/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.NoncyclicAbsorbH3Split
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Case `h = 3`, Part (A) shared setup: Lemma N14a, `h3CubicP`, `GL₃`-equivariance, symmetrization

Shared infrastructure for the regular elliptic hard core (`h = 3`, `β(V, K) = 0`, all `p ≥ 2`):

1. `h3_funcRank_eq_three_of_no_eigen`: an elliptic pencil forces `alg.funcRank χ = 3` for all
   nonzero `χ`.
2. `absorbAlg_density_of_N14a` (Lemma N14a): when `alg.funcRank χ = 3` for all `χ ≠ 0`, any
   nondegenerate linear/bilinear term (`α ≠ 0 ∨ (b ≠ 0 ∧ ι ≠ 0)`) directly yields the `p ^ 5`
   density bound for all primes `p ≥ 2`.
3. `h3Phi`, `h3CubicP`, `h3EvalCubic_eq_trace_mul_P`: exact trace formulation
   `χ(T(z)) = tr(M_χ · P(Z))` for all `p ≥ 2`, with `GL₃`-equivariance
   `h3CubicP_mul_left`, `h3CubicP_mul_transpose_gl`, and `trace_mul_h3CubicP_mul_transpose_gl`.
4. `h3SymmD`, `h3CubicP_symm_trace_zero`, `trace_mul_h3CubicP_symm_eq`: traceless symmetrization
   for `p ≠ 3`.
5. `absorbAlg_density_of_cubic_bound`: reduces `evalAbsorb = 0` on `X × V ^ m` to the purely cubic
   system `tr(M₁ P(Z)) = tr(M₂ P(Z)) = 0` on `Fin 3 → Fin m → ZMod p`.
-/

public section

namespace AmitClass3Rank2

open Matrix Multiplicative

section CoreHelpers

private theorem finrank_range_add_ker_h3c {K V U : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup U] [Module K U] (f : V →ₗ[K] U) :
    Module.finrank K (LinearMap.range f) + Module.finrank K (LinearMap.ker f) =
      Module.finrank K V := by
  rw [← LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange f)]
  exact Submodule.finrank_quotient_add_finrank (LinearMap.ker f)

private theorem finrank_linearMap_eq_h3c {K V U : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup U] [Module K U] [Module.Finite K U] :
    Module.finrank K (V →ₗ[K] U) = Module.finrank K V * Module.finrank K U := by
  let b := Module.finBasis K V
  let e : (V →ₗ[K] U) ≃ₗ[K] (Fin (Module.finrank K V) → U) :=
    { toFun := fun f i => f (b i)
      invFun := fun g => b.constr K g
      left_inv := fun f => b.ext fun i => by simp
      right_inv := fun g => funext fun i => by simp
      map_add' := fun _ _ => funext fun _ => rfl
      map_smul' := fun _ _ => funext fun _ => rfl }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

private theorem natCard_eq_pow_finrank_zmod (p : ℕ) [Fact p.Prime] {U : Type*}
    [AddCommGroup U] [Module (ZMod p) U] [Finite U] :
    Nat.card U = p ^ Module.finrank (ZMod p) U := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]

private theorem card_fiber_eq_ker {p : ℕ} [Fact p.Prime] {U Y : Type*}
    [AddCommGroup U] [Module (ZMod p) U] [AddCommGroup Y] [Module (ZMod p) Y]
    (f : U →ₗ[ZMod p] Y) {y : Y} (hy : y ∈ LinearMap.range f) :
    Nat.card {u : U // f u = y} = Nat.card (LinearMap.ker f) := by
  obtain ⟨u₀, hu₀⟩ := hy
  let e : {u : U // f u = y} ≃ LinearMap.ker f :=
    { toFun := fun u => ⟨u.1 - u₀, by
        rw [LinearMap.mem_ker, map_sub, u.2, hu₀, sub_self]⟩
      invFun := fun k => ⟨k.1 + u₀, by
        rw [map_add, LinearMap.mem_ker.mp k.2, zero_add, hu₀]⟩
      left_inv := fun u => Subtype.ext (sub_add_cancel u.1 u₀)
      right_inv := fun k => Subtype.ext (add_sub_cancel_right k.1 u₀) }
  exact Nat.card_congr e

private theorem card_add_eq_zero_of_mem_range {p : ℕ} [Fact p.Prime] {U Y : Type*}
    [AddCommGroup U] [Module (ZMod p) U] [Finite U]
    [AddCommGroup Y] [Module (ZMod p) Y]
    (f : U →ₗ[ZMod p] Y) {y : Y} (hy : y ∈ LinearMap.range f) :
    p ^ Module.finrank (ZMod p) (LinearMap.range f) * Nat.card {u : U // f u + y = 0} =
      Nat.card U := by
  have : Module.Finite (ZMod p) U := Module.Finite.of_finite
  have hneg : -y ∈ LinearMap.range f := Submodule.neg_mem _ hy
  have hiff : ∀ u : U, f u + y = 0 ↔ f u = -y := fun u => eq_neg_iff_add_eq_zero.symm
  have hcard : Nat.card {u : U // f u + y = 0} = Nat.card (LinearMap.ker f) := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight hiff)]
    exact card_fiber_eq_ker f hneg
  rw [hcard, natCard_eq_pow_finrank_zmod p, natCard_eq_pow_finrank_zmod p, ← pow_add,
    finrank_range_add_ker_h3c f]

private def projFunc (p : ℕ) [Fact p.Prime] :
    Option (ZMod p) → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p
  | none => LinearMap.snd (ZMod p) (ZMod p) (ZMod p)
  | some t =>
      LinearMap.fst (ZMod p) (ZMod p) (ZMod p) + t • LinearMap.snd (ZMod p) (ZMod p) (ZMod p)

private theorem projFunc_ne_zero {p : ℕ} [Fact p.Prime] (o : Option (ZMod p)) :
    projFunc p o ≠ 0 := by
  cases o with
  | none =>
    intro h
    have h1 := LinearMap.congr_fun h (0, 1)
    simp [projFunc] at h1
  | some t =>
    intro h
    have h1 := LinearMap.congr_fun h (1, 0)
    simp [projFunc] at h1

private theorem exists_func_ker_eq_span {p : ℕ} [Fact p.Prime]
    (d : ZMod p × ZMod p) (hd : d ≠ 0) :
    ∃ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p,
      χ ≠ 0 ∧ ∀ y : ZMod p × ZMod p, χ y = 0 ↔ ∃ t : ZMod p, y = t • d := by
  let χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p :=
    d.2 • LinearMap.fst (ZMod p) (ZMod p) (ZMod p) -
      d.1 • LinearMap.snd (ZMod p) (ZMod p) (ZMod p)
  have hχ_apply : ∀ y : ZMod p × ZMod p, χ y = d.2 * y.1 - d.1 * y.2 := fun _ => rfl
  have hχ_ne : χ ≠ 0 := by
    intro h
    by_cases h1 : d.1 = 0
    · have h2 : d.2 ≠ 0 := fun h2 => hd (Prod.ext h1 h2)
      have hev := LinearMap.congr_fun h (1, 0)
      rw [hχ_apply] at hev
      simp at hev
      exact h2 hev
    · have hev := LinearMap.congr_fun h (0, 1)
      rw [hχ_apply] at hev
      simp at hev
      exact h1 hev
  refine ⟨χ, hχ_ne, fun y => ⟨fun hy => ?_, ?_⟩⟩
  · rw [hχ_apply] at hy
    by_cases h1 : d.1 = 0
    · have h2 : d.2 ≠ 0 := fun h2 => hd (Prod.ext h1 h2)
      rw [h1, zero_mul, sub_zero] at hy
      have hy1 : y.1 = 0 := (mul_eq_zero.mp hy).resolve_left h2
      refine ⟨d.2⁻¹ * y.2, Prod.ext ?_ ?_⟩
      · simp [h1, hy1]
      · simp [← mul_assoc, mul_comm (d.2⁻¹ * y.2), ← mul_assoc, mul_inv_cancel₀ h2]
    · refine ⟨d.1⁻¹ * y.1, Prod.ext ?_ ?_⟩
      · simp [mul_comm (d.1⁻¹ * y.1), ← mul_assoc, mul_inv_cancel₀ h1]
      · have hmul : d.1 * (d.1⁻¹ * y.1 * d.2) = d.1 * y.2 := by
          calc d.1 * (d.1⁻¹ * y.1 * d.2) = (d.1 * d.1⁻¹) * y.1 * d.2 := by ring
            _ = d.2 * y.1 := by rw [mul_inv_cancel₀ h1, one_mul, mul_comm]
            _ = d.1 * y.2 := sub_eq_zero.mp hy
        exact (mul_left_cancel₀ h1 hmul).symm
  · rintro ⟨t, rfl⟩
    rw [hχ_apply]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

private theorem linearMap_prod_apply {p : ℕ} [Fact p.Prime]
    (χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p) (d : ZMod p × ZMod p) :
    χ d = χ (1, 0) * d.1 + χ (0, 1) * d.2 := by
  have hxy : d = d.1 • ((1 : ZMod p), (0 : ZMod p)) + d.2 • ((0 : ZMod p), (1 : ZMod p)) := by
    ext <;> simp
  conv_lhs => rw [hxy]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

private theorem surjective_iff_forall_projFunc {p : ℕ} [Fact p.Prime] {X : Type*}
    [AddCommGroup X] [Module (ZMod p) X] (f : X →ₗ[ZMod p] (ZMod p × ZMod p)) :
    Function.Surjective f ↔ ∀ o : Option (ZMod p), (projFunc p o).comp f ≠ 0 := by
  constructor
  · intro hsurj o hcomp
    apply projFunc_ne_zero o
    refine LinearMap.ext fun d => ?_
    obtain ⟨x, rfl⟩ := hsurj d
    exact LinearMap.congr_fun hcomp x
  · intro hall
    have hkill : ∀ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 → χ.comp f ≠ 0 := by
      intro χ hχ hcomp
      by_cases hc1 : χ (1, 0) = 0
      · have hc2 : χ (0, 1) ≠ 0 := by
          intro hc2
          apply hχ
          refine LinearMap.ext fun d => ?_
          rw [linearMap_prod_apply χ d, hc1, hc2]; simp
        have hχeq : χ = χ (0, 1) • projFunc p none := by
          refine LinearMap.ext fun d => ?_
          rw [linearMap_prod_apply χ d, hc1]; simp [projFunc]
        apply hall none
        refine LinearMap.ext fun x => ?_
        have hx := LinearMap.congr_fun hcomp x
        rw [LinearMap.comp_apply, hχeq, LinearMap.smul_apply, smul_eq_mul,
          LinearMap.zero_apply] at hx
        exact (mul_eq_zero.mp hx).resolve_left hc2
      · have hχeq : χ = χ (1, 0) • projFunc p (some ((χ (1, 0))⁻¹ * χ (0, 1))) := by
          refine LinearMap.ext fun d => ?_
          rw [linearMap_prod_apply χ d]
          simp only [projFunc, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.fst_apply,
            LinearMap.snd_apply, smul_eq_mul]
          rw [mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hc1, one_mul]
        apply hall (some ((χ (1, 0))⁻¹ * χ (0, 1)))
        refine LinearMap.ext fun x => ?_
        have hx := LinearMap.congr_fun hcomp x
        rw [LinearMap.comp_apply, hχeq, LinearMap.smul_apply, smul_eq_mul,
          LinearMap.zero_apply] at hx
        exact (mul_eq_zero.mp hx).resolve_left hc1
    by_contra hnsurj
    have hlt : LinearMap.range f ≠ ⊤ := fun htop => hnsurj (LinearMap.range_eq_top.mp htop)
    have hle : Module.finrank (ZMod p) (LinearMap.range f) ≤ 1 := by
      have hle2 : Module.finrank (ZMod p) (LinearMap.range f) ≤ 2 := by
        calc Module.finrank (ZMod p) (LinearMap.range f)
            ≤ Module.finrank (ZMod p) (ZMod p × ZMod p) := Submodule.finrank_le _
          _ = 2 := by rw [Module.finrank_prod, Module.finrank_self]
      by_contra hgt
      have heq2 : Module.finrank (ZMod p) (LinearMap.range f) = 2 := by omega
      exact hlt (Submodule.eq_top_of_finrank_eq
        (by rw [heq2, Module.finrank_prod, Module.finrank_self]))
    by_cases hbot : LinearMap.range f = ⊥
    · apply hkill (projFunc p none) (projFunc_ne_zero none)
      refine LinearMap.ext fun x => ?_
      have hx : f x ∈ (⊥ : Submodule (ZMod p) (ZMod p × ZMod p)) := hbot ▸ ⟨x, rfl⟩
      rw [LinearMap.comp_apply, (Submodule.mem_bot _).mp hx, map_zero, LinearMap.zero_apply]
    · have hne_bot : ∃ d ∈ LinearMap.range f, d ≠ 0 := by
        by_contra hnone; push Not at hnone
        exact hbot (eq_bot_iff.mpr fun d hd => (Submodule.mem_bot _).mpr (hnone d hd))
      obtain ⟨d, hd_mem, hd_ne⟩ := hne_bot
      obtain ⟨χ, hχ_ne, hker⟩ := exists_func_ker_eq_span d hd_ne
      have hspan_le : Submodule.span (ZMod p) {d} ≤ LinearMap.range f :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hd_mem)
      have hspan_dim : Module.finrank (ZMod p) (Submodule.span (ZMod p) {d}) = 1 :=
        finrank_span_singleton hd_ne
      have hrg_eq : LinearMap.range f = Submodule.span (ZMod p) {d} :=
        (Submodule.eq_of_le_of_finrank_le hspan_le (by omega)).symm
      apply hkill χ hχ_ne
      refine LinearMap.ext fun x => ?_
      have hx : f x ∈ Submodule.span (ZMod p) {d} := hrg_eq ▸ ⟨x, rfl⟩
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hx
      rw [LinearMap.comp_apply, LinearMap.zero_apply]
      exact (hker (f x)).mpr ⟨t, ht.symm⟩

private theorem exists_dual_eq_one (p : ℕ) [Fact p.Prime] {W : Type*}
    [AddCommGroup W] [Module (ZMod p) W] [Finite W] {w : W} (hw : w ≠ 0) :
    ∃ η : W →ₗ[ZMod p] ZMod p, η w = 1 := by
  have : Module.Finite (ZMod p) W := Module.Finite.of_finite
  let bW := Module.finBasis (ZMod p) W
  have hex : ∃ i, bW.repr w i ≠ 0 := by
    by_contra hall; push Not at hall
    exact hw (bW.repr.injective (Finsupp.ext fun i => by simpa using hall i))
  obtain ⟨i, hi⟩ := hex
  refine ⟨(bW.repr w i)⁻¹ • bW.coord i, ?_⟩
  simp [smul_eq_mul, inv_mul_cancel₀ hi]

private noncomputable def h3CoordEquiv {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    (alg : AbsorbAlg p V W) {e : Fin 3 → V} (he : LinearIndependent (ZMod p) e)
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer) :
    (Fin 3 → ZMod p) × alg.actionKer ≃ V :=
  Equiv.ofBijective (fun yk => (∑ α : Fin 3, yk.1 α • e α) + yk.2.1)
    ⟨by
      rintro ⟨y₁, k₁⟩ ⟨y₂, k₂⟩ heq
      dsimp only at heq
      have hdiff : ∑ α : Fin 3, (y₁ α - y₂ α) • e α = k₂.1 - k₁.1 := by
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [sub_eq_iff_eq_add, sub_add_eq_add_sub, eq_sub_iff_add_eq, heq, add_comm]
      have hmem_span : ∑ α : Fin 3, (y₁ α - y₂ α) • e α ∈
          Submodule.span (ZMod p) (Set.range e) :=
        Submodule.sum_mem _ fun α _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
      have hmem_ker : ∑ α : Fin 3, (y₁ α - y₂ α) • e α ∈ alg.actionKer :=
        hdiff ▸ alg.actionKer.sub_mem k₂.2 k₁.2
      have h0 : ∑ α : Fin 3, (y₁ α - y₂ α) • e α = 0 := by
        have hbot : ∑ α : Fin 3, (y₁ α - y₂ α) • e α ∈
            Submodule.span (ZMod p) (Set.range e) ⊓ alg.actionKer := ⟨hmem_span, hmem_ker⟩
        rw [hc.disjoint.eq_bot] at hbot
        exact (Submodule.mem_bot _).mp hbot
      have hk_eq : k₁ = k₂ := Subtype.ext (sub_eq_zero.mp (hdiff.symm.trans h0)).symm
      have hy_eq : y₁ = y₂ := funext fun α =>
        sub_eq_zero.mp (Fintype.linearIndependent_iff.mp he (fun α => y₁ α - y₂ α) h0 α)
      exact Prod.ext hy_eq hk_eq,
     by
      intro v
      have hv : v ∈ Submodule.span (ZMod p) (Set.range e) ⊔ alg.actionKer := by
        rw [hc.codisjoint.eq_top]; trivial
      obtain ⟨u, hu, k, hk, rfl⟩ := Submodule.mem_sup.mp hv
      obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).mp hu
      refine ⟨(y, ⟨k, hk⟩), ?_⟩
      dsimp only
      rw [hy]⟩

private noncomputable def h3CoordProj {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    (alg : AbsorbAlg p V W) {e : Fin 3 → V} (he : LinearIndependent (ZMod p) e)
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer) :
    V →ₗ[ZMod p] (Fin 3 → ZMod p) :=
  let eV := h3CoordEquiv alg he hc
  { toFun := fun v => (eV.symm v).1
    map_add' := fun v₁ v₂ => by
      have hsum : eV ((eV.symm v₁).1 + (eV.symm v₂).1, (eV.symm v₁).2 + (eV.symm v₂).2) =
          v₁ + v₂ := by
        have h1 : (∑ α : Fin 3, (eV.symm v₁).1 α • e α) + (eV.symm v₁).2.1 = v₁ :=
          eV.apply_symm_apply v₁
        have h2 : (∑ α : Fin 3, (eV.symm v₂).1 α • e α) + (eV.symm v₂).2.1 = v₂ :=
          eV.apply_symm_apply v₂
        change (∑ α : Fin 3, ((eV.symm v₁).1 α + (eV.symm v₂).1 α) • e α) +
            ((eV.symm v₁).2.1 + (eV.symm v₂).2.1) = v₁ + v₂
        simp only [add_smul, Finset.sum_add_distrib]
        conv_rhs => rw [← h1, ← h2]
        abel
      have hsymm : eV.symm (v₁ + v₂) =
          ((eV.symm v₁).1 + (eV.symm v₂).1, (eV.symm v₁).2 + (eV.symm v₂).2) := by
        rw [← hsum, eV.symm_apply_apply]
      exact congrArg Prod.fst hsymm
    map_smul' := fun c v => by
      have hsmul : eV (c • (eV.symm v).1, c • (eV.symm v).2) = c • v := by
        have h1 : (∑ α : Fin 3, (eV.symm v).1 α • e α) + (eV.symm v).2.1 = v :=
          eV.apply_symm_apply v
        change (∑ α : Fin 3, (c * (eV.symm v).1 α) • e α) + c • (eV.symm v).2.1 = c • v
        simp only [mul_smul, ← Finset.smul_sum, ← smul_add, h1]
      have hsymm : eV.symm (c • v) = (c • (eV.symm v).1, c • (eV.symm v).2) := by
        rw [← hsmul, eV.symm_apply_apply]
      exact congrArg Prod.fst hsymm }

private theorem h3CoordProj_surj {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    (alg : AbsorbAlg p V W) {e : Fin 3 → V} (he : LinearIndependent (ZMod p) e)
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer) :
    Function.Surjective (h3CoordProj alg he hc) := fun y => by
  refine ⟨∑ α : Fin 3, y α • e α, ?_⟩
  let eV := h3CoordEquiv alg he hc
  have h : eV (y, 0) = ∑ α : Fin 3, y α • e α := by
    change (∑ α : Fin 3, y α • e α) + 0 = _
    rw [add_zero]
  change (eV.symm (∑ α : Fin 3, y α • e α)).1 = y
  rw [← h, eV.symm_apply_apply]

private theorem Γ_eq_sum_h3CoordProj {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    (alg : AbsorbAlg p V W) {e : Fin 3 → V} (he : LinearIndependent (ZMod p) e)
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer) (v : V) :
    alg.Γ v = alg.Γ (∑ α : Fin 3, h3CoordProj alg he hc v α • e α) := by
  let eV := h3CoordEquiv alg he hc
  have hv : (∑ α : Fin 3, (eV.symm v).1 α • e α) + (eV.symm v).2.1 = v :=
    eV.apply_symm_apply v
  have hk : alg.Γ (eV.symm v).2.1 = 0 := LinearMap.mem_ker.mp (eV.symm v).2.2
  conv_lhs => rw [← hv]
  rw [map_add, hk, add_zero]
  rfl

private theorem isPolyMap_cubic_shift {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    (alg : AbsorbAlg p V W) {m : ℕ} (c : Fin m → Fin m → Fin m → ZMod p)
    (χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p)
    (U : Submodule (ZMod p) (Fin m → V)) (z₀ : Fin m → V) :
    IsPolyMap p 3 (fun u : Multiplicative U =>
      χ (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
        c r l s • alg.Γ (z₀ s + (toAdd u).1 s)
          (alg.β (z₀ r + (toAdd u).1 r) (z₀ l + (toAdd u).1 l)))) := by
  have hsum_eq : (fun u : Multiplicative U =>
      χ (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
        c r l s • alg.Γ (z₀ s + (toAdd u).1 s)
          (alg.β (z₀ r + (toAdd u).1 r) (z₀ l + (toAdd u).1 l)))) =
      fun u => ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
        c r l s * χ (alg.Γ (z₀ s + (toAdd u).1 s)
          (alg.β (z₀ r + (toAdd u).1 r) (z₀ l + (toAdd u).1 l))) := by
    funext u
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [hsum_eq]
  let pU : Fin m → U →ₗ[ZMod p] V := fun i => (LinearMap.proj i).comp U.subtype
  refine IsPolyMap.sum Finset.univ fun r _ => IsPolyMap.sum Finset.univ fun l _ =>
    IsPolyMap.sum Finset.univ fun s _ => ?_
  have hc : IsPolyMap p 0 (fun _ : Multiplicative U => c r l s) := IsPolyMap.const (c r l s)
  suffices hinner : IsPolyMap p 3 (fun u : Multiplicative U =>
      χ (alg.Γ (z₀ s + (toAdd u).1 s)
        (alg.β (z₀ r + (toAdd u).1 r) (z₀ l + (toAdd u).1 l)))) by
    simpa using hc.mul hinner
  have hexp : ∀ u : Multiplicative U,
      χ (alg.Γ (z₀ s + (toAdd u).1 s)
        (alg.β (z₀ r + (toAdd u).1 r) (z₀ l + (toAdd u).1 l))) =
      χ (alg.Γ (z₀ s) (alg.β (z₀ r) (z₀ l))) +
      χ (alg.Γ (z₀ s) (alg.β (z₀ r) ((toAdd u).1 l))) +
      χ (alg.Γ (z₀ s) (alg.β ((toAdd u).1 r) (z₀ l))) +
      χ (alg.Γ (z₀ s) (alg.β ((toAdd u).1 r) ((toAdd u).1 l))) +
      χ (alg.Γ ((toAdd u).1 s) (alg.β (z₀ r) (z₀ l))) +
      χ (alg.Γ ((toAdd u).1 s) (alg.β (z₀ r) ((toAdd u).1 l))) +
      χ (alg.Γ ((toAdd u).1 s) (alg.β ((toAdd u).1 r) (z₀ l))) +
      χ (alg.Γ ((toAdd u).1 s) (alg.β ((toAdd u).1 r) ((toAdd u).1 l))) := by
    intro u
    simp only [map_add, LinearMap.add_apply]
    ring
  simp_rw [hexp]
  have h0 : IsPolyMap p 3 (fun _ : Multiplicative U =>
      χ (alg.Γ (z₀ s) (alg.β (z₀ r) (z₀ l)))) :=
    (IsPolyMap.const _).mono (by omega)
  have h1 : IsPolyMap p 3 (fun u : Multiplicative U =>
      χ (alg.Γ (z₀ s) (alg.β (z₀ r) ((toAdd u).1 l)))) :=
    (isPolyMap_linearMap (((χ.comp (alg.Γ (z₀ s))).comp (alg.β (z₀ r))).comp (pU l))).mono
      (by omega)
  have h2 : IsPolyMap p 3 (fun u : Multiplicative U =>
      χ (alg.Γ (z₀ s) (alg.β ((toAdd u).1 r) (z₀ l)))) :=
    (isPolyMap_linearMap (((χ.comp (alg.Γ (z₀ s))).comp (alg.β.flip (z₀ l))).comp (pU r))).mono
      (by omega)
  have h3 : IsPolyMap p 3 (fun u : Multiplicative U =>
      χ (alg.Γ (z₀ s) (alg.β ((toAdd u).1 r) ((toAdd u).1 l)))) :=
    (isPolyMap_bilinear
      ((LinearMap.llcomp (ZMod p) V W (ZMod p) (χ.comp (alg.Γ (z₀ s)))).comp alg.β)
      (pU r) (pU l)).mono (by omega)
  have h4 : IsPolyMap p 3 (fun u : Multiplicative U =>
      χ (alg.Γ ((toAdd u).1 s) (alg.β (z₀ r) (z₀ l)))) :=
    (isPolyMap_linearMap ((χ.comp (alg.Γ.flip (alg.β (z₀ r) (z₀ l)))).comp (pU s))).mono
      (by omega)
  have h5 : IsPolyMap p 3 (fun u : Multiplicative U =>
      χ (alg.Γ ((toAdd u).1 s) (alg.β (z₀ r) ((toAdd u).1 l)))) :=
    (isPolyMap_bilinear
      ((LinearMap.llcomp (ZMod p) W (ZMod p × ZMod p) (ZMod p) χ).comp alg.Γ)
      (pU s) ((alg.β (z₀ r)).comp (pU l))).mono (by omega)
  have h6 : IsPolyMap p 3 (fun u : Multiplicative U =>
      χ (alg.Γ ((toAdd u).1 s) (alg.β ((toAdd u).1 r) (z₀ l)))) :=
    (isPolyMap_bilinear
      ((LinearMap.llcomp (ZMod p) W (ZMod p × ZMod p) (ZMod p) χ).comp alg.Γ)
      (pU s) ((alg.β.flip (z₀ l)).comp (pU r))).mono (by omega)
  let T3 : V →ₗ[ZMod p] V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p :=
    { toFun := fun a =>
        { toFun := fun b => χ.comp (alg.Γ.flip (alg.β a b))
          map_add' := fun b₁ b₂ => LinearMap.ext fun e => by
            change χ (alg.Γ e (alg.β a (b₁ + b₂))) = _
            rw [map_add, map_add, map_add]; rfl
          map_smul' := fun k b => LinearMap.ext fun e => by
            change χ (alg.Γ e (alg.β a (k • b))) = _
            rw [map_smul, map_smul, map_smul]; rfl }
      map_add' := fun a₁ a₂ => LinearMap.ext fun b => LinearMap.ext fun e => by
        change χ (alg.Γ e (alg.β (a₁ + a₂) b)) = _
        rw [map_add, LinearMap.add_apply, map_add, map_add]; rfl
      map_smul' := fun k a => LinearMap.ext fun b => LinearMap.ext fun e => by
        change χ (alg.Γ e (alg.β (k • a) b)) = _
        rw [map_smul, LinearMap.smul_apply, map_smul, map_smul]; rfl }
  have h7 : IsPolyMap p 3 (fun u : Multiplicative U =>
      χ (alg.Γ ((toAdd u).1 s) (alg.β ((toAdd u).1 r) ((toAdd u).1 l)))) :=
    isPolyMap_trilinear T3 (pU r) (pU l) (pU s)
  exact ((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7

end CoreHelpers

/-! ### 1. Full functional rank from an elliptic pencil -/

section H3FuncRank

/-- If no nonzero pencil matrix `h3Pencil alg e χ` has an eigenvalue in `ZMod p`, then every
nonzero `χ` has full functional rank `alg.funcRank χ = 3`. -/
theorem h3_funcRank_eq_three_of_no_eigen {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W) (hW : Module.finrank (ZMod p) W = 3)
    (_hβK : ∀ v, ∀ k ∈ alg.actionKer, alg.β v k = 0)
    {e : Fin 3 → V} (_he : LinearIndependent (ZMod p) e)
    (_hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer)
    (hno_eig : ∀ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 →
      ∀ n : Fin 3 → ZMod p, n ≠ 0 → ∀ μ : ZMod p, h3Pencil alg e χ *ᵥ n ≠ μ • n) :
    ∀ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 → alg.funcRank χ = 3 := by
  have : Module.Finite (ZMod p) W := Module.Finite.of_finite
  intro χ hχ
  set M := h3Pencil alg e χ
  have hdet : M.det ≠ 0 := by
    intro h0
    obtain ⟨n, hn, hMn⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hno_eig χ hχ n hn 0 (by simpa using hMn)
  have hdetT : Mᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hMt_inj : ∀ c : Fin 3 → ZMod p, Mᵀ *ᵥ c = 0 → c = 0 := by
    intro c hc
    by_contra hne
    exact hdetT (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hne, hc⟩)
  let Φ : V →ₗ[ZMod p] (W →ₗ[ZMod p] ZMod p) :=
    (LinearMap.llcomp (ZMod p) W (ZMod p × ZMod p) (ZMod p) χ).comp alg.Γ
  let rows : Fin 3 → (W →ₗ[ZMod p] ZMod p) := fun j => Φ (e j)
  have hrows_ind : LinearIndependent (ZMod p) rows := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hMt : Mᵀ *ᵥ c = 0 := by
      funext i
      have h0 : (∑ j : Fin 3, c j • rows j) (h3wB alg e i) = 0 := by
        rw [hc]; rfl
      simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, rows, Φ,
        LinearMap.comp_apply, LinearMap.llcomp_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, M, h3Pencil, Matrix.of_apply, mul_comm, Pi.zero_apply] using h0
    exact fun j => congrFun (hMt_inj c hMt) j
  have hspan_le : Submodule.span (ZMod p) (Set.range rows) ≤ LinearMap.range Φ :=
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact ⟨e j, rfl⟩)
  have hle1 : 3 ≤ alg.funcRank χ := by
    have h1 := Submodule.finrank_mono hspan_le
    rwa [finrank_span_eq_card hrows_ind, Fintype.card_fin] at h1
  have hle2 : alg.funcRank χ ≤ 3 := by
    calc alg.funcRank χ
        ≤ Module.finrank (ZMod p) (W →ₗ[ZMod p] ZMod p) := Submodule.finrank_le _
      _ = Module.finrank (ZMod p) W * Module.finrank (ZMod p) (ZMod p) :=
            finrank_linearMap_eq_h3c
      _ = 3 := by rw [hW, Module.finrank_self, mul_one]
  omega

end H3FuncRank

/-! ### 2. Lemma N14a (reduction to purely cubic `T`) -/

section LemmaN14a

private theorem card_evalAbsorb_eq_sum {p : ℕ} [Fact p.Prime] {V W X : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    [AddCommGroup W] [Module (ZMod p) W]
    [AddCommGroup X] [Module (ZMod p) X] [Fintype X]
    (alg : AbsorbAlg p V W) (α : X →ₗ[ZMod p] (ZMod p × ZMod p)) (ι : X →ₗ[ZMod p] W)
    {m : ℕ} (b : Fin m → ZMod p) (c : Fin m → Fin m → Fin m → ZMod p) :
    Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} =
      ∑ z : Fin m → V, Nat.card {x : X // evalAbsorb alg α ι b c x z = 0} := by
  classical
  let eSig : {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} ≃
      Σ z : Fin m → V, {x : X // evalAbsorb alg α ι b c x z = 0} :=
    { toFun := fun xz => ⟨xz.1.2, ⟨xz.1.1, xz.2⟩⟩
      invFun := fun zx => ⟨(zx.2.1, zx.1), zx.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr eSig, Nat.card_eq_fintype_card, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun _ _ => (Nat.card_eq_fintype_card).symm

private theorem n14a_case0 {p : ℕ} [Fact p.Prime] {V W X : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W]
    [AddCommGroup X] [Module (ZMod p) X] [Finite X]
    (alg : AbsorbAlg p V W)
    (α : X →ₗ[ZMod p] (ZMod p × ZMod p)) (ι : X →ₗ[ZMod p] W)
    {m : ℕ} (b : Fin m → ZMod p) (c : Fin m → Fin m → Fin m → ZMod p)
    (hbi : b = 0 ∨ ι = 0) (hα : α ≠ 0) :
    Nat.card (X × (Fin m → V)) ≤ p ^ 5 *
      Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} := by
  classical
  have hp : p.Prime := Fact.out
  have : Fintype V := Fintype.ofFinite V
  have : Fintype X := Fintype.ofFinite X
  have : Module.Finite (ZMod p) V := Module.Finite.of_finite
  have : Module.Finite (ZMod p) X := Module.Finite.of_finite
  let T : (Fin m → V) → ZMod p × ZMod p := fun z =>
    ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m, c r l s • alg.Γ (z s) (alg.β (z r) (z l))
  have heval0 : ∀ x z, evalAbsorb alg α ι b c x z = α x + T z := fun x z => by
    unfold evalAbsorb
    rcases hbi with rfl | rfl <;> simp [T]
  have hα_le2 : Module.finrank (ZMod p) (LinearMap.range α) ≤ 2 := by
    calc Module.finrank (ZMod p) (LinearMap.range α)
        ≤ Module.finrank (ZMod p) (ZMod p × ZMod p) := Submodule.finrank_le _
      _ = 2 := by rw [Module.finrank_prod, Module.finrank_self]
  have hα_pos : 0 < Module.finrank (ZMod p) (LinearMap.range α) := by
    by_contra h0
    have hbot : LinearMap.range α = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    apply hα
    refine LinearMap.ext fun x => ?_
    have hx : α x ∈ (⊥ : Submodule (ZMod p) (ZMod p × ZMod p)) := hbot ▸ ⟨x, rfl⟩
    exact (Submodule.mem_bot _).mp hx
  by_cases hrk2 : Module.finrank (ZMod p) (LinearMap.range α) = 2
  · have htop : LinearMap.range α = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hrk2, Module.finrank_prod, Module.finrank_self])
    have hfib : ∀ z : Fin m → V,
        p ^ 2 * Nat.card {x : X // evalAbsorb alg α ι b c x z = 0} = Nat.card X := fun z => by
      simp_rw [heval0]
      have h := card_add_eq_zero_of_mem_range α (y := T z) (htop ▸ Submodule.mem_top)
      rwa [hrk2] at h
    have htot : p ^ 2 *
        Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} =
        Nat.card (X × (Fin m → V)) := by
      rw [card_evalAbsorb_eq_sum, Finset.mul_sum, Nat.card_prod]
      simp_rw [hfib]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, mul_comm]
    rw [← htot]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos (by omega))
  · have hrk1 : Module.finrank (ZMod p) (LinearMap.range α) = 1 := by omega
    have hne_bot : LinearMap.range α ≠ ⊥ := fun hbot => by
      rw [hbot, finrank_bot] at hrk1; omega
    have hex_d : ∃ d ∈ LinearMap.range α, d ≠ 0 := by
      by_contra hnone; push Not at hnone
      exact hne_bot (eq_bot_iff.mpr fun d hd => (Submodule.mem_bot _).mpr (hnone d hd))
    obtain ⟨d, hd_mem, hd_ne⟩ := hex_d
    obtain ⟨χ, _, hker⟩ := exists_func_ker_eq_span d hd_ne
    have hrg_eq : LinearMap.range α = Submodule.span (ZMod p) {d} :=
      (Submodule.eq_of_le_of_finrank_le
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hd_mem))
        (by rw [hrk1, finrank_span_singleton hd_ne])).symm
    have hmem_iff : ∀ y : ZMod p × ZMod p, y ∈ LinearMap.range α ↔ χ y = 0 := fun y => by
      rw [hrg_eq, Submodule.mem_span_singleton, hker]
      exact ⟨fun ⟨t, ht⟩ => ⟨t, ht.symm⟩, fun ⟨t, ht⟩ => ⟨t, ht.symm⟩⟩
    let TopU : Submodule (ZMod p) (Fin m → V) := ⊤
    have hpoly : IsPolyMap p 3 (fun u : Multiplicative TopU => χ (T (toAdd u).1)) := by
      simpa [T] using isPolyMap_cubic_shift alg c χ TopU 0
    have hT0 : T 0 = 0 := by
      simp only [T, Pi.zero_apply, map_zero, smul_zero, Finset.sum_const_zero]
    have hwarn := card_zeros_system_ge (p := p) (isPGroup_multiplicative_zmod (U := TopU))
      (ι := Unit) (f := fun _ u => χ (T (toAdd u).1)) (k := fun _ => 3)
      (fun _ => hpoly) (1 : Multiplicative TopU) (fun _ => by
        change χ (T (0 : Fin m → V)) = 0
        rw [hT0, map_zero])
    have htop_equiv : TopU ≃ (Fin m → V) :=
      { toFun := Subtype.val
        invFun := fun z => ⟨z, trivial⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcard_z : Nat.card (Fin m → V) ≤
        p ^ 3 * Nat.card {z : Fin m → V // χ (T z) = 0} := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_unit, smul_eq_mul, one_mul,
        Nat.card_congr toAdd, Nat.card_congr htop_equiv] at hwarn
      refine hwarn.trans (Nat.mul_le_mul_left _ (le_of_eq (Nat.card_congr ?_)))
      exact
        { toFun := fun u => ⟨(toAdd u.1).1, u.2 ()⟩
          invFun := fun z => ⟨ofAdd ⟨z.1, trivial⟩, fun _ => z.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hfib : ∀ z : Fin m → V, χ (T z) = 0 →
        p * Nat.card {x : X // evalAbsorb alg α ι b c x z = 0} = Nat.card X := fun z hz => by
      simp_rw [heval0]
      have h := card_add_eq_zero_of_mem_range α ((hmem_iff (T z)).mpr hz)
      rwa [hrk1, pow_one] at h
    have hsub_le : Nat.card {z : Fin m → V // χ (T z) = 0} * Nat.card X ≤
        p * Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} := by
      rw [card_evalAbsorb_eq_sum, Finset.mul_sum]
      have h1 : Nat.card {z : Fin m → V // χ (T z) = 0} * Nat.card X =
          ∑ z ∈ Finset.univ.filter (fun z : Fin m → V => χ (T z) = 0), Nat.card X := by
        rw [Finset.sum_const, smul_eq_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [h1]
      calc ∑ z ∈ Finset.univ.filter (fun z : Fin m → V => χ (T z) = 0), Nat.card X
          = ∑ z ∈ Finset.univ.filter (fun z : Fin m → V => χ (T z) = 0),
              p * Nat.card {x : X // evalAbsorb alg α ι b c x z = 0} :=
              Finset.sum_congr rfl fun z hz => (hfib z (Finset.mem_filter.mp hz).2).symm
        _ ≤ ∑ z : Fin m → V, p * Nat.card {x : X // evalAbsorb alg α ι b c x z = 0} :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    calc Nat.card (X × (Fin m → V))
        = Nat.card (Fin m → V) * Nat.card X := by rw [Nat.card_prod, mul_comm]
      _ ≤ p ^ 3 * Nat.card {z : Fin m → V // χ (T z) = 0} * Nat.card X :=
            Nat.mul_le_mul_right _ hcard_z
      _ = p ^ 3 * (Nat.card {z : Fin m → V // χ (T z) = 0} * Nat.card X) := by ring
      _ ≤ p ^ 3 * (p *
            Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0}) :=
            Nat.mul_le_mul_left _ hsub_le
      _ = p ^ 4 *
            Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} := by ring
      _ ≤ p ^ 5 *
            Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos (by omega))

private theorem n14a_of_exists_surj {p : ℕ} [Fact p.Prime] {V W X : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W]
    [AddCommGroup X] [Module (ZMod p) X] [Finite X]
    (alg : AbsorbAlg p V W) {e : Fin 3 → V} (he : LinearIndependent (ZMod p) e)
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer)
    (α : X →ₗ[ZMod p] (ZMod p × ZMod p)) (ι : X →ₗ[ZMod p] W)
    {m : ℕ} (b : Fin m → ZMod p) (c : Fin m → Fin m → Fin m → ZMod p)
    (hb : b ≠ 0)
    (hsurj : ∃ y₀ : Fin 3 → ZMod p,
      Function.Surjective (α + (alg.Γ (∑ i : Fin 3, y₀ i • e i)).comp ι)) :
    Nat.card (X × (Fin m → V)) ≤ p ^ 5 *
      Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype X := Fintype.ofFinite X
  have : Module.Finite (ZMod p) V := Module.Finite.of_finite
  have : Module.Finite (ZMod p) X := Module.Finite.of_finite
  have hex_j : ∃ j : Fin m, b j ≠ 0 := by
    by_contra h0; push Not at h0
    exact hb (funext h0)
  obtain ⟨j₀, hj₀⟩ := hex_j
  let L : (Fin m → V) →ₗ[ZMod p] V := ∑ i : Fin m, b i • LinearMap.proj i
  have hL_apply : ∀ z : Fin m → V, L z = ∑ i : Fin m, b i • z i := fun z => by simp [L]
  have hL_surj : Function.Surjective L := fun v => by
    refine ⟨Pi.single j₀ ((b j₀)⁻¹ • v), ?_⟩
    rw [hL_apply, Finset.sum_eq_single j₀]
    · rw [Pi.single_eq_same, smul_smul, mul_inv_cancel₀ hj₀, one_smul]
    · intro i _ hi; rw [Pi.single_eq_of_ne hi, smul_zero]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  let gL : (Fin m → V) →ₗ[ZMod p] (Fin 3 → ZMod p) := (h3CoordProj alg he hc).comp L
  have hgL_surj : Function.Surjective gL := (h3CoordProj_surj alg he hc).comp hL_surj
  let T : (Fin m → V) → ZMod p × ZMod p := fun z =>
    ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m, c r l s • alg.Γ (z s) (alg.β (z r) (z l))
  obtain ⟨y₀, hy₀⟩ := hsurj
  set M₀ : X →ₗ[ZMod p] (ZMod p × ZMod p) := α + (alg.Γ (∑ i : Fin 3, y₀ i • e i)).comp ι
  have heval_eq : ∀ x z, gL z = y₀ → evalAbsorb alg α ι b c x z = M₀ x + T z := fun x z hz => by
    unfold evalAbsorb
    rw [← hL_apply z, Γ_eq_sum_h3CoordProj alg he hc (L z)]
    have hg : h3CoordProj alg he hc (L z) = y₀ := hz
    rw [hg]
    rfl
  have hfib_z : p ^ 3 * Nat.card {z : Fin m → V // gL z = y₀} = Nat.card (Fin m → V) := by
    have hmem : y₀ ∈ LinearMap.range gL := LinearMap.range_eq_top.mpr hgL_surj ▸ Submodule.mem_top
    rw [card_fiber_eq_ker gL hmem, natCard_eq_pow_finrank_zmod p, natCard_eq_pow_finrank_zmod p,
      ← pow_add]
    congr 1
    have h := finrank_range_add_ker_h3c gL
    rw [LinearMap.range_eq_top.mpr hgL_surj, finrank_top, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, Module.finrank_self, smul_eq_mul,
      mul_one] at h
    exact h
  have hfib_x : ∀ z : Fin m → V, gL z = y₀ →
      p ^ 2 * Nat.card {x : X // evalAbsorb alg α ι b c x z = 0} = Nat.card X := fun z hz => by
    simp_rw [heval_eq _ z hz]
    have htop : LinearMap.range M₀ = ⊤ := LinearMap.range_eq_top.mpr hy₀
    have h := card_add_eq_zero_of_mem_range M₀ (y := T z) (htop ▸ Submodule.mem_top)
    rwa [htop, finrank_top, Module.finrank_prod, Module.finrank_self] at h
  have hsum_ge : Nat.card {z : Fin m → V // gL z = y₀} * Nat.card X ≤
      p ^ 2 * Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} := by
    rw [card_evalAbsorb_eq_sum, Finset.mul_sum]
    have h1 : Nat.card {z : Fin m → V // gL z = y₀} * Nat.card X =
        ∑ z ∈ Finset.univ.filter (fun z : Fin m → V => gL z = y₀), Nat.card X := by
      rw [Finset.sum_const, smul_eq_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [h1]
    calc ∑ z ∈ Finset.univ.filter (fun z : Fin m → V => gL z = y₀), Nat.card X
        = ∑ z ∈ Finset.univ.filter (fun z : Fin m → V => gL z = y₀),
            p ^ 2 * Nat.card {x : X // evalAbsorb alg α ι b c x z = 0} :=
            Finset.sum_congr rfl fun z hz => (hfib_x z (Finset.mem_filter.mp hz).2).symm
      _ ≤ ∑ z : Fin m → V, p ^ 2 * Nat.card {x : X // evalAbsorb alg α ι b c x z = 0} :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  calc Nat.card (X × (Fin m → V))
      = Nat.card (Fin m → V) * Nat.card X := by rw [Nat.card_prod, mul_comm]
    _ = p ^ 3 * (Nat.card {z : Fin m → V // gL z = y₀} * Nat.card X) := by
          rw [← hfib_z, mul_assoc]
    _ ≤ p ^ 3 * (p ^ 2 *
          Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0}) :=
          Nat.mul_le_mul_left _ hsum_ge
    _ = p ^ 5 *
          Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} := by ring

private def h3LinComb {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] (e : Fin 3 → V) :
    (Fin 3 → ZMod p) →ₗ[ZMod p] V where
  toFun y := ∑ i : Fin 3, y i • e i
  map_add' y₁ y₂ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c y := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]; rfl

private theorem h3_psi_bijective {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W) (hW : Module.finrank (ZMod p) W = 3)
    {e : Fin 3 → V} (he : LinearIndependent (ZMod p) e)
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer)
    (hfull : ∀ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 → alg.funcRank χ = 3)
    (χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p) (hχ : χ ≠ 0) :
    Function.Bijective
      (((LinearMap.llcomp (ZMod p) W (ZMod p × ZMod p) (ZMod p) χ).comp alg.Γ).comp
        (h3LinComb e)) := by
  have : Module.Finite (ZMod p) W := Module.Finite.of_finite
  set Ψ := ((LinearMap.llcomp (ZMod p) W (ZMod p × ZMod p) (ZMod p) χ).comp alg.Γ).comp
    (h3LinComb e)
  have hrg : LinearMap.range Ψ =
      LinearMap.range ((LinearMap.llcomp (ZMod p) W (ZMod p × ZMod p) (ZMod p) χ).comp
        alg.Γ) := by
    ext ℓ
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨h3LinComb e y, rfl⟩
    · rintro ⟨v, rfl⟩
      refine ⟨h3CoordProj alg he hc v, ?_⟩
      change χ.comp (alg.Γ (∑ i : Fin 3, h3CoordProj alg he hc v i • e i)) = χ.comp (alg.Γ v)
      rw [← Γ_eq_sum_h3CoordProj alg he hc v]
  have hrg_dim : Module.finrank (ZMod p) (LinearMap.range Ψ) = 3 := by
    rw [hrg]; exact hfull χ hχ
  have hsurj : Function.Surjective Ψ := by
    rw [← LinearMap.range_eq_top]
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [hrg_dim, finrank_linearMap_eq_h3c, hW, Module.finrank_self, mul_one]
  have hker0 : LinearMap.ker Ψ = ⊥ := by
    have h := finrank_range_add_ker_h3c Ψ
    rw [hrg_dim, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Module.finrank_self, smul_eq_mul, mul_one] at h
    exact Submodule.finrank_eq_zero.mp (by omega)
  exact ⟨LinearMap.ker_eq_bot.mp hker0, hsurj⟩

private theorem n14a_exists_surj_of_finrank_ge_two {p : ℕ} [Fact p.Prime] {V W X : Type*}
    [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    [AddCommGroup X] [Module (ZMod p) X]
    (alg : AbsorbAlg p V W) (hW : Module.finrank (ZMod p) W = 3)
    {e : Fin 3 → V} (he : LinearIndependent (ZMod p) e)
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer)
    (hfull : ∀ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 → alg.funcRank χ = 3)
    (α : X →ₗ[ZMod p] (ZMod p × ZMod p)) (ι : X →ₗ[ZMod p] W)
    (hι2 : 2 ≤ Module.finrank (ZMod p) (LinearMap.range ι)) :
    ∃ y₀ : Fin 3 → ZMod p,
      Function.Surjective (α + (alg.Γ (∑ i : Fin 3, y₀ i • e i)).comp ι) := by
  classical
  have hp : p.Prime := Fact.out
  have : Module.Finite (ZMod p) W := Module.Finite.of_finite
  have hex1 : ∃ x₁ : X, ι x₁ ≠ 0 := by
    by_contra h0; push Not at h0
    have hbot : LinearMap.range ι = ⊥ := eq_bot_iff.mpr (by
      rintro _ ⟨x, rfl⟩; exact (Submodule.mem_bot _).mpr (h0 x))
    rw [hbot, finrank_bot] at hι2
    omega
  obtain ⟨x₁, hx₁⟩ := hex1
  have hex2 : ∃ x₂ : X, ι x₂ ∉ Submodule.span (ZMod p) {ι x₁} := by
    by_contra h0; push Not at h0
    have hle : LinearMap.range ι ≤ Submodule.span (ZMod p) {ι x₁} := by
      rintro _ ⟨x, rfl⟩; exact h0 x
    have hdim := Submodule.finrank_mono hle
    rw [finrank_span_singleton hx₁] at hdim
    omega
  obtain ⟨x₂, hx₂⟩ := hex2
  have hli : ∀ a₁ a₂ : ZMod p, a₁ • ι x₁ + a₂ • ι x₂ = 0 → a₁ = 0 ∧ a₂ = 0 := by
    intro a₁ a₂ hsum
    have ha₂ : a₂ = 0 := by
      by_contra hne
      have heq : ι x₂ = (-(a₂⁻¹ * a₁)) • ι x₁ := by
        have h1 : a₂ • ι x₂ = -(a₁ • ι x₁) := eq_neg_of_add_eq_zero_right hsum
        calc ι x₂ = a₂⁻¹ • (a₂ • ι x₂) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
          _ = a₂⁻¹ • (-(a₁ • ι x₁)) := by rw [h1]
          _ = (-(a₂⁻¹ * a₁)) • ι x₁ := by rw [smul_neg, smul_smul, neg_smul]
      exact hx₂ (Submodule.mem_span_singleton.mpr ⟨-(a₂⁻¹ * a₁), heq.symm⟩)
    subst ha₂
    rw [zero_smul, add_zero] at hsum
    exact ⟨(smul_eq_zero.mp hsum).resolve_right hx₁, rfl⟩
  let ev₂ : (W →ₗ[ZMod p] ZMod p) →ₗ[ZMod p] (ZMod p × ZMod p) :=
    { toFun := fun ℓ => (ℓ (ι x₁), ℓ (ι x₂))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hev₂_surj : Function.Surjective ev₂ := by
    rw [surjective_iff_forall_projFunc]
    intro o hcomp
    set χ := projFunc p o
    have hχ : χ ≠ 0 := projFunc_ne_zero o
    have hcomb0 : χ (1, 0) • ι x₁ + χ (0, 1) • ι x₂ = 0 := by
      by_contra hne
      obtain ⟨η, hη⟩ := exists_dual_eq_one p hne
      have h0 := LinearMap.congr_fun hcomp η
      rw [LinearMap.comp_apply, LinearMap.zero_apply, linearMap_prod_apply χ (ev₂ η)] at h0
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hη
      exact one_ne_zero (hη.symm.trans h0)
    obtain ⟨ha₁, ha₂⟩ := hli (χ (1, 0)) (χ (0, 1)) hcomb0
    apply hχ
    refine LinearMap.ext fun d => ?_
    rw [linearMap_prod_apply χ d, ha₁, ha₂]; simp
  let M' : (Fin 3 → ZMod p) → X →ₗ[ZMod p] (ZMod p × ZMod p) :=
    fun y => α + (alg.Γ (∑ i : Fin 3, y i • e i)).comp ι
  have hbad_o : ∀ o : Option (ZMod p),
      (Finset.univ.filter fun y : Fin 3 → ZMod p => (projFunc p o).comp (M' y) = 0).card ≤ p := by
    intro o
    set χ := projFunc p o
    have hχ : χ ≠ 0 := projFunc_ne_zero o
    let Ψ : (Fin 3 → ZMod p) →ₗ[ZMod p] (W →ₗ[ZMod p] ZMod p) :=
      ((LinearMap.llcomp (ZMod p) W (ZMod p × ZMod p) (ZMod p) χ).comp alg.Γ).comp (h3LinComb e)
    have hΨ_bij : Function.Bijective Ψ := h3_psi_bijective alg hW he hc hfull χ hχ
    let F : (Fin 3 → ZMod p) →ₗ[ZMod p] (X →ₗ[ZMod p] ZMod p) :=
      { toFun := fun y => (Ψ y).comp ι
        map_add' := fun _ _ => LinearMap.ext fun _ => by simp
        map_smul' := fun _ _ => LinearMap.ext fun _ => by simp }
    have hker_le : LinearMap.ker F ≤ LinearMap.ker (ev₂.comp Ψ) := by
      intro y hy
      rw [LinearMap.mem_ker, LinearMap.comp_apply]
      have hFx : ∀ x : X, Ψ y (ι x) = 0 := fun x => LinearMap.congr_fun hy x
      exact Prod.ext (hFx x₁) (hFx x₂)
    have hcomp_surj : Function.Surjective (ev₂.comp Ψ) := hev₂_surj.comp hΨ_bij.2
    have hker_dim : Module.finrank (ZMod p) (LinearMap.ker F) ≤ 1 := by
      have h := finrank_range_add_ker_h3c (ev₂.comp Ψ)
      rw [LinearMap.range_eq_top.mpr hcomp_surj, finrank_top, Module.finrank_prod,
        Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Module.finrank_self, smul_eq_mul, mul_one] at h
      have hmono := Submodule.finrank_mono hker_le
      omega
    have hker_card : Nat.card (LinearMap.ker F) ≤ p := by
      rw [natCard_eq_pow_finrank_zmod p]
      calc p ^ Module.finrank (ZMod p) (LinearMap.ker F)
          ≤ p ^ 1 := Nat.pow_le_pow_right hp.pos hker_dim
        _ = p := pow_one p
    by_cases hne : ∃ y : Fin 3 → ZMod p, (projFunc p o).comp (M' y) = 0
    · obtain ⟨y₁, hy₁⟩ := hne
      have hiff : ∀ y : Fin 3 → ZMod p,
          (projFunc p o).comp (M' y) = 0 ↔ F y = -(χ.comp α) := fun y => by
        have heq : (projFunc p o).comp (M' y) = χ.comp α + F y := by
          refine LinearMap.ext fun x => ?_
          simp [M', F, χ, Ψ, h3LinComb]
        rw [heq, add_comm, eq_neg_iff_add_eq_zero]
      have hmem : -(χ.comp α) ∈ LinearMap.range F := ⟨y₁, (hiff y₁).mp hy₁⟩
      have hcard_eq : (Finset.univ.filter fun y : Fin 3 → ZMod p =>
          (projFunc p o).comp (M' y) = 0).card = Nat.card (LinearMap.ker F) := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
          Nat.card_congr (Equiv.subtypeEquivRight hiff)]
        exact card_fiber_eq_ker F hmem
      rw [hcard_eq]
      exact hker_card
    · push Not at hne
      have hempty : (Finset.univ.filter fun y : Fin 3 → ZMod p =>
          (projFunc p o).comp (M' y) = 0) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun y _ => hne y
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le p
  let B : Finset (Fin 3 → ZMod p) :=
    Finset.univ.filter fun y : Fin 3 → ZMod p => ¬ Function.Surjective (M' y)
  have hB_sub : B ⊆ Finset.univ.biUnion (fun o : Option (ZMod p) =>
      Finset.univ.filter fun y : Fin 3 → ZMod p => (projFunc p o).comp (M' y) = 0) := by
    intro y hy
    have hns := (Finset.mem_filter.mp hy).2
    rw [surjective_iff_forall_projFunc] at hns
    push Not at hns
    obtain ⟨o, ho⟩ := hns
    exact Finset.mem_biUnion.mpr ⟨o, Finset.mem_univ o,
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, ho⟩⟩
  have hB_lt : B.card < Fintype.card (Fin 3 → ZMod p) := by
    have hle_sum : B.card ≤ (p + 1) * p := by
      calc B.card
          ≤ ∑ o : Option (ZMod p),
              (Finset.univ.filter fun y : Fin 3 → ZMod p =>
                (projFunc p o).comp (M' y) = 0).card :=
              (Finset.card_le_card hB_sub).trans Finset.card_biUnion_le
        _ ≤ ∑ _o : Option (ZMod p), p := Finset.sum_le_sum fun o _ => hbad_o o
        _ = (p + 1) * p := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_option, ZMod.card, smul_eq_mul]
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  have hex_y₀ : ∃ y₀ : Fin 3 → ZMod p, y₀ ∉ B := by
    by_contra hall; push Not at hall
    have htop : B = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [htop, Finset.card_univ] at hB_lt
    exact lt_irrefl _ hB_lt
  obtain ⟨y₀, hy₀⟩ := hex_y₀
  have hy₀' : Function.Surjective (M' y₀) := by simpa [B] using hy₀
  exact ⟨y₀, hy₀'⟩

private theorem n14a_case3c {p : ℕ} [Fact p.Prime] {V W X : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    [AddCommGroup X] [Module (ZMod p) X] [Finite X]
    (alg : AbsorbAlg p V W) (hW : Module.finrank (ZMod p) W = 3)
    {e : Fin 3 → V} (he : LinearIndependent (ZMod p) e)
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer)
    (hfull : ∀ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 → alg.funcRank χ = 3)
    (α : X →ₗ[ZMod p] (ZMod p × ZMod p)) (ι : X →ₗ[ZMod p] W)
    {m : ℕ} (b : Fin m → ZMod p) (c : Fin m → Fin m → Fin m → ZMod p)
    (hb : b ≠ 0) {x₀ : X} (hx₀ : ι x₀ ≠ 0)
    (hrg_ι : LinearMap.range ι = Submodule.span (ZMod p) {ι x₀})
    (hα_ker : ∀ k ∈ LinearMap.ker ι, α k = 0) :
    Nat.card (X × (Fin m → V)) ≤ p ^ 5 *
      Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} := by
  classical
  have hp : p.Prime := Fact.out
  have : Fintype V := Fintype.ofFinite V
  have : Fintype X := Fintype.ofFinite X
  have : Module.Finite (ZMod p) V := Module.Finite.of_finite
  have : Module.Finite (ZMod p) W := Module.Finite.of_finite
  have : Module.Finite (ZMod p) X := Module.Finite.of_finite
  have hex_j : ∃ j : Fin m, b j ≠ 0 := by
    by_contra h0; push Not at h0
    exact hb (funext h0)
  obtain ⟨j₀, hj₀⟩ := hex_j
  let L : (Fin m → V) →ₗ[ZMod p] V := ∑ i : Fin m, b i • LinearMap.proj i
  have hL_apply : ∀ z : Fin m → V, L z = ∑ i : Fin m, b i • z i := fun z => by simp [L]
  have hL_surj : Function.Surjective L := fun v => by
    refine ⟨Pi.single j₀ ((b j₀)⁻¹ • v), ?_⟩
    rw [hL_apply, Finset.sum_eq_single j₀]
    · rw [Pi.single_eq_same, smul_smul, mul_inv_cancel₀ hj₀, one_smul]
    · intro i _ hi; rw [Pi.single_eq_of_ne hi, smul_zero]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  let T : (Fin m → V) → ZMod p × ZMod p := fun z =>
    ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m, c r l s • alg.Γ (z s) (alg.β (z r) (z l))
  set w₀ := ι x₀
  obtain ⟨η, hη⟩ := exists_dual_eq_one p hx₀
  let φ : X →ₗ[ZMod p] ZMod p := η.comp ι
  have hφ_x0 : φ x₀ = 1 := hη
  have hι_eq : ∀ x : X, ι x = φ x • w₀ := fun x => by
    have hm : ι x ∈ Submodule.span (ZMod p) {w₀} := hrg_ι ▸ ⟨x, rfl⟩
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hm
    have hφx : φ x = t := by
      change η (ι x) = t
      rw [← ht, map_smul, hη, smul_eq_mul, mul_one]
    rw [hφx, ht]
  have hα_eq : ∀ x : X, α x = φ x • α x₀ := fun x => by
    have hk : x - φ x • x₀ ∈ LinearMap.ker ι := by
      rw [LinearMap.mem_ker, map_sub, map_smul, hι_eq x, sub_self]
    have h0 := hα_ker _ hk
    rw [map_sub, map_smul] at h0
    exact sub_eq_zero.mp h0
  have heval_3c : ∀ x z,
      evalAbsorb alg α ι b c x z = φ x • (α x₀ + alg.Γ (L z) w₀) + T z := fun x z => by
    unfold evalAbsorb
    rw [← hL_apply z, hα_eq x, hι_eq x, map_smul, smul_add]
  let ψ : V →ₗ[ZMod p] (ZMod p × ZMod p) := alg.Γ.flip w₀
  have hψ_surj : Function.Surjective ψ := by
    rw [surjective_iff_forall_projFunc]
    intro o hcomp
    obtain ⟨y, hy⟩ := (h3_psi_bijective alg hW he hc hfull (projFunc p o)
      (projFunc_ne_zero o)).2 η
    let v : V := ∑ i : Fin 3, y i • e i
    have hv0 := LinearMap.congr_fun hcomp v
    have h1 : (projFunc p o) (alg.Γ v w₀) = 1 := by
      have h := LinearMap.congr_fun hy w₀
      simpa [v, h3LinComb] using h.trans hη
    exact one_ne_zero (h1.symm.trans hv0)
  let ψL : (Fin m → V) →ₗ[ZMod p] (ZMod p × ZMod p) := ψ.comp L
  have hψL_surj : Function.Surjective ψL := hψ_surj.comp hL_surj
  let U := LinearMap.ker ψL
  have hU_card : p ^ 2 * Nat.card U = Nat.card (Fin m → V) := by
    rw [natCard_eq_pow_finrank_zmod p, natCard_eq_pow_finrank_zmod p, ← pow_add]
    congr 1
    have h := finrank_range_add_ker_h3c ψL
    rw [LinearMap.range_eq_top.mpr hψL_surj, finrank_top, Module.finrank_prod,
      Module.finrank_self] at h
    exact h
  have hφ_surj : Function.Surjective φ := fun t =>
    ⟨t • x₀, by rw [map_smul, hφ_x0, smul_eq_mul, mul_one]⟩
  have hφ_fib : ∀ t₀ : ZMod p, p * Nat.card {x : X // φ x + t₀ = 0} = Nat.card X := fun t₀ => by
    have htop : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hφ_surj
    have h := card_add_eq_zero_of_mem_range φ (y := t₀) (htop ▸ Submodule.mem_top)
    rwa [htop, finrank_top, Module.finrank_self, pow_one] at h
  set a₀ := α x₀
  have hslice_bound : ∀ d₀ : ZMod p × ZMod p, d₀ ≠ -a₀ →
      Nat.card U * Nat.card X ≤ p ^ 4 *
        Nat.card {xz : X × (Fin m → V) // ψL xz.2 = d₀ ∧ evalAbsorb alg α ι b c xz.1 xz.2 = 0} := by
    intro d₀ hd₀
    set d' := a₀ + d₀
    have hd'_ne : d' ≠ 0 := fun h => hd₀ (eq_neg_of_add_eq_zero_right h)
    obtain ⟨v₀, hv₀⟩ := hψ_surj d₀
    let z₀ : Fin m → V := Pi.single j₀ ((b j₀)⁻¹ • v₀)
    have hLz0 : L z₀ = v₀ := by
      rw [hL_apply, Finset.sum_eq_single j₀]
      · simp [z₀, smul_smul, mul_inv_cancel₀ hj₀]
      · intro i _ hi; simp [z₀, Pi.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    have hψLz0 : ψL z₀ = d₀ := by
      change ψ (L z₀) = d₀
      rw [hLz0, hv₀]
    have hTz0 : T z₀ = 0 := by
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun l _ =>
        Finset.sum_eq_zero fun s _ => ?_
      have hβ0 : alg.β (z₀ r) (z₀ l) = 0 := by
        by_cases hr : r = j₀
        · by_cases hl : l = j₀
          · rw [hr, hl, alg.β_self]
          · simp [z₀, Pi.single_eq_of_ne hl]
        · simp [z₀, Pi.single_eq_of_ne hr]
      rw [hβ0, map_zero, smul_zero]
    obtain ⟨χ, _, hker⟩ := exists_func_ker_eq_span d' hd'_ne
    have hpoly : IsPolyMap p 3 (fun u : Multiplicative U => χ (T (z₀ + (toAdd u).1))) := by
      simpa [T, Pi.add_apply] using isPolyMap_cubic_shift alg c χ U z₀
    have hwarn := card_zeros_system_ge (p := p) (isPGroup_multiplicative_zmod (U := U))
      (ι := Unit) (f := fun _ u => χ (T (z₀ + (toAdd u).1))) (k := fun _ => 3)
      (fun _ => hpoly) (1 : Multiplicative U) (fun _ => by
        change χ (T (z₀ + 0)) = 0
        rw [add_zero, hTz0, map_zero])
    have hU_le : Nat.card U ≤ p ^ 3 * Nat.card {u : U // χ (T (z₀ + u.1)) = 0} := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_unit, smul_eq_mul, one_mul,
        Nat.card_congr toAdd] at hwarn
      refine hwarn.trans (Nat.mul_le_mul_left _ (le_of_eq (Nat.card_congr ?_)))
      exact
        { toFun := fun u => ⟨toAdd u.1, u.2 ()⟩
          invFun := fun u => ⟨ofAdd u.1, fun _ => u.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    let G_u := {u : U // χ (T (z₀ + u.1)) = 0}
    have hfib_u : ∀ u : G_u,
        p * Nat.card {x : X // evalAbsorb alg α ι b c x (z₀ + u.1.1) = 0} = Nat.card X := by
      intro u
      obtain ⟨t₀, ht₀⟩ := (hker (T (z₀ + u.1.1))).mp u.2
      have hψu : alg.Γ (L (z₀ + u.1.1)) w₀ = d₀ := by
        change ψL (z₀ + u.1.1) = d₀
        rw [map_add, hψLz0, LinearMap.mem_ker.mp u.1.2, add_zero]
      have hiff : ∀ x : X, evalAbsorb alg α ι b c x (z₀ + u.1.1) = 0 ↔ φ x + t₀ = 0 := fun x => by
        rw [heval_3c, hψu, ht₀, ← add_smul]
        exact ⟨fun h => (smul_eq_zero.mp h).resolve_right hd'_ne, fun h => by rw [h, zero_smul]⟩
      rw [Nat.card_congr (Equiv.subtypeEquivRight hiff)]
      exact hφ_fib t₀
    let fInj : (Σ u : G_u, {x : X // evalAbsorb alg α ι b c x (z₀ + u.1.1) = 0}) →
        {xz : X × (Fin m → V) // ψL xz.2 = d₀ ∧ evalAbsorb alg α ι b c xz.1 xz.2 = 0} :=
      fun ux => ⟨(ux.2.1, z₀ + ux.1.1.1),
        ⟨by rw [map_add, hψLz0, LinearMap.mem_ker.mp ux.1.1.2, add_zero], ux.2.2⟩⟩
    have hfInj : Function.Injective fInj := by
      rintro ⟨⟨⟨u₁, hu₁⟩, hχ₁⟩, ⟨x₁, hx₁⟩⟩ ⟨⟨⟨u₂, hu₂⟩, hχ₂⟩, ⟨x₂, hx₂⟩⟩ heq
      have hp' := Prod.mk.inj (Subtype.mk.inj heq)
      have hx : x₁ = x₂ := hp'.1
      have hu : u₁ = u₂ := add_left_cancel hp'.2
      subst hx hu
      rfl
    have hcard_sig : Nat.card G_u * Nat.card X ≤
        p * Nat.card {xz : X × (Fin m → V) //
          ψL xz.2 = d₀ ∧ evalAbsorb alg α ι b c xz.1 xz.2 = 0} := by
      have hle := Nat.card_le_card_of_injective fInj hfInj
      have hsig : p * Nat.card (Σ u : G_u, {x : X // evalAbsorb alg α ι b c x (z₀ + u.1.1) = 0}) =
          Nat.card G_u * Nat.card X := by
        rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Finset.mul_sum]
        have hcongr : ∀ u : G_u,
            p * Fintype.card {x : X // evalAbsorb alg α ι b c x (z₀ + u.1.1) = 0} = Nat.card X :=
          fun u => by rw [← Nat.card_eq_fintype_card]; exact hfib_u u
        simp_rw [hcongr]
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
      rw [← hsig]
      exact Nat.mul_le_mul_left p hle
    calc Nat.card U * Nat.card X
        ≤ p ^ 3 * Nat.card G_u * Nat.card X := Nat.mul_le_mul_right _ hU_le
      _ = p ^ 3 * (Nat.card G_u * Nat.card X) := by ring
      _ ≤ p ^ 3 * (p * Nat.card {xz : X × (Fin m → V) //
            ψL xz.2 = d₀ ∧ evalAbsorb alg α ι b c xz.1 xz.2 = 0}) :=
            Nat.mul_le_mul_left _ hcard_sig
      _ = p ^ 4 * Nat.card {xz : X × (Fin m → V) //
            ψL xz.2 = d₀ ∧ evalAbsorb alg α ι b c xz.1 xz.2 = 0} := by ring
  have hsum_slices :
      ∑ d₀ ∈ Finset.univ.erase (-a₀),
        Nat.card {xz : X × (Fin m → V) // ψL xz.2 = d₀ ∧ evalAbsorb alg α ι b c xz.1 xz.2 = 0} ≤
      Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} := by
    let eAll : {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} ≃
        Σ d₀ : ZMod p × ZMod p,
          {xz : X × (Fin m → V) // ψL xz.2 = d₀ ∧ evalAbsorb alg α ι b c xz.1 xz.2 = 0} :=
      { toFun := fun xz => ⟨ψL xz.1.2, ⟨xz.1, rfl, xz.2⟩⟩
        invFun := fun dxz => ⟨dxz.2.1, dxz.2.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun ⟨d₀, ⟨xz, hd, hev⟩⟩ => by subst hd; rfl }
    rw [Nat.card_congr eAll, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp_rw [← Nat.card_eq_fintype_card]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have herase_card : (Finset.univ.erase (-a₀) : Finset (ZMod p × ZMod p)).card = p ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
      ZMod.card, sq]
  have hbig : (p ^ 2 - 1) * (Nat.card U * Nat.card X) ≤
      p ^ 4 * Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} := by
    calc (p ^ 2 - 1) * (Nat.card U * Nat.card X)
        = ∑ _d₀ ∈ Finset.univ.erase (-a₀), Nat.card U * Nat.card X := by
            rw [Finset.sum_const, herase_card, smul_eq_mul]
      _ ≤ ∑ d₀ ∈ Finset.univ.erase (-a₀), p ^ 4 *
            Nat.card {xz : X × (Fin m → V) //
              ψL xz.2 = d₀ ∧ evalAbsorb alg α ι b c xz.1 xz.2 = 0} :=
            Finset.sum_le_sum fun d₀ hd₀ => hslice_bound d₀ (Finset.mem_erase.mp hd₀).1
      _ = p ^ 4 * ∑ d₀ ∈ Finset.univ.erase (-a₀),
            Nat.card {xz : X × (Fin m → V) //
              ψL xz.2 = d₀ ∧ evalAbsorb alg α ι b c xz.1 xz.2 = 0} := (Finset.mul_sum ..).symm
      _ ≤ p ^ 4 * Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} :=
            Nat.mul_le_mul_left _ hsum_slices
  have hp_le : p ≤ p ^ 2 - 1 := by
    have hp2 : 2 ≤ p := hp.two_le
    have hsq : p + 1 ≤ p ^ 2 := by nlinarith
    omega
  have hmul_p : p * Nat.card (X × (Fin m → V)) ≤
      p * (p ^ 5 * Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0}) := by
    calc p * Nat.card (X × (Fin m → V))
        ≤ (p ^ 2 - 1) * Nat.card (X × (Fin m → V)) := Nat.mul_le_mul_right _ hp_le
      _ = p ^ 2 * ((p ^ 2 - 1) * (Nat.card U * Nat.card X)) := by
            rw [Nat.card_prod, ← hU_card]; ring
      _ ≤ p ^ 2 * (p ^ 4 *
            Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0}) :=
            Nat.mul_le_mul_left _ hbig
      _ = p * (p ^ 5 *
            Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0}) := by ring
  exact Nat.le_of_mul_le_mul_left hmul_p hp.pos

/-- **Lemma N14a (all primes `p ≥ 2`, arbitrary `m`, arbitrary `K`):**
when `dim W = 3`, `h = 3`, and `d(χ) = 3` for every `χ ≠ 0`, any nondegenerate linear or bilinear
term (`α ≠ 0 ∨ (b ≠ 0 ∧ ι ≠ 0)`) directly yields the `p ^ 5` density bound for `evalAbsorb`. -/
theorem absorbAlg_density_of_N14a {p : ℕ} [Fact p.Prime] {V W X : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    [AddCommGroup X] [Module (ZMod p) X] [Finite X]
    (alg : AbsorbAlg p V W) (hW : Module.finrank (ZMod p) W = 3) (hh3 : alg.conjRank = 3)
    (hfull : ∀ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 → alg.funcRank χ = 3)
    (α : X →ₗ[ZMod p] (ZMod p × ZMod p)) (ι : X →ₗ[ZMod p] W)
    {m : ℕ} (b : Fin m → ZMod p) (c : Fin m → Fin m → Fin m → ZMod p)
    (hnondeg : α ≠ 0 ∨ (b ≠ 0 ∧ ι ≠ 0)) :
    Nat.card (X × (Fin m → V)) ≤ p ^ 5 *
      Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} := by
  have : Module.Finite (ZMod p) V := Module.Finite.of_finite
  have : Module.Finite (ZMod p) W := Module.Finite.of_finite
  by_cases hbi : b = 0 ∨ ι = 0
  · have hα : α ≠ 0 := by
      rcases hnondeg with hα | ⟨hb, hι⟩
      · exact hα
      · rcases hbi with rfl | rfl
        · exact absurd rfl hb
        · exact absurd rfl hι
    exact n14a_case0 alg α ι b c hbi hα
  · push Not at hbi
    obtain ⟨hb, hι⟩ := hbi
    obtain ⟨e, he, hc⟩ := exists_compl_ker_of_finrank_range alg.Γ hh3
    by_cases hι2 : 2 ≤ Module.finrank (ZMod p) (LinearMap.range ι)
    · exact n14a_of_exists_surj alg he hc α ι b c hb
        (n14a_exists_surj_of_finrank_ge_two alg hW he hc hfull α ι hι2)
    · have hι_pos : 0 < Module.finrank (ZMod p) (LinearMap.range ι) := by
        by_contra h0
        have hbot : LinearMap.range ι = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
        apply hι
        refine LinearMap.ext fun x => ?_
        have hx : ι x ∈ (⊥ : Submodule (ZMod p) W) := hbot ▸ ⟨x, rfl⟩
        exact (Submodule.mem_bot _).mp hx
      have hι1 : Module.finrank (ZMod p) (LinearMap.range ι) = 1 := by omega
      have hex_x0 : ∃ x₀ : X, ι x₀ ≠ 0 := by
        by_contra h0; push Not at h0
        exact hι (LinearMap.ext h0)
      obtain ⟨x₀, hx₀⟩ := hex_x0
      have hrg_ι : LinearMap.range ι = Submodule.span (ZMod p) {ι x₀} :=
        (Submodule.eq_of_le_of_finrank_le
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (LinearMap.mem_range.mpr ⟨x₀, rfl⟩)))
          (by rw [hι1, finrank_span_singleton hx₀])).symm
      let SK : Submodule (ZMod p) (ZMod p × ZMod p) := (LinearMap.ker ι).map α
      have hSK_le2 : Module.finrank (ZMod p) SK ≤ 2 := by
        calc Module.finrank (ZMod p) SK
            ≤ Module.finrank (ZMod p) (ZMod p × ZMod p) := Submodule.finrank_le _
          _ = 2 := by rw [Module.finrank_prod, Module.finrank_self]
      by_cases hSK2 : Module.finrank (ZMod p) SK = 2
      · refine n14a_of_exists_surj alg he hc α ι b c hb ⟨0, fun y => ?_⟩
        have htop : SK = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [hSK2, Module.finrank_prod, Module.finrank_self])
        obtain ⟨k, hk_ker, hk_eq⟩ := Submodule.mem_map.mp (htop ▸ Submodule.mem_top : y ∈ SK)
        refine ⟨k, ?_⟩
        simpa [LinearMap.mem_ker.mp hk_ker] using hk_eq
      · by_cases hSK1 : Module.finrank (ZMod p) SK = 1
        · refine n14a_of_exists_surj alg he hc α ι b c hb ?_
          have hne_bot : SK ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at hSK1; omega
          have hex_d : ∃ d ∈ SK, d ≠ 0 := by
            by_contra hnone; push Not at hnone
            exact hne_bot (eq_bot_iff.mpr fun d hd => (Submodule.mem_bot _).mpr (hnone d hd))
          obtain ⟨d, hd_mem, hd_ne⟩ := hex_d
          obtain ⟨k₀, hk₀_ker, hk₀_eq⟩ := Submodule.mem_map.mp hd_mem
          obtain ⟨χ₀, hχ₀_ne, hker⟩ := exists_func_ker_eq_span d hd_ne
          obtain ⟨η, hη⟩ := exists_dual_eq_one p hx₀
          obtain ⟨y₁, hy₁⟩ := (h3_psi_bijective alg hW he hc hfull χ₀ hχ₀_ne).2 η
          have hy₁_val : χ₀ (alg.Γ (∑ i : Fin 3, y₁ i • e i) (ι x₀)) = 1 := by
            have h := LinearMap.congr_fun hy₁ (ι x₀)
            simpa [h3LinComb] using h.trans hη
          have hex_y₀ : ∃ y₀ : Fin 3 → ZMod p,
              χ₀ (α x₀ + alg.Γ (∑ i : Fin 3, y₀ i • e i) (ι x₀)) ≠ 0 := by
            by_cases h0 : χ₀ (α x₀) = 0
            · refine ⟨y₁, ?_⟩
              rw [map_add, h0, zero_add, hy₁_val]
              exact one_ne_zero
            · refine ⟨0, ?_⟩
              simpa using h0
          obtain ⟨y₀, hy₀⟩ := hex_y₀
          refine ⟨y₀, fun y => ?_⟩
          set M₀ : X →ₗ[ZMod p] (ZMod p × ZMod p) := α + (alg.Γ (∑ i : Fin 3, y₀ i • e i)).comp ι
          set d₀ := M₀ x₀
          have hd₀_ne : χ₀ d₀ ≠ 0 := hy₀
          set s := (χ₀ d₀)⁻¹ * χ₀ y
          have hdiff : χ₀ (y - s • d₀) = 0 := by
            rw [map_sub, map_smul, smul_eq_mul]
            calc χ₀ y - (χ₀ d₀)⁻¹ * χ₀ y * χ₀ d₀
                = χ₀ y - ((χ₀ d₀)⁻¹ * χ₀ d₀) * χ₀ y := by ring
              _ = 0 := by rw [inv_mul_cancel₀ hd₀_ne, one_mul, sub_self]
          obtain ⟨t, ht⟩ := (hker (y - s • d₀)).mp hdiff
          refine ⟨s • x₀ + t • k₀, ?_⟩
          have hMk0 : M₀ k₀ = d := by
            simp only [M₀, LinearMap.add_apply, LinearMap.comp_apply,
              LinearMap.mem_ker.mp hk₀_ker, map_zero, add_zero]
            exact hk₀_eq
          rw [map_add, map_smul, map_smul, hMk0, ← ht, add_sub_cancel]
        · have hSK0 : Module.finrank (ZMod p) SK = 0 := by omega
          have hbot : SK = ⊥ := Submodule.finrank_eq_zero.mp hSK0
          have hα_ker : ∀ k ∈ LinearMap.ker ι, α k = 0 := fun k hk => by
            have hm : α k ∈ (⊥ : Submodule (ZMod p) (ZMod p × ZMod p)) :=
              hbot ▸ Submodule.mem_map_of_mem hk
            exact (Submodule.mem_bot _).mp hm
          exact n14a_case3c alg hW he hc hfull α ι b c hb hx₀ hrg_ι hα_ker

end LemmaN14a

/-! ### 3. Trilinear form `h3Phi`, cubic matrix `h3CubicP`, and `GL₃`-equivariance -/

section H3CubicP

/-- Trilinear scalar form `Φ_d(x, y, z) = ∑_{r, l, s} d_{r l s} x_r y_l z_s`. -/
@[expose] def h3Phi {p : ℕ} [Fact p.Prime] {m : ℕ}
    (d : Fin m → Fin m → Fin m → ZMod p) (x y z : Fin m → ZMod p) : ZMod p :=
  ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m, d r l s * x r * y l * z s

/-- The `3 × 3` cubic matrix `P_d(Z)_{α, γ} = Φ_d(Z_{α+1}, Z_{α+2}, Z_γ)`. -/
@[expose] def h3CubicP {p : ℕ} [Fact p.Prime] {m : ℕ}
    (d : Fin m → Fin m → Fin m → ZMod p) (Z : Fin 3 → Fin m → ZMod p) :
    Matrix (Fin 3) (Fin 3) (ZMod p) :=
  Matrix.of fun α γ => h3Phi d (Z (α + 1)) (Z (α + 2)) (Z γ)

theorem h3Phi_zero_left {p : ℕ} [Fact p.Prime] {m : ℕ}
    (d : Fin m → Fin m → Fin m → ZMod p) (y z : Fin m → ZMod p) :
    h3Phi d 0 y z = 0 := by
  simp [h3Phi]

theorem h3Phi_zero_mid {p : ℕ} [Fact p.Prime] {m : ℕ}
    (d : Fin m → Fin m → Fin m → ZMod p) (x z : Fin m → ZMod p) :
    h3Phi d x 0 z = 0 := by
  simp [h3Phi]

theorem h3Phi_zero_right {p : ℕ} [Fact p.Prime] {m : ℕ}
    (d : Fin m → Fin m → Fin m → ZMod p) (x y : Fin m → ZMod p) :
    h3Phi d x y 0 = 0 := by
  simp [h3Phi]

theorem h3Phi_add_left {p : ℕ} [Fact p.Prime] {m : ℕ}
    (d : Fin m → Fin m → Fin m → ZMod p) (x₁ x₂ y z : Fin m → ZMod p) :
    h3Phi d (x₁ + x₂) y z = h3Phi d x₁ y z + h3Phi d x₂ y z := by
  simp only [h3Phi, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun s _ => by ring

theorem h3Phi_add_mid {p : ℕ} [Fact p.Prime] {m : ℕ}
    (d : Fin m → Fin m → Fin m → ZMod p) (x y₁ y₂ z : Fin m → ZMod p) :
    h3Phi d x (y₁ + y₂) z = h3Phi d x y₁ z + h3Phi d x y₂ z := by
  simp only [h3Phi, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun s _ => by ring

theorem h3Phi_add_right {p : ℕ} [Fact p.Prime] {m : ℕ}
    (d : Fin m → Fin m → Fin m → ZMod p) (x y z₁ z₂ : Fin m → ZMod p) :
    h3Phi d x y (z₁ + z₂) = h3Phi d x y z₁ + h3Phi d x y z₂ := by
  simp only [h3Phi, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun s _ => by ring

theorem h3Phi_smul_left {p : ℕ} [Fact p.Prime] {m : ℕ}
    (d : Fin m → Fin m → Fin m → ZMod p) (a : ZMod p) (x y z : Fin m → ZMod p) :
    h3Phi d (a • x) y z = a * h3Phi d x y z := by
  simp only [h3Phi, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun s _ => by ring

theorem h3Phi_smul_mid {p : ℕ} [Fact p.Prime] {m : ℕ}
    (d : Fin m → Fin m → Fin m → ZMod p) (a : ZMod p) (x y z : Fin m → ZMod p) :
    h3Phi d x (a • y) z = a * h3Phi d x y z := by
  simp only [h3Phi, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun s _ => by ring

theorem h3Phi_smul_right {p : ℕ} [Fact p.Prime] {m : ℕ}
    (d : Fin m → Fin m → Fin m → ZMod p) (a : ZMod p) (x y z : Fin m → ZMod p) :
    h3Phi d x y (a • z) = a * h3Phi d x y z := by
  simp only [h3Phi, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun s _ => by ring

theorem h3Phi_sum_left {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : Type*}
    (d : Fin m → Fin m → Fin m → ZMod p) (s : Finset ι)
    (f : ι → Fin m → ZMod p) (y z : Fin m → ZMod p) :
    h3Phi d (∑ i ∈ s, f i) y z = ∑ i ∈ s, h3Phi d (f i) y z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h3Phi_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, h3Phi_add_left, ih, Finset.sum_insert ha]

theorem h3Phi_sum_mid {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : Type*}
    (d : Fin m → Fin m → Fin m → ZMod p) (s : Finset ι)
    (x : Fin m → ZMod p) (f : ι → Fin m → ZMod p) (z : Fin m → ZMod p) :
    h3Phi d x (∑ i ∈ s, f i) z = ∑ i ∈ s, h3Phi d x (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h3Phi_zero_mid]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, h3Phi_add_mid, ih, Finset.sum_insert ha]

theorem h3Phi_sum_right {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : Type*}
    (d : Fin m → Fin m → Fin m → ZMod p) (s : Finset ι)
    (x y : Fin m → ZMod p) (f : ι → Fin m → ZMod p) :
    h3Phi d x y (∑ i ∈ s, f i) = ∑ i ∈ s, h3Phi d x y (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h3Phi_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, h3Phi_add_right, ih, Finset.sum_insert ha]

theorem h3Phi_skew {p : ℕ} [Fact p.Prime] {m : ℕ}
    (d : Fin m → Fin m → Fin m → ZMod p) (halt : ∀ r l s, d l r s = -d r l s)
    (x y z : Fin m → ZMod p) :
    h3Phi d y x z = -h3Phi d x y z := by
  unfold h3Phi
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [halt r l s]
  ring

theorem h3Phi_self {p : ℕ} [Fact p.Prime] {m : ℕ}
    (d : Fin m → Fin m → Fin m → ZMod p)
    (halt : ∀ r l s, d l r s = -d r l s) (hdiag : ∀ r s, d r r s = 0)
    (x z : Fin m → ZMod p) :
    h3Phi d x x z = 0 := by
  classical
  unfold h3Phi
  have hsplit : ∀ r : Fin m,
      (∑ l : Fin m, ∑ s : Fin m, d r l s * x r * x l * z s) =
      (∑ l ∈ Finset.univ.filter (fun l : Fin m => r < l),
        ∑ s : Fin m, d r l s * x r * x l * z s) +
      (∑ l ∈ Finset.univ.filter (fun l : Fin m => l < r),
        ∑ s : Fin m, d r l s * x r * x l * z s) := fun r => by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin m => r < l)]
    congr 1
    refine (Finset.sum_subset (fun l hl => Finset.mem_filter.mpr
      ⟨Finset.mem_univ l, not_lt.mpr (le_of_lt (Finset.mem_filter.mp hl).2)⟩) ?_).symm
    intro l hl hnot
    have hle : l ≤ r := not_lt.mp (Finset.mem_filter.mp hl).2
    have hge : r ≤ l := not_lt.mp fun hlt =>
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlt⟩)
    have heq : r = l := le_antisymm hge hle
    subst heq
    exact Finset.sum_eq_zero fun s _ => by rw [hdiag r s]; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hgt : (∑ r : Fin m, ∑ l ∈ Finset.univ.filter (fun l : Fin m => l < r),
        ∑ s : Fin m, d r l s * x r * x l * z s) =
      -(∑ r : Fin m, ∑ l ∈ Finset.univ.filter (fun l : Fin m => r < l),
        ∑ s : Fin m, d r l s * x r * x l * z s) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with h
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [halt r l s]
      ring
    · simp
  rw [hgt, add_neg_cancel]

/-- Exact trace evaluation of the cubic `T(z)` in coordinates `z_i = ∑ α, Z α i • e α + k_i`
for every prime `p ≥ 2` (no factor of `2`). -/
theorem h3EvalCubic_eq_trace_mul_P {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    (alg : AbsorbAlg p V W) (hβK : ∀ v, ∀ k ∈ alg.actionKer, alg.β v k = 0)
    (e : Fin 3 → V) {m : ℕ} (Z : Fin 3 → Fin m → ZMod p) (k : Fin m → V)
    (hk : ∀ i, k i ∈ alg.actionKer) (c : Fin m → Fin m → Fin m → ZMod p)
    (χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p) :
    χ (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
        c r l s • alg.Γ ((∑ α : Fin 3, Z α s • e α) + k s)
          (alg.β ((∑ α : Fin 3, Z α r • e α) + k r)
            ((∑ α : Fin 3, Z α l • e α) + k l))) =
      (h3Pencil alg e χ * h3CubicP (fun r l s => c r l s - c l r s) Z).trace := by
  have hβK_left : ∀ u ∈ alg.actionKer, ∀ v : V, alg.β u v = 0 := fun u hu v => by
    rw [alg.β_skew, hβK v u hu, neg_zero]
  have hβ_pair : ∀ r l : Fin m,
      alg.β ((∑ α : Fin 3, Z α r • e α) + k r) ((∑ α : Fin 3, Z α l • e α) + k l) =
      ∑ α : Fin 3, (Z (α + 1) r * Z (α + 2) l - Z (α + 2) r * Z (α + 1) l) •
        h3wB alg e α := by
    intro r l
    rw [map_add alg.β, LinearMap.add_apply, map_add, map_add, hβK _ (k l) (hk l),
      hβK_left (k r) (hk r), hβK_left (k r) (hk r), add_zero, add_zero, add_zero]
    simp only [Fin.sum_univ_three, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      alg.β_self, smul_zero, add_zero, zero_add, h3wB, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have h11 : (1 : Fin 3) + 1 = 2 := by decide
    have h12 : (1 : Fin 3) + 2 = 0 := by decide
    have h21 : (2 : Fin 3) + 1 = 0 := by decide
    have h22 : (2 : Fin 3) + 2 = 1 := by decide
    rw [h11, h12, h21, h22]
    rw [alg.β_skew (e 2) (e 1), alg.β_skew (e 0) (e 2), alg.β_skew (e 1) (e 0)]
    module
  have hterm : ∀ r l s : Fin m,
      χ (alg.Γ ((∑ α : Fin 3, Z α s • e α) + k s)
        (alg.β ((∑ α : Fin 3, Z α r • e α) + k r)
          ((∑ α : Fin 3, Z α l • e α) + k l))) =
      ∑ γ : Fin 3, ∑ α : Fin 3, h3Pencil alg e χ γ α *
        ((Z (α + 1) r * Z (α + 2) l - Z (α + 2) r * Z (α + 1) l) * Z γ s) := by
    intro r l s
    have hΓk : alg.Γ (k s) = 0 := LinearMap.mem_ker.mp (hk s)
    rw [hβ_pair r l, map_add alg.Γ, LinearMap.add_apply, hΓk, LinearMap.zero_apply, add_zero,
      map_sum alg.Γ, LinearMap.sum_apply, map_sum χ]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [map_smul alg.Γ, LinearMap.smul_apply, map_smul χ, map_sum, map_sum χ, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_smul, map_smul, smul_eq_mul]
    simp only [h3Pencil, Matrix.of_apply]
    ring
  simp only [map_sum, map_smul, smul_eq_mul, hterm]
  have hswap :
      (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
        c r l s * ∑ γ : Fin 3, ∑ α : Fin 3, h3Pencil alg e χ γ α *
          ((Z (α + 1) r * Z (α + 2) l - Z (α + 2) r * Z (α + 1) l) * Z γ s)) =
      ∑ γ : Fin 3, ∑ α : Fin 3, h3Pencil alg e χ γ α *
        (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
          c r l s * (Z (α + 1) r * Z (α + 2) l - Z (α + 2) r * Z (α + 1) l) * Z γ s) := by
    simp_rw [Finset.mul_sum]
    trans (∑ r : Fin m, ∑ l : Fin m, ∑ γ : Fin 3, ∑ α : Fin 3, ∑ s : Fin m,
        c r l s * (h3Pencil alg e χ γ α *
          ((Z (α + 1) r * Z (α + 2) l - Z (α + 2) r * Z (α + 1) l) * Z γ s)))
    · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => Finset.sum_comm
    trans (∑ r : Fin m, ∑ γ : Fin 3, ∑ α : Fin 3, ∑ l : Fin m, ∑ s : Fin m,
        c r l s * (h3Pencil alg e χ γ α *
          ((Z (α + 1) r * Z (α + 2) l - Z (α + 2) r * Z (α + 1) l) * Z γ s)))
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => Finset.sum_comm
    trans (∑ γ : Fin 3, ∑ α : Fin 3, ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
        c r l s * (h3Pencil alg e χ γ α *
          ((Z (α + 1) r * Z (α + 2) l - Z (α + 2) r * Z (α + 1) l) * Z γ s)))
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => Finset.sum_comm
    refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun α _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun s _ => by ring
  rw [hswap]
  have hinner : ∀ γ α : Fin 3,
      (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
        c r l s * (Z (α + 1) r * Z (α + 2) l - Z (α + 2) r * Z (α + 1) l) * Z γ s) =
      h3CubicP (fun r l s => c r l s - c l r s) Z α γ := by
    intro γ α
    have hsub : ∀ r l s : Fin m,
        c r l s * (Z (α + 1) r * Z (α + 2) l - Z (α + 2) r * Z (α + 1) l) * Z γ s =
        c r l s * Z (α + 1) r * Z (α + 2) l * Z γ s -
          c r l s * Z (α + 2) r * Z (α + 1) l * Z γ s := fun _ _ _ => by ring
    simp_rw [hsub, Finset.sum_sub_distrib]
    have hflip :
        (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
          c r l s * Z (α + 2) r * Z (α + 1) l * Z γ s) =
        ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
          c l r s * Z (α + 1) r * Z (α + 2) l * Z γ s := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun s _ => by ring
    rw [hflip, ← Finset.sum_sub_distrib]
    simp only [h3CubicP, h3Phi, Matrix.of_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => by ring
  simp_rw [hinner]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]

private theorem adjugate_fin_three_eq {R : Type*} [CommRing R] (g : Matrix (Fin 3) (Fin 3) R)
    (α σ : Fin 3) :
    g.adjugate σ α =
      g (α + 1) (σ + 1) * g (α + 2) (σ + 2) - g (α + 1) (σ + 2) * g (α + 2) (σ + 1) := by
  rw [Matrix.adjugate_apply, Matrix.det_fin_three]
  fin_cases α <;> fin_cases σ <;>
    first | (simp [Matrix.updateRow_apply]; done) | (simp [Matrix.updateRow_apply]; ring)

/-- Left `M₃(𝔽_p)` equivariance of `h3CubicP`:
`P_d(g Z) = adj(g)ᵀ · P_d(Z) · gᵀ`. -/
theorem h3CubicP_mul_left {p : ℕ} [Fact p.Prime] {m : ℕ}
    (d : Fin m → Fin m → Fin m → ZMod p)
    (halt : ∀ r l s, d l r s = -d r l s) (hdiag : ∀ r s, d r r s = 0)
    (g : Matrix (Fin 3) (Fin 3) (ZMod p)) (Z : Fin 3 → Fin m → ZMod p) :
    h3CubicP d (fun α i => ∑ β : Fin 3, g α β * Z β i) =
      g.adjugateᵀ * h3CubicP d Z * gᵀ := by
  have hgZ : ∀ α : Fin 3,
      (fun i => ∑ β : Fin 3, g α β * Z β i) = ∑ β : Fin 3, g α β • Z β := fun α => by
    funext i
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  ext α γ
  simp only [h3CubicP, Matrix.of_apply, hgZ]
  rw [h3Phi_sum_left]
  simp_rw [h3Phi_smul_left, h3Phi_sum_mid, h3Phi_smul_mid, h3Phi_sum_right, h3Phi_smul_right]
  have hpair : ∀ δ : Fin 3,
      (∑ β₁ : Fin 3, g (α + 1) β₁ *
        ∑ β₂ : Fin 3, g (α + 2) β₂ * (g γ δ * h3Phi d (Z β₁) (Z β₂) (Z δ))) =
      ∑ σ : Fin 3, g.adjugate σ α * h3Phi d (Z (σ + 1)) (Z (σ + 2)) (Z δ) * g γ δ := by
    intro δ
    simp only [Fin.sum_univ_three, h3Phi_self d halt hdiag, mul_zero, add_zero, zero_add,
      adjugate_fin_three_eq]
    have h11 : (1 : Fin 3) + 1 = 2 := by decide
    have h12 : (1 : Fin 3) + 2 = 0 := by decide
    have h21 : (2 : Fin 3) + 1 = 0 := by decide
    have h22 : (2 : Fin 3) + 2 = 1 := by decide
    rw [h11, h12, h21, h22]
    rw [h3Phi_skew d halt (Z 1) (Z 2) (Z δ), h3Phi_skew d halt (Z 2) (Z 0) (Z δ),
      h3Phi_skew d halt (Z 0) (Z 1) (Z δ)]
    ring
  trans (∑ δ : Fin 3, ∑ β₁ : Fin 3, g (α + 1) β₁ *
      ∑ β₂ : Fin 3, g (α + 2) β₂ * (g γ δ * h3Phi d (Z β₁) (Z β₂) (Z δ)))
  · simp_rw [Finset.mul_sum]
    trans (∑ β₁ : Fin 3, ∑ δ : Fin 3, ∑ β₂ : Fin 3,
        g (α + 1) β₁ * (g (α + 2) β₂ * (g γ δ * h3Phi d (Z β₁) (Z β₂) (Z δ))))
    · refine Finset.sum_congr rfl fun β₁ _ => Finset.sum_comm
    rw [Finset.sum_comm]
  simp_rw [hpair]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]

/-- `GL₃`-equivariance of `h3CubicP` under transpose action `Z ↦ hᵀ Z`:
`P_d(hᵀ Z) = (det h) • (h⁻¹ · P_d(Z) · h)`. -/
theorem h3CubicP_mul_transpose_gl {p : ℕ} [Fact p.Prime] {m : ℕ}
    (d : Fin m → Fin m → Fin m → ZMod p)
    (halt : ∀ r l s, d l r s = -d r l s) (hdiag : ∀ r s, d r r s = 0)
    (h : GL (Fin 3) (ZMod p)) (Z : Fin 3 → Fin m → ZMod p) :
    h3CubicP d (fun α i => ∑ β : Fin 3, h.1 β α * Z β i) =
      h.1.det • (h⁻¹.1 * h3CubicP d Z * h.1) := by
  have h1 := h3CubicP_mul_left d halt hdiag h.1ᵀ Z
  have hadj : h.1.adjugate = h.1.det • h⁻¹.1 := by
    have hinv : h⁻¹.1 * h.1 = 1 := congrArg Units.val (inv_mul_cancel h)
    calc h.1.adjugate = (h⁻¹.1 * h.1) * h.1.adjugate := by rw [hinv, Matrix.one_mul]
      _ = h⁻¹.1 * (h.1 * h.1.adjugate) := Matrix.mul_assoc _ _ _
      _ = h⁻¹.1 * (h.1.det • (1 : Matrix (Fin 3) (Fin 3) (ZMod p))) := by rw [Matrix.mul_adjugate]
      _ = h.1.det • h⁻¹.1 := by rw [Matrix.mul_smul, Matrix.mul_one]
  simpa only [Matrix.transpose_apply, Matrix.adjugate_transpose, Matrix.transpose_transpose,
    hadj, Matrix.smul_mul] using h1

/-- Trace equivariance under `Z ↦ hᵀ Z`:
`tr(M · P_d(hᵀ Z)) = det(h) · tr((h M h⁻¹) · P_d(Z))`. -/
theorem trace_mul_h3CubicP_mul_transpose_gl {p : ℕ} [Fact p.Prime] {m : ℕ}
    (d : Fin m → Fin m → Fin m → ZMod p)
    (halt : ∀ r l s, d l r s = -d r l s) (hdiag : ∀ r s, d r r s = 0)
    (h : GL (Fin 3) (ZMod p)) (M : Matrix (Fin 3) (Fin 3) (ZMod p))
    (Z : Fin 3 → Fin m → ZMod p) :
    (M * h3CubicP d (fun α i => ∑ β : Fin 3, h.1 β α * Z β i)).trace =
      h.1.det * ((h.1 * M * h⁻¹.1) * h3CubicP d Z).trace := by
  rw [h3CubicP_mul_transpose_gl d halt hdiag h Z, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  calc (M * (h⁻¹.1 * h3CubicP d Z * h.1)).trace
      = ((M * h⁻¹.1 * h3CubicP d Z) * h.1).trace := by simp only [Matrix.mul_assoc]
    _ = (h.1 * (M * h⁻¹.1 * h3CubicP d Z)).trace := Matrix.trace_mul_comm _ _
    _ = ((h.1 * M * h⁻¹.1) * h3CubicP d Z).trace := by simp only [Matrix.mul_assoc]

end H3CubicP

/-! ### 4. Traceless symmetrization `h3SymmD` for `p ≠ 3` -/

section H3Symm

/-- Cyclic-free symmetrization `d̃_{r l s} = d_{r l s} - 3⁻¹ (d_{r l s} + d_{l s r} + d_{s r l})`.
-/
@[expose] def h3SymmD {p : ℕ} [Fact p.Prime] {m : ℕ}
    (d : Fin m → Fin m → Fin m → ZMod p) : Fin m → Fin m → Fin m → ZMod p :=
  fun r l s => d r l s - (3 : ZMod p)⁻¹ * (d r l s + d l s r + d s r l)

private def h3CycPart {p : ℕ} [Fact p.Prime] {m : ℕ}
    (d : Fin m → Fin m → Fin m → ZMod p) : Fin m → Fin m → Fin m → ZMod p :=
  fun r l s => (3 : ZMod p)⁻¹ * (d r l s + d l s r + d s r l)

theorem h3SymmD_skew {p : ℕ} [Fact p.Prime] {m : ℕ}
    (d : Fin m → Fin m → Fin m → ZMod p)
    (halt : ∀ r l s, d l r s = -d r l s) (r l s : Fin m) :
    h3SymmD d l r s = -h3SymmD d r l s := by
  simp only [h3SymmD, halt r l s, halt s r l, halt l s r]
  ring

theorem h3SymmD_diag {p : ℕ} [Fact p.Prime] {m : ℕ}
    (d : Fin m → Fin m → Fin m → ZMod p)
    (halt : ∀ r l s, d l r s = -d r l s) (hdiag : ∀ r s, d r r s = 0) (r s : Fin m) :
    h3SymmD d r r s = 0 := by
  simp only [h3SymmD, hdiag r s, halt s r r]
  ring

theorem h3SymmD_cyc {p : ℕ} [Fact p.Prime] {m : ℕ}
    (d : Fin m → Fin m → Fin m → ZMod p) (h3ne : (3 : ZMod p) ≠ 0) (r l s : Fin m) :
    h3SymmD d r l s + h3SymmD d l s r + h3SymmD d s r l = 0 := by
  simp only [h3SymmD]
  have h3 : (3 : ZMod p) * (3 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h3ne
  linear_combination -(d r l s + d l s r + d s r l) * h3

private theorem h3Phi_cycPart_cyc {p : ℕ} [Fact p.Prime] {m : ℕ}
    (d : Fin m → Fin m → Fin m → ZMod p) (x y z : Fin m → ZMod p) :
    h3Phi (h3CycPart d) x y z = h3Phi (h3CycPart d) y z x := by
  unfold h3Phi
  trans (∑ l : Fin m, ∑ s : Fin m, ∑ r : Fin m, h3CycPart d r l s * x r * y l * z s)
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun r _ => ?_
  simp only [h3CycPart]
  ring

private theorem h3CubicP_symm_eq {p : ℕ} [Fact p.Prime] {m : ℕ}
    (d : Fin m → Fin m → Fin m → ZMod p)
    (halt : ∀ r l s, d l r s = -d r l s) (hdiag : ∀ r s, d r r s = 0)
    (Z : Fin 3 → Fin m → ZMod p) :
    h3CubicP (h3SymmD d) Z =
      h3CubicP d Z - h3Phi (h3CycPart d) (Z 1) (Z 2) (Z 0) •
        (1 : Matrix (Fin 3) (Fin 3) (ZMod p)) := by
  have hδ_skew : ∀ r l s, h3CycPart d l r s = -h3CycPart d r l s := fun r l s => by
    simp only [h3CycPart, halt r l s, halt s r l, halt l s r]; ring
  have hδ_diag : ∀ r s, h3CycPart d r r s = 0 := fun r s => by
    simp only [h3CycPart, hdiag r s, halt s r r]; ring
  have hδ_self : ∀ x z, h3Phi (h3CycPart d) x x z = 0 := h3Phi_self (h3CycPart d) hδ_skew hδ_diag
  have hδ_aba : ∀ a b, h3Phi (h3CycPart d) a b a = 0 := fun a b => by
    rw [h3Phi_cycPart_cyc d a b a, h3Phi_cycPart_cyc d b a a, hδ_self]
  have hδ_abb : ∀ a b, h3Phi (h3CycPart d) a b b = 0 := fun a b => by
    rw [h3Phi_cycPart_cyc d a b b, hδ_self]
  have hcyc1 : h3Phi (h3CycPart d) (Z 2) (Z 0) (Z 1) = h3Phi (h3CycPart d) (Z 1) (Z 2) (Z 0) :=
    (h3Phi_cycPart_cyc d (Z 1) (Z 2) (Z 0)).symm
  have hcyc2 : h3Phi (h3CycPart d) (Z 0) (Z 1) (Z 2) = h3Phi (h3CycPart d) (Z 1) (Z 2) (Z 0) :=
    (h3Phi_cycPart_cyc d (Z 2) (Z 0) (Z 1)).symm.trans hcyc1
  have hphi_sub : ∀ x y z, h3Phi (h3SymmD d) x y z = h3Phi d x y z - h3Phi (h3CycPart d) x y z :=
    fun x y z => by
      simp only [h3Phi, h3SymmD, h3CycPart, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun s _ => by ring
  ext α γ
  simp only [h3CubicP, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, hphi_sub]
  fin_cases α <;> fin_cases γ <;> simp [hδ_aba, hδ_abb, hcyc1, hcyc2]

/-- `h3CubicP (h3SymmD d) Z` is traceless whenever `(3 : ZMod p) ≠ 0`. -/
theorem h3CubicP_symm_trace_zero {p : ℕ} [Fact p.Prime] {m : ℕ}
    (d : Fin m → Fin m → Fin m → ZMod p)
    (_halt : ∀ r l s, d l r s = -d r l s) (_hdiag : ∀ r s, d r r s = 0)
    (h3ne : (3 : ZMod p) ≠ 0) (Z : Fin 3 → Fin m → ZMod p) :
    (h3CubicP (h3SymmD d) Z).trace = 0 := by
  rw [Matrix.trace_fin_three]
  simp only [h3CubicP, Matrix.of_apply, h3Phi, zero_add]
  have h11 : (1 : Fin 3) + 1 = 2 := by decide
  have h12 : (1 : Fin 3) + 2 = 0 := by decide
  have h21 : (2 : Fin 3) + 1 = 0 := by decide
  have h22 : (2 : Fin 3) + 2 = 1 := by decide
  rw [h11, h12, h21, h22]
  have hshift1 :
      (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m, h3SymmD d r l s * Z 2 r * Z 0 l * Z 1 s) =
      ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m, h3SymmD d l s r * Z 1 r * Z 2 l * Z 0 s := by
    trans (∑ s : Fin m, ∑ r : Fin m, ∑ l : Fin m, h3SymmD d r l s * Z 2 r * Z 0 l * Z 1 s)
    · trans (∑ r : Fin m, ∑ s : Fin m, ∑ l : Fin m, h3SymmD d r l s * Z 2 r * Z 0 l * Z 1 s)
      · exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
      exact Finset.sum_comm
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun s _ => by ring
  have hshift2 :
      (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m, h3SymmD d r l s * Z 0 r * Z 1 l * Z 2 s) =
      ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m, h3SymmD d s r l * Z 1 r * Z 2 l * Z 0 s := by
    trans (∑ l : Fin m, ∑ s : Fin m, ∑ r : Fin m, h3SymmD d r l s * Z 0 r * Z 1 l * Z 2 s)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun s _ => by ring
  rw [hshift1, hshift2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun s _ => ?_
  have hcyc := h3SymmD_cyc d h3ne r l s
  linear_combination (Z 1 r * Z 2 l * Z 0 s) * hcyc

/-- Pairing `h3CubicP (h3SymmD d) Z` against any traceless matrix `M` equals pairing against
`h3CubicP d Z`. -/
theorem trace_mul_h3CubicP_symm_eq {p : ℕ} [Fact p.Prime] {m : ℕ}
    (d : Fin m → Fin m → Fin m → ZMod p)
    (halt : ∀ r l s, d l r s = -d r l s) (hdiag : ∀ r s, d r r s = 0)
    (_h3ne : (3 : ZMod p) ≠ 0) (M : Matrix (Fin 3) (Fin 3) (ZMod p))
    (hMtr : M.trace = 0) (Z : Fin 3 → Fin m → ZMod p) :
    (M * h3CubicP (h3SymmD d) Z).trace = (M * h3CubicP d Z).trace := by
  rw [h3CubicP_symm_eq d halt hdiag Z, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul,
    Matrix.mul_one, Matrix.trace_smul, hMtr, smul_zero, sub_zero]

/-- Symmetrization preserves the quadratic form `q(a, b) = Φ(a, b, a)`. -/
theorem h3Phi_symm_aba {p : ℕ} [Fact p.Prime] {m : ℕ}
    (d : Fin m → Fin m → Fin m → ZMod p)
    (halt : ∀ r l s, d l r s = -d r l s) (hdiag : ∀ r s, d r r s = 0)
    (a b : Fin m → ZMod p) :
    h3Phi (h3SymmD d) a b a = h3Phi d a b a := by
  have hδ_skew : ∀ r l s, h3CycPart d l r s = -h3CycPart d r l s := fun r l s => by
    simp only [h3CycPart, halt r l s, halt s r l, halt l s r]; ring
  have hδ_diag : ∀ r s, h3CycPart d r r s = 0 := fun r s => by
    simp only [h3CycPart, hdiag r s, halt s r r]; ring
  have hδ_aba : h3Phi (h3CycPart d) a b a = 0 := by
    rw [h3Phi_cycPart_cyc d a b a, h3Phi_cycPart_cyc d b a a,
      h3Phi_self (h3CycPart d) hδ_skew hδ_diag]
  have hphi_sub : h3Phi (h3SymmD d) a b a = h3Phi d a b a - h3Phi (h3CycPart d) a b a := by
    simp only [h3Phi, h3SymmD, h3CycPart, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun s _ => by ring
  rw [hphi_sub, hδ_aba, sub_zero]

end H3Symm

/-! ### 5. Reduction of `evalAbsorb = 0` to the purely cubic trace system -/

section H3CubicReduction

/-- Reduces `evalAbsorb = 0` (under `h = 3`, `β(V, K) = 0`, full functional rank) to the purely
cubic trace system on `Z : Fin 3 → Fin m → ZMod p` for every prime `p ≥ 2`. -/
theorem absorbAlg_density_of_cubic_bound {p : ℕ} [Fact p.Prime] {V W X : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    [AddCommGroup X] [Module (ZMod p) X] [Finite X]
    (alg : AbsorbAlg p V W) (hW : Module.finrank (ZMod p) W = 3) (hh3 : alg.conjRank = 3)
    (hβK : ∀ v, ∀ k ∈ alg.actionKer, alg.β v k = 0)
    {e : Fin 3 → V} (he : LinearIndependent (ZMod p) e)
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer)
    (hfull : ∀ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 → alg.funcRank χ = 3)
    (α : X →ₗ[ZMod p] (ZMod p × ZMod p)) (ι : X →ₗ[ZMod p] W)
    {m : ℕ} (b : Fin m → ZMod p) (c : Fin m → Fin m → Fin m → ZMod p)
    (hcubic : Nat.card (Fin 3 → Fin m → ZMod p) ≤ p ^ 5 *
      Nat.card {Z : Fin 3 → Fin m → ZMod p //
        (h3Pencil alg e (LinearMap.fst _ _ _) *
          h3CubicP (fun r l s => c r l s - c l r s) Z).trace = 0 ∧
        (h3Pencil alg e (LinearMap.snd _ _ _) *
          h3CubicP (fun r l s => c r l s - c l r s) Z).trace = 0}) :
    Nat.card (X × (Fin m → V)) ≤ p ^ 5 *
      Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} := by
  by_cases hnondeg : α ≠ 0 ∨ (b ≠ 0 ∧ ι ≠ 0)
  · exact absorbAlg_density_of_N14a alg hW hh3 hfull α ι b c hnondeg
  · push Not at hnondeg
    obtain ⟨rfl, hbi⟩ := hnondeg
    have heval_cub : ∀ (x : X) (z : Fin m → V),
        evalAbsorb alg 0 ι b c x z =
        ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m, c r l s • alg.Γ (z s) (alg.β (z r) (z l)) := by
      intro x z
      unfold evalAbsorb
      by_cases hb : b = 0
      · subst hb; simp
      · have hι0 : ι = 0 := hbi hb
        subst hι0; simp
    let eV : (Fin 3 → ZMod p) × alg.actionKer ≃ V := h3CoordEquiv alg he hc
    let eAll : (X × (Fin m → alg.actionKer)) × (Fin 3 → Fin m → ZMod p) ≃ X × (Fin m → V) :=
      { toFun := fun xkZ =>
          (xkZ.1.1, fun i => (∑ α : Fin 3, xkZ.2 α i • e α) + (xkZ.1.2 i).1)
        invFun := fun xz =>
          ((xz.1, fun i => (eV.symm (xz.2 i)).2), fun α i => (eV.symm (xz.2 i)).1 α)
        left_inv := fun ⟨⟨x, k⟩, Z⟩ => by
          refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun α => funext fun i => ?_)
          · exact congrArg Prod.snd (eV.symm_apply_apply (fun β => Z β i, k i))
          · exact congrFun (congrArg Prod.fst (eV.symm_apply_apply (fun β => Z β i, k i))) α
        right_inv := fun ⟨x, z⟩ => Prod.ext rfl (funext fun i => eV.apply_symm_apply (z i)) }
    have hiff : ∀ xkZ : (X × (Fin m → alg.actionKer)) × (Fin 3 → Fin m → ZMod p),
        evalAbsorb alg 0 ι b c (eAll xkZ).1 (eAll xkZ).2 = 0 ↔
        (h3Pencil alg e (LinearMap.fst _ _ _) *
          h3CubicP (fun r l s => c r l s - c l r s) xkZ.2).trace = 0 ∧
        (h3Pencil alg e (LinearMap.snd _ _ _) *
          h3CubicP (fun r l s => c r l s - c l r s) xkZ.2).trace = 0 := by
      rintro ⟨⟨x, k⟩, Z⟩
      dsimp only [eAll, Equiv.coe_fn_mk]
      rw [heval_cub, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
      have h1 := h3EvalCubic_eq_trace_mul_P alg hβK e Z (fun i => (k i).1) (fun i => (k i).2)
        c (LinearMap.fst _ _ _)
      have h2 := h3EvalCubic_eq_trace_mul_P alg hβK e Z (fun i => (k i).1) (fun i => (k i).2)
        c (LinearMap.snd _ _ _)
      rw [LinearMap.fst_apply] at h1
      rw [LinearMap.snd_apply] at h2
      rw [h1, h2]
    let eSol : {xz : X × (Fin m → V) // evalAbsorb alg 0 ι b c xz.1 xz.2 = 0} ≃
        (X × (Fin m → alg.actionKer)) ×
          {Z : Fin 3 → Fin m → ZMod p //
            (h3Pencil alg e (LinearMap.fst _ _ _) *
              h3CubicP (fun r l s => c r l s - c l r s) Z).trace = 0 ∧
            (h3Pencil alg e (LinearMap.snd _ _ _) *
              h3CubicP (fun r l s => c r l s - c l r s) Z).trace = 0} :=
      { toFun := fun xz => ⟨(eAll.symm xz.1).1, ⟨(eAll.symm xz.1).2,
          (hiff (eAll.symm xz.1)).mp (by rw [eAll.apply_symm_apply]; exact xz.2)⟩⟩
        invFun := fun xkZ => ⟨eAll (xkZ.1, xkZ.2.1), (hiff (xkZ.1, xkZ.2.1)).mpr xkZ.2.2⟩
        left_inv := fun xz => Subtype.ext (eAll.apply_symm_apply xz.1)
        right_inv := fun ⟨xk, ⟨Z, hZ⟩⟩ => by
          refine Prod.ext ?_ (Subtype.ext ?_)
          · change (eAll.symm (eAll (xk, Z))).1 = xk
            rw [eAll.symm_apply_apply]
          · change (eAll.symm (eAll (xk, Z))).2 = Z
            rw [eAll.symm_apply_apply] }
    have hcard_dom : Nat.card (X × (Fin m → V)) =
        Nat.card (X × (Fin m → alg.actionKer)) * Nat.card (Fin 3 → Fin m → ZMod p) := by
      rw [← Nat.card_congr eAll, Nat.card_prod]
    have hcard_sol :
        Nat.card {xz : X × (Fin m → V) // evalAbsorb alg 0 ι b c xz.1 xz.2 = 0} =
        Nat.card (X × (Fin m → alg.actionKer)) *
          Nat.card {Z : Fin 3 → Fin m → ZMod p //
            (h3Pencil alg e (LinearMap.fst _ _ _) *
              h3CubicP (fun r l s => c r l s - c l r s) Z).trace = 0 ∧
            (h3Pencil alg e (LinearMap.snd _ _ _) *
              h3CubicP (fun r l s => c r l s - c l r s) Z).trace = 0} := by
      rw [Nat.card_congr eSol, Nat.card_prod]
    rw [hcard_dom, hcard_sol, mul_left_comm (p ^ 5)]
    exact Nat.mul_le_mul_left _ hcubic

end H3CubicReduction

end AmitClass3Rank2
