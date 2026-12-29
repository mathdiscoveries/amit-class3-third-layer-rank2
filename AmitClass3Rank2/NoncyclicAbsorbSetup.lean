/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.AbsorbedPairs
public import AmitClass3Rank2.NoncyclicSetup
public import AmitClass3Rank2.PolyMap

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Foundations for Branch 1 (absorbable residual pairs, `D ≅ C_p × C_p`)

Provides the abstract `𝔽_p`-linear algebra framework and shared reductions for all absorbable
pair cases with elementary abelian rank-two third layer `D ≅ C_p × C_p` (appendix §§R13.3, R13.9, R13.10, 24.2):

1. `AbsorbAlg` and `evalAbsorb`: reduced `(β, Γ)` algebra on `V₁ × V₁ → W_bar` and
   `V₁ → Hom(W_bar, 𝔽_p²)` and Eq. (R13.1) of the appendix `f(x, z) = α(x) + Γ(∑ b_i z_i)(ι x) + T(z)`.
2. `fibreBoundWF_of_noncyclic_not_dvd_n` (`p ∤ W.n`) and `fibreBoundWF_of_absorbAlg_density`
   (the exact bridge from `𝔽_p`-density `p ^ (-(2 + mW))` to `FibreBoundWF` when `p ∣ W.n`).
3. `PartialSplit` and `absorbAlg_density_of_partial_split` (Lemma N3: partial 2-split gives
   `p ^ (-(6 - c))`, closing `mW ≥ 4` (`c = 0`), `mW ≥ 3` (`c = 1`), `mW ≥ 2` (`c = 2`)).
4. `absorbAlg_density_of_vanishing_Q` (Lemma N12a), `partialSplit_of_quot_inert` (Lemma N13a),
   and `finrank_actionKer_le_of_inert_bot` (Lemma N13b).
5. `exists_full_bilinear_2split_of_finrank_two` (Lemma 24.2: universal full bilinear 2-split for
   `dim W_bar = 2`, closing all `w_eff = 2` in Branch 1 and reused in Branch 3A).
-/

public section

namespace AmitClass3Rank2

open scoped commutatorElement
open Multiplicative

section FinrankHelpers

private theorem finrank_range_add_ker {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) :
    Module.finrank K (LinearMap.range f) + Module.finrank K (LinearMap.ker f) =
      Module.finrank K V := by
  rw [← LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange f)]
  exact Submodule.finrank_quotient_add_finrank (LinearMap.ker f)

private theorem finrank_linearMap_eq {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W] :
    Module.finrank K (V →ₗ[K] W) = Module.finrank K V * Module.finrank K W := by
  let b := Module.finBasis K V
  let e : (V →ₗ[K] W) ≃ₗ[K] (Fin (Module.finrank K V) → W) :=
    { toFun := fun f i => f (b i)
      invFun := fun g => b.constr K g
      left_inv := fun f => b.ext fun i => by simp
      right_inv := fun g => funext fun i => by simp
      map_add' := fun _ _ => funext fun _ => rfl
      map_smul' := fun _ _ => funext fun _ => rfl }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

private theorem finrank_sup_eq_add_of_disjoint {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (A B : Submodule K V) (hd : Disjoint A B) :
    Module.finrank K (A ⊔ B : Submodule K V) = Module.finrank K A + Module.finrank K B := by
  let f : A × B →ₗ[K] (A ⊔ B : Submodule K V) :=
    { toFun := fun ab => ⟨ab.1.1 + ab.2.1, Submodule.add_mem_sup ab.1.2 ab.2.2⟩
      map_add' := fun _ _ => Subtype.ext (by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel)
      map_smul' := fun _ _ => Subtype.ext (by simp [smul_add]) }
  have hbij : Function.Bijective f := by
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨a, b⟩ hab
      have h0 : a.1 + b.1 = 0 := congrArg Subtype.val hab
      have ha_eq : a.1 = -b.1 := eq_neg_of_add_eq_zero_left h0
      have hmem : a.1 ∈ A ⊓ B := ⟨a.2, ha_eq ▸ B.neg_mem b.2⟩
      rw [hd.eq_bot] at hmem
      have ha0 : a.1 = 0 := (Submodule.mem_bot _).mp hmem
      have hb0 : b.1 = 0 := by rw [ha0, zero_add] at h0; exact h0
      exact Prod.ext (Subtype.ext ha0) (Subtype.ext hb0)
    · rintro ⟨_, hv⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective f hbij), Module.finrank_prod]

private theorem finrank_map_eq_of_inj {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] {f : V →ₗ[K] W} (hf : Function.Injective f)
    (S : Submodule K V) :
    Module.finrank K (S.map f) = Module.finrank K S := by
  let g : S →ₗ[K] S.map f := (f.comp S.subtype).codRestrict (S.map f) fun s =>
    Submodule.mem_map_of_mem s.2
  have hbij : Function.Bijective g :=
    ⟨fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h)),
     fun ⟨_, ⟨s, hs, rfl⟩⟩ => ⟨⟨s, hs⟩, Subtype.ext rfl⟩⟩
  exact (LinearEquiv.finrank_eq (LinearEquiv.ofBijective g hbij)).symm

end FinrankHelpers

/-! ### 1. Abstract reduced algebra `AbsorbAlg` and Eq. (R13.1) of the appendix -/

section AbsorbAlgDefs

/-- A reduced class-3 `𝔽_p`-Lie-type algebra `(V, W, β, Γ)` valued in `𝔽_p²` with faithful
action `⋂_v ker Γ(v) = 0`, spanning `β`, spanning `Γ`, and exact Jacobi identity (all `p ≥ 2`). -/
structure AbsorbAlg (p : ℕ) [Fact p.Prime] (V W : Type*)
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W] where
  β : V →ₗ[ZMod p] V →ₗ[ZMod p] W
  Γ : V →ₗ[ZMod p] W →ₗ[ZMod p] (ZMod p × ZMod p)
  β_self : ∀ v : V, β v v = 0
  β_span : Submodule.span (ZMod p) {w : W | ∃ u v : V, β u v = w} = ⊤
  Γ_jacobi : ∀ a b c : V, Γ c (β a b) + Γ a (β b c) + Γ b (β c a) = 0
  Γ_span : Submodule.span (ZMod p) {d : ZMod p × ZMod p | ∃ v w, Γ v w = d} = ⊤
  Γ_faith : ⨅ v : V, LinearMap.ker (Γ v) = ⊥

namespace AbsorbAlg

variable {p : ℕ} [Fact p.Prime] {V W : Type*}
  [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]

theorem β_skew (alg : AbsorbAlg p V W) (u v : V) : alg.β u v = -alg.β v u := by
  have h := alg.β_self (u + v)
  rw [map_add alg.β, LinearMap.add_apply, map_add, map_add, alg.β_self, alg.β_self,
    zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The action kernel `K = ker Γ ≤ V`. -/
@[expose] noncomputable def actionKer (alg : AbsorbAlg p V W) : Submodule (ZMod p) V :=
  LinearMap.ker alg.Γ

/-- The conjugation rank `h = dim(range Γ)`. -/
@[expose] noncomputable def conjRank (alg : AbsorbAlg p V W) : ℕ :=
  Module.finrank (ZMod p) (LinearMap.range alg.Γ)

/-- For `χ ∈ (𝔽_p²)*`, `K_χ = ker(χ ∘ Γ) ≤ V`. -/
@[expose] noncomputable def funcKer (alg : AbsorbAlg p V W)
    (χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p) : Submodule (ZMod p) V :=
  LinearMap.ker ((LinearMap.llcomp (ZMod p) W (ZMod p × ZMod p) (ZMod p) χ).comp alg.Γ)

theorem mem_funcKer_iff (alg : AbsorbAlg p V W) (χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p)
    (v : V) : v ∈ alg.funcKer χ ↔ ∀ w : W, χ (alg.Γ v w) = 0 := by
  change (χ.comp (alg.Γ v)) = 0 ↔ _
  exact ⟨fun h w => by rw [← LinearMap.comp_apply, h]; rfl,
    fun h => LinearMap.ext fun w => h w⟩

/-- `d(χ) = dim(range(χ ∘ Γ)) = codim(K_χ)`. -/
@[expose] noncomputable def funcRank (alg : AbsorbAlg p V W)
    (χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p) : ℕ :=
  Module.finrank (ZMod p)
    (LinearMap.range ((LinearMap.llcomp (ZMod p) W (ZMod p × ZMod p) (ZMod p) χ).comp alg.Γ))

theorem β_actionKer_eq_zero (alg : AbsorbAlg p V W) {u₁ u₂ : V}
    (hu₁ : u₁ ∈ alg.actionKer) (hu₂ : u₂ ∈ alg.actionKer) : alg.β u₁ u₂ = 0 := by
  have hmem : alg.β u₁ u₂ ∈ (⨅ v : V, LinearMap.ker (alg.Γ v)) := by
    rw [Submodule.mem_iInf]
    intro v
    rw [LinearMap.mem_ker]
    have hjac := alg.Γ_jacobi u₁ u₂ v
    have h1 : alg.Γ u₁ = 0 := LinearMap.mem_ker.mp hu₁
    have h2 : alg.Γ u₂ = 0 := LinearMap.mem_ker.mp hu₂
    rw [h1, h2, LinearMap.zero_apply, LinearMap.zero_apply, add_zero, add_zero] at hjac
    exact hjac
  rw [alg.Γ_faith] at hmem
  exact (Submodule.mem_bot _).mp hmem

theorem func_triple_funcKer_eq_zero (alg : AbsorbAlg p V W)
    (χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p)
    {a b : V} (ha : a ∈ alg.funcKer χ) (hb : b ∈ alg.funcKer χ) (v : V) :
    χ (alg.Γ v (alg.β a b)) = 0 := by
  have hjac := congrArg χ (alg.Γ_jacobi a b v)
  rw [map_add, map_add, map_zero, (alg.mem_funcKer_iff χ a).mp ha,
    (alg.mem_funcKer_iff χ b).mp hb, add_zero, add_zero] at hjac
  exact hjac

theorem β_funcKer_eq_zero_of_funcRank_eq_finrank [Finite V] [Finite W]
    (alg : AbsorbAlg p V W) (χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p)
    (hrk : alg.funcRank χ = Module.finrank (ZMod p) W)
    {a b : V} (ha : a ∈ alg.funcKer χ) (hb : b ∈ alg.funcKer χ) :
    alg.β a b = 0 := by
  let Φ : V →ₗ[ZMod p] (W →ₗ[ZMod p] ZMod p) :=
    (LinearMap.llcomp (ZMod p) W (ZMod p × ZMod p) (ZMod p) χ).comp alg.Γ
  have htop : LinearMap.range Φ = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    change alg.funcRank χ = Module.finrank (ZMod p) (W →ₗ[ZMod p] ZMod p)
    rw [hrk, finrank_linearMap_eq, Module.finrank_self, mul_one]
  by_contra hne
  have hdual : ∃ ℓ : W →ₗ[ZMod p] ZMod p, ℓ (alg.β a b) ≠ 0 := by
    let bW := Module.finBasis (ZMod p) W
    have hex : ∃ i, bW.repr (alg.β a b) i ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (bW.repr.injective (Finsupp.ext fun i => by simpa using hall i))
    obtain ⟨i, hi⟩ := hex
    exact ⟨bW.coord i, hi⟩
  obtain ⟨ℓ, hℓ⟩ := hdual
  have hmem : ℓ ∈ LinearMap.range Φ := htop ▸ Submodule.mem_top
  obtain ⟨v, hv⟩ := hmem
  have h0 : ℓ (alg.β a b) = 0 := by
    rw [← hv]
    exact alg.func_triple_funcKer_eq_zero χ ha hb v
  exact hℓ h0

/-- The inert kernel `K₀ = {u ∈ ker Γ | ∀ v, β v u = 0} ≤ V`. -/
@[expose] noncomputable def inertKer (alg : AbsorbAlg p V W) : Submodule (ZMod p) V where
  carrier := {u : V | u ∈ alg.actionKer ∧ ∀ v : V, alg.β v u = 0}
  add_mem' := fun {u₁ u₂} h₁ h₂ =>
    ⟨alg.actionKer.add_mem h₁.1 h₂.1,
      fun v => by rw [map_add, h₁.2 v, h₂.2 v, add_zero]⟩
  zero_mem' := ⟨alg.actionKer.zero_mem, fun v => map_zero _⟩
  smul_mem' := fun c {u} hu =>
    ⟨alg.actionKer.smul_mem c hu.1, fun v => by rw [map_smul, hu.2 v, smul_zero]⟩

theorem inertKer_le_actionKer (alg : AbsorbAlg p V W) : alg.inertKer ≤ alg.actionKer :=
  fun _ hu => hu.1

/-- The descended algebra on `V ⧸ K₀` (Lemma N13a). -/
@[expose] noncomputable def quotInert (alg : AbsorbAlg p V W) :
    AbsorbAlg p (V ⧸ alg.inertKer) W where
  β :=
    Submodule.liftQ alg.inertKer
      { toFun := fun u => Submodule.liftQ alg.inertKer (alg.β u)
          fun v hv => LinearMap.mem_ker.mpr (hv.2 u)
        map_add' := fun u₁ u₂ => Submodule.linearMap_qext _ (LinearMap.ext fun v => by
          change alg.β (u₁ + u₂) v = alg.β u₁ v + alg.β u₂ v
          rw [map_add, LinearMap.add_apply])
        map_smul' := fun c u => Submodule.linearMap_qext _ (LinearMap.ext fun v => by
          change alg.β (c • u) v = c • alg.β u v
          rw [map_smul, LinearMap.smul_apply]) }
      fun u hu => LinearMap.mem_ker.mpr (Submodule.linearMap_qext _ (LinearMap.ext fun v => by
        change alg.β u v = 0
        rw [alg.β_skew, hu.2 v, neg_zero]))
  Γ := Submodule.liftQ alg.inertKer alg.Γ fun u hu => hu.1
  β_self := fun v => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective alg.inertKer v
    exact alg.β_self x
  β_span := by
    rw [← alg.β_span]
    congr 1; ext w; constructor
    · rintro ⟨u, v, rfl⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective alg.inertKer u
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective alg.inertKer v
      exact ⟨x, y, rfl⟩
    · rintro ⟨x, y, rfl⟩
      exact ⟨Submodule.Quotient.mk x, Submodule.Quotient.mk y, rfl⟩
  Γ_jacobi := fun a b c => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective alg.inertKer a
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective alg.inertKer b
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective alg.inertKer c
    exact alg.Γ_jacobi x y z
  Γ_span := by
    rw [← alg.Γ_span]
    congr 1; ext d; constructor
    · rintro ⟨v, w, rfl⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective alg.inertKer v
      exact ⟨x, w, rfl⟩
    · rintro ⟨x, w, rfl⟩
      exact ⟨Submodule.Quotient.mk x, w, rfl⟩
  Γ_faith := by
    rw [← alg.Γ_faith]
    ext w
    simp only [Submodule.mem_iInf, LinearMap.mem_ker]
    exact ⟨fun h x => h (Submodule.Quotient.mk x), fun h v => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective alg.inertKer v; exact h x⟩

theorem quotInert_inertKer_eq_bot (alg : AbsorbAlg p V W) :
    alg.quotInert.inertKer = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective alg.inertKer v
  rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
  refine ⟨hv.1, fun y => hv.2 (Submodule.Quotient.mk y)⟩

end AbsorbAlg

/-- Evaluation of Eq. (R13.1) of the appendix:
`f(x, z) = α(x) + Γ(∑ b_i z_i)(ι x) + ∑ c_{rls} Γ(z_s)(β(z_r, z_l))`. -/
@[expose] noncomputable def evalAbsorb {p : ℕ} [Fact p.Prime] {V W X : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [AddCommGroup X] [Module (ZMod p) X]
    (alg : AbsorbAlg p V W) (α : X →ₗ[ZMod p] (ZMod p × ZMod p)) (ι : X →ₗ[ZMod p] W)
    {m : ℕ} (b : Fin m → ZMod p) (c : Fin m → Fin m → Fin m → ZMod p)
    (x : X) (z : Fin m → V) : ZMod p × ZMod p :=
  α x + alg.Γ (∑ i : Fin m, b i • z i) (ι x) +
    ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m, c r l s • alg.Γ (z s) (alg.β (z r) (z l))

/-- The canonical reduced `AbsorbAlg` associated to a finite class-`≤ 3` `p`-group with
`D ≅ C_p × C_p`, on `V₁` and `W_bar = W₁ ⧸ R_W`. -/
@[expose] noncomputable def groupAbsorbAlg {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) :
    AbsorbAlg p (V1Space p G) (W1Space p h3 ⧸ weffSubspace (p := p) h3 eD) where
  β := (LinearMap.llcomp (ZMod p) (V1Space p G) (W1Space p h3) _
      (Submodule.mkQ (weffSubspace (p := p) h3 eD))).comp (beta1Lin (p := p) h3)
  Γ :=
    { toFun := fun v =>
        Submodule.liftQ (weffSubspace (p := p) h3 eD) (gamma1Lin (p := p) h3 eD v)
          fun w hw => LinearMap.mem_ker.mpr ((Submodule.mem_iInf _).mp hw v)
      map_add' := fun u v => Submodule.linearMap_qext _ (LinearMap.ext fun w => by
        change gamma1Lin (p := p) h3 eD (u + v) w =
          gamma1Lin (p := p) h3 eD u w + gamma1Lin (p := p) h3 eD v w
        rw [map_add, LinearMap.add_apply])
      map_smul' := fun c u => Submodule.linearMap_qext _ (LinearMap.ext fun w => by
        change gamma1Lin (p := p) h3 eD (c • u) w = c • gamma1Lin (p := p) h3 eD u w
        rw [map_smul, LinearMap.smul_apply]) }
  β_self := fun v => by
    change Submodule.Quotient.mk (beta1Lin (p := p) h3 v v) = 0
    rw [beta1Lin_self]; rfl
  β_span := by
    rw [eq_top_iff]
    intro w _
    obtain ⟨w₀, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    have hw₀ : w₀ ∈ Submodule.span (ZMod p)
        {x : W1Space p h3 | ∃ u v, beta1Lin (p := p) h3 u v = x} := by
      rw [beta1Lin_span_eq_top]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw₀
    · rintro _ ⟨u, v, rfl⟩
      exact Submodule.subset_span ⟨u, v, rfl⟩
    · exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      rw [Submodule.Quotient.mk_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      rw [Submodule.Quotient.mk_smul]; exact Submodule.smul_mem _ c hx
  Γ_jacobi := fun a b c => gamma1_jacobi (p := p) h3 eD a b c
  Γ_span := by
    rw [← gamma1Lin_span_eq_top (p := p) h3 eD]
    congr 1; ext d; constructor
    · rintro ⟨v, w, rfl⟩
      obtain ⟨w₀, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      exact ⟨v, w₀, rfl⟩
    · rintro ⟨v, w₀, rfl⟩
      exact ⟨v, Submodule.Quotient.mk w₀, rfl⟩
  Γ_faith := by
    rw [eq_bot_iff]
    intro w hw
    obtain ⟨w₀, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    unfold weffSubspace
    rw [Submodule.mem_iInf] at hw ⊢
    exact fun v => hw v

end AbsorbAlgDefs

/-! ### 2. Group-to-`AbsorbAlg` bridge for absorbable words (`D ≅ C_p × C_p`) -/

section AbsorbBridge

/-- **Unit exponent `p ∤ W.n` closure (all `p ≥ 2`, arbitrary `D ≅ C_p × C_p`):**
when `W.n` absorbs all residual pairs and `¬ (p : ℤ) ∣ W.n`, `x ↦ x ^ W.n` is bijective on `D`,
and `linTail` vanishes on `D`, so every `v : Fin m → V` has a unique solution in `D`. -/
theorem fibreBoundWF_of_noncyclic_not_dvd_n {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {m : ℕ} (W : WordForm m)
    (habsorb : ∀ i j : Fin m, i < j →
      ∃ q : ℤ, ∀ a : commutator G, a ^ W.e i j = a ^ (W.n * q))
    (hndvd : ¬ (p : ℤ) ∣ W.n) :
    FibreBoundWF G h3 W := by
  classical
  have hp : p.Prime := Fact.out
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let D := thirdLayer (⊤ : Subgroup G)
  have hD_exp : ∀ d : D, d ^ p = 1 := elemThirdLayer_pow_p eD
  have hq_ex : ∀ i j : Fin m, ∃ q : ℤ, i < j → ∀ a : commutator G,
      a ^ W.e i j = a ^ (q * W.n) := fun i j => by
    by_cases h : i < j
    · obtain ⟨q, hq⟩ := habsorb i j h; exact ⟨q, fun _ a => by rw [hq a, mul_comm]⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose q hq using hq_ex
  let ι : D →* commutator G := Subgroup.inclusion thirdLayer_le_commutator
  let c : Fin m → Fin m → Fin m → ℤ := fun r l s =>
    (if r < l then -(q r l * W.b s) else 0) + W.c (r.succ, l.succ, s.succ)
  obtain ⟨u, v, huv⟩ := (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr hndvd
  have hD_pow : ∀ d : D, (d ^ v) ^ W.n = d := fun d => by
    calc (d ^ v) ^ W.n = d ^ (v * W.n) := (zpow_mul d v W.n).symm
      _ = d ^ (1 - u * (p : ℤ)) := by congr 1; linarith
      _ = d ^ (1 : ℤ) * (d ^ (p : ℤ)) ^ (-u) := by
            rw [sub_eq_add_neg, zpow_add, mul_comm u (p : ℤ), ← mul_neg, zpow_mul]
      _ = d := by rw [zpow_one, zpow_natCast, hD_exp d, one_zpow, mul_one]
  let sol : (Fin m → G) → G × (Fin m → G) := fun y =>
    let d₀ : D := (cubicTail h3 c (fun i => QuotientGroup.mk' (commutator G) (y i))
      (fun i => QuotientGroup.mk' (commutator G) (y i))
      (fun i => QuotientGroup.mk' (commutator G) (y i)))⁻¹
    (((ι (d₀ ^ v) * (pairProd h3 q y)⁻¹ : commutator G) : G), y)
  have hsol_eval : ∀ y : Fin m → G, W.eval h3 (sol y).1 (sol y).2 = 1 := fun y => by
    dsimp only [sol]
    rw [eval_mul_pairProd_inv h3 W q hq]
    set t := cubicTail h3 c (fun i => QuotientGroup.mk' (commutator G) (y i))
      (fun i => QuotientGroup.mk' (commutator G) (y i))
      (fun i => QuotientGroup.mk' (commutator G) (y i))
    have hlin1 : linTail h3 W.b (ι (t⁻¹ ^ v))
        (fun i => QuotientGroup.mk' (commutator G) (y i)) = 1 :=
      linTail_eq_one_of_mem_thirdLayer h3 W.b (t⁻¹ ^ v).2 _
    rw [hlin1, one_mul, ← map_zpow ι, hD_pow t⁻¹, ← map_mul ι, inv_mul_cancel, map_one,
      Subgroup.coe_one]
  have hsol_inj : Function.Injective sol := fun y₁ y₂ h => congrArg Prod.snd h
  unfold FibreBoundWF
  have hcard : Nat.card G ^ m = Nat.card (Fin m → G) := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin]
  rw [hcard]
  exact Nat.card_le_card_of_injective (fun y => ⟨sol y, hsol_eval y⟩)
    fun y₁ y₂ h => hsol_inj (congrArg Subtype.val h)

/-- When `(p : ℤ) ∣ W.n`, the `W.n`-torsion exponent `mW` of `W = A / D` obeys `weff ≤ mW`. -/
theorem weff_le_log_card_ker_zpow {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (_hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {n : ℤ} (hn : (p : ℤ) ∣ n)
    {mW : ℕ}
    (hmW : letI := derivedThirdQuotCommGroup h3
      Nat.card (zpowGroupHom n :
        (commutator G ⧸ derivedThirdLayer G) →*
        (commutator G ⧸ derivedThirdLayer G)).ker = p ^ mW) :
    weff (p := p) h3 eD ≤ mW := by
  have hp : p.Prime := Fact.out
  let : CommGroup (commutator G ⧸ derivedThirdLayer G) := derivedThirdQuotCommGroup h3
  let W := commutator G ⧸ derivedThirdLayer G
  have hle_weff : weff (p := p) h3 eD ≤ Module.finrank (ZMod p) (W1Space p h3) :=
    LinearMap.finrank_le_finrank_of_surjective
      (Submodule.mkQ_surjective (weffSubspace (p := p) h3 eD))
  have hsub : (powMonoidHom p : W →* W).ker ≤ (zpowGroupHom n : W →* W).ker := by
    intro w hw
    rw [MonoidHom.mem_ker, zpowGroupHom_apply]
    obtain ⟨r, rfl⟩ := hn
    have hwp : w ^ p = 1 := MonoidHom.mem_ker.mp hw
    rw [zpow_mul, zpow_natCast, hwp, one_zpow]
  have hcard_le : p ^ Module.finrank (ZMod p) (W1Space p h3) ≤ p ^ mW := by
    rw [← ModPVec.card_eq_pow_finrank (p := p) W, ModPVec.card_eq_card_ker p W, ← hmW]
    exact Nat.card_le_card_of_injective (Subgroup.inclusion hsub)
      (Subgroup.inclusion_injective hsub)
  have hfin_le : Module.finrank (ZMod p) (W1Space p h3) ≤ mW :=
    (Nat.pow_le_pow_iff_right hp.one_lt).mp hcard_le
  exact hle_weff.trans hfin_le

/-- **Bridge Theorem (Eq. R13.1):** For `D ≅ C_p × C_p`, `(p : ℤ) ∣ W.n`, and absorbable
pairs, any density bound `|X × V₁^m| ≤ p ^ (2 + mW) * #{evalAbsorb = 0}` on the reduced
`AbsorbAlg` immediately yields `FibreBoundWF G h3 W`. -/
theorem fibreBoundWF_of_absorbAlg_density.{u} {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [Finite G]
    (_hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {m : ℕ} (W : WordForm m)
    (habsorb : ∀ i j : Fin m, i < j →
      ∃ q : ℤ, ∀ a : commutator G, a ^ W.e i j = a ^ (W.n * q))
    (_hn : (p : ℤ) ∣ W.n)
    {mW : ℕ}
    (hmW : letI := derivedThirdQuotCommGroup h3
      Nat.card (zpowGroupHom W.n :
        (commutator G ⧸ derivedThirdLayer G) →*
        (commutator G ⧸ derivedThirdLayer G)).ker = p ^ mW)
    (hdens : ∀ (X : Type u) [AddCommGroup X] [Module (ZMod p) X] [Finite X]
      (α : X →ₗ[ZMod p] (ZMod p × ZMod p))
      (ι : X →ₗ[ZMod p] (W1Space p h3 ⧸ weffSubspace (p := p) h3 eD))
      (b : Fin m → ZMod p) (c : Fin m → Fin m → Fin m → ZMod p),
      Nat.card (X × (Fin m → V1Space p G)) ≤ p ^ (2 + mW) *
        Nat.card {xz : X × (Fin m → V1Space p G) //
          evalAbsorb (groupAbsorbAlg (p := p) h3 eD) α ι b c xz.1 xz.2 = 0}) :
    FibreBoundWF G h3 W := by
  classical
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (commutator G ⧸ derivedThirdLayer G) := derivedThirdQuotCommGroup h3
  let A := commutator G
  let D := thirdLayer (⊤ : Subgroup G)
  let V := G ⧸ commutator G
  let Wq := commutator G ⧸ derivedThirdLayer G
  have hD_exp : ∀ d : D, d ^ p = 1 := elemThirdLayer_pow_p eD
  have hq_ex : ∀ i j : Fin m, ∃ q : ℤ, i < j → ∀ a : A, a ^ W.e i j = a ^ (q * W.n) := by
    intro i j
    by_cases h : i < j
    · obtain ⟨q, hq⟩ := habsorb i j h; exact ⟨q, fun _ a => by rw [hq a, mul_comm]⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose q hq using hq_ex
  let ιD : D →* A := Subgroup.inclusion thirdLayer_le_commutator
  let cInt : Fin m → Fin m → Fin m → ℤ := fun r l s =>
    (if r < l then -(q r l * W.b s) else 0) + W.c (r.succ, l.succ, s.succ)
  -- Subgroup `E = {a ∈ A | a ^ W.n ∈ D}` of order `p ^ (2 + mW)`.
  let πW : A →* Wq := QuotientGroup.mk' (derivedThirdLayer G)
  let E : Subgroup A := ((zpowGroupHom W.n : Wq →* Wq).comp πW).ker
  have hE_mem : ∀ a : A, a ∈ E ↔ (a ^ W.n : G) ∈ D := fun a => by
    change πW a ^ W.n = 1 ↔ _
    rw [← map_zpow πW]
    exact QuotientGroup.eq_one_iff (a ^ W.n)
  have hE_card : Nat.card E = p ^ (2 + mW) := by
    let φE : E →* (zpowGroupHom W.n : Wq →* Wq).ker :=
      (πW.comp E.subtype).codRestrict _ fun a => a.2
    have hφE_surj : Function.Surjective φE := fun y => by
      obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective (derivedThirdLayer G) y.1
      have haE : a ∈ E := by change πW a ^ W.n = 1; rw [ha]; exact y.2
      exact ⟨⟨a, haE⟩, Subtype.ext ha⟩
    have hkerE : Nat.card φE.ker = Nat.card D := by
      let eK : φE.ker ≃ D :=
        { toFun := fun a => ⟨a.1.1.1, (QuotientGroup.eq_one_iff a.1.1).mp
            (congrArg Subtype.val (MonoidHom.mem_ker.mp a.2))⟩
          invFun := fun d => ⟨⟨ιD d, (hE_mem (ιD d)).mpr (by
            have h1 : ((ιD d) ^ W.n : G) = ((d ^ W.n : D) : G) :=
              congrArg Subtype.val (map_zpow ιD d W.n).symm
            rw [h1]; exact (d ^ W.n).2)⟩, MonoidHom.mem_ker.mpr (Subtype.ext
            ((QuotientGroup.eq_one_iff (ιD d)).mpr d.2))⟩
          left_inv := fun _ => Subtype.ext (Subtype.ext (Subtype.ext rfl))
          right_inv := fun _ => Subtype.ext rfl }
      exact Nat.card_congr eK
    have hquot : Nat.card (E ⧸ φE.ker) = Nat.card (zpowGroupHom W.n : Wq →* Wq).ker := by
      have he := QuotientGroup.quotientKerEquivOfSurjective φE hφE_surj
      exact Nat.card_congr he.toEquiv
    calc Nat.card E
        = Nat.card (E ⧸ φE.ker) * Nat.card φE.ker :=
            Subgroup.card_eq_card_quotient_mul_card_subgroup φE.ker
      _ = p ^ mW * p ^ 2 := by rw [hquot, hkerE, hmW, elemThirdLayer_card eD]
      _ = p ^ (2 + mW) := by rw [pow_add, mul_comm]
  -- Linear maps `α : ModPVec p E →ₗ 𝔽_p²` and `ι : ModPVec p E →ₗ W_bar`.
  let powE : E →* Multiplicative (ZMod p × ZMod p) :=
    { toFun := fun a => eDToVec eD ⟨(a.1 ^ W.n : G), (hE_mem a.1).mp a.2⟩
      map_one' := by
        have h1 : (⟨((1 : E).1 ^ W.n : G), (hE_mem (1 : E).1).mp (1 : E).2⟩ : D) = 1 :=
          Subtype.ext (by simp)
        rw [h1, map_one]
      map_mul' := fun a₁ a₂ => by
        rw [← map_mul (eDToVec eD)]
        congr 1; apply Subtype.ext
        have hm : (a₁.1 * a₂.1 : A) ^ W.n = a₁.1 ^ W.n * a₂.1 ^ W.n := mul_zpow a₁.1 a₂.1 W.n
        simpa only [Subgroup.coe_zpow, Subgroup.coe_mul] using congrArg Subtype.val hm }
  let α : ModPVec p E →ₗ[ZMod p] (ZMod p × ZMod p) := ModPVec.liftLinear powE
  let W_bar := W1Space p h3 ⧸ weffSubspace (p := p) h3 eD
  let ιMap : E →* Multiplicative W_bar :=
    { toFun := fun a => ofAdd (Submodule.Quotient.mk (ModPVec.mk p (πW a.1)))
      map_one' := by
        change ofAdd (Submodule.Quotient.mk (ModPVec.mk p (πW 1))) = 1
        rw [map_one, ModPVec.mk_one]; rfl
      map_mul' := fun a₁ a₂ => by
        change ofAdd (Submodule.Quotient.mk (ModPVec.mk p (πW (a₁.1 * a₂.1)))) =
          ofAdd (Submodule.Quotient.mk (ModPVec.mk p (πW a₁.1))) *
          ofAdd (Submodule.Quotient.mk (ModPVec.mk p (πW a₂.1)))
        rw [map_mul, ModPVec.mk_mul, Submodule.Quotient.mk_add]; rfl }
  let ι : ModPVec p E →ₗ[ZMod p] W_bar := ModPVec.liftLinear ιMap
  let bMod : Fin m → ZMod p := fun i => (W.b i : ZMod p)
  let cMod : Fin m → Fin m → Fin m → ZMod p := fun r l s => (cInt r l s : ZMod p)
  -- Surjective hom `ψ : E × (Fin m → V) →* Multiplicative (ModPVec p E × (Fin m → V₁))`.
  let ψ : E × (Fin m → V) →* Multiplicative (ModPVec p E × (Fin m → V1Space p G)) :=
    { toFun := fun ev => ofAdd (ModPVec.mk p ev.1, fun i => ModPVec.mk p (ev.2 i))
      map_one' := by
        change ofAdd (ModPVec.mk p 1, fun _ => ModPVec.mk p 1) = 1
        simp only [ModPVec.mk_one]; rfl
      map_mul' := fun x y => by
        change ofAdd (ModPVec.mk p (x.1 * y.1), fun i => ModPVec.mk p (x.2 i * y.2 i)) =
          ofAdd (ModPVec.mk p x.1, fun i => ModPVec.mk p (x.2 i)) *
          ofAdd (ModPVec.mk p y.1, fun i => ModPVec.mk p (y.2 i))
        simp only [ModPVec.mk_mul]; rfl }
  have hψ_surj : Function.Surjective ψ := fun z => by
    obtain ⟨x₀, hx₀⟩ := ModPVec.mk_surjective p (M := E) (toAdd z).1
    choose v₀ hv₀ using fun i => ModPVec.mk_surjective p (M := V) ((toAdd z).2 i)
    refine ⟨(x₀, v₀), toAdd.injective ?_⟩
    exact Prod.ext hx₀ (funext hv₀)
  -- Exact compatibility between the group equation on `E × V^m` and `evalAbsorb`.
  have hcompat : ∀ (x : E) (v : Fin m → V),
      x.1 ^ W.n * ιD (linTail h3 W.b x.1 v * cubicTail h3 cInt v v v) = 1 ↔
      evalAbsorb (groupAbsorbAlg (p := p) h3 eD) α ι bMod cMod
        (ModPVec.mk p x) (fun i => ModPVec.mk p (v i)) = 0 := by
    intro x v
    let dx : D := ⟨(x.1 ^ W.n : G), (hE_mem x.1).mp x.2⟩
    have hdx : x.1 ^ W.n = ιD dx := Subtype.ext rfl
    rw [hdx, ← map_mul ιD]
    have hinj : ιD (dx * (linTail h3 W.b x.1 v * cubicTail h3 cInt v v v)) = 1 ↔
        toAdd (eDToVec eD (dx * (linTail h3 W.b x.1 v * cubicTail h3 cInt v v v))) = 0 := by
      constructor
      · intro h
        have h1 : dx * (linTail h3 W.b x.1 v * cubicTail h3 cInt v v v) = 1 :=
          Subgroup.inclusion_injective thirdLayer_le_commutator (h.trans (map_one ιD).symm)
        rw [h1, map_one, toAdd_one]
      · intro h
        have h1 : dx * (linTail h3 W.b x.1 v * cubicTail h3 cInt v v v) = 1 :=
          (eDToVec_bijective eD).1 (toAdd.injective (h.trans (by rw [map_one, toAdd_one])))
        rw [h1, map_one]
    rw [hinj, map_mul (eDToVec eD), map_mul (eDToVec eD), toAdd_mul, toAdd_mul]
    have hα : toAdd (eDToVec eD dx) = α (ModPVec.mk p x) := rfl
    have hlin : toAdd (eDToVec eD (linTail h3 W.b x.1 v)) =
        (groupAbsorbAlg (p := p) h3 eD).Γ (∑ i : Fin m, bMod i • ModPVec.mk p (v i))
          (ι (ModPVec.mk p x)) := by
      change toAdd (eDToVec eD (∏ i : Fin m, bracketAV h3 x.1 (v i) ^ W.b i)) = _
      rw [map_prod, toAdd_prod, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zpow, toAdd_zpow, map_smul, LinearMap.smul_apply]
      change W.b i • toAdd (eDToVec eD (bracketAV h3 x.1 (v i))) =
        (W.b i : ZMod p) • gamma1Lin (p := p) h3 eD (ModPVec.mk p (v i))
          (ModPVec.mk p (πW x.1))
      rw [gamma1Lin_mk, ← Int.cast_smul_eq_zsmul (ZMod p)]
    have hcub : toAdd (eDToVec eD (cubicTail h3 cInt v v v)) =
        ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
          cMod r l s • (groupAbsorbAlg (p := p) h3 eD).Γ (ModPVec.mk p (v s))
            ((groupAbsorbAlg (p := p) h3 eD).β (ModPVec.mk p (v r)) (ModPVec.mk p (v l))) := by
      change toAdd (eDToVec eD (∏ r, ∏ l, ∏ s, tripleV h3 (v r) (v l) (v s) ^ cInt r l s)) = _
      simp only [map_prod, toAdd_prod, map_zpow, toAdd_zpow]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun s _ => ?_
      change cInt r l s • toAdd (eDToVec eD (tripleV h3 (v r) (v l) (v s))) =
        (cInt r l s : ZMod p) • gamma1Lin (p := p) h3 eD (ModPVec.mk p (v s))
          (beta1Lin (p := p) h3 (ModPVec.mk p (v r)) (ModPVec.mk p (v l)))
      rw [gamma1Lin_beta1Lin_mk, ← Int.cast_smul_eq_zsmul (ZMod p)]
    rw [hα, hlin, hcub, ← add_assoc]
    rfl
  -- Pull back the `AbsorbAlg` density bound along `ψ`, then along `E × G^m → E × V^m`.
  have hcnt := hdens (ModPVec p E) α ι bMod cMod
  have hcnt_mul : Nat.card (Multiplicative (ModPVec p E × (Fin m → V1Space p G))) ≤
      p ^ (2 + mW) * Nat.card {z : Multiplicative (ModPVec p E × (Fin m → V1Space p G)) //
        evalAbsorb (groupAbsorbAlg (p := p) h3 eD) α ι bMod cMod
          (toAdd z).1 (toAdd z).2 = 0} := by
    rw [Nat.card_congr toAdd]
    refine hcnt.trans (Nat.mul_le_mul_left _ (le_of_eq (Nat.card_congr ?_)))
    exact Equiv.subtypeEquiv toAdd.symm fun _ => Iff.rfl
  have hE_pull := (density_of_pullback ψ hψ_surj
    (fun z => evalAbsorb (groupAbsorbAlg (p := p) h3 eD) α ι bMod cMod
      (toAdd z).1 (toAdd z).2 = 0)
    (p ^ (2 + mW))).mpr hcnt_mul
  rw [Nat.card_prod, hE_card] at hE_pull
  have hV_cnt : Nat.card (Fin m → V) ≤ Nat.card {ev : E × (Fin m → V) //
      ev.1.1 ^ W.n * ιD (linTail h3 W.b ev.1.1 ev.2 * cubicTail h3 cInt ev.2 ev.2 ev.2) = 1} := by
    have h1 := Nat.le_of_mul_le_mul_left hE_pull (pow_pos (Fact.out : p.Prime).pos _)
    refine h1.trans (le_of_eq (Nat.card_congr (Equiv.subtypeEquivRight fun ev => ?_)))
    exact (hcompat ev.1 ev.2).symm
  have hA_cnt : Nat.card (Fin m → V) ≤ Nat.card {av : A × (Fin m → V) //
      av.1 ^ W.n * ιD (linTail h3 W.b av.1 av.2 * cubicTail h3 cInt av.2 av.2 av.2) = 1} :=
    hV_cnt.trans (Nat.card_le_card_of_injective
      (fun ev => ⟨(ev.1.1.1, ev.1.2), ev.2⟩)
      (fun a b h => by
        have h' := Prod.mk.inj (Subtype.mk.inj h)
        exact Subtype.ext (Prod.ext (Subtype.ext h'.1) h'.2)))
  -- Pull back to `A × G^m` and shift `x ↦ x * pairProd⁻¹` as in `AbsorbedPairs`.
  let πV : (Fin m → G) →* (Fin m → V) := (QuotientGroup.mk' (commutator G)).compLeft (Fin m)
  let φ : A × (Fin m → G) →* A × (Fin m → V) := MonoidHom.prodMap (MonoidHom.id A) πV
  have hφ : Function.Surjective φ := by
    rintro ⟨x, v⟩
    choose y hy using fun i => QuotientGroup.mk'_surjective (commutator G) (v i)
    exact ⟨(x, y), Prod.ext rfl (funext hy)⟩
  have hpull := (density_of_pullback φ hφ (fun av =>
    av.1 ^ W.n * ιD (linTail h3 W.b av.1 av.2 * cubicTail h3 cInt av.2 av.2 av.2) = 1)
    (Nat.card A)).mpr (by rw [Nat.card_prod]; exact Nat.mul_le_mul_left _ hA_cnt)
  rw [Nat.card_prod] at hpull
  have hG := Nat.le_of_mul_le_mul_left hpull Nat.card_pos
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin] at hG
  refine hG.trans (Nat.card_le_card_of_injective
    (fun xy => ⟨(((xy.1.1 * (pairProd h3 q xy.1.2)⁻¹ : A) : G), xy.1.2), ?_⟩)
    fun a b hab => ?_)
  · rw [eval_mul_pairProd_inv h3 W q hq]
    exact congrArg (fun z : A => (z : G)) xy.2
  · have h := Prod.mk.inj (Subtype.mk.inj hab)
    have hy : a.1.2 = b.1.2 := h.2
    have hx : a.1.1 * (pairProd h3 q a.1.2)⁻¹ = b.1.1 * (pairProd h3 q b.1.2)⁻¹ :=
      Subtype.ext h.1
    rw [hy] at hx
    exact Subtype.ext (Prod.ext (mul_right_cancel hx) hy)

end AbsorbBridge

/-! ### 3. Warning's theorem on `𝔽_p`-vector spaces & Lemma N3 (Partial 2-Split) -/

section PartialSplit

/-- Every finite `ZMod p`-vector space (viewed multiplicatively) is a finite `p`-group. -/
theorem isPGroup_multiplicative_zmod {p : ℕ} [Fact p.Prime] {U : Type*}
    [AddCommGroup U] [Module (ZMod p) U] [Finite U] :
    IsPGroup p (Multiplicative U) := by
  rw [IsPGroup.iff_card]
  refine ⟨Module.finrank (ZMod p) U, ?_⟩
  rw [Nat.card_congr toAdd, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]

/-- A `ZMod p`-linear functional is a polynomial map of degree `1` on `Multiplicative U`. -/
theorem isPolyMap_linearMap {p : ℕ} [Fact p.Prime] {U : Type*}
    [AddCommGroup U] [Module (ZMod p) U] (ℓ : U →ₗ[ZMod p] ZMod p) :
    IsPolyMap p 1 (fun u : Multiplicative U => ℓ (toAdd u)) :=
  IsPolyMap.hom
    { toFun := fun u => ofAdd (ℓ (toAdd u))
      map_one' := by rw [toAdd_one, map_zero]; rfl
      map_mul' := fun x y => by rw [toAdd_mul, map_add]; rfl }

/-- A `ZMod p`-bilinear form composed with linear maps is a polynomial map of degree `2`. -/
theorem isPolyMap_bilinear {p : ℕ} [Fact p.Prime] {U U₁ U₂ : Type*}
    [AddCommGroup U] [Module (ZMod p) U] [AddCommGroup U₁] [Module (ZMod p) U₁]
    [AddCommGroup U₂] [Module (ZMod p) U₂]
    (B : U₁ →ₗ[ZMod p] U₂ →ₗ[ZMod p] ZMod p)
    (f₁ : U →ₗ[ZMod p] U₁) (f₂ : U →ₗ[ZMod p] U₂) :
    IsPolyMap p 2 (fun u : Multiplicative U => B (f₁ (toAdd u)) (f₂ (toAdd u))) :=
  IsPolyMap.bilin
    { toFun := fun x =>
        { toFun := fun y => ofAdd (B (toAdd x) (toAdd y))
          map_one' := by rw [toAdd_one, map_zero]; rfl
          map_mul' := fun y₁ y₂ => by rw [toAdd_mul, map_add]; rfl }
      map_one' := MonoidHom.ext fun y => by
        change ofAdd (B (toAdd (1 : Multiplicative U₁)) (toAdd y)) = 1
        rw [toAdd_one, map_zero, LinearMap.zero_apply]; rfl
      map_mul' := fun x₁ x₂ => MonoidHom.ext fun y => by
        change ofAdd (B (toAdd (x₁ * x₂)) (toAdd y)) =
          ofAdd (B (toAdd x₁) (toAdd y)) * ofAdd (B (toAdd x₂) (toAdd y))
        rw [toAdd_mul, map_add, LinearMap.add_apply]; rfl }
    { toFun := fun u => ofAdd (f₁ (toAdd u))
      map_one' := by rw [toAdd_one, map_zero]; rfl
      map_mul' := fun x y => by rw [toAdd_mul, map_add]; rfl }
    { toFun := fun u => ofAdd (f₂ (toAdd u))
      map_one' := by rw [toAdd_one, map_zero]; rfl
      map_mul' := fun x y => by rw [toAdd_mul, map_add]; rfl }

/-- A `ZMod p`-trilinear form composed with linear maps is a polynomial map of degree `3`. -/
theorem isPolyMap_trilinear {p : ℕ} [Fact p.Prime] {U U₁ U₂ U₃ : Type*}
    [AddCommGroup U] [Module (ZMod p) U] [AddCommGroup U₁] [Module (ZMod p) U₁]
    [AddCommGroup U₂] [Module (ZMod p) U₂] [AddCommGroup U₃] [Module (ZMod p) U₃]
    (T : U₁ →ₗ[ZMod p] U₂ →ₗ[ZMod p] U₃ →ₗ[ZMod p] ZMod p)
    (f₁ : U →ₗ[ZMod p] U₁) (f₂ : U →ₗ[ZMod p] U₂) (f₃ : U →ₗ[ZMod p] U₃) :
    IsPolyMap p 3
      (fun u : Multiplicative U => T (f₁ (toAdd u)) (f₂ (toAdd u)) (f₃ (toAdd u))) :=
  IsPolyMap.trilin
    { toFun := fun x =>
        { toFun := fun y =>
            { toFun := fun z => ofAdd (T (toAdd x) (toAdd y) (toAdd z))
              map_one' := by rw [toAdd_one, map_zero]; rfl
              map_mul' := fun z₁ z₂ => by rw [toAdd_mul, map_add]; rfl }
          map_one' := MonoidHom.ext fun z => by
            change ofAdd (T (toAdd x) (toAdd (1 : Multiplicative U₂)) (toAdd z)) = 1
            rw [toAdd_one, map_zero, LinearMap.zero_apply]; rfl
          map_mul' := fun y₁ y₂ => MonoidHom.ext fun z => by
            change ofAdd (T (toAdd x) (toAdd (y₁ * y₂)) (toAdd z)) =
              ofAdd (T (toAdd x) (toAdd y₁) (toAdd z)) *
              ofAdd (T (toAdd x) (toAdd y₂) (toAdd z))
            rw [toAdd_mul, map_add, LinearMap.add_apply]; rfl }
      map_one' := MonoidHom.ext fun y => MonoidHom.ext fun z => by
        change ofAdd (T (toAdd (1 : Multiplicative U₁)) (toAdd y) (toAdd z)) = 1
        rw [toAdd_one, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]; rfl
      map_mul' := fun x₁ x₂ => MonoidHom.ext fun y => MonoidHom.ext fun z => by
        change ofAdd (T (toAdd (x₁ * x₂)) (toAdd y) (toAdd z)) =
          ofAdd (T (toAdd x₁) (toAdd y) (toAdd z)) * ofAdd (T (toAdd x₂) (toAdd y) (toAdd z))
        rw [toAdd_mul, map_add, LinearMap.add_apply, LinearMap.add_apply]; rfl }
    { toFun := fun u => ofAdd (f₁ (toAdd u))
      map_one' := by rw [toAdd_one, map_zero]; rfl
      map_mul' := fun x y => by rw [toAdd_mul, map_add]; rfl }
    { toFun := fun u => ofAdd (f₂ (toAdd u))
      map_one' := by rw [toAdd_one, map_zero]; rfl
      map_mul' := fun x y => by rw [toAdd_mul, map_add]; rfl }
    { toFun := fun u => ofAdd (f₃ (toAdd u))
      map_one' := by rw [toAdd_one, map_zero]; rfl
      map_mul' := fun x y => by rw [toAdd_mul, map_add]; rfl }

/-- A partial 2-split `V = T₀ ⊕ S₀` with `[[T₀, T₀], T₀] = 0` and `cSplit ∈ {0, 1, 2}`
independent functionals killing `[[S₀, S₀], S₀]`. -/
@[expose] def PartialSplit {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    (alg : AbsorbAlg p V W) (cSplit : ℕ) : Prop :=
  ∃ (T₀ S₀ : Submodule (ZMod p) V), IsCompl T₀ S₀ ∧
    (∀ a ∈ T₀, ∀ b ∈ T₀, ∀ c ∈ T₀, alg.Γ c (alg.β a b) = 0) ∧
    (cSplit = 0 ∨
      (cSplit = 1 ∧ ∃ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 ∧
        ∀ a ∈ S₀, ∀ b ∈ S₀, ∀ c ∈ S₀, χ (alg.Γ c (alg.β a b)) = 0) ∨
      (cSplit = 2 ∧ ∀ a ∈ S₀, ∀ b ∈ S₀, ∀ c ∈ S₀, alg.Γ c (alg.β a b) = 0))

/-- Any nonzero functional `χ : 𝔽_p² →ₗ 𝔽_p` can be completed to a basis `(χ, χ')` of
`(𝔽_p²)*`. -/
theorem exists_compl_func_pair {p : ℕ} [Fact p.Prime]
    (χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p) (hχ : χ ≠ 0) :
    ∃ χ' : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p,
      ∀ d : ZMod p × ZMod p, χ d = 0 → χ' d = 0 → d = 0 := by
  have hne : χ (1, 0) ≠ 0 ∨ χ (0, 1) ≠ 0 := by
    by_contra hall; push Not at hall
    apply hχ; refine LinearMap.ext fun ⟨x, y⟩ => ?_
    have hxy : (x, y) =
        x • ((1 : ZMod p), (0 : ZMod p)) + y • ((0 : ZMod p), (1 : ZMod p)) := by
      ext <;> simp
    rw [hxy, map_add, map_smul, map_smul, hall.1, hall.2, smul_zero, smul_zero, add_zero]; rfl
  rcases hne with h1 | h2
  · refine ⟨LinearMap.snd (ZMod p) (ZMod p) (ZMod p), fun ⟨x, y⟩ hx hy => ?_⟩
    have hy0 : y = 0 := hy
    subst hy0
    have hxy : (x, (0 : ZMod p)) = x • ((1 : ZMod p), (0 : ZMod p)) := by ext <;> simp
    rw [hxy, map_smul, smul_eq_mul] at hx
    have hx0 : x = 0 := (mul_eq_zero.mp hx).resolve_right h1
    subst hx0; rfl
  · refine ⟨LinearMap.fst (ZMod p) (ZMod p) (ZMod p), fun ⟨x, y⟩ hx hy => ?_⟩
    have hx0 : x = 0 := hy
    subst hx0
    have hxy : ((0 : ZMod p), y) = y • ((0 : ZMod p), (1 : ZMod p)) := by ext <;> simp
    rw [hxy, map_smul, smul_eq_mul] at hx
    have hy0 : y = 0 := (mul_eq_zero.mp hx).resolve_right h2
    subst hy0; rfl

/-- **Lemma N3 (Partial 2-Split Lemma, all `p ≥ 2`, all `m ≥ 1`):**
a `PartialSplit alg cSplit` yields `|X × V^m| ≤ p ^ (6 - cSplit) * #{evalAbsorb = 0}`. -/
theorem absorbAlg_density_of_partial_split {p : ℕ} [Fact p.Prime] {V W X : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W]
    [AddCommGroup X] [Module (ZMod p) X] [Finite X]
    (alg : AbsorbAlg p V W) {cSplit : ℕ} (hsplit : PartialSplit alg cSplit)
    (α : X →ₗ[ZMod p] (ZMod p × ZMod p)) (ι : X →ₗ[ZMod p] W)
    {m : ℕ} (b : Fin m → ZMod p) (c : Fin m → Fin m → Fin m → ZMod p) :
    Nat.card (X × (Fin m → V)) ≤ p ^ (6 - cSplit) *
      Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite X
  obtain ⟨T₀, S₀, hcompl, hT, hS⟩ := hsplit
  -- Build the coordinate bijection `T₀ × S₀ ≃ V`.
  have hsum_bij : Function.Bijective (fun ts : T₀ × S₀ => ts.1.1 + ts.2.1) := by
    constructor
    · rintro ⟨t₁, s₁⟩ ⟨t₂, s₂⟩ heq
      have hdiff : t₁.1 - t₂.1 = s₂.1 - s₁.1 := by
        have h1 := congrArg (· - t₂.1 - s₁.1) heq
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h1
      have hmem : t₁.1 - t₂.1 ∈ T₀ ⊓ S₀ :=
        ⟨T₀.sub_mem t₁.2 t₂.2, hdiff ▸ S₀.sub_mem s₂.2 s₁.2⟩
      rw [hcompl.disjoint.eq_bot] at hmem
      have ht0 : t₁.1 - t₂.1 = 0 := (Submodule.mem_bot _).mp hmem
      have hs0 : s₂.1 - s₁.1 = 0 := hdiff ▸ ht0
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp ht0)) (Subtype.ext (sub_eq_zero.mp hs0).symm)
    · intro v
      have hv : v ∈ T₀ ⊔ S₀ := by rw [hcompl.codisjoint.eq_top]; trivial
      obtain ⟨t, ht, s, hs, rfl⟩ := Submodule.mem_sup.mp hv
      exact ⟨(⟨t, ht⟩, ⟨s, hs⟩), rfl⟩
  let eTS : T₀ × S₀ ≃ V := Equiv.ofBijective _ hsum_bij
  -- Choose the two functionals `(χ₀, χ₁)` and their degree caps `(d₀, d₁)`.
  have hex_χ : ∃ (χ₀ χ₁ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p) (d₀ d₁ : ℕ),
      d₀ + d₁ = 6 - cSplit ∧
      (∀ d : ZMod p × ZMod p, χ₀ d = 0 → χ₁ d = 0 → d = 0) ∧
      (d₀ = 2 → ∀ a ∈ S₀, ∀ b ∈ S₀, ∀ c ∈ S₀,
        χ₀ (alg.Γ c (alg.β a b)) = 0) ∧
      (d₁ = 2 → ∀ a ∈ S₀, ∀ b ∈ S₀, ∀ c ∈ S₀,
        χ₁ (alg.Γ c (alg.β a b)) = 0) ∧
      (d₀ = 2 ∨ d₀ = 3) ∧ (d₁ = 2 ∨ d₁ = 3) := by
    rcases hS with rfl | ⟨rfl, χ, hχ, hχS⟩ | ⟨rfl, hS0⟩
    · exact ⟨LinearMap.fst _ _ _, LinearMap.snd _ _ _, 3, 3, rfl,
        fun ⟨_, _⟩ h1 h2 => Prod.ext h1 h2, fun h => by omega, fun h => by omega,
        Or.inr rfl, Or.inr rfl⟩
    · obtain ⟨χ', hχ'⟩ := exists_compl_func_pair χ hχ
      exact ⟨χ, χ', 2, 3, rfl, hχ', fun _ => hχS, fun h => by omega, Or.inl rfl, Or.inr rfl⟩
    · exact ⟨LinearMap.fst _ _ _, LinearMap.snd _ _ _, 2, 2, rfl,
        fun ⟨_, _⟩ h1 h2 => Prod.ext h1 h2,
        fun _ a ha b hb c hc => congrArg Prod.fst (hS0 a ha b hb c hc),
        fun _ a ha b hb c hc => congrArg Prod.snd (hS0 a ha b hb c hc),
        Or.inl rfl, Or.inl rfl⟩
  obtain ⟨χ₀, χ₁, d₀, d₁, hdsum, hχ_inj, hχ₀_deg, hχ₁_deg, hd₀, hd₁⟩ :=
    hex_χ
  -- Helper: for any fixed `t : Fin m → T₀` and functional `χ`, `χ(evalAbsorb x (t + s))` is a
  -- polynomial map of degree `≤ 3`, or `≤ 2` if `χ` kills `[[S₀, S₀], S₀]`.
  let U := X × (Fin m → S₀)
  have hpoly : ∀ (t : Fin m → T₀) (χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p) (deg : ℕ),
      (deg = 2 ∨ deg = 3) →
      (deg = 2 → ∀ a ∈ S₀, ∀ b ∈ S₀, ∀ c ∈ S₀,
        χ (alg.Γ c (alg.β a b)) = 0) →
      IsPolyMap p deg (fun u : Multiplicative U =>
        χ (evalAbsorb alg α ι b c (toAdd u).1 (fun i => (t i).1 + ((toAdd u).2 i).1))) := by
    intro t χ deg hdeg hdeg2
    have h2le : 2 ≤ deg := by rcases hdeg with rfl | rfl <;> omega
    have h1le : 1 ≤ deg := by omega
    let pX : U →ₗ[ZMod p] X := LinearMap.fst (ZMod p) X (Fin m → S₀)
    let pS : Fin m → U →ₗ[ZMod p] V := fun i =>
      S₀.subtype.comp ((LinearMap.proj i).comp (LinearMap.snd (ZMod p) X (Fin m → S₀)))
    -- Split `evalAbsorb` into linear/bilinear `x`-terms and `8` expanded triple terms.
    have hα_poly : IsPolyMap p deg (fun u : Multiplicative U => χ (α (toAdd u).1)) :=
      (isPolyMap_linearMap ((χ.comp α).comp pX)).mono h1le
    let tsum : V := ∑ i : Fin m, b i • (t i).1
    have hlinT_poly : IsPolyMap p deg
        (fun u : Multiplicative U => χ (alg.Γ tsum (ι (toAdd u).1))) :=
      (isPolyMap_linearMap (((χ.comp (alg.Γ tsum)).comp ι).comp pX)).mono h1le
    let L_S : U →ₗ[ZMod p] V := ∑ i : Fin m, b i • pS i
    have hlinS_poly : IsPolyMap p deg (fun u : Multiplicative U =>
        χ (alg.Γ (∑ i : Fin m, b i • ((toAdd u).2 i).1) (ι (toAdd u).1))) := by
      let hB : V →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p :=
        (LinearMap.llcomp (ZMod p) W (ZMod p × ZMod p) (ZMod p) χ).comp alg.Γ
      have h := (isPolyMap_bilinear hB L_S (ι.comp pX)).mono h2le
      convert h using 1
      funext u; simp [hB, L_S, pS, pX]; rfl
    have htri_poly : IsPolyMap p deg (fun u : Multiplicative U =>
        ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m, c r l s *
          χ (alg.Γ ((t s).1 + ((toAdd u).2 s).1)
            (alg.β ((t r).1 + ((toAdd u).2 r).1) ((t l).1 + ((toAdd u).2 l).1)))) := by
      refine IsPolyMap.sum Finset.univ fun r _ => IsPolyMap.sum Finset.univ fun l _ =>
        IsPolyMap.sum Finset.univ fun s _ => ?_
      have hconst_c : IsPolyMap p 0 (fun _ : Multiplicative U => c r l s) :=
        IsPolyMap.const (c r l s)
      suffices hinner : IsPolyMap p deg (fun u : Multiplicative U =>
          χ (alg.Γ ((t s).1 + ((toAdd u).2 s).1)
            (alg.β ((t r).1 + ((toAdd u).2 r).1) ((t l).1 + ((toAdd u).2 l).1)))) by
        simpa using hconst_c.mul hinner
      have hexp : ∀ u : Multiplicative U,
          χ (alg.Γ ((t s).1 + ((toAdd u).2 s).1)
            (alg.β ((t r).1 + ((toAdd u).2 r).1) ((t l).1 + ((toAdd u).2 l).1))) =
          χ (alg.Γ (t s).1 (alg.β (t r).1 ((toAdd u).2 l).1)) +
          χ (alg.Γ (t s).1 (alg.β ((toAdd u).2 r).1 (t l).1)) +
          χ (alg.Γ (t s).1 (alg.β ((toAdd u).2 r).1 ((toAdd u).2 l).1)) +
          χ (alg.Γ ((toAdd u).2 s).1 (alg.β (t r).1 (t l).1)) +
          χ (alg.Γ ((toAdd u).2 s).1 (alg.β (t r).1 ((toAdd u).2 l).1)) +
          χ (alg.Γ ((toAdd u).2 s).1 (alg.β ((toAdd u).2 r).1 (t l).1)) +
          χ (alg.Γ ((toAdd u).2 s).1 (alg.β ((toAdd u).2 r).1 ((toAdd u).2 l).1)) := by
        intro u
        have h0 : alg.Γ (t s).1 (alg.β (t r).1 (t l).1) = 0 := hT _ (t r).2 _ (t l).2 _ (t s).2
        simp only [map_add, LinearMap.add_apply, h0, zero_add]
        ring
      simp_rw [hexp]
      have h1 : IsPolyMap p deg (fun u : Multiplicative U =>
          χ (alg.Γ (t s).1 (alg.β (t r).1 ((toAdd u).2 l).1))) :=
        (isPolyMap_linearMap (((χ.comp (alg.Γ (t s).1)).comp (alg.β (t r).1)).comp (pS l))).mono
          h1le
      have h2 : IsPolyMap p deg (fun u : Multiplicative U =>
          χ (alg.Γ (t s).1 (alg.β ((toAdd u).2 r).1 (t l).1))) :=
        (isPolyMap_linearMap (((χ.comp (alg.Γ (t s).1)).comp (alg.β.flip (t l).1)).comp
          (pS r))).mono h1le
      have h3 : IsPolyMap p deg (fun u : Multiplicative U =>
          χ (alg.Γ (t s).1 (alg.β ((toAdd u).2 r).1 ((toAdd u).2 l).1))) :=
        (isPolyMap_bilinear
          ((LinearMap.llcomp (ZMod p) V W (ZMod p) (χ.comp (alg.Γ (t s).1))).comp alg.β)
          (pS r) (pS l)).mono h2le
      have h4 : IsPolyMap p deg (fun u : Multiplicative U =>
          χ (alg.Γ ((toAdd u).2 s).1 (alg.β (t r).1 (t l).1))) :=
        (isPolyMap_linearMap ((χ.comp (alg.Γ.flip (alg.β (t r).1 (t l).1))).comp (pS s))).mono
          h1le
      have h5 : IsPolyMap p deg (fun u : Multiplicative U =>
          χ (alg.Γ ((toAdd u).2 s).1 (alg.β (t r).1 ((toAdd u).2 l).1))) :=
        (isPolyMap_bilinear
          ((LinearMap.llcomp (ZMod p) W (ZMod p × ZMod p) (ZMod p) χ).comp alg.Γ)
          (pS s) ((alg.β (t r).1).comp (pS l))).mono h2le
      have h6 : IsPolyMap p deg (fun u : Multiplicative U =>
          χ (alg.Γ ((toAdd u).2 s).1 (alg.β ((toAdd u).2 r).1 (t l).1))) :=
        (isPolyMap_bilinear
          ((LinearMap.llcomp (ZMod p) W (ZMod p × ZMod p) (ZMod p) χ).comp alg.Γ)
          (pS s) ((alg.β.flip (t l).1).comp (pS r))).mono h2le
      have h7 : IsPolyMap p deg (fun u : Multiplicative U =>
          χ (alg.Γ ((toAdd u).2 s).1 (alg.β ((toAdd u).2 r).1 ((toAdd u).2 l).1))) := by
        rcases hdeg with rfl | rfl
        · have hz : (fun u : Multiplicative U =>
              χ (alg.Γ ((toAdd u).2 s).1 (alg.β ((toAdd u).2 r).1 ((toAdd u).2 l).1))) =
              fun _ => 0 :=
            funext fun u => hdeg2 rfl _ ((toAdd u).2 r).2 _ ((toAdd u).2 l).2 _ ((toAdd u).2 s).2
          rw [hz]; exact (IsPolyMap.const 0).mono (Nat.zero_le 2)
        · let T3 : V →ₗ[ZMod p] V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p :=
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
          exact isPolyMap_trilinear T3 (pS r) (pS l) (pS s)
      exact (((((h1.add h2).add h3).add h4).add h5).add h6).add h7
    have hsum_eq : (fun u : Multiplicative U =>
          χ (evalAbsorb alg α ι b c (toAdd u).1 (fun i => (t i).1 + ((toAdd u).2 i).1))) =
        fun u => (χ (α (toAdd u).1) + χ (alg.Γ tsum (ι (toAdd u).1)) +
          χ (alg.Γ (∑ i : Fin m, b i • ((toAdd u).2 i).1) (ι (toAdd u).1))) +
          ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m, c r l s *
            χ (alg.Γ ((t s).1 + ((toAdd u).2 s).1)
              (alg.β ((t r).1 + ((toAdd u).2 r).1) ((t l).1 + ((toAdd u).2 l).1))) := by
      funext u
      unfold evalAbsorb
      have hlin_sp : (∑ i : Fin m, b i • ((t i).1 + ((toAdd u).2 i).1)) =
          tsum + ∑ i : Fin m, b i • ((toAdd u).2 i).1 := by
        simp only [smul_add, Finset.sum_add_distrib, tsum]
      rw [hlin_sp, map_add alg.Γ, LinearMap.add_apply, map_add χ, map_add χ, map_add χ,
        map_sum χ]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_sum χ]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_sum χ]
        refine Finset.sum_congr rfl fun s _ => by rw [map_smul, smul_eq_mul]
    rw [hsum_eq]
    exact ((hα_poly.add hlinT_poly).add hlinS_poly).add htri_poly
  -- For each fixed `t : Fin m → T₀`, Warning gives `|U| ≤ p ^ (d₀ + d₁) * #{zeros}`.
  have hfiber : ∀ t : Fin m → T₀, Nat.card U ≤ p ^ (6 - cSplit) *
      Nat.card {u : U // evalAbsorb alg α ι b c u.1 (fun i => (t i).1 + (u.2 i).1) = 0} := by
    intro t
    have h0 :
        evalAbsorb alg α ι b c (0 : X) (fun i => (t i).1 + ((0 : Fin m → S₀) i).1) = 0 := by
      unfold evalAbsorb
      simp only [map_zero, Pi.zero_apply, Submodule.coe_zero, add_zero, zero_add]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun l _ =>
        Finset.sum_eq_zero fun s _ => ?_
      rw [hT _ (t r).2 _ (t l).2 _ (t s).2, smul_zero]
    let f : Bool → Multiplicative U → ZMod p := fun b' u =>
      cond b'
        (χ₀ (evalAbsorb alg α ι b c (toAdd u).1 (fun i => (t i).1 + ((toAdd u).2 i).1)))
        (χ₁ (evalAbsorb alg α ι b c (toAdd u).1 (fun i => (t i).1 + ((toAdd u).2 i).1)))
    let k : Bool → ℕ := fun b' => cond b' d₀ d₁
    have hf : ∀ b', IsPolyMap p (k b') (f b') := fun b' => by
      cases b'
      · exact hpoly t χ₁ d₁ hd₁ hχ₁_deg
      · exact hpoly t χ₀ d₀ hd₀ hχ₀_deg
    have hwarn := card_zeros_system_ge (p := p) (isPGroup_multiplicative_zmod (p := p) (U := U))
      hf (1 : Multiplicative U) (fun b' => by
        cases b' <;> simp only [f, Bool.cond_false, Bool.cond_true, toAdd_one, Prod.fst_zero,
          Prod.snd_zero, h0, map_zero])
    have hsum_k : (∑ b' : Bool, k b') = 6 - cSplit := by
      rw [Fintype.sum_bool]; exact hdsum
    rw [hsum_k, Nat.card_congr toAdd] at hwarn
    refine hwarn.trans (Nat.mul_le_mul_left _ (le_of_eq (Nat.card_congr ?_)))
    refine Equiv.subtypeEquiv toAdd fun u => ?_
    constructor
    · intro hall
      exact hχ_inj _ (hall true) (hall false)
    · intro heq b'; cases b' <;> simp [f, heq]
  -- Sum over `t : Fin m → T₀` via the bijection `X × (Fin m → V) ≃ (Fin m → T₀) × U`.
  let eAll : (Fin m → T₀) × U ≃ X × (Fin m → V) :=
    { toFun := fun tu => (tu.2.1, fun i => (tu.1 i).1 + (tu.2.2 i).1)
      invFun := fun xz => (fun i => (eTS.symm (xz.2 i)).1, (xz.1, fun i => (eTS.symm (xz.2 i)).2))
      left_inv := fun ⟨t, ⟨x, s⟩⟩ => Prod.ext
        (funext fun i => congrArg Prod.fst (eTS.symm_apply_apply (t i, s i)))
        (Prod.ext rfl (funext fun i => congrArg Prod.snd (eTS.symm_apply_apply (t i, s i))))
      right_inv := fun ⟨x, z⟩ => Prod.ext rfl (funext fun i => eTS.apply_symm_apply (z i)) }
  rw [← Nat.card_congr eAll, Nat.card_prod]
  have hsub_eq : Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} =
      ∑ t : Fin m → T₀,
        Nat.card {u : U // evalAbsorb alg α ι b c u.1 (fun i => (t i).1 + (u.2 i).1) = 0} := by
    have h1 : Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} =
        Nat.card {tu : (Fin m → T₀) × U //
          evalAbsorb alg α ι b c tu.2.1 (fun i => (tu.1 i).1 + (tu.2.2 i).1) = 0} :=
      Nat.card_congr (Equiv.subtypeEquiv eAll.symm fun _ => by
        have h : ∀ z : Fin m → V,
            (fun i => ((eTS.symm (z i)).1 : V) + (eTS.symm (z i)).2) = z :=
          fun z => funext fun i => eTS.apply_symm_apply (z i)
        simp only [eAll, Equiv.coe_fn_symm_mk, h])
    rw [h1]
    let eSig : {tu : (Fin m → T₀) × U //
        evalAbsorb alg α ι b c tu.2.1 (fun i => (tu.1 i).1 + (tu.2.2 i).1) = 0} ≃
        Σ t : Fin m → T₀,
          {u : U // evalAbsorb alg α ι b c u.1 (fun i => (t i).1 + (u.2 i).1) = 0} :=
      { toFun := fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
        invFun := fun y => ⟨(y.1, y.2.1), y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr eSig, Nat.card_eq_fintype_card, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun t _ => (Nat.card_eq_fintype_card).symm
  rw [hsub_eq, Finset.mul_sum]
  calc Nat.card (Fin m → T₀) * Nat.card U
      = ∑ _t : Fin m → T₀, Nat.card U := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ ∑ t : Fin m → T₀, p ^ (6 - cSplit) *
          Nat.card {u : U // evalAbsorb alg α ι b c u.1 (fun i => (t i).1 + (u.2 i).1) = 0} :=
          Finset.sum_le_sum fun t _ => hfiber t

/-- Trivial `c = 0` split (`T₀ = ⊥, S₀ = ⊤`) closes all `mW ≥ 4` unconditionally. -/
theorem absorbAlg_density_pow_six {p : ℕ} [Fact p.Prime] {V W X : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W]
    [AddCommGroup X] [Module (ZMod p) X] [Finite X]
    (alg : AbsorbAlg p V W) (α : X →ₗ[ZMod p] (ZMod p × ZMod p)) (ι : X →ₗ[ZMod p] W)
    {m : ℕ} (b : Fin m → ZMod p) (c : Fin m → Fin m → Fin m → ZMod p) :
    Nat.card (X × (Fin m → V)) ≤ p ^ 6 *
      Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} :=
  absorbAlg_density_of_partial_split alg
    ⟨⊥, ⊤, isCompl_bot_top, fun _ ha _ _ _ _ => by
      rw [(Submodule.mem_bot _).mp ha, map_zero, LinearMap.zero_apply, map_zero], Or.inl rfl⟩
    α ι b c

end PartialSplit

/-! ### 4. Lemmas N12a (Vanishing `Q_s`), N13a (Inert Kernel), and N13b (Bounded Kernel) -/

section StructuralLemmas

/-- **Lemma N12a (Vanishing-`Q_s` Lemma, all `p ≥ 2`, all `m ≥ 1`):**
if `d r l s := c r l s - c l r s` satisfies `∑ r l, d r s l * a r * a l = 0` for every `s` and
every `a : Fin m → ZMod p`, then the cubic `T(z)` vanishes identically on `V ^ m`, so Eq. (R13.1) of the appendix
holds with density `≥ p ^ (-2)`. -/
theorem absorbAlg_density_of_vanishing_Q {p : ℕ} [Fact p.Prime] {V W X : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W]
    [AddCommGroup X] [Module (ZMod p) X] [Finite X]
    (alg : AbsorbAlg p V W) (α : X →ₗ[ZMod p] (ZMod p × ZMod p)) (ι : X →ₗ[ZMod p] W)
    {m : ℕ} (b : Fin m → ZMod p) (c : Fin m → Fin m → Fin m → ZMod p)
    (hQ : ∀ (s : Fin m) (a : Fin m → ZMod p),
      (∑ r : Fin m, ∑ l : Fin m, (c r s l - c s r l) * a r * a l) = 0) :
    Nat.card (X × (Fin m → V)) ≤ p ^ 2 *
      Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite X
  let d : Fin m → Fin m → Fin m → ZMod p := fun r l s => c r l s - c l r s
  have hd_skew : ∀ r l s, d l r s = -d r l s := fun r l s => by simp [d]
  have hd_diag : ∀ r s, d r r s = 0 := fun r s => by simp [d]
  have hd_rep1 : ∀ i j, d i j i = 0 := fun i j => by
    let ei : Fin m → ZMod p := Pi.single i (1 : ZMod p)
    have h := hQ j ei
    have hsum : (∑ r : Fin m, ∑ l : Fin m, d r j l * ei r * ei l) = d i j i := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · simp [ei]
        · intro l _ hl; simp [ei, Pi.single_eq_of_ne hl]
        · exact fun h' => absurd (Finset.mem_univ i) h'
      · intro r _ hr
        exact Finset.sum_eq_zero fun l _ => by simp [ei, Pi.single_eq_of_ne hr]
      · exact fun h' => absurd (Finset.mem_univ i) h'
    exact hsum.symm.trans h
  have hd_rep2 : ∀ i j, d i j j = 0 := fun i j => by
    rw [← neg_eq_zero, ← hd_skew]; exact hd_rep1 j i
  have hd_swap13 : ∀ i j l, d i j l + d l j i = 0 := fun i j l => by
    by_cases hil : i = l
    · subst hil; rw [hd_rep1, add_zero]
    · let ei : Fin m → ZMod p := fun r => if r = i then 1 else 0
      let el : Fin m → ZMod p := fun r => if r = l then 1 else 0
      have h := hQ j (ei + el)
      have hterm : ∀ r s : Fin m,
          d r j s * (ei + el) r * (ei + el) s =
          d r j s * ei r * ei s + d r j s * ei r * el s +
          d r j s * el r * ei s + d r j s * el r * el s := fun r s => by
        simp only [Pi.add_apply]; ring
      have hsum_single : ∀ u v : Fin m,
          (∑ r : Fin m, ∑ s : Fin m,
            d r j s * (if r = u then (1 : ZMod p) else 0) *
              (if s = v then (1 : ZMod p) else 0)) = d u j v :=
        fun u v => by
          rw [Finset.sum_eq_single u]
          · rw [Finset.sum_eq_single v]
            · simp
            · intro s _ hs; simp [hs]
            · exact fun h' => absurd (Finset.mem_univ v) h'
          · intro r _ hr; exact Finset.sum_eq_zero fun s _ => by simp [hr]
          · exact fun h' => absurd (Finset.mem_univ u) h'
      change (∑ r : Fin m, ∑ s : Fin m,
        d r j s * (ei + el) r * (ei + el) s) = 0 at h
      simp_rw [hterm, Finset.sum_add_distrib] at h
      rw [hsum_single i i, hsum_single i l, hsum_single l i, hsum_single l l,
        hd_rep1, hd_rep1, zero_add, add_zero] at h
      exact h
  have hd_cyc : ∀ i j l, d j l i = d i j l := fun i j l => by
    have h1 := hd_swap13 i j l
    have h2 : d l j i = -d i j l := eq_neg_of_add_eq_zero_right h1
    rw [hd_skew j l i] at h2
    exact neg_inj.mp h2
  -- Show `T(z) = 0` for every `z : Fin m → V` without dividing by 2 or 3.
  have hT_zero : ∀ z : Fin m → V,
      (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
        c r l s • alg.Γ (z s) (alg.β (z r) (z l))) = 0 := by
    intro z
    let tr : Fin m → Fin m → Fin m → ZMod p × ZMod p := fun r l s =>
      alg.Γ (z s) (alg.β (z r) (z l))
    -- First fold `(r, l)` to `r < l` using `β(z l, z r) = -β(z r, z l)`.
    have hfold : ∀ s : Fin m,
        (∑ r : Fin m, ∑ l : Fin m, c r l s • tr r l s) =
        ∑ r : Fin m, ∑ l ∈ Finset.univ.filter (fun l : Fin m => r < l),
          d r l s • tr r l s := by
      intro s
      have hsplit : ∀ r : Fin m,
          (∑ l : Fin m, c r l s • tr r l s) =
          (∑ l ∈ Finset.univ.filter (fun l : Fin m => r < l), c r l s • tr r l s) +
          (∑ l ∈ Finset.univ.filter (fun l : Fin m => l < r),
            c r l s • tr r l s) := fun r => by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin m => r < l)]
        congr 1
        refine (Finset.sum_subset (fun l hl => Finset.mem_filter.mpr
          ⟨Finset.mem_univ l, not_lt.mpr (le_of_lt (Finset.mem_filter.mp hl).2)⟩) ?_).symm
        intro l hl hnot
        have hle : l ≤ r := not_lt.mp (Finset.mem_filter.mp hl).2
        have hge : r ≤ l := not_lt.mp fun hlt =>
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlt⟩)
        have heq : r = l := le_antisymm hge hle
        subst heq; simp [tr, alg.β_self]
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hgt : (∑ r : Fin m, ∑ l ∈ Finset.univ.filter (fun l : Fin m => l < r),
            c r l s • tr r l s) =
          ∑ r : Fin m, ∑ l ∈ Finset.univ.filter (fun l : Fin m => r < l),
            (-c l r s) • tr r l s := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => ?_
        split_ifs with h
        · change c l r s • alg.Γ (z s) (alg.β (z l) (z r)) =
            (-c l r s) • alg.Γ (z s) (alg.β (z r) (z l))
          rw [alg.β_skew (z l) (z r), map_neg, smul_neg, neg_smul]
        · rfl
      rw [hgt, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => by
        rw [← add_smul, ← sub_eq_add_neg]
    have hstep1 : (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m, c r l s • tr r l s) =
        ∑ r : Fin m, ∑ l ∈ Finset.univ.filter (fun l : Fin m => r < l),
          ∑ s : Fin m, d r l s • tr r l s := by
      calc ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m, c r l s • tr r l s
          = ∑ r : Fin m, ∑ s : Fin m, ∑ l : Fin m, c r l s • tr r l s :=
              Finset.sum_congr rfl fun r _ => Finset.sum_comm
        _ = ∑ s : Fin m, ∑ r : Fin m, ∑ l : Fin m, c r l s • tr r l s := Finset.sum_comm
        _ = ∑ s : Fin m, ∑ r : Fin m,
              ∑ l ∈ Finset.univ.filter (fun l : Fin m => r < l), d r l s • tr r l s :=
              Finset.sum_congr rfl fun s _ => hfold s
        _ = ∑ r : Fin m, ∑ s : Fin m,
              ∑ l ∈ Finset.univ.filter (fun l : Fin m => r < l), d r l s • tr r l s :=
              Finset.sum_comm
        _ = ∑ r : Fin m, ∑ l ∈ Finset.univ.filter (fun l : Fin m => r < l),
              ∑ s : Fin m, d r l s • tr r l s :=
              Finset.sum_congr rfl fun r _ => Finset.sum_comm
    rw [hstep1]
    -- Partition `s` into `s < r`, `r < s ∧ s < l`, and `l < s` (ignoring `s = r, s = l`).
    have h3parts : ∀ (r l : Fin m), r < l →
        (∑ s : Fin m, d r l s • tr r l s) =
        (∑ s : Fin m, if s < r then d r l s • tr r l s else 0) +
        (∑ s : Fin m, if r < s ∧ s < l then d r l s • tr r l s else 0) +
        (∑ s : Fin m, if l < s then d r l s • tr r l s else 0) := fun r l hrl => by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rcases lt_trichotomy s r with hsr | rfl | hrs
      · have h1 : ¬ (r < s ∧ s < l) := fun h => absurd h.1 (not_lt_of_gt hsr)
        have h2 : ¬ (l < s) := not_lt_of_gt (hsr.trans hrl)
        simp [hsr, h1, h2]
      · simp [hd_rep1]
      · rcases lt_trichotomy s l with hsl | rfl | hls
        · have h1 : ¬ (s < r) := not_lt_of_gt hrs
          have h2 : ¬ (l < s) := not_lt_of_gt hsl
          simp [h1, hrs, hsl, h2]
        · simp [hd_rep2]
        · have h1 : ¬ (s < r) := not_lt_of_gt (hrl.trans hls)
          have h2 : ¬ (r < s ∧ s < l) := fun h => absurd h.2 (not_lt_of_gt hls)
          simp [h1, h2, hls]
    have hrew : (∑ r : Fin m, ∑ l ∈ Finset.univ.filter (fun l : Fin m => r < l),
          ∑ s : Fin m, d r l s • tr r l s) =
        (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
          if r < l ∧ s < r then d r l s • tr r l s else 0) +
        (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
          if r < l ∧ r < s ∧ s < l then d r l s • tr r l s else 0) +
        (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
          if r < l ∧ l < s then d r l s • tr r l s else 0) := by
      have h1 : ∀ r : Fin m,
          (∑ l ∈ Finset.univ.filter (fun l : Fin m => r < l),
            ∑ s : Fin m, d r l s • tr r l s) =
          (∑ l : Fin m, ∑ s : Fin m,
            if r < l ∧ s < r then d r l s • tr r l s else 0) +
          (∑ l : Fin m, ∑ s : Fin m,
            if r < l ∧ r < s ∧ s < l then d r l s • tr r l s else 0) +
          (∑ l : Fin m, ∑ s : Fin m,
            if r < l ∧ l < s then d r l s • tr r l s else 0) := fun r => by
        rw [Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hrl : r < l
        · rw [ite_eq_left hrl, h3parts r l hrl]
          congr 1; · congr 1 <;> exact Finset.sum_congr rfl fun s _ => by simp [hrl]
          · exact Finset.sum_congr rfl fun s _ => by simp [hrl]
        · simp [hrl]
      simp_rw [h1, Finset.sum_add_distrib]
    rw [hrew]
    -- Reindex the first two triple sums onto `(i < j < k)`!
    have hP1 : (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
          if r < l ∧ s < r then d r l s • tr r l s else 0) =
        ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
          if i < j ∧ j < k then d i j k • tr j k i else 0 := by
      have hswap : (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
            if r < l ∧ s < r then d r l s • tr r l s else 0) =
          ∑ s : Fin m, ∑ r : Fin m, ∑ l : Fin m,
            if s < r ∧ r < l then d r l s • tr r l s else 0 := by
        have h1 : (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
              if r < l ∧ s < r then d r l s • tr r l s else 0) =
            ∑ r : Fin m, ∑ s : Fin m, ∑ l : Fin m,
              if r < l ∧ s < r then d r l s • tr r l s else 0 :=
          Finset.sum_congr rfl fun r _ => Finset.sum_comm
        rw [h1, Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ =>
          Finset.sum_congr rfl fun l _ => by simp [and_comm]
      rw [hswap]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by rw [hd_cyc i j k]
    have hP2 : (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
          if r < l ∧ r < s ∧ s < l then d r l s • tr r l s else 0) =
        ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
          if i < j ∧ j < k then d i j k • tr k i j else 0 := by
      have hswap : (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
            if r < l ∧ r < s ∧ s < l then d r l s • tr r l s else 0) =
          ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
            if i < j ∧ j < k then d i k j • tr i k j else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        have hiff : (i < k ∧ i < j ∧ j < k) ↔ (i < j ∧ j < k) :=
          ⟨fun h => h.2, fun h => ⟨h.1.trans h.2, h⟩⟩
        simp only [hiff]
      rw [hswap]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      split_ifs with h
      · have hd' : d i k j = -d i j k := by
          have h1 : d k i j = d i j k := (hd_cyc j k i).trans (hd_cyc i j k)
          rw [← h1, hd_skew i k j, neg_neg]
        have htr : tr i k j = -tr k i j := by
          change alg.Γ (z j) (alg.β (z i) (z k)) = -alg.Γ (z j) (alg.β (z k) (z i))
          rw [alg.β_skew (z i) (z k), map_neg]
        rw [hd', htr, neg_smul, smul_neg, neg_neg]
      · rfl
    rw [hP1, hP2]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      Finset.sum_eq_zero fun k _ => ?_
    split_ifs with h
    · rw [← smul_add, ← smul_add, show tr j k i + tr k i j + tr i j k =
        tr i j k + tr j k i + tr k i j by abel, alg.Γ_jacobi, smul_zero]
    · simp
  -- Now for fixed `z`, `x ↦ evalAbsorb x z` is linear `X →ₗ 𝔽_p²`, giving density `p⁻²`.
  have hfiber : ∀ z : Fin m → V, Nat.card X ≤ p ^ 2 *
      Nat.card {x : X // evalAbsorb alg α ι b c x z = 0} := fun z => by
    let Lz : X →ₗ[ZMod p] (ZMod p × ZMod p) :=
      α + (alg.Γ (∑ i : Fin m, b i • z i)).comp ι
    have heq : ∀ x : X, evalAbsorb alg α ι b c x z = Lz x := fun x => by
      unfold evalAbsorb; rw [hT_zero z, add_zero]; rfl
    have hsub : Nat.card {x : X // evalAbsorb alg α ι b c x z = 0} =
        Nat.card (LinearMap.ker Lz) :=
      Nat.card_congr (Equiv.subtypeEquivRight fun x => by rw [heq x]; rfl)
    rw [hsub]
    have hcard_range : Nat.card (LinearMap.range Lz) ≤ p ^ 2 := by
      calc Nat.card (LinearMap.range Lz)
          ≤ Nat.card (ZMod p × ZMod p) :=
              Nat.card_le_card_of_injective (Submodule.subtype _) Subtype.val_injective
        _ = p ^ 2 := by rw [Nat.card_prod, Nat.card_zmod, sq]
    have hquot : Nat.card (X ⧸ LinearMap.ker Lz) = Nat.card (LinearMap.range Lz) :=
      Nat.card_congr (LinearMap.quotKerEquivRange Lz).toEquiv
    have hlag : Nat.card X = Nat.card (X ⧸ LinearMap.ker Lz) * Nat.card (LinearMap.ker Lz) := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := X),
        Module.natCard_eq_pow_finrank (K := ZMod p) (V := X ⧸ LinearMap.ker Lz),
        Module.natCard_eq_pow_finrank (K := ZMod p) (V := LinearMap.ker Lz),
        Nat.card_zmod, ← pow_add, Submodule.finrank_quotient_add_finrank]
    rw [hlag, hquot]
    exact Nat.mul_le_mul_right _ hcard_range
  -- Sum over `z : Fin m → V`.
  let eSig : {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} ≃
      Σ z : Fin m → V, {x : X // evalAbsorb alg α ι b c x z = 0} :=
    { toFun := fun xz => ⟨xz.1.2, ⟨xz.1.1, xz.2⟩⟩
      invFun := fun y => ⟨(y.2.1, y.1), y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard_sig :
      Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} =
      ∑ z : Fin m → V, Nat.card {x : X // evalAbsorb alg α ι b c x z = 0} := by
    rw [Nat.card_congr eSig, Nat.card_eq_fintype_card, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun z _ => (Nat.card_eq_fintype_card).symm
  rw [Nat.card_prod, mul_comm, hcard_sig, Finset.mul_sum]
  calc Nat.card (Fin m → V) * Nat.card X
      = ∑ _z : Fin m → V, Nat.card X := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ ∑ z : Fin m → V, p ^ 2 * Nat.card {x : X // evalAbsorb alg α ι b c x z = 0} :=
          Finset.sum_le_sum fun z _ => hfiber z

/-- **Lemma N13a (Inert Kernel Lift, all `p ≥ 2`):** any `PartialSplit` on `V ⧸ K₀` lifts to a
`PartialSplit` on `V` with the same `cSplit`. -/
theorem partialSplit_of_quot_inert {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    (alg : AbsorbAlg p V W) {cSplit : ℕ}
    (hsplit : PartialSplit alg.quotInert cSplit) :
    PartialSplit alg cSplit := by
  obtain ⟨T', S', hcompl', hT', hS'⟩ := hsplit
  let π := Submodule.mkQ alg.inertKer
  -- Lift `T'` linearly via a section on `T'`: pick a complement `T₀` of `K₀` in `π⁻¹(T')`.
  let preT : Submodule (ZMod p) V := T'.comap π
  have hK_le : alg.inertKer ≤ preT := fun u hu => by
    change Submodule.Quotient.mk u ∈ T'
    rw [(Submodule.Quotient.mk_eq_zero _).mpr hu]
    exact T'.zero_mem
  obtain ⟨T_sub, hT_compl⟩ := Submodule.exists_isCompl (alg.inertKer.comap preT.subtype)
  let T₀ : Submodule (ZMod p) V := T_sub.map preT.subtype
  let S₀ : Submodule (ZMod p) V := S'.comap π
  have hdisj : Disjoint T₀ S₀ := by
    rw [Submodule.disjoint_def]
    intro v hvT hvS
    obtain ⟨⟨v', hv'⟩, hv_sub, rfl⟩ := Submodule.mem_map.mp hvT
    have hπv : π v' ∈ T' ⊓ S' := ⟨hv', hvS⟩
    rw [hcompl'.disjoint.eq_bot] at hπv
    have hvK : v' ∈ alg.inertKer := (Submodule.Quotient.mk_eq_zero _).mp
      ((Submodule.mem_bot _).mp hπv)
    have hmem : (⟨v', hv'⟩ : preT) ∈ alg.inertKer.comap preT.subtype ⊓ T_sub :=
      ⟨hvK, hv_sub⟩
    rw [hT_compl.disjoint.eq_bot] at hmem
    exact congrArg Subtype.val ((Submodule.mem_bot _).mp hmem)
  have hcodisj : Codisjoint T₀ S₀ := by
    rw [codisjoint_iff, eq_top_iff]
    intro v _
    have hvq : π v ∈ T' ⊔ S' := by rw [hcompl'.codisjoint.eq_top]; trivial
    obtain ⟨t', ht', s', hs', heq⟩ := Submodule.mem_sup.mp hvq
    obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective alg.inertKer t'
    have ht_pre : t ∈ preT := ht'
    have ht_sup : (⟨t, ht_pre⟩ : preT) ∈ alg.inertKer.comap preT.subtype ⊔ T_sub := by
      rw [hT_compl.codisjoint.eq_top]; trivial
    obtain ⟨⟨k, hk_pre⟩, hkK, ⟨t₀, ht₀_pre⟩, ht₀_sub, hkt⟩ :=
      Submodule.mem_sup.mp ht_sup
    have hkt_val : k + t₀ = t := congrArg Subtype.val hkt
    have hv_sub : v - t₀ ∈ S₀ := by
      change π (v - t₀) ∈ S'
      have hπk : π k = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hkK
      have hπt : π t = π t₀ := by rw [← hkt_val, map_add, hπk, zero_add]
      rw [map_sub, ← hπt]
      have h1 : π v - π t = s' := sub_eq_of_eq_add' heq.symm
      rw [h1]; exact hs'
    have hv_eq : v = t₀ + (v - t₀) := by abel
    rw [hv_eq]
    exact Submodule.add_mem_sup (Submodule.mem_map_of_mem ht₀_sub) hv_sub
  refine ⟨T₀, S₀, ⟨hdisj, hcodisj⟩, fun a ha b hb c hc => ?_, ?_⟩
  · obtain ⟨⟨a', ha'⟩, _, rfl⟩ := Submodule.mem_map.mp ha
    obtain ⟨⟨b', hb'⟩, _, rfl⟩ := Submodule.mem_map.mp hb
    obtain ⟨⟨c', hc'⟩, _, rfl⟩ := Submodule.mem_map.mp hc
    exact hT' (π a') ha' (π b') hb' (π c') hc'
  · rcases hS' with rfl | ⟨rfl, χ, hχ, hχS'⟩ | ⟨rfl, hS0'⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl, χ, hχ,
        fun a ha b hb c hc => hχS' (π a) ha (π b) hb (π c) hc⟩)
    · exact Or.inr (Or.inr ⟨rfl, fun a ha b hb c hc => hS0' (π a) ha (π b) hb (π c) hc⟩)

/-- **Lemma N13b (Bounded Kernel, all `p ≥ 2`, any `h`):**
when `K₀ = ⊥` and `V₀` complements `K = ker Γ`, `u ↦ (a ↦ β a u)` embeds `K` into
`M_o = {b : V₀ →ₗ W | ∀ a c : V₀, Γ a (b c) = Γ c (b a)}`. -/
theorem finrank_actionKer_le_of_inert_bot {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W) (hinert : alg.inertKer = ⊥)
    (V₀ : Submodule (ZMod p) V) (hcompl : IsCompl V₀ alg.actionKer) :
    let Mo : Submodule (ZMod p) (V₀ →ₗ[ZMod p] W) :=
      { carrier := {b | ∀ a c : V₀, alg.Γ a.1 (b c) = alg.Γ c.1 (b a)}
        add_mem' := fun {b₁ b₂} h₁ h₂ a c => by
          simp only [LinearMap.add_apply, map_add, h₁ a c, h₂ a c]
        zero_mem' := fun _ _ => by simp
        smul_mem' := fun r {b} hb a c => by
          simp only [LinearMap.smul_apply, map_smul, hb a c] }
    Module.finrank (ZMod p) alg.actionKer ≤ Module.finrank (ZMod p) Mo := by
  let Mo : Submodule (ZMod p) (V₀ →ₗ[ZMod p] W) :=
    { carrier := {b | ∀ a c : V₀, alg.Γ a.1 (b c) = alg.Γ c.1 (b a)}
      add_mem' := fun {b₁ b₂} h₁ h₂ a c => by
        simp only [LinearMap.add_apply, map_add, h₁ a c, h₂ a c]
      zero_mem' := fun _ _ => by simp
      smul_mem' := fun r {b} hb a c => by
        simp only [LinearMap.smul_apply, map_smul, hb a c] }
  let φ : alg.actionKer →ₗ[ZMod p] Mo :=
    { toFun := fun u =>
        ⟨(alg.β.flip u.1).comp V₀.subtype, fun a c => by
          have hjac := alg.Γ_jacobi a.1 c.1 u.1
          have hu : alg.Γ u.1 = 0 := LinearMap.mem_ker.mp u.2
          rw [hu, LinearMap.zero_apply, zero_add] at hjac
          have h1 : alg.Γ a.1 (alg.β c.1 u.1) = -alg.Γ c.1 (alg.β u.1 a.1) :=
            eq_neg_of_add_eq_zero_left hjac
          rw [alg.β_skew u.1 a.1, map_neg, neg_neg] at h1
          exact h1⟩
      map_add' := fun u₁ u₂ => Subtype.ext (LinearMap.ext fun a => by
        change alg.β a.1 (u₁.1 + u₂.1) = alg.β a.1 u₁.1 + alg.β a.1 u₂.1
        rw [map_add])
      map_smul' := fun r u => Subtype.ext (LinearMap.ext fun a => by
        change alg.β a.1 (r • u.1) = r • alg.β a.1 u.1
        rw [map_smul]) }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hV0 : ∀ a : V₀, alg.β a.1 u.1 = 0 := fun a =>
      LinearMap.congr_fun (congrArg Subtype.val hu) a
    have hall : ∀ v : V, alg.β v u.1 = 0 := fun v => by
      have hv : v ∈ V₀ ⊔ alg.actionKer := by rw [hcompl.codisjoint.eq_top]; trivial
      obtain ⟨a, ha, k, hk, rfl⟩ := Submodule.mem_sup.mp hv
      rw [map_add, LinearMap.add_apply, hV0 ⟨a, ha⟩, alg.β_actionKer_eq_zero hk u.2, add_zero]
    have hmem : u.1 ∈ alg.inertKer := ⟨u.2, hall⟩
    rw [hinert] at hmem
    exact Subtype.ext ((Submodule.mem_bot _).mp hmem)
  exact LinearMap.finrank_le_finrank_of_injective hφ_inj

end StructuralLemmas

/-! ### 5. Lemma 24.2: Universal full bilinear 2-split for `dim W = 2` (`w_eff = 2`) -/

section Lemma24_2

/-- On a `3`-dimensional space `V₀`, any alternating map `β : V₀ × V₀ → W` into a `2`-dim
space `W` admits a `2`-dimensional `β`-isotropic subspace `S₁ ≤ V₀` (all `p ≥ 2`). -/
private theorem exists_iso_plane_of_dim3_to_dim2 {p : ℕ} [Fact p.Prime] {V₀ W : Type*}
    [AddCommGroup V₀] [Module (ZMod p) V₀] [Finite V₀]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (hV₀ : Module.finrank (ZMod p) V₀ = 3) (hW : Module.finrank (ZMod p) W = 2)
    (β : V₀ →ₗ[ZMod p] V₀ →ₗ[ZMod p] W) (hself : ∀ v, β v v = 0) :
    ∃ (T₁ S₁ : Submodule (ZMod p) V₀), IsCompl T₁ S₁ ∧
      (∀ a ∈ T₁, ∀ b ∈ T₁, β a b = 0) ∧
      (∀ a ∈ S₁, ∀ b ∈ S₁, β a b = 0) := by
  let bV := (Module.finBasis (ZMod p) V₀).reindex (finCongr hV₀)
  let e0 := bV 0; let e1 := bV 1; let e2 := bV 2
  -- Map `c : Fin 3 → ZMod p ↦ c 0 • β e1 e2 + c 1 • β e2 e0 + c 2 • β e0 e1` has nontrivial ker.
  let Ψ : (Fin 3 → ZMod p) →ₗ[ZMod p] W :=
    { toFun := fun c => c 0 • β e1 e2 + c 1 • β e2 e0 + c 2 • β e0 e1
      map_add' := fun x y => by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add] }
  have hker_pos : 0 < Module.finrank (ZMod p) (LinearMap.ker Ψ) := by
    have h1 := finrank_range_add_ker Ψ
    have h2 : Module.finrank (ZMod p) (LinearMap.range Ψ) ≤ 2 :=
      (Submodule.finrank_le _).trans hW.le
    have h3 : Module.finrank (ZMod p) (Fin 3 → ZMod p) = 3 := by simp
    omega
  have hex_c : ∃ c : Fin 3 → ZMod p, c ≠ 0 ∧ Ψ c = 0 := by
    by_contra hall; push Not at hall
    have hbot : LinearMap.ker Ψ = ⊥ := by
      rw [eq_bot_iff]; intro c hc
      by_contra hne; exact hall c hne (LinearMap.mem_ker.mp hc)
    rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨c, hc_ne, hc0⟩ := hex_c
  let ℓ : V₀ →ₗ[ZMod p] ZMod p :=
    c 0 • bV.coord 0 + c 1 • bV.coord 1 + c 2 • bV.coord 2
  have hℓ_ne : ℓ ≠ 0 := fun h0 => hc_ne (funext fun i => by
    have hi := LinearMap.congr_fun h0 (bV i)
    fin_cases i <;> simp [ℓ, bV, LinearMap.add_apply, LinearMap.smul_apply] at hi <;> exact hi)
  have hex_t : ∃ t : V₀, ℓ t ≠ 0 := by
    by_contra hall; push Not at hall; exact hℓ_ne (LinearMap.ext hall)
  obtain ⟨t, ht⟩ := hex_t
  let T₁ : Submodule (ZMod p) V₀ := Submodule.span (ZMod p) {t}
  let S₁ : Submodule (ZMod p) V₀ := LinearMap.ker ℓ
  have hcompl : IsCompl T₁ S₁ := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro v hvT hvS
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hvT
      have h0 : r * ℓ t = 0 := by
        simpa [S₁, LinearMap.mem_ker, map_smul, smul_eq_mul] using hvS
      rw [(mul_eq_zero.mp h0).resolve_right ht, zero_smul]
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      let r := ℓ v * (ℓ t)⁻¹
      have hs : v - r • t ∈ S₁ := by
        rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul]
        dsimp only [r]; rw [mul_assoc, inv_mul_cancel₀ ht, mul_one, sub_self]
      have hv : v = r • t + (v - r • t) := by abel
      rw [hv]
      exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨r, rfl⟩) hs
  have hskew : ∀ u v : V₀, β u v = -β v u := fun u v => by
    have h := hself (u + v)
    rw [map_add β, LinearMap.add_apply, map_add, map_add, hself, hself, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  refine ⟨T₁, S₁, hcompl, fun a ha b hb => ?_, fun a ha b hb => ?_⟩
  · obtain ⟨r₁, rfl⟩ := Submodule.mem_span_singleton.mp ha
    obtain ⟨r₂, rfl⟩ := Submodule.mem_span_singleton.mp hb
    rw [map_smul β, LinearMap.smul_apply, map_smul, hself, smul_zero, smul_zero]
  · -- Expand `a, b ∈ ker ℓ` in basis `bV`: cross product is a multiple of `c`, so `β a b = 0`.
    let xa := fun i : Fin 3 => bV.coord i a
    let xb := fun i : Fin 3 => bV.coord i b
    have ha_exp : a = xa 0 • e0 + xa 1 • e1 + xa 2 • e2 := by
      have h := (bV.sum_repr a).symm
      rw [Fin.sum_univ_three] at h; exact h
    have hb_exp : b = xb 0 • e0 + xb 1 • e1 + xb 2 • e2 := by
      have h := (bV.sum_repr b).symm
      rw [Fin.sum_univ_three] at h; exact h
    have hℓa : c 0 * xa 0 + c 1 * xa 1 + c 2 * xa 2 = 0 := by
      simpa [S₁, ℓ, xa, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply] using ha
    have hℓb : c 0 * xb 0 + c 1 * xb 1 + c 2 * xb 2 = 0 := by
      simpa [S₁, ℓ, xb, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply] using hb
    have hβab : β a b =
        (xa 1 * xb 2 - xa 2 * xb 1) • β e1 e2 +
        (xa 2 * xb 0 - xa 0 * xb 2) • β e2 e0 +
        (xa 0 * xb 1 - xa 1 * xb 0) • β e0 e1 := by
      conv_lhs => rw [ha_exp, hb_exp]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, hself, smul_zero,
        add_zero, zero_add]
      rw [hskew e1 e0, hskew e0 e2, hskew e2 e1]
      simp only [smul_add, smul_neg, sub_smul, smul_smul]
      simp only [mul_comm (xb _)]
      abel
    rw [hβab]
    have hex_i : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hc_ne (funext fun i => by fin_cases i <;> tauto)
    have hcross : ∃ t0 : ZMod p,
        xa 1 * xb 2 - xa 2 * xb 1 = t0 * c 0 ∧
        xa 2 * xb 0 - xa 0 * xb 2 = t0 * c 1 ∧
        xa 0 * xb 1 - xa 1 * xb 0 = t0 * c 2 := by
      rcases hex_i with h0 | h1 | h2
      · refine ⟨(xa 1 * xb 2 - xa 2 * xb 1) * (c 0)⁻¹, ?_, ?_, ?_⟩
        · rw [mul_assoc, inv_mul_cancel₀ h0, mul_one]
        · apply mul_right_cancel₀ h0
          calc (xa 2 * xb 0 - xa 0 * xb 2) * c 0
              = xa 2 * (c 0 * xb 0) - xb 2 * (c 0 * xa 0) := by ring
            _ = xa 2 * (-(c 1 * xb 1 + c 2 * xb 2)) - xb 2 * (-(c 1 * xa 1 + c 2 * xa 2)) := by
                  rw [show c 0 * xb 0 = -(c 1 * xb 1 + c 2 * xb 2) by linear_combination hℓb,
                    show c 0 * xa 0 = -(c 1 * xa 1 + c 2 * xa 2) by linear_combination hℓa]
            _ = (xa 1 * xb 2 - xa 2 * xb 1) * c 1 := by ring
            _ = (xa 1 * xb 2 - xa 2 * xb 1) * (c 0)⁻¹ * c 1 * c 0 := by
                  rw [mul_comm _ (c 0), ← mul_assoc (c 0), mul_comm (c 0),
                    mul_assoc _ (c 0)⁻¹, inv_mul_cancel₀ h0, mul_one]
        · apply mul_right_cancel₀ h0
          calc (xa 0 * xb 1 - xa 1 * xb 0) * c 0
              = xb 1 * (c 0 * xa 0) - xa 1 * (c 0 * xb 0) := by ring
            _ = xb 1 * (-(c 1 * xa 1 + c 2 * xa 2)) - xa 1 * (-(c 1 * xb 1 + c 2 * xb 2)) := by
                  rw [show c 0 * xb 0 = -(c 1 * xb 1 + c 2 * xb 2) by linear_combination hℓb,
                    show c 0 * xa 0 = -(c 1 * xa 1 + c 2 * xa 2) by linear_combination hℓa]
            _ = (xa 1 * xb 2 - xa 2 * xb 1) * c 2 := by ring
            _ = (xa 1 * xb 2 - xa 2 * xb 1) * (c 0)⁻¹ * c 2 * c 0 := by
                  rw [mul_comm _ (c 0), ← mul_assoc (c 0), mul_comm (c 0),
                    mul_assoc _ (c 0)⁻¹, inv_mul_cancel₀ h0, mul_one]
      · refine ⟨(xa 2 * xb 0 - xa 0 * xb 2) * (c 1)⁻¹, ?_, ?_, ?_⟩
        · apply mul_right_cancel₀ h1
          calc (xa 1 * xb 2 - xa 2 * xb 1) * c 1
              = xb 2 * (c 1 * xa 1) - xa 2 * (c 1 * xb 1) := by ring
            _ = xb 2 * (-(c 0 * xa 0 + c 2 * xa 2)) - xa 2 * (-(c 0 * xb 0 + c 2 * xb 2)) := by
                  rw [show c 1 * xb 1 = -(c 0 * xb 0 + c 2 * xb 2) by linear_combination hℓb,
                    show c 1 * xa 1 = -(c 0 * xa 0 + c 2 * xa 2) by linear_combination hℓa]
            _ = (xa 2 * xb 0 - xa 0 * xb 2) * c 0 := by ring
            _ = (xa 2 * xb 0 - xa 0 * xb 2) * (c 1)⁻¹ * c 0 * c 1 := by
                  rw [mul_comm _ (c 1), ← mul_assoc (c 1), mul_comm (c 1),
                    mul_assoc _ (c 1)⁻¹, inv_mul_cancel₀ h1, mul_one]
        · rw [mul_assoc, inv_mul_cancel₀ h1, mul_one]
        · apply mul_right_cancel₀ h1
          calc (xa 0 * xb 1 - xa 1 * xb 0) * c 1
              = xa 0 * (c 1 * xb 1) - xb 0 * (c 1 * xa 1) := by ring
            _ = xa 0 * (-(c 0 * xb 0 + c 2 * xb 2)) - xb 0 * (-(c 0 * xa 0 + c 2 * xa 2)) := by
                  rw [show c 1 * xb 1 = -(c 0 * xb 0 + c 2 * xb 2) by linear_combination hℓb,
                    show c 1 * xa 1 = -(c 0 * xa 0 + c 2 * xa 2) by linear_combination hℓa]
            _ = (xa 2 * xb 0 - xa 0 * xb 2) * c 2 := by ring
            _ = (xa 2 * xb 0 - xa 0 * xb 2) * (c 1)⁻¹ * c 2 * c 1 := by
                  rw [mul_comm _ (c 1), ← mul_assoc (c 1), mul_comm (c 1),
                    mul_assoc _ (c 1)⁻¹, inv_mul_cancel₀ h1, mul_one]
      · refine ⟨(xa 0 * xb 1 - xa 1 * xb 0) * (c 2)⁻¹, ?_, ?_, ?_⟩
        · apply mul_right_cancel₀ h2
          calc (xa 1 * xb 2 - xa 2 * xb 1) * c 2
              = xa 1 * (c 2 * xb 2) - xb 1 * (c 2 * xa 2) := by ring
            _ = xa 1 * (-(c 0 * xb 0 + c 1 * xb 1)) - xb 1 * (-(c 0 * xa 0 + c 1 * xa 1)) := by
                  rw [show c 2 * xb 2 = -(c 0 * xb 0 + c 1 * xb 1) by linear_combination hℓb,
                    show c 2 * xa 2 = -(c 0 * xa 0 + c 1 * xa 1) by linear_combination hℓa]
            _ = (xa 0 * xb 1 - xa 1 * xb 0) * c 0 := by ring
            _ = (xa 0 * xb 1 - xa 1 * xb 0) * (c 2)⁻¹ * c 0 * c 2 := by
                  rw [mul_comm _ (c 2), ← mul_assoc (c 2), mul_comm (c 2),
                    mul_assoc _ (c 2)⁻¹, inv_mul_cancel₀ h2, mul_one]
        · apply mul_right_cancel₀ h2
          calc (xa 2 * xb 0 - xa 0 * xb 2) * c 2
              = xb 0 * (c 2 * xa 2) - xa 0 * (c 2 * xb 2) := by ring
            _ = xb 0 * (-(c 0 * xa 0 + c 1 * xa 1)) - xa 0 * (-(c 0 * xb 0 + c 1 * xb 1)) := by
                  rw [show c 2 * xb 2 = -(c 0 * xb 0 + c 1 * xb 1) by linear_combination hℓb,
                    show c 2 * xa 2 = -(c 0 * xa 0 + c 1 * xa 1) by linear_combination hℓa]
            _ = (xa 0 * xb 1 - xa 1 * xb 0) * c 1 := by ring
            _ = (xa 0 * xb 1 - xa 1 * xb 0) * (c 2)⁻¹ * c 1 * c 2 := by
                  rw [mul_comm _ (c 2), ← mul_assoc (c 2), mul_comm (c 2),
                    mul_assoc _ (c 2)⁻¹, inv_mul_cancel₀ h2, mul_one]
        · rw [mul_assoc, inv_mul_cancel₀ h2, mul_one]
    obtain ⟨t0, ht0, ht1, ht2⟩ := hcross
    rw [ht0, ht1, ht2, mul_smul, mul_smul, mul_smul, ← smul_add, ← smul_add]
    change t0 • Ψ c = 0
    rw [hc0, smul_zero]

/-- Helper: lift a bilinear 2-split of `V₀` to `V = V₀ ⊕ K` when `β(V, K) = 0`. -/
private theorem lift_2split_of_βVK_zero {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W) {V₀ : Submodule (ZMod p) V}
    (hV₀_compl : IsCompl V₀ alg.actionKer)
    (hVK : ∀ v : V, ∀ u ∈ alg.actionKer, alg.β v u = 0)
    (hsplit : ∃ T₁ S₁ : Submodule (ZMod p) V₀, IsCompl T₁ S₁ ∧
      (∀ a ∈ T₁, ∀ b ∈ T₁, alg.β a.1 b.1 = 0) ∧
      (∀ a ∈ S₁, ∀ b ∈ S₁, alg.β a.1 b.1 = 0)) :
    ∃ T₀ S₀ : Submodule (ZMod p) V, IsCompl T₀ S₀ ∧
      (∀ a ∈ T₀, ∀ b ∈ T₀, alg.β a b = 0) ∧
      (∀ a ∈ S₀, ∀ b ∈ S₀, alg.β a b = 0) := by
  let K := alg.actionKer
  obtain ⟨T₁, S₁, h1, hT₁, hS₁⟩ := hsplit
  let T₀ := T₁.map V₀.subtype
  let S₀ := S₁.map V₀.subtype ⊔ K
  refine ⟨T₀, S₀, ⟨?_, ?_⟩, fun a ha b hb => ?_, fun a ha b hb => ?_⟩
  · rw [Submodule.disjoint_def]
    intro v hvT hvS
    obtain ⟨⟨v', hv'⟩, hv1, rfl⟩ := Submodule.mem_map.mp hvT
    obtain ⟨s, hs, k, hk, heq⟩ := Submodule.mem_sup.mp hvS
    obtain ⟨⟨s', hs'⟩, hs1, rfl⟩ := Submodule.mem_map.mp hs
    have hdiff : v' - s' ∈ V₀ ⊓ K :=
      ⟨V₀.sub_mem hv' hs', by
        have hk' : v' - s' = k := sub_eq_of_eq_add' heq.symm
        rw [hk']; exact hk⟩
    rw [hV₀_compl.disjoint.eq_bot] at hdiff
    have hvs : v' = s' := sub_eq_zero.mp ((Submodule.mem_bot _).mp hdiff)
    have hvs' : (⟨v', hv'⟩ : V₀) = ⟨s', hs'⟩ := Subtype.ext hvs
    have hmem : (⟨v', hv'⟩ : V₀) ∈ T₁ ⊓ S₁ := ⟨hv1, hvs'.symm ▸ hs1⟩
    rw [h1.disjoint.eq_bot] at hmem
    exact congrArg Subtype.val ((Submodule.mem_bot _).mp hmem)
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    have hv : v ∈ V₀ ⊔ K := by rw [hV₀_compl.codisjoint.eq_top]; trivial
    obtain ⟨v₀, hv₀, k, hk, rfl⟩ := Submodule.mem_sup.mp hv
    have hv1 : (⟨v₀, hv₀⟩ : V₀) ∈ T₁ ⊔ S₁ := by rw [h1.codisjoint.eq_top]; trivial
    obtain ⟨t, ht, s, hs, hts⟩ := Submodule.mem_sup.mp hv1
    have hv0_eq : v₀ = t.1 + s.1 := (congrArg Subtype.val hts).symm
    rw [hv0_eq, add_assoc]
    exact Submodule.add_mem_sup (Submodule.mem_map_of_mem ht)
      (Submodule.add_mem_sup (Submodule.mem_map_of_mem hs) hk)
  · obtain ⟨a', ha', rfl⟩ := Submodule.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := Submodule.mem_map.mp hb
    exact hT₁ a' ha' b' hb'
  · obtain ⟨s₁, hs₁, k₁, hk₁, rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨s₂, hs₂, k₂, hk₂, rfl⟩ := Submodule.mem_sup.mp hb
    obtain ⟨a', ha', rfl⟩ := Submodule.mem_map.mp hs₁
    obtain ⟨b', hb', rfl⟩ := Submodule.mem_map.mp hs₂
    rw [map_add alg.β, LinearMap.add_apply, map_add, map_add, Submodule.coe_subtype,
      hS₁ a' ha' b' hb', hVK a'.1 k₂ hk₂, alg.β_skew k₁ b'.1, hVK b'.1 k₁ hk₁,
      neg_zero, alg.β_actionKer_eq_zero hk₁ hk₂]
    simp

/-- Helper for Lemma 24.2: Case `h = 2`. -/
private theorem exists_full_bilinear_2split_h2 {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W) (hW : Module.finrank (ZMod p) W = 2)
    {V₀ : Submodule (ZMod p) V} (hV₀_compl : IsCompl V₀ alg.actionKer)
    (hV₀_dim2 : Module.finrank (ZMod p) V₀ = 2) :
    ∃ (T₀ S₀ : Submodule (ZMod p) V), IsCompl T₀ S₀ ∧
      (∀ a ∈ T₀, ∀ b ∈ T₀, alg.β a b = 0) ∧
      (∀ a ∈ S₀, ∀ b ∈ S₀, alg.β a b = 0) := by
  let K := alg.actionKer
  let b0 := (Module.finBasis (ZMod p) V₀).reindex (finCongr hV₀_dim2)
  let e₁ : V := (b0 0).1; let e₂ : V := (b0 1).1
  have hV₀_span : ∀ v : V, v ∈ V₀ ↔ ∃ x₁ x₂ : ZMod p, x₁ • e₁ + x₂ • e₂ = v := by
    intro v; constructor
    · intro hv
      have h := congrArg Subtype.val (b0.sum_repr ⟨v, hv⟩)
      rw [Fin.sum_univ_two] at h
      exact ⟨b0.repr ⟨v, hv⟩ 0, b0.repr ⟨v, hv⟩ 1, h⟩
    · rintro ⟨x₁, x₂, rfl⟩
      exact V₀.add_mem (V₀.smul_mem _ (b0 0).2) (V₀.smul_mem _ (b0 1).2)
  have hlin_ind : ∀ x₁ x₂ : ZMod p, x₁ • e₁ + x₂ • e₂ ∈ K → x₁ = 0 ∧ x₂ = 0 := by
    intro x₁ x₂ hm
    have hmem : x₁ • e₁ + x₂ • e₂ ∈ V₀ ⊓ K :=
      ⟨(hV₀_span _).mpr ⟨x₁, x₂, rfl⟩, hm⟩
    rw [hV₀_compl.disjoint.eq_bot] at hmem
    have h0 : x₁ • b0 0 + x₂ • b0 1 = 0 := Subtype.ext ((Submodule.mem_bot _).mp hmem)
    have hrep := congrArg b0.repr h0
    have h0' : x₁ = 0 := by
      have := congrFun (congrArg DFunLike.coe hrep) 0
      simpa [map_add, map_smul, b0.repr_self] using this
    have h1' : x₂ = 0 := by
      have := congrFun (congrArg DFunLike.coe hrep) 1
      simpa [map_add, map_smul, b0.repr_self] using this
    exact ⟨h0', h1'⟩
  let R₁ := LinearMap.range ((alg.β e₁).comp K.subtype)
  let R₂ := LinearMap.range ((alg.β e₂).comp K.subtype)
  let U₀ : Submodule (ZMod p) W := R₁ ⊔ R₂
  by_cases hmem : alg.β e₁ e₂ ∈ U₀
  · -- Subcase 2a: `β(e₁, e₂) ∈ U₀`, shift `e₁, e₂` by `u₁, u₂ ∈ K`.
    obtain ⟨w₁, hw₁, w₂, hw₂, hw_eq⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨u₂, hu₂⟩ := hw₁
    obtain ⟨u₁, hu₁⟩ := hw₂
    let e₁' : V := e₁ + u₁.1; let e₂' : V := e₂ - u₂.1
    let T₀ : Submodule (ZMod p) V := Submodule.span (ZMod p) {e₁', e₂'}
    have hβ12' : alg.β e₁' e₂' = 0 := by
      dsimp only [e₁', e₂']
      rw [map_add, LinearMap.add_apply, map_sub, map_sub, alg.β_actionKer_eq_zero u₁.2 u₂.2,
        sub_zero, alg.β_skew u₁.1 e₂]
      have h1 : alg.β e₁ u₂.1 = w₁ := hu₂
      have h2 : alg.β e₂ u₁.1 = w₂ := hu₁
      rw [h1, h2, ← hw_eq]; abel
    have hcompl : IsCompl T₀ K := by
      refine ⟨?_, ?_⟩
      · rw [Submodule.disjoint_def]
        intro v hvT hvK
        rw [Submodule.mem_span_pair] at hvT
        obtain ⟨x₁, x₂, rfl⟩ := hvT
        have h1 : x₁ • e₁ + x₂ • e₂ ∈ K := by
          have heq : x₁ • e₁ + x₂ • e₂ =
              (x₁ • e₁' + x₂ • e₂') - (x₁ • u₁.1 - x₂ • u₂.1) := by
            dsimp only [e₁', e₂']; rw [smul_add, smul_sub]; abel
          rw [heq]; exact K.sub_mem hvK (K.sub_mem (K.smul_mem _ u₁.2) (K.smul_mem _ u₂.2))
        obtain ⟨rfl, rfl⟩ := hlin_ind x₁ x₂ h1
        simp
      · rw [codisjoint_iff, eq_top_iff]
        intro v _
        have hv : v ∈ V₀ ⊔ K := by rw [hV₀_compl.codisjoint.eq_top]; trivial
        obtain ⟨v₀, hv₀, k, hk, rfl⟩ := Submodule.mem_sup.mp hv
        obtain ⟨x₁, x₂, rfl⟩ := (hV₀_span v₀).mp hv₀
        have heq : (x₁ • e₁ + x₂ • e₂) + k =
            (x₁ • e₁' + x₂ • e₂') + (k - x₁ • u₁.1 + x₂ • u₂.1) := by
          dsimp only [e₁', e₂']; rw [smul_add, smul_sub]; abel
        rw [heq]
        exact Submodule.add_mem_sup
          (Submodule.mem_span_pair.mpr ⟨x₁, x₂, rfl⟩)
          (K.add_mem (K.sub_mem hk (K.smul_mem _ u₁.2)) (K.smul_mem _ u₂.2))
    refine ⟨T₀, K, hcompl, fun a ha b hb => ?_,
      fun a ha b hb => alg.β_actionKer_eq_zero ha hb⟩
    rw [Submodule.mem_span_pair] at ha hb
    obtain ⟨x₁, x₂, rfl⟩ := ha; obtain ⟨y₁, y₂, rfl⟩ := hb
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, alg.β_self,
      hβ12', alg.β_skew e₂' e₁', neg_zero, smul_zero, add_zero]
  · -- Subcase 2b: `β(e₁, e₂) ∉ U₀`, so `dim U₀ ≤ 1`.
    have hU₀_le1 : Module.finrank (ZMod p) U₀ ≤ 1 := by
      by_contra hgt
      have htop : U₀ = ⊤ := Submodule.eq_top_of_finrank_eq
        (le_antisymm (Submodule.finrank_le U₀) (by omega))
      exact hmem (htop ▸ Submodule.mem_top)
    by_cases hU₀_bot : U₀ = ⊥
    · -- `β(V, K) = 0`: `T₀ = span{e₁}`, `S₀ = span{e₂} ⊔ K`.
      have hVK : ∀ v : V, ∀ u ∈ K, alg.β v u = 0 := fun v u hu => by
        have hv : v ∈ V₀ ⊔ K := by rw [hV₀_compl.codisjoint.eq_top]; trivial
        obtain ⟨v₀, hv₀, k, hk, rfl⟩ := Submodule.mem_sup.mp hv
        obtain ⟨x₁, x₂, rfl⟩ := (hV₀_span v₀).mp hv₀
        have h1m : alg.β e₁ u ∈ U₀ :=
          Submodule.mem_sup_left (⟨⟨u, hu⟩, rfl⟩ : alg.β e₁ u ∈ R₁)
        have h2m : alg.β e₂ u ∈ U₀ :=
          Submodule.mem_sup_right (⟨⟨u, hu⟩, rfl⟩ : alg.β e₂ u ∈ R₂)
        have h1 : alg.β e₁ u = 0 := (Submodule.mem_bot _).mp (hU₀_bot ▸ h1m)
        have h2 : alg.β e₂ u = 0 := (Submodule.mem_bot _).mp (hU₀_bot ▸ h2m)
        rw [map_add alg.β, LinearMap.add_apply, map_add alg.β, LinearMap.add_apply,
          map_smul alg.β, LinearMap.smul_apply, map_smul alg.β, LinearMap.smul_apply, h1, h2,
          alg.β_actionKer_eq_zero hk hu]
        simp
      refine lift_2split_of_βVK_zero alg hV₀_compl hVK ⟨Submodule.span (ZMod p) {b0 0},
        Submodule.span (ZMod p) {b0 1}, ⟨?_, ?_⟩, fun a ha b hb => ?_, fun a ha b hb => ?_⟩
      · rw [Submodule.disjoint_def]
        intro v hv1 hv2
        obtain ⟨r₁, rfl⟩ := Submodule.mem_span_singleton.mp hv1
        obtain ⟨r₂, hr₂⟩ := Submodule.mem_span_singleton.mp hv2
        have h0 : r₁ • e₁ + (-r₂) • e₂ ∈ K := by
          have heq : r₁ • e₁ + (-r₂) • e₂ = 0 := by
            have := congrArg Subtype.val hr₂
            rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero]; exact this.symm
          rw [heq]; exact K.zero_mem
        rw [(hlin_ind r₁ (-r₂) h0).1, zero_smul]
      · rw [codisjoint_iff, eq_top_iff]
        intro v _
        have hv := (b0.sum_repr v).symm
        rw [Fin.sum_univ_two] at hv; rw [hv]
        exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩)
          (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩)
      · obtain ⟨r₁, rfl⟩ := Submodule.mem_span_singleton.mp ha
        obtain ⟨r₂, rfl⟩ := Submodule.mem_span_singleton.mp hb
        change alg.β (r₁ • e₁) (r₂ • e₁) = 0
        rw [map_smul alg.β, LinearMap.smul_apply, map_smul, alg.β_self, smul_zero, smul_zero]
      · obtain ⟨r₁, rfl⟩ := Submodule.mem_span_singleton.mp ha
        obtain ⟨r₂, rfl⟩ := Submodule.mem_span_singleton.mp hb
        change alg.β (r₁ • e₂) (r₂ • e₂) = 0
        rw [map_smul alg.β, LinearMap.smul_apply, map_smul, alg.β_self, smul_zero, smul_zero]
    · -- `dim U₀ = 1`: `U₀ = F_p w₂`. Jacobi makes `Γ(e₁) w₂, Γ(e₂) w₂` dependent!
      have hex_w2 : ∃ w₂ : W, w₂ ∈ U₀ ∧ w₂ ≠ 0 := by
        by_contra hall; push Not at hall
        exact hU₀_bot (eq_bot_iff.mpr fun w hw => (Submodule.mem_bot _).mpr (hall w hw))
      obtain ⟨w₂, hw₂_mem, hw₂_ne⟩ := hex_w2
      have hspan_le : Submodule.span (ZMod p) {w₂} ≤ U₀ :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw₂_mem)
      have hU₀_eq : U₀ = Submodule.span (ZMod p) {w₂} :=
        (Submodule.eq_of_le_of_finrank_eq hspan_le
          (le_antisymm (Submodule.finrank_mono hspan_le)
            (by rw [finrank_span_singleton hw₂_ne]; exact hU₀_le1))).symm
      have hβ1_span : ∀ u : K, ∃ c : ZMod p, c • w₂ = alg.β e₁ u.1 := fun u =>
        Submodule.mem_span_singleton.mp
          (hU₀_eq ▸ Submodule.mem_sup_left (⟨u, rfl⟩ : alg.β e₁ u.1 ∈ R₁))
      have hβ2_span : ∀ u : K, ∃ c : ZMod p, c • w₂ = alg.β e₂ u.1 := fun u =>
        Submodule.mem_span_singleton.mp
          (hU₀_eq ▸ Submodule.mem_sup_right (⟨u, rfl⟩ : alg.β e₂ u.1 ∈ R₂))
      choose ℓ₁ hℓ₁ using hβ1_span
      choose ℓ₂ hℓ₂ using hβ2_span
      have hex_u : ∃ u : K, ℓ₁ u ≠ 0 ∨ ℓ₂ u ≠ 0 := by
        by_contra hall; push Not at hall
        apply hw₂_ne
        have h1 : U₀ = ⊥ := by
          rw [sup_eq_bot_iff]
          constructor <;> rw [eq_bot_iff] <;> rintro w ⟨u, rfl⟩
          · change alg.β e₁ u.1 ∈ (⊥ : Submodule (ZMod p) W)
            rw [Submodule.mem_bot, ← hℓ₁ u, (hall u).1, zero_smul]
          · change alg.β e₂ u.1 ∈ (⊥ : Submodule (ZMod p) W)
            rw [Submodule.mem_bot, ← hℓ₂ u, (hall u).2, zero_smul]
        exact (Submodule.mem_bot _).mp (h1 ▸ hw₂_mem)
      obtain ⟨u₀, hu₀⟩ := hex_u
      -- Jacobi on `(e₁, e₂, u₀)` gives `ℓ₂ u₀ • Γ(e₁) w₂ = ℓ₁ u₀ • Γ(e₂) w₂`.
      have hjac0 : ℓ₂ u₀ • alg.Γ e₁ w₂ = ℓ₁ u₀ • alg.Γ e₂ w₂ := by
        have hjac := alg.Γ_jacobi e₁ e₂ u₀.1
        rw [LinearMap.mem_ker.mp u₀.2, LinearMap.zero_apply, zero_add, ← hℓ₂ u₀,
          alg.β_skew u₀.1 e₁, ← hℓ₁ u₀, map_neg, map_smul, map_smul] at hjac
        exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
      have hΓ_ne : alg.Γ e₁ w₂ ≠ 0 ∨ alg.Γ e₂ w₂ ≠ 0 := by
        by_contra h0; push Not at h0
        have hmem : w₂ ∈ ⨅ v : V, LinearMap.ker (alg.Γ v) := by
          rw [Submodule.mem_iInf]; intro v; rw [LinearMap.mem_ker]
          have hv : v ∈ V₀ ⊔ K := by rw [hV₀_compl.codisjoint.eq_top]; trivial
          obtain ⟨v₀, hv₀, k, hk, rfl⟩ := Submodule.mem_sup.mp hv
          obtain ⟨x₁, x₂, rfl⟩ := (hV₀_span v₀).mp hv₀
          rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, map_smul,
            LinearMap.smul_apply, map_smul, LinearMap.smul_apply, h0.1, h0.2,
            LinearMap.mem_ker.mp hk, LinearMap.zero_apply]
          simp
        rw [alg.Γ_faith] at hmem; exact hw₂_ne ((Submodule.mem_bot _).mp hmem)
      -- Change basis `(e₁', e₂')` of `V₀` so `Γ(e₂') w₂ = 0` and `Γ(e₁') w₂ ≠ 0`.
      have hex_basis : ∃ (e₁' e₂' : V), e₁' ∈ V₀ ∧ e₂' ∈ V₀ ∧
          alg.Γ e₂' w₂ = 0 ∧ alg.Γ e₁' w₂ ≠ 0 ∧
          (∀ x₁ x₂ : ZMod p,
            x₁ • e₁' + x₂ • e₂' ∈ K → x₁ = 0 ∧ x₂ = 0) ∧
          (∀ v₀ ∈ V₀, ∃ x₁ x₂ : ZMod p, x₁ • e₁' + x₂ • e₂' = v₀) := by
        rcases hΓ_ne with h1 | h2
        · by_cases hℓ1 : ℓ₁ u₀ ≠ 0
          · let c := ℓ₂ u₀ * (ℓ₁ u₀)⁻¹
            refine ⟨e₁, e₂ - c • e₁, (b0 0).2,
              V₀.sub_mem (b0 1).2 (V₀.smul_mem _ (b0 0).2),
              ?_, h1, fun x₁ x₂ hm => ?_, fun v₀ hv₀ => ?_⟩
            · rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, sub_eq_zero]
              apply smul_right_injective (ZMod p × ZMod p) hℓ1
              dsimp only; rw [← hjac0, smul_smul]; congr 1
              dsimp only [c]
              rw [mul_comm (ℓ₁ u₀), mul_assoc, inv_mul_cancel₀ hℓ1, mul_one]
            · have heq : x₁ • e₁ + x₂ • (e₂ - c • e₁) =
                  (x₁ - x₂ * c) • e₁ + x₂ • e₂ := by
                rw [smul_sub, sub_smul, smul_smul]; abel
              rw [heq] at hm
              obtain ⟨ha, hb⟩ := hlin_ind _ _ hm
              subst hb; simp only [zero_mul, sub_zero] at ha; exact ⟨ha, rfl⟩
            · obtain ⟨x₁, x₂, rfl⟩ := (hV₀_span v₀).mp hv₀
              refine ⟨x₁ + x₂ * c, x₂, ?_⟩
              rw [add_smul, smul_sub, smul_smul]; abel
          · push Not at hℓ1
            have hℓ2 : ℓ₂ u₀ ≠ 0 := hu₀.resolve_left (not_not.mpr hℓ1)
            rw [hℓ1, zero_smul] at hjac0
            exact absurd (smul_eq_zero.mp hjac0 |>.resolve_left hℓ2) h1
        · by_cases hℓ2 : ℓ₂ u₀ ≠ 0
          · let c := ℓ₁ u₀ * (ℓ₂ u₀)⁻¹
            refine ⟨e₂, e₁ - c • e₂, (b0 1).2,
              V₀.sub_mem (b0 0).2 (V₀.smul_mem _ (b0 1).2),
              ?_, h2, fun x₁ x₂ hm => ?_, fun v₀ hv₀ => ?_⟩
            · rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, sub_eq_zero]
              apply smul_right_injective (ZMod p × ZMod p) hℓ2
              dsimp only; rw [hjac0, smul_smul]; congr 1
              dsimp only [c]
              rw [mul_comm (ℓ₂ u₀), mul_assoc, inv_mul_cancel₀ hℓ2, mul_one]
            · have heq : x₁ • e₂ + x₂ • (e₁ - c • e₂) =
                  x₂ • e₁ + (x₁ - x₂ * c) • e₂ := by
                rw [smul_sub, sub_smul, smul_smul]; abel
              rw [heq] at hm
              obtain ⟨ha, hb⟩ := hlin_ind _ _ hm
              subst ha; simp only [zero_mul, sub_zero] at hb; exact ⟨hb, rfl⟩
            · obtain ⟨x₁, x₂, rfl⟩ := (hV₀_span v₀).mp hv₀
              refine ⟨x₂ + x₁ * c, x₁, ?_⟩
              rw [add_smul, smul_sub, smul_smul]; abel
          · push Not at hℓ2
            have hℓ1 : ℓ₁ u₀ ≠ 0 := hu₀.resolve_right (not_not.mpr hℓ2)
            rw [hℓ2, zero_smul] at hjac0
            exact absurd (smul_eq_zero.mp hjac0.symm |>.resolve_left hℓ1) h2
      obtain ⟨e₁', e₂', he₁'V, he₂'V, hΓ20, hΓ1ne, hind', hspan'⟩ := hex_basis
      have hβ2K : ∀ u ∈ K, alg.β e₂' u = 0 := fun u hu => by
        obtain ⟨a₁, a₂, he2_eq⟩ := (hV₀_span e₂').mp he₂'V
        have hmem_U : alg.β e₂' u ∈ U₀ := by
          rw [← he2_eq, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smul,
            LinearMap.smul_apply]
          exact U₀.add_mem (U₀.smul_mem _ (Submodule.mem_sup_left ⟨⟨u, hu⟩, rfl⟩))
            (U₀.smul_mem _ (Submodule.mem_sup_right ⟨⟨u, hu⟩, rfl⟩))
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hU₀_eq ▸ hmem_U)
        obtain ⟨b₁, b₂, he1_eq⟩ := (hV₀_span e₁').mp he₁'V
        have hmem_U1 : alg.β e₁' u ∈ U₀ := by
          rw [← he1_eq, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smul,
            LinearMap.smul_apply]
          exact U₀.add_mem (U₀.smul_mem _ (Submodule.mem_sup_left ⟨⟨u, hu⟩, rfl⟩))
            (U₀.smul_mem _ (Submodule.mem_sup_right ⟨⟨u, hu⟩, rfl⟩))
        obtain ⟨c', hc'⟩ := Submodule.mem_span_singleton.mp (hU₀_eq ▸ hmem_U1)
        have hjac := alg.Γ_jacobi e₁' e₂' u
        rw [LinearMap.mem_ker.mp hu, LinearMap.zero_apply, zero_add, ← hc,
          alg.β_skew u e₁', ← hc', map_neg, map_smul, map_smul, hΓ20, smul_zero, neg_zero,
          add_zero] at hjac
        have hc0 : c = 0 := (smul_eq_zero.mp hjac).resolve_right hΓ1ne
        rw [← hc, hc0, zero_smul]
      let T₀ : Submodule (ZMod p) V := Submodule.span (ZMod p) {e₁'}
      let S₀ : Submodule (ZMod p) V := Submodule.span (ZMod p) {e₂'} ⊔ K
      refine ⟨T₀, S₀, ⟨?_, ?_⟩, fun a ha b hb => ?_, fun a ha b hb => ?_⟩
      · rw [Submodule.disjoint_def]
        intro v hvT hvS
        obtain ⟨x₁, rfl⟩ := Submodule.mem_span_singleton.mp hvT
        obtain ⟨s, hs, k, hk, heq⟩ := Submodule.mem_sup.mp hvS
        obtain ⟨x₂, rfl⟩ := Submodule.mem_span_singleton.mp hs
        have hm : x₁ • e₁' + (-x₂) • e₂' ∈ K := by
          have h1 : x₁ • e₁' + (-x₂) • e₂' = k := by
            rw [neg_smul, ← sub_eq_add_neg]; exact sub_eq_of_eq_add' heq.symm
          rw [h1]; exact hk
        rw [(hind' x₁ (-x₂) hm).1, zero_smul]
      · rw [codisjoint_iff, eq_top_iff]
        intro v _
        have hv : v ∈ V₀ ⊔ K := by rw [hV₀_compl.codisjoint.eq_top]; trivial
        obtain ⟨v₀, hv₀, k, hk, rfl⟩ := Submodule.mem_sup.mp hv
        obtain ⟨x₁, x₂, rfl⟩ := hspan' v₀ hv₀
        rw [add_assoc]
        exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨x₁, rfl⟩)
          (Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨x₂, rfl⟩) hk)
      · obtain ⟨x₁, rfl⟩ := Submodule.mem_span_singleton.mp ha
        obtain ⟨x₂, rfl⟩ := Submodule.mem_span_singleton.mp hb
        rw [map_smul alg.β, LinearMap.smul_apply, map_smul, alg.β_self, smul_zero, smul_zero]
      · obtain ⟨s₁, hs₁, k₁, hk₁, rfl⟩ := Submodule.mem_sup.mp ha
        obtain ⟨s₂, hs₂, k₂, hk₂, rfl⟩ := Submodule.mem_sup.mp hb
        obtain ⟨x₁, rfl⟩ := Submodule.mem_span_singleton.mp hs₁
        obtain ⟨x₂, rfl⟩ := Submodule.mem_span_singleton.mp hs₂
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, alg.β_self,
          hβ2K k₂ hk₂, alg.β_skew k₁ e₂', hβ2K k₁ hk₁,
          alg.β_actionKer_eq_zero hk₁ hk₂, neg_zero, smul_zero, add_zero]

/-- Helper for Lemma 24.2: Case `h = 3`, `det(A) ≠ 0` (rank 2). -/
private theorem exists_full_bilinear_2split_h3_rank2 {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W) (hW : Module.finrank (ZMod p) W = 2)
    (hh3 : alg.conjRank = 3)
    {V₀ : Submodule (ZMod p) V} (hV₀_compl : IsCompl V₀ alg.actionKer)
    (hV₀_dim3 : Module.finrank (ZMod p) V₀ = 3)
    (bW : Module.Basis (Fin 2) (ZMod p) W) (a : Fin 4 → ZMod p)
    (hR3_eq_ker : ∀ x : Fin 4 → ZMod p,
      a 0 * x 0 + a 1 * x 1 + a 2 * x 2 + a 3 * x 3 = 0 →
      ∃ v : V, (alg.Γ v (bW 0)).1 = x 0 ∧ (alg.Γ v (bW 1)).1 = x 1 ∧
        (alg.Γ v (bW 0)).2 = x 2 ∧ (alg.Γ v (bW 1)).2 = x 3)
    (hdet : a 0 * a 3 - a 1 * a 2 ≠ 0) :
    ∃ (T₀ S₀ : Submodule (ZMod p) V), IsCompl T₀ S₀ ∧
      (∀ a ∈ T₀, ∀ b ∈ T₀, alg.β a b = 0) ∧
      (∀ a ∈ S₀, ∀ b ∈ S₀, alg.β a b = 0) := by
  let K := alg.actionKer
  let w₀ := bW 0; let w₁ := bW 1
  have hA_sol : ∀ m00 m01 m10 m11 : ZMod p, m00 + m11 = 0 →
      ∃ v : V,
        a 0 * (alg.Γ v w₀).1 + a 2 * (alg.Γ v w₀).2 = m00 ∧
        a 0 * (alg.Γ v w₁).1 + a 2 * (alg.Γ v w₁).2 = m01 ∧
        a 1 * (alg.Γ v w₀).1 + a 3 * (alg.Γ v w₀).2 = m10 ∧
        a 1 * (alg.Γ v w₁).1 + a 3 * (alg.Γ v w₁).2 = m11 := by
    intro m00 m01 m10 m11 htr
    let Δ := a 0 * a 3 - a 1 * a 2
    let x0 := (a 3 * m00 - a 2 * m10) * Δ⁻¹
    let x1 := (a 3 * m01 - a 2 * m11) * Δ⁻¹
    let x2 := (-a 1 * m00 + a 0 * m10) * Δ⁻¹
    let x3 := (-a 1 * m01 + a 0 * m11) * Δ⁻¹
    let x : Fin 4 → ZMod p := ![x0, x1, x2, x3]
    have hx0 : a 0 * x0 + a 2 * x2 = m00 := by
      calc a 0 * x0 + a 2 * x2
          = m00 * (Δ * Δ⁻¹) := by dsimp only [x0, x2, Δ]; ring
        _ = m00 := by rw [mul_inv_cancel₀ hdet, mul_one]
    have hx1 : a 0 * x1 + a 2 * x3 = m01 := by
      calc a 0 * x1 + a 2 * x3
          = m01 * (Δ * Δ⁻¹) := by dsimp only [x1, x3, Δ]; ring
        _ = m01 := by rw [mul_inv_cancel₀ hdet, mul_one]
    have hx2 : a 1 * x0 + a 3 * x2 = m10 := by
      calc a 1 * x0 + a 3 * x2
          = m10 * (Δ * Δ⁻¹) := by dsimp only [x0, x2, Δ]; ring
        _ = m10 := by rw [mul_inv_cancel₀ hdet, mul_one]
    have hx3 : a 1 * x1 + a 3 * x3 = m11 := by
      calc a 1 * x1 + a 3 * x3
          = m11 * (Δ * Δ⁻¹) := by dsimp only [x1, x3, Δ]; ring
        _ = m11 := by rw [mul_inv_cancel₀ hdet, mul_one]
    have horth : a 0 * x 0 + a 1 * x 1 + a 2 * x 2 + a 3 * x 3 = 0 := by
      change a 0 * x0 + a 1 * x1 + a 2 * x2 + a 3 * x3 = 0
      calc a 0 * x0 + a 1 * x1 + a 2 * x2 + a 3 * x3
          = (a 0 * x0 + a 2 * x2) + (a 1 * x1 + a 3 * x3) := by ring
        _ = m00 + m11 := by rw [hx0, hx3]
        _ = 0 := htr
    obtain ⟨v, h0, h1, h2, h3⟩ := hR3_eq_ker x horth
    exact ⟨v, by rw [h0, h2]; exact hx0, by rw [h1, h3]; exact hx1,
      by rw [h0, h2]; exact hx2, by rw [h1, h3]; exact hx3⟩
  obtain ⟨e₀, he₀00, he₀01, he₀10, he₀11⟩ := hA_sol 1 0 0 (-1) (by ring)
  obtain ⟨e₁, he₁00, he₁01, he₁10, he₁11⟩ := hA_sol 0 1 0 0 (by ring)
  obtain ⟨e₂, he₂00, he₂01, he₂10, he₂11⟩ := hA_sol 0 0 1 0 (by ring)
  let A_lin : (ZMod p × ZMod p) →ₗ[ZMod p] (ZMod p × ZMod p) :=
    { toFun := fun d => (a 0 * d.1 + a 2 * d.2, a 1 * d.1 + a 3 * d.2)
      map_add' := fun x y => by ext <;> simp <;> ring
      map_smul' := fun r x => by ext <;> simp <;> ring }
  have hΦ_jac : ∀ x y : V, ∀ u ∈ K,
      A_lin (alg.Γ x (alg.β y u)) = A_lin (alg.Γ y (alg.β x u)) := fun x y u hu => by
    have hjac := alg.Γ_jacobi x y u
    rw [LinearMap.mem_ker.mp hu, LinearMap.zero_apply, zero_add, alg.β_skew u x,
      map_neg] at hjac
    have heq : alg.Γ x (alg.β y u) = alg.Γ y (alg.β x u) :=
      sub_eq_zero.mp (by rwa [sub_eq_add_neg])
    rw [heq]
  have hΦ_val : ∀ v : V, ∀ w : W,
      A_lin (alg.Γ v w) =
        (bW.coord 0 w * (a 0 * (alg.Γ v w₀).1 + a 2 * (alg.Γ v w₀).2) +
         bW.coord 1 w * (a 0 * (alg.Γ v w₁).1 + a 2 * (alg.Γ v w₁).2),
         bW.coord 0 w * (a 1 * (alg.Γ v w₀).1 + a 3 * (alg.Γ v w₀).2) +
         bW.coord 1 w * (a 1 * (alg.Γ v w₁).1 + a 3 * (alg.Γ v w₁).2)) := fun v w => by
    have hw : w = bW.coord 0 w • w₀ + bW.coord 1 w • w₁ := by
      have h := (bW.sum_repr w).symm; rw [Fin.sum_univ_two] at h; exact h
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
    ext <;> simp only [A_lin, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hβe_zero : ∀ u ∈ K, alg.β e₀ u = 0 ∧ alg.β e₁ u = 0 ∧ alg.β e₂ u = 0 := by
    intro u hu
    have h12 := hΦ_jac e₁ e₂ u hu
    have h01 := hΦ_jac e₀ e₁ u hu
    have h02 := hΦ_jac e₀ e₂ u hu
    rw [hΦ_val, hΦ_val, he₁00, he₁01, he₁10, he₁11, he₂00, he₂01, he₂10,
      he₂11] at h12
    rw [hΦ_val, hΦ_val, he₀00, he₀01, he₀10, he₀11, he₁00, he₁01, he₁10,
      he₁11] at h01
    rw [hΦ_val, hΦ_val, he₀00, he₀01, he₀10, he₀11, he₂00, he₂01, he₂10,
      he₂11] at h02
    simp only [mul_zero, mul_one, mul_neg, add_zero, zero_add] at h12 h01 h02
    have hb1_0 : bW.coord 0 (alg.β e₁ u) = 0 := (congrArg Prod.snd h12).symm
    have hb2_1 : bW.coord 1 (alg.β e₂ u) = 0 := congrArg Prod.fst h12
    have hb1_1 : bW.coord 1 (alg.β e₁ u) = 0 := by
      have := congrArg Prod.snd h01; simpa using this
    have hb0_1 : bW.coord 1 (alg.β e₀ u) = 0 := by
      have := congrArg Prod.fst h01; rw [hb1_0] at this; exact this.symm
    have hb2_0 : bW.coord 0 (alg.β e₂ u) = 0 := by
      have := congrArg Prod.fst h02; simpa using this
    have hb0_0 : bW.coord 0 (alg.β e₀ u) = 0 := by
      have := congrArg Prod.snd h02; rw [hb2_1] at this; simpa using this.symm
    have mk0 : ∀ w : W, bW.coord 0 w = 0 → bW.coord 1 w = 0 → w = 0 := fun w h0 h1 => by
      have hw := (bW.sum_repr w).symm; rw [Fin.sum_univ_two] at hw
      change w = bW.coord 0 w • w₀ + bW.coord 1 w • w₁ at hw
      rw [hw, h0, h1, zero_smul, zero_smul, add_zero]
    exact ⟨mk0 _ hb0_0 hb0_1, mk0 _ hb1_0 hb1_1, mk0 _ hb2_0 hb2_1⟩
  have htop_e : Submodule.span (ZMod p) {e₀, e₁, e₂} ⊔ K = ⊤ := by
    have hind : ∀ x0 x1 x2 : ZMod p, x0 • e₀ + x1 • e₁ + x2 • e₂ ∈ K →
        x0 = 0 ∧ x1 = 0 ∧ x2 = 0 := fun x0 x1 x2 hm => by
      have h0 : A_lin (alg.Γ (x0 • e₀ + x1 • e₁ + x2 • e₂) w₀) = 0 := by
        rw [LinearMap.mem_ker.mp hm, LinearMap.zero_apply, map_zero]
      have h1 : A_lin (alg.Γ (x0 • e₀ + x1 • e₁ + x2 • e₂) w₁) = 0 := by
        rw [LinearMap.mem_ker.mp hm, LinearMap.zero_apply, map_zero]
      have h0_1 := congrArg Prod.fst h0
      have h0_2 := congrArg Prod.snd h0
      have h1_1 := congrArg Prod.fst h1
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        A_lin, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero, smul_eq_mul,
        he₀00, he₁00, he₂00, he₀10, he₁10, he₂10, he₀01, he₁01, he₂01,
        mul_one, mul_zero, add_zero, zero_add] at h0_1 h0_2 h1_1
      exact ⟨h0_1, h1_1, h0_2⟩
    let E3 := Submodule.span (ZMod p) ({e₀, e₁, e₂} : Set V)
    have hdisj : Disjoint E3 K := by
      rw [Submodule.disjoint_def]
      intro v hvE hvK
      rw [Submodule.mem_span_insert] at hvE
      obtain ⟨x0, v', hv', rfl⟩ := hvE
      rw [Submodule.mem_span_pair] at hv'
      obtain ⟨x1, x2, rfl⟩ := hv'
      have heq : x0 • e₀ + (x1 • e₁ + x2 • e₂) =
          x0 • e₀ + x1 • e₁ + x2 • e₂ := by abel
      rw [heq] at hvK ⊢
      obtain ⟨rfl, rfl, rfl⟩ := hind x0 x1 x2 hvK
      simp
    have hE3_dim : 3 ≤ Module.finrank (ZMod p) E3 := by
      let f : (Fin 3 → ZMod p) →ₗ[ZMod p] E3 :=
        { toFun := fun x => ⟨x 0 • e₀ + x 1 • e₁ + x 2 • e₂,
            Submodule.add_mem _ (Submodule.add_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))⟩
          map_add' := fun x y => Subtype.ext (by
            change (x 0 + y 0) • e₀ + (x 1 + y 1) • e₁ + (x 2 + y 2) • e₂ =
              (x 0 • e₀ + x 1 • e₁ + x 2 • e₂) +
                (y 0 • e₀ + y 1 • e₁ + y 2 • e₂)
            simp only [add_smul]; abel)
          map_smul' := fun r x => Subtype.ext (by
            change (r * x 0) • e₀ + (r * x 1) • e₁ + (r * x 2) • e₂ =
              r • (x 0 • e₀ + x 1 • e₁ + x 2 • e₂)
            simp only [mul_smul, smul_add]) }
      have hf_inj : Function.Injective f := by
        rw [injective_iff_map_eq_zero]
        intro x hx
        have hm : x 0 • e₀ + x 1 • e₁ + x 2 • e₂ ∈ K := by
          have h0 : x 0 • e₀ + x 1 • e₁ + x 2 • e₂ = 0 := congrArg Subtype.val hx
          rw [h0]; exact K.zero_mem
        obtain ⟨h0, h1, h2⟩ := hind (x 0) (x 1) (x 2) hm
        funext i; fin_cases i <;> assumption
      simpa using LinearMap.finrank_le_finrank_of_injective hf_inj
    have hsup := finrank_sup_eq_add_of_disjoint E3 K hdisj
    have hV_dim : Module.finrank (ZMod p) V = 3 + Module.finrank (ZMod p) K := by
      have h1 := finrank_range_add_ker alg.Γ
      change alg.conjRank + Module.finrank (ZMod p) K = Module.finrank (ZMod p) V at h1
      omega
    change E3 ⊔ K = ⊤
    exact Submodule.eq_top_of_finrank_eq
      (le_antisymm (Submodule.finrank_le _) (by omega))
  have hVK : ∀ v : V, ∀ u ∈ K, alg.β v u = 0 := fun v u hu => by
    have hv : v ∈ Submodule.span (ZMod p) ({e₀, e₁, e₂} : Set V) ⊔ K := by
      rw [htop_e]; trivial
    obtain ⟨e, he, k, hk, rfl⟩ := Submodule.mem_sup.mp hv
    rw [Submodule.mem_span_insert] at he
    obtain ⟨x0, v', hv', rfl⟩ := he
    rw [Submodule.mem_span_pair] at hv'
    obtain ⟨x1, x2, rfl⟩ := hv'
    obtain ⟨h0, h1, h2⟩ := hβe_zero u hu
    rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, map_add,
      LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
      map_smul, LinearMap.smul_apply, h0, h1, h2, alg.β_actionKer_eq_zero hk hu]
    simp
  let βV₀ : V₀ →ₗ[ZMod p] V₀ →ₗ[ZMod p] W :=
    { toFun := fun a => (alg.β a.1).comp V₀.subtype
      map_add' := fun a b => LinearMap.ext fun c => by
        change alg.β (a.1 + b.1) c.1 = alg.β a.1 c.1 + alg.β b.1 c.1
        rw [map_add, LinearMap.add_apply]
      map_smul' := fun r a => LinearMap.ext fun c => by
        change alg.β (r • a.1) c.1 = r • alg.β a.1 c.1
        rw [map_smul, LinearMap.smul_apply] }
  exact lift_2split_of_βVK_zero alg hV₀_compl hVK
    (exists_iso_plane_of_dim3_to_dim2 hV₀_dim3 hW βV₀ fun v => alg.β_self v.1)

/-- Helper for Lemma 24.2: Case `h = 3`, `det(A) = 0` (rank 1). -/
private theorem exists_full_bilinear_2split_h3_rank1 {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W) (hW : Module.finrank (ZMod p) W = 2)
    (hh3 : alg.conjRank = 3)
    {V₀ : Submodule (ZMod p) V} (hV₀_compl : IsCompl V₀ alg.actionKer)
    (hV₀_dim3 : Module.finrank (ZMod p) V₀ = 3)
    (bW : Module.Basis (Fin 2) (ZMod p) W) (a : Fin 4 → ZMod p) (ha_ne : a ≠ 0)
    (hR3_eq_ker : ∀ x : Fin 4 → ZMod p,
      a 0 * x 0 + a 1 * x 1 + a 2 * x 2 + a 3 * x 3 = 0 →
      ∃ v : V, (alg.Γ v (bW 0)).1 = x 0 ∧ (alg.Γ v (bW 1)).1 = x 1 ∧
        (alg.Γ v (bW 0)).2 = x 2 ∧ (alg.Γ v (bW 1)).2 = x 3)
    (hdet0 : a 0 * a 3 - a 1 * a 2 = 0) :
    ∃ (T₀ S₀ : Submodule (ZMod p) V), IsCompl T₀ S₀ ∧
      (∀ a ∈ T₀, ∀ b ∈ T₀, alg.β a b = 0) ∧
      (∀ a ∈ S₀, ∀ b ∈ S₀, alg.β a b = 0) := by
  let K := alg.actionKer
  let w₀ := bW 0; let w₁ := bW 1
  have hfac : ∃ (r0 r1 s0 s1 : ZMod p), (r0 ≠ 0 ∨ r1 ≠ 0) ∧ (s0 ≠ 0 ∨ s1 ≠ 0) ∧
      a 0 = r0 * s0 ∧ a 1 = r0 * s1 ∧ a 2 = r1 * s0 ∧ a 3 = r1 * s1 := by
    by_cases h0 : a 0 ≠ 0
    · refine ⟨1, a 2 * (a 0)⁻¹, a 0, a 1, Or.inl one_ne_zero, Or.inl h0, by ring, by ring,
        by rw [mul_assoc, inv_mul_cancel₀ h0, mul_one], ?_⟩
      have h1 : a 0 * a 3 = a 1 * a 2 := sub_eq_zero.mp hdet0
      calc a 3 = (a 0)⁻¹ * (a 0 * a 3) := by rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
        _ = (a 0)⁻¹ * (a 1 * a 2) := by rw [h1]
        _ = a 2 * (a 0)⁻¹ * a 1 := by ring
    · push Not at h0
      by_cases h1 : a 1 ≠ 0
      · have h2 : a 2 = 0 := by
          rw [h0, zero_mul, zero_sub, neg_eq_zero] at hdet0
          exact (mul_eq_zero.mp hdet0).resolve_left h1
        exact ⟨a 1, a 3, 0, 1, Or.inl h1, Or.inr one_ne_zero,
          by rw [h0, mul_zero], by ring, by rw [h2, mul_zero], by ring⟩
      · push Not at h1
        have h23 : a 2 ≠ 0 ∨ a 3 ≠ 0 := by
          by_contra hall; push Not at hall
          exact ha_ne (funext fun i => by fin_cases i <;> tauto)
        exact ⟨0, 1, a 2, a 3, Or.inr one_ne_zero, h23,
          by rw [h0, zero_mul], by rw [h1, zero_mul], by ring, by ring⟩
  obtain ⟨r0, r1, s0, s1, hr_ne, hs_ne, ha0, ha1, ha2, ha3⟩ := hfac
  have hex_r' : ∃ r0' r1' : ZMod p, r0' * r1 - r1' * r0 = 1 := by
    rcases hr_ne with h | h
    · exact ⟨0, -r0⁻¹, by rw [zero_mul, zero_sub, neg_mul, neg_neg, inv_mul_cancel₀ h]⟩
    · exact ⟨r1⁻¹, 0, by rw [zero_mul, sub_zero, inv_mul_cancel₀ h]⟩
  have hex_s' : ∃ s0' s1' : ZMod p, s0' * s1 - s1' * s0 = 1 := by
    rcases hs_ne with h | h
    · exact ⟨0, -s0⁻¹, by rw [zero_mul, zero_sub, neg_mul, neg_neg, inv_mul_cancel₀ h]⟩
    · exact ⟨s1⁻¹, 0, by rw [zero_mul, sub_zero, inv_mul_cancel₀ h]⟩
  obtain ⟨r0', r1', hrdet⟩ := hex_r'
  obtain ⟨s0', s1', hsdet⟩ := hex_s'
  let u₁ : W := s0' • w₀ + s1' • w₁
  let u₂ : W := s0 • w₀ + s1 • w₁
  let χ₁ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p :=
    { toFun := fun d => r0' * d.1 + r1' * d.2
      map_add' := fun x y => by simp; ring
      map_smul' := fun c x => by simp; ring }
  let χ₂ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p :=
    { toFun := fun d => r0 * d.1 + r1 * d.2
      map_add' := fun x y => by simp; ring
      map_smul' := fun c x => by simp; ring }
  let μ₁ : W →ₗ[ZMod p] ZMod p := s1 • bW.coord 0 - s0 • bW.coord 1
  let μ₂ : W →ₗ[ZMod p] ZMod p := (-s1') • bW.coord 0 + s0' • bW.coord 1
  have hw_decomp : ∀ w : W, w = μ₁ w • u₁ + μ₂ w • u₂ := fun w => by
    have hw : w = bW.coord 0 w • w₀ + bW.coord 1 w • w₁ := by
      have h := (bW.sum_repr w).symm; rw [Fin.sum_univ_two] at h; exact h
    have hc1 : μ₁ w = s1 * bW.coord 0 w - s0 * bW.coord 1 w := rfl
    have hc2 : μ₂ w = -s1' * bW.coord 0 w + s0' * bW.coord 1 w := rfl
    have h0 : μ₁ w * s0' + μ₂ w * s0 = bW.coord 0 w := by
      rw [hc1, hc2]; linear_combination bW.coord 0 w * hsdet
    have h1 : μ₁ w * s1' + μ₂ w * s1 = bW.coord 1 w := by
      rw [hc1, hc2]; linear_combination bW.coord 1 w * hsdet
    calc w = bW.coord 0 w • w₀ + bW.coord 1 w • w₁ := hw
      _ = (μ₁ w * s0' + μ₂ w * s0) • w₀ +
            (μ₁ w * s1' + μ₂ w * s1) • w₁ := by rw [h0, h1]
      _ = μ₁ w • (s0' • w₀ + s1' • w₁) + μ₂ w • (s0 • w₀ + s1 • w₁) := by
            rw [add_smul, add_smul, smul_add, smul_add, mul_smul, mul_smul, mul_smul, mul_smul]
            abel
  have hmk0 : ∀ w : W, μ₁ w = 0 → μ₂ w = 0 → w = 0 := fun w h1 h2 => by
    rw [hw_decomp w, h1, h2, zero_smul, zero_smul, add_zero]
  have hsol : ∀ m00 m01 m10 : ZMod p,
      ∃ v : V,
        χ₁ (alg.Γ v u₁) = m00 ∧ χ₁ (alg.Γ v u₂) = m01 ∧
        χ₂ (alg.Γ v u₁) = m10 ∧ χ₂ (alg.Γ v u₂) = 0 := by
    intro m00 m01 m10
    let d11 := r1 * m00 - r1' * m10
    let d12 := -r0 * m00 + r0' * m10
    let d21 := r1 * m01
    let d22 := -r0 * m01
    let x0 := s1 * d11 - s1' * d21
    let x1 := -s0 * d11 + s0' * d21
    let x2 := s1 * d12 - s1' * d22
    let x3 := -s0 * d12 + s0' * d22
    let x : Fin 4 → ZMod p := ![x0, x1, x2, x3]
    have horth : a 0 * x 0 + a 1 * x 1 + a 2 * x 2 + a 3 * x 3 = 0 := by
      change a 0 * x0 + a 1 * x1 + a 2 * x2 + a 3 * x3 = 0
      rw [ha0, ha1, ha2, ha3]; dsimp only [x0, x1, x2, x3, d11, d12, d21, d22]; ring
    obtain ⟨v, hv0, hv1, hv2, hv3⟩ := hR3_eq_ker x horth
    change (alg.Γ v w₀).1 = x0 at hv0
    change (alg.Γ v w₁).1 = x1 at hv1
    change (alg.Γ v w₀).2 = x2 at hv2
    change (alg.Γ v w₁).2 = x3 at hv3
    refine ⟨v, ?_, ?_, ?_, ?_⟩
    · simp only [χ₁, u₁, map_add, map_smul, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul,
        hv0, hv1, hv2, hv3]
      calc _ = m00 * (r0' * r1 - r1' * r0) * (s0' * s1 - s1' * s0) := by
              dsimp only [x0, x1, x2, x3, d11, d12, d21, d22]; ring
        _ = m00 := by rw [hrdet, hsdet]; ring
    · simp only [χ₁, u₂, map_add, map_smul, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul,
        hv0, hv1, hv2, hv3]
      calc _ = m01 * (r0' * r1 - r1' * r0) * (s0' * s1 - s1' * s0) := by
              dsimp only [x0, x1, x2, x3, d11, d12, d21, d22]; ring
        _ = m01 := by rw [hrdet, hsdet]; ring
    · simp only [χ₂, u₁, map_add, map_smul, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul,
        hv0, hv1, hv2, hv3]
      calc _ = m10 * (r0' * r1 - r1' * r0) * (s0' * s1 - s1' * s0) := by
              dsimp only [x0, x1, x2, x3, d11, d12, d21, d22]; ring
        _ = m10 := by rw [hrdet, hsdet]; ring
    · simp only [χ₂, u₂, map_add, map_smul, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul,
        hv0, hv1, hv2, hv3]
      dsimp only [x0, x1, x2, x3, d11, d12, d21, d22]; ring
  obtain ⟨e₀, he₀00, he₀01, he₀10, he₀11⟩ := hsol 1 0 0
  obtain ⟨e₁, he₁00, he₁01, he₁10, he₁11⟩ := hsol 0 1 0
  obtain ⟨e₂, he₂00, he₂01, he₂10, he₂11⟩ := hsol 0 0 1
  have hχ_eval : ∀ (v : V) (w : W),
      (χ₁ (alg.Γ v w), χ₂ (alg.Γ v w)) =
        (μ₁ w * χ₁ (alg.Γ v u₁) + μ₂ w * χ₁ (alg.Γ v u₂),
         μ₁ w * χ₂ (alg.Γ v u₁) + μ₂ w * χ₂ (alg.Γ v u₂)) := fun v w => by
    conv_lhs => rw [hw_decomp w]
    simp only [map_add, map_smul, smul_eq_mul]
  have hjac_K : ∀ x y : V, ∀ u ∈ K,
      (χ₁ (alg.Γ x (alg.β y u)), χ₂ (alg.Γ x (alg.β y u))) =
      (χ₁ (alg.Γ y (alg.β x u)), χ₂ (alg.Γ y (alg.β x u))) := fun x y u hu => by
    have hjac := alg.Γ_jacobi x y u
    rw [LinearMap.mem_ker.mp hu, LinearMap.zero_apply, zero_add, alg.β_skew u x,
      map_neg] at hjac
    have heq : alg.Γ x (alg.β y u) = alg.Γ y (alg.β x u) :=
      sub_eq_zero.mp (by rwa [sub_eq_add_neg])
    rw [heq]
  have hβK_form : ∀ u ∈ K,
      alg.β e₀ u = 0 ∧ alg.β e₂ u = 0 ∧
        alg.β e₁ u = μ₂ (alg.β e₁ u) • u₂ := by
    intro u hu
    have h02 := hjac_K e₀ e₂ u hu
    have h12 := hjac_K e₁ e₂ u hu
    have h01 := hjac_K e₀ e₁ u hu
    rw [hχ_eval, hχ_eval, he₀00, he₀01, he₀10, he₀11, he₂00, he₂01, he₂10,
      he₂11] at h02
    rw [hχ_eval, hχ_eval, he₁00, he₁01, he₁10, he₁11, he₂00, he₂01, he₂10,
      he₂11] at h12
    rw [hχ_eval, hχ_eval, he₀00, he₀01, he₀10, he₀11, he₁00, he₁01, he₁10,
      he₁11] at h01
    simp only [mul_zero, mul_one, add_zero, zero_add] at h02 h12 h01
    have h21 : μ₁ (alg.β e₂ u) = 0 := congrArg Prod.fst h02
    have h01' : μ₁ (alg.β e₀ u) = 0 := (congrArg Prod.snd h02).symm
    have h22 : μ₂ (alg.β e₂ u) = 0 := congrArg Prod.fst h12
    have h11 : μ₁ (alg.β e₁ u) = 0 := (congrArg Prod.snd h12).symm
    have h02' : μ₂ (alg.β e₀ u) = 0 := by
      have := congrArg Prod.fst h01; rw [h11] at this; exact this.symm
    refine ⟨hmk0 _ h01' h02', hmk0 _ h21 h22, ?_⟩
    conv_lhs => rw [hw_decomp (alg.β e₁ u)]
    rw [h11, zero_smul, zero_add]
  have hind_e : ∀ x0 x1 x2 : ZMod p, x0 • e₀ + x1 • e₁ + x2 • e₂ ∈ K →
      x0 = 0 ∧ x1 = 0 ∧ x2 = 0 := fun x0 x1 x2 hm => by
    have h1 : χ₁ (alg.Γ (x0 • e₀ + x1 • e₁ + x2 • e₂) u₁) = 0 := by
      rw [LinearMap.mem_ker.mp hm, LinearMap.zero_apply, map_zero]
    have h2 : χ₁ (alg.Γ (x0 • e₀ + x1 • e₁ + x2 • e₂) u₂) = 0 := by
      rw [LinearMap.mem_ker.mp hm, LinearMap.zero_apply, map_zero]
    have h3 : χ₂ (alg.Γ (x0 • e₀ + x1 • e₁ + x2 • e₂) u₁) = 0 := by
      rw [LinearMap.mem_ker.mp hm, LinearMap.zero_apply, map_zero]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      he₀00, he₁00, he₂00, he₀01, he₁01, he₂01, he₀10, he₁10, he₂10, mul_one,
      mul_zero, add_zero, zero_add] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  let E3 := Submodule.span (ZMod p) ({e₀, e₁, e₂} : Set V)
  have hE3_compl : IsCompl E3 K := by
    have hdisj : Disjoint E3 K := by
      rw [Submodule.disjoint_def]
      intro v hvE hvK
      rw [Submodule.mem_span_insert] at hvE
      obtain ⟨x0, v', hv', rfl⟩ := hvE
      rw [Submodule.mem_span_pair] at hv'
      obtain ⟨x1, x2, rfl⟩ := hv'
      have heq : x0 • e₀ + (x1 • e₁ + x2 • e₂) =
          x0 • e₀ + x1 • e₁ + x2 • e₂ := by abel
      rw [heq] at hvK ⊢
      obtain ⟨rfl, rfl, rfl⟩ := hind_e x0 x1 x2 hvK
      simp
    have hE3_dim : 3 ≤ Module.finrank (ZMod p) E3 := by
      let f : (Fin 3 → ZMod p) →ₗ[ZMod p] E3 :=
        { toFun := fun x => ⟨x 0 • e₀ + x 1 • e₁ + x 2 • e₂,
            Submodule.add_mem _ (Submodule.add_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))⟩
          map_add' := fun x y => Subtype.ext (by
            change (x 0 + y 0) • e₀ + (x 1 + y 1) • e₁ + (x 2 + y 2) • e₂ =
              (x 0 • e₀ + x 1 • e₁ + x 2 • e₂) +
                (y 0 • e₀ + y 1 • e₁ + y 2 • e₂)
            simp only [add_smul]; abel)
          map_smul' := fun r x => Subtype.ext (by
            change (r * x 0) • e₀ + (r * x 1) • e₁ + (r * x 2) • e₂ =
              r • (x 0 • e₀ + x 1 • e₁ + x 2 • e₂)
            simp only [mul_smul, smul_add]) }
      have hf_inj : Function.Injective f := by
        rw [injective_iff_map_eq_zero]
        intro x hx
        have hm : x 0 • e₀ + x 1 • e₁ + x 2 • e₂ ∈ K := by
          have h0 : x 0 • e₀ + x 1 • e₁ + x 2 • e₂ = 0 := congrArg Subtype.val hx
          rw [h0]; exact K.zero_mem
        obtain ⟨h0, h1, h2⟩ := hind_e (x 0) (x 1) (x 2) hm
        funext i; fin_cases i <;> assumption
      simpa using LinearMap.finrank_le_finrank_of_injective hf_inj
    have hsup := finrank_sup_eq_add_of_disjoint E3 K hdisj
    have hV_dim : Module.finrank (ZMod p) V = 3 + Module.finrank (ZMod p) K := by
      have h1 := finrank_range_add_ker alg.Γ
      change alg.conjRank + Module.finrank (ZMod p) K = Module.finrank (ZMod p) V at h1
      omega
    exact ⟨hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq
      (le_antisymm (Submodule.finrank_le _) (by omega)))⟩
  let ℓK : K →ₗ[ZMod p] ZMod p := μ₂.comp ((alg.β e₁).comp K.subtype)
  by_cases hℓ0 : ℓK = 0
  · have hVK : ∀ v : V, ∀ u ∈ K, alg.β v u = 0 := fun v u hu => by
      have hv : v ∈ E3 ⊔ K := by rw [hE3_compl.codisjoint.eq_top]; trivial
      obtain ⟨e, he, k, hk, rfl⟩ := Submodule.mem_sup.mp hv
      rw [Submodule.mem_span_insert] at he
      obtain ⟨x0, v', hv', rfl⟩ := he
      rw [Submodule.mem_span_pair] at hv'
      obtain ⟨x1, x2, rfl⟩ := hv'
      obtain ⟨h0, h2, h1⟩ := hβK_form u hu
      have h10 : alg.β e₁ u = 0 := by
        have hl : μ₂ (alg.β e₁ u) = 0 := LinearMap.congr_fun hℓ0 ⟨u, hu⟩
        rw [h1, hl, zero_smul]
      rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, map_add,
        LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
        map_smul, LinearMap.smul_apply, h0, h10, h2, alg.β_actionKer_eq_zero hk hu]
      simp
    let βV₀ : V₀ →ₗ[ZMod p] V₀ →ₗ[ZMod p] W :=
      { toFun := fun a => (alg.β a.1).comp V₀.subtype
        map_add' := fun a b => LinearMap.ext fun c => by
          change alg.β (a.1 + b.1) c.1 = alg.β a.1 c.1 + alg.β b.1 c.1
          rw [map_add, LinearMap.add_apply]
        map_smul' := fun r a => LinearMap.ext fun c => by
          change alg.β (r • a.1) c.1 = r • alg.β a.1 c.1
          rw [map_smul, LinearMap.smul_apply] }
    exact lift_2split_of_βVK_zero alg hV₀_compl hVK
      (exists_iso_plane_of_dim3_to_dim2 hV₀_dim3 hW βV₀ fun v => alg.β_self v.1)
  · have hex_u0 : ∃ u₀ : K, ℓK u₀ = 1 := by
      have hex : ∃ u : K, ℓK u ≠ 0 := by
        by_contra hall; push Not at hall; exact hℓ0 (LinearMap.ext hall)
      obtain ⟨u, hu⟩ := hex
      exact ⟨(ℓK u)⁻¹ • u, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hu]⟩
    obtain ⟨u₀, hu₀⟩ := hex_u0
    have hβ1u0 : alg.β e₁ u₀.1 = u₂ := by
      have h := (hβK_form u₀.1 u₀.2).2.2
      have h1 : μ₂ (alg.β e₁ u₀.1) = 1 := hu₀
      rw [h1, one_smul] at h; exact h
    have hβ01_u2 : alg.β e₀ e₁ = μ₂ (alg.β e₀ e₁) • u₂ := by
      have hjac := congrArg χ₂ (alg.Γ_jacobi e₀ e₁ e₂)
      rw [map_add, map_add, map_zero] at hjac
      have h2 := congrArg Prod.snd (hχ_eval e₂ (alg.β e₀ e₁))
      have h0 := congrArg Prod.snd (hχ_eval e₀ (alg.β e₁ e₂))
      have h1 := congrArg Prod.snd (hχ_eval e₁ (alg.β e₂ e₀))
      dsimp only at h2 h0 h1
      rw [he₂10, he₂11, mul_one, mul_zero, add_zero] at h2
      rw [he₀10, he₀11, mul_zero, mul_zero, add_zero] at h0
      rw [he₁10, he₁11, mul_zero, mul_zero, add_zero] at h1
      rw [h2, h0, h1, add_zero, add_zero] at hjac
      conv_lhs => rw [hw_decomp (alg.β e₀ e₁)]
      rw [hjac, zero_smul, zero_add]
    let p₂ : ZMod p := μ₂ (alg.β e₀ e₁)
    let e₀' : V := e₀ + p₂ • u₀.1
    let K₀ : Submodule (ZMod p) V := (LinearMap.ker ℓK).map K.subtype
    let T₀ : Submodule (ZMod p) V := Submodule.span (ZMod p) {e₀', e₁}
    let S₀ : Submodule (ZMod p) V := Submodule.span (ZMod p) {e₂, u₀.1} ⊔ K₀
    have hβ0'1 : alg.β e₀' e₁ = 0 := by
      dsimp only [e₀']
      rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, alg.β_skew u₀.1 e₁,
        hβ1u0, hβ01_u2, smul_neg, add_neg_cancel]
    have hcompl : IsCompl T₀ S₀ := by
      refine ⟨?_, ?_⟩
      · rw [Submodule.disjoint_def]
        intro v hvT hvS
        rw [Submodule.mem_span_pair] at hvT
        obtain ⟨x0, x1, rfl⟩ := hvT
        obtain ⟨s, hs, k0, hk0, heq⟩ := Submodule.mem_sup.mp hvS
        rw [Submodule.mem_span_pair] at hs
        obtain ⟨x2, y0, rfl⟩ := hs
        obtain ⟨⟨k, hkK⟩, _, rfl⟩ := Submodule.mem_map.mp hk0
        have hm : x0 • e₀ + x1 • e₁ + (-x2) • e₂ ∈ K := by
          have h1 : x0 • e₀ + x1 • e₁ + (-x2) • e₂ =
              (y0 - x0 * p₂) • u₀.1 + k := by
            have h' : x0 • (e₀ + p₂ • u₀.1) + x1 • e₁ =
                (x2 • e₂ + y0 • u₀.1) + k := heq.symm
            rw [smul_add, smul_smul] at h'
            rw [neg_smul, sub_smul]
            calc x0 • e₀ + x1 • e₁ + -(x2 • e₂)
                = (x0 • e₀ + (x0 * p₂) • u₀.1 + x1 • e₁) -
                    x2 • e₂ - (x0 * p₂) • u₀.1 := by abel
              _ = ((x2 • e₂ + y0 • u₀.1) + k) -
                    x2 • e₂ - (x0 * p₂) • u₀.1 := by rw [h']
              _ = (y0 • u₀.1 - (x0 * p₂) • u₀.1) + k := by abel
          rw [h1]; exact K.add_mem (K.smul_mem _ u₀.2) hkK
        obtain ⟨rfl, rfl, _⟩ := hind_e x0 x1 (-x2) hm
        simp
      · rw [codisjoint_iff, eq_top_iff]
        intro v _
        have hv : v ∈ E3 ⊔ K := by rw [hE3_compl.codisjoint.eq_top]; trivial
        obtain ⟨e, he, k, hk, rfl⟩ := Submodule.mem_sup.mp hv
        rw [Submodule.mem_span_insert] at he
        obtain ⟨x0, v', hv', rfl⟩ := he
        rw [Submodule.mem_span_pair] at hv'
        obtain ⟨x1, x2, rfl⟩ := hv'
        let k' : K := ⟨k, hk⟩ - ℓK ⟨k, hk⟩ • u₀
        have hk'_ker : k' ∈ LinearMap.ker ℓK := by
          rw [LinearMap.mem_ker, map_sub, map_smul, hu₀, smul_eq_mul, mul_one, sub_self]
        have hk_eq : k = ℓK ⟨k, hk⟩ • u₀.1 + k'.1 := by
          change k = ℓK ⟨k, hk⟩ • u₀.1 + (k - ℓK ⟨k, hk⟩ • u₀.1); abel
        have hv_eq : (x0 • e₀ + (x1 • e₁ + x2 • e₂)) + k =
            (x0 • e₀' + x1 • e₁) +
              ((x2 • e₂ + (ℓK ⟨k, hk⟩ - x0 * p₂) • u₀.1) + k'.1) := by
          conv_lhs => rw [hk_eq]
          dsimp only [e₀']; rw [smul_add, sub_smul, smul_smul]; abel
        rw [hv_eq]
        exact Submodule.add_mem_sup
          (Submodule.mem_span_pair.mpr ⟨x0, x1, rfl⟩)
          (Submodule.add_mem_sup (Submodule.mem_span_pair.mpr ⟨x2, _, rfl⟩)
            (Submodule.mem_map_of_mem hk'_ker))
    refine ⟨T₀, S₀, hcompl, fun a ha b hb => ?_, fun a ha b hb => ?_⟩
    · rw [Submodule.mem_span_pair] at ha hb
      obtain ⟨x0, x1, rfl⟩ := ha; obtain ⟨y0, y1, rfl⟩ := hb
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, alg.β_self,
        hβ0'1, alg.β_skew e₁ e₀', neg_zero, smul_zero, add_zero]
    · obtain ⟨s₁, hs₁, k₁, hk₁, rfl⟩ := Submodule.mem_sup.mp ha
      obtain ⟨s₂, hs₂, k₂, hk₂, rfl⟩ := Submodule.mem_sup.mp hb
      rw [Submodule.mem_span_pair] at hs₁ hs₂
      obtain ⟨x1, y1, rfl⟩ := hs₁; obtain ⟨x2, y2, rfl⟩ := hs₂
      obtain ⟨⟨k₁', hk₁K⟩, _, rfl⟩ := Submodule.mem_map.mp hk₁
      obtain ⟨⟨k₂', hk₂K⟩, _, rfl⟩ := Submodule.mem_map.mp hk₂
      have he2_u0 : alg.β e₂ u₀.1 = 0 := (hβK_form u₀.1 u₀.2).2.1
      have he2_k1 : alg.β e₂ k₁' = 0 := (hβK_form k₁' hk₁K).2.1
      have he2_k2 : alg.β e₂ k₂' = 0 := (hβK_form k₂' hk₂K).2.1
      have hu0_k1 : alg.β u₀.1 k₁' = 0 := alg.β_actionKer_eq_zero u₀.2 hk₁K
      have hu0_k2 : alg.β u₀.1 k₂' = 0 := alg.β_actionKer_eq_zero u₀.2 hk₂K
      have hk1_k2 : alg.β k₁' k₂' = 0 := alg.β_actionKer_eq_zero hk₁K hk₂K
      have hu0_e2 : alg.β u₀.1 e₂ = 0 := by rw [alg.β_skew, he2_u0, neg_zero]
      have hk1_e2 : alg.β k₁' e₂ = 0 := by rw [alg.β_skew, he2_k1, neg_zero]
      have hk1_u0 : alg.β k₁' u₀.1 = 0 := by rw [alg.β_skew, hu0_k1, neg_zero]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        Submodule.coe_subtype, alg.β_self, he2_u0, he2_k2, hu0_e2, hu0_k2, hk1_e2, hk1_u0,
        hk1_k2, smul_zero, add_zero]

/-- Helper for Lemma 24.2: Case `h = 4`. -/
private theorem exists_full_bilinear_2split_h4 {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W) (hW : Module.finrank (ZMod p) W = 2)
    (hh4 : alg.conjRank = 4) :
    ∃ (T₀ S₀ : Submodule (ZMod p) V), IsCompl T₀ S₀ ∧
      (∀ a ∈ T₀, ∀ b ∈ T₀, alg.β a b = 0) ∧
      (∀ a ∈ S₀, ∀ b ∈ S₀, alg.β a b = 0) := by
  let K := alg.actionKer
  let χ₁ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p := LinearMap.fst (ZMod p) (ZMod p) (ZMod p)
  let χ₂ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p := LinearMap.snd (ZMod p) (ZMod p) (ZMod p)
  let K₁ := alg.funcKer χ₁
  let K₂ := alg.funcKer χ₂
  have hK₁_K₂ : K₁ ⊓ K₂ = K := by
    ext v; simp only [Submodule.mem_inf, K₁, K₂, alg.mem_funcKer_iff, K, AbsorbAlg.actionKer,
      LinearMap.mem_ker]
    constructor
    · rintro ⟨h1, h2⟩; exact LinearMap.ext fun w => Prod.ext (h1 w) (h2 w)
    · intro h; rw [h]; exact ⟨fun _ => rfl, fun _ => rfl⟩
  have htop : LinearMap.range alg.Γ = ⊤ := Submodule.eq_top_of_finrank_eq (by
    change alg.conjRank = Module.finrank (ZMod p) (W →ₗ[ZMod p] (ZMod p × ZMod p))
    rw [hh4, finrank_linearMap_eq, hW, Module.finrank_prod, Module.finrank_self])
  have hK₁_rk : alg.funcRank χ₁ = 2 := by
    have hsurj : Function.Surjective
        ((LinearMap.llcomp (ZMod p) W (ZMod p × ZMod p) (ZMod p) χ₁).comp
          alg.Γ) := fun ℓ => by
      let X : W →ₗ[ZMod p] (ZMod p × ZMod p) := ℓ.prod 0
      obtain ⟨v, hv⟩ := (LinearMap.range_eq_top.mp htop) X
      exact ⟨v, LinearMap.ext fun w => by change (alg.Γ v w).1 = ℓ w; rw [hv]; rfl⟩
    change Module.finrank (ZMod p) (LinearMap.range _) = 2
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_linearMap_eq, hW,
      Module.finrank_self, mul_one]
  have hK₂_rk : alg.funcRank χ₂ = 2 := by
    have hsurj : Function.Surjective
        ((LinearMap.llcomp (ZMod p) W (ZMod p × ZMod p) (ZMod p) χ₂).comp
          alg.Γ) := fun ℓ => by
      let X : W →ₗ[ZMod p] (ZMod p × ZMod p) := (0 : W →ₗ[ZMod p] ZMod p).prod ℓ
      obtain ⟨v, hv⟩ := (LinearMap.range_eq_top.mp htop) X
      exact ⟨v, LinearMap.ext fun w => by change (alg.Γ v w).2 = ℓ w; rw [hv]; rfl⟩
    change Module.finrank (ZMod p) (LinearMap.range _) = 2
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_linearMap_eq, hW,
      Module.finrank_self, mul_one]
  obtain ⟨T_sub, hT_compl⟩ := Submodule.exists_isCompl (K.comap K₂.subtype)
  let T₀ : Submodule (ZMod p) V := T_sub.map K₂.subtype
  have hdisj : Disjoint T₀ K₁ := by
    rw [Submodule.disjoint_def]
    intro v hvT hv1
    obtain ⟨⟨v', hv'⟩, hv_sub, rfl⟩ := Submodule.mem_map.mp hvT
    have hvK : v' ∈ K := hK₁_K₂ ▸ ⟨hv1, hv'⟩
    have hmem : (⟨v', hv'⟩ : K₂) ∈ K.comap K₂.subtype ⊓ T_sub := ⟨hvK, hv_sub⟩
    rw [hT_compl.disjoint.eq_bot] at hmem
    exact congrArg Subtype.val ((Submodule.mem_bot _).mp hmem)
  have hcodisj : Codisjoint T₀ K₁ := by
    rw [codisjoint_iff, eq_top_iff]
    intro v _
    let X₂ : W →ₗ[ZMod p] (ZMod p × ZMod p) :=
      (0 : W →ₗ[ZMod p] ZMod p).prod (χ₂.comp (alg.Γ v))
    obtain ⟨v₁, hv₁⟩ := (LinearMap.range_eq_top.mp htop) X₂
    have hv₁_K₁ : v₁ ∈ K₁ := (alg.mem_funcKer_iff χ₁ v₁).mpr fun w => by
      change (alg.Γ v₁ w).1 = 0; rw [hv₁]; rfl
    have hv₂_K₂ : v - v₁ ∈ K₂ := (alg.mem_funcKer_iff χ₂ (v - v₁)).mpr fun w => by
      change (alg.Γ (v - v₁) w).2 = 0
      rw [map_sub, LinearMap.sub_apply, Prod.snd_sub, hv₁]
      exact sub_self _
    have hv₂_sup : (⟨v - v₁, hv₂_K₂⟩ : K₂) ∈ K.comap K₂.subtype ⊔ T_sub := by
      rw [hT_compl.codisjoint.eq_top]; trivial
    obtain ⟨⟨k, _⟩, hkK, ⟨t, _⟩, ht_sub, hkt⟩ := Submodule.mem_sup.mp hv₂_sup
    have hkt_val : k + t = v - v₁ := congrArg Subtype.val hkt
    have hv_eq : v = t + (k + v₁) := by
      calc v = (v - v₁) + v₁ := by abel
        _ = (k + t) + v₁ := by rw [← hkt_val]
        _ = t + (k + v₁) := by abel
    have hk_K₁ : k ∈ K₁ := (hK₁_K₂ ▸ hkK).1
    rw [hv_eq]
    exact Submodule.add_mem_sup (Submodule.mem_map_of_mem ht_sub)
      (K₁.add_mem hk_K₁ hv₁_K₁)
  refine ⟨T₀, K₁, ⟨hdisj, hcodisj⟩, fun a ha b hb => ?_, fun a ha b hb => ?_⟩
  · obtain ⟨a', _, rfl⟩ := Submodule.mem_map.mp ha
    obtain ⟨b', _, rfl⟩ := Submodule.mem_map.mp hb
    exact alg.β_funcKer_eq_zero_of_funcRank_eq_finrank χ₂ (hK₂_rk.trans hW.symm) a'.2 b'.2
  · exact alg.β_funcKer_eq_zero_of_funcRank_eq_finrank χ₁ (hK₁_rk.trans hW.symm) ha hb

/-- **Lemma 24.2 (Universal Full Bilinear 2-Split for `w_eff = 2`, all `p ≥ 2`):**
every reduced `AbsorbAlg` with `dim W = 2` admits a direct sum decomposition `V = T₀ ⊕ S₀`
with BOTH `β(T₀, T₀) = 0` AND `β(S₀, S₀) = 0`. -/
theorem exists_full_bilinear_2split_of_finrank_two {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W) (hW : Module.finrank (ZMod p) W = 2) :
    ∃ (T₀ S₀ : Submodule (ZMod p) V), IsCompl T₀ S₀ ∧
      (∀ a ∈ T₀, ∀ b ∈ T₀, alg.β a b = 0) ∧
      (∀ a ∈ S₀, ∀ b ∈ S₀, alg.β a b = 0) := by
  let K := alg.actionKer
  obtain ⟨V₀, hV₀_compl'⟩ := Submodule.exists_isCompl K
  have hV₀_compl : IsCompl V₀ K := hV₀_compl'.symm
  have hV₀_dim : Module.finrank (ZMod p) V₀ = alg.conjRank := by
    have h1 := finrank_range_add_ker alg.Γ
    have h2 : Module.finrank (ZMod p) V₀ + Module.finrank (ZMod p) alg.Γ.ker =
        Module.finrank (ZMod p) V := by
      have h := finrank_sup_eq_add_of_disjoint V₀ K hV₀_compl.disjoint
      rw [hV₀_compl.codisjoint.eq_top, finrank_top] at h
      exact h.symm
    change Module.finrank (ZMod p) V₀ = Module.finrank (ZMod p) (LinearMap.range alg.Γ)
    omega
  have hh_pos : 1 ≤ alg.conjRank := by
    by_contra hlt
    have h0 : alg.conjRank = 0 := by omega
    have hbot : LinearMap.range alg.Γ = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hall : ∀ v w, alg.Γ v w = 0 := fun v w => by
      have hm : alg.Γ v ∈ (⊥ : Submodule (ZMod p) _) :=
        hbot ▸ LinearMap.mem_range_self alg.Γ v
      rw [(Submodule.mem_bot _).mp hm]; rfl
    have hspan := alg.Γ_span
    have hsb : Submodule.span (ZMod p) {d : ZMod p × ZMod p | ∃ v w, alg.Γ v w = d} = ⊥ := by
      rw [Submodule.span_eq_bot]; rintro d ⟨v, w, rfl⟩; exact hall v w
    rw [hsb] at hspan
    have h10 : ((1 : ZMod p), (0 : ZMod p)) ∈ (⊥ : Submodule (ZMod p) (ZMod p × ZMod p)) := by
      rw [hspan]; trivial
    exact one_ne_zero (congrArg Prod.fst ((Submodule.mem_bot _).mp h10))
  have hh_le4 : alg.conjRank ≤ 4 := by
    calc alg.conjRank
        ≤ Module.finrank (ZMod p) (W →ₗ[ZMod p] (ZMod p × ZMod p)) := Submodule.finrank_le _
      _ = 4 := by
            rw [finrank_linearMap_eq, hW, Module.finrank_prod, Module.finrank_self]
  have hh_cases : alg.conjRank = 1 ∨ alg.conjRank = 2 ∨
      alg.conjRank = 3 ∨ alg.conjRank = 4 := by omega
  rcases hh_cases with hh1 | hh2 | hh3 | hh4
  · refine ⟨V₀, K, hV₀_compl, fun a ha b hb => ?_,
      fun a ha b hb => alg.β_actionKer_eq_zero ha hb⟩
    let b0 := (Module.finBasis (ZMod p) V₀).reindex (finCongr (hV₀_dim.trans hh1))
    have ha' : a = (b0.repr ⟨a, ha⟩ 0) • (b0 0).1 := by
      have h := congrArg Subtype.val (b0.sum_repr ⟨a, ha⟩).symm
      simpa using h
    have hb' : b = (b0.repr ⟨b, hb⟩ 0) • (b0 0).1 := by
      have h := congrArg Subtype.val (b0.sum_repr ⟨b, hb⟩).symm
      simpa using h
    rw [ha', hb', map_smul alg.β, LinearMap.smul_apply, map_smul, alg.β_self, smul_zero,
      smul_zero]
  · exact exists_full_bilinear_2split_h2 alg hW hV₀_compl (hV₀_dim.trans hh2)
  · let bW := (Module.finBasis (ZMod p) W).reindex (finCongr hW)
    let w₀ := bW 0; let w₁ := bW 1
    let toVec4 : (W →ₗ[ZMod p] (ZMod p × ZMod p)) →ₗ[ZMod p] (Fin 4 → ZMod p) :=
      { toFun := fun X => ![(X w₀).1, (X w₁).1, (X w₀).2, (X w₁).2]
        map_add' := fun X Y => by ext i; fin_cases i <;> rfl
        map_smul' := fun r X => by ext i; fin_cases i <;> rfl }
    have htoVec4_inj : Function.Injective toVec4 := by
      rw [injective_iff_map_eq_zero]
      intro X hX
      apply bW.ext; intro i; fin_cases i
      · exact Prod.ext (congrFun hX 0) (congrFun hX 2)
      · exact Prod.ext (congrFun hX 1) (congrFun hX 3)
    let R3 : Submodule (ZMod p) (Fin 4 → ZMod p) := LinearMap.range (toVec4.comp alg.Γ)
    have hR3_dim : Module.finrank (ZMod p) R3 = 3 := by
      rw [show R3 = (LinearMap.range alg.Γ).map toVec4 from LinearMap.range_comp _ _,
        finrank_map_eq_of_inj htoVec4_inj]; exact hh3
    have hex_a : ∃ a : Fin 4 → ZMod p, a ≠ 0 ∧ ∀ v : V,
        a 0 * (alg.Γ v w₀).1 + a 1 * (alg.Γ v w₁).1 +
        a 2 * (alg.Γ v w₀).2 + a 3 * (alg.Γ v w₁).2 = 0 := by
      let ev4 : (Fin 4 → ZMod p) →ₗ[ZMod p] (R3 →ₗ[ZMod p] ZMod p) :=
        { toFun := fun a =>
            { toFun := fun x => ∑ i : Fin 4, a i * x.1 i
              map_add' := fun x y => by simp only [Submodule.coe_add, Pi.add_apply, mul_add,
                Finset.sum_add_distrib]
              map_smul' := fun r x => by
                simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
                  RingHom.id_apply, Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ => by ring }
          map_add' := fun a₁ a₂ => LinearMap.ext fun x => by
            simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
              add_mul, Finset.sum_add_distrib]
          map_smul' := fun r a => LinearMap.ext fun x => by
            simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
              smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring }
      have hker_pos : 0 < Module.finrank (ZMod p) (LinearMap.ker ev4) := by
        have h1 := finrank_range_add_ker ev4
        have h2 : Module.finrank (ZMod p) (LinearMap.range ev4) ≤ 3 :=
          (Submodule.finrank_le _).trans (by
            rw [finrank_linearMap_eq, hR3_dim, Module.finrank_self, mul_one])
        have h3 : Module.finrank (ZMod p) (Fin 4 → ZMod p) = 4 := by simp
        omega
      have hex : ∃ a : Fin 4 → ZMod p, a ≠ 0 ∧ ev4 a = 0 := by
        by_contra hall; push Not at hall
        have hbot : LinearMap.ker ev4 = ⊥ := eq_bot_iff.mpr fun a ha => by
          by_contra hne; exact hall a hne (LinearMap.mem_ker.mp ha)
        rw [hbot, finrank_bot] at hker_pos; omega
      obtain ⟨a, ha_ne, ha0⟩ := hex
      refine ⟨a, ha_ne, fun v => ?_⟩
      have hv := LinearMap.congr_fun ha0 ⟨toVec4 (alg.Γ v), ⟨v, rfl⟩⟩
      simpa [ev4, toVec4, Fin.sum_univ_four] using hv
    obtain ⟨a, ha_ne, ha_eq⟩ := hex_a
    have hR3_eq_ker : ∀ x : Fin 4 → ZMod p,
        a 0 * x 0 + a 1 * x 1 + a 2 * x 2 + a 3 * x 3 = 0 →
        ∃ v : V, (alg.Γ v w₀).1 = x 0 ∧ (alg.Γ v w₁).1 = x 1 ∧
          (alg.Γ v w₀).2 = x 2 ∧ (alg.Γ v w₁).2 = x 3 := by
      let L_a : (Fin 4 → ZMod p) →ₗ[ZMod p] ZMod p :=
        { toFun := fun x => a 0 * x 0 + a 1 * x 1 + a 2 * x 2 + a 3 * x 3
          map_add' := fun x y => by simp only [Pi.add_apply]; ring
          map_smul' := fun r x => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      have hL_ne : L_a ≠ 0 := fun h0 => ha_ne (funext fun i => by
        have hi := LinearMap.congr_fun h0 (Pi.single i 1)
        fin_cases i <;> simp [L_a] at hi <;> exact hi)
      have hker_dim : Module.finrank (ZMod p) (LinearMap.ker L_a) = 3 := by
        have h1 := finrank_range_add_ker L_a
        have hrg : Module.finrank (ZMod p) (LinearMap.range L_a) = 1 := by
          have hle : Module.finrank (ZMod p) (LinearMap.range L_a) ≤ 1 :=
            (Submodule.finrank_le _).trans (by rw [Module.finrank_self])
          have hpos : 0 < Module.finrank (ZMod p) (LinearMap.range L_a) := by
            by_contra h0
            have hb : LinearMap.range L_a = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
            exact hL_ne (LinearMap.ext fun x => (Submodule.mem_bot _).mp
              (hb ▸ LinearMap.mem_range_self L_a x))
          omega
        have h4 : Module.finrank (ZMod p) (Fin 4 → ZMod p) = 4 := by simp
        omega
      have hle : R3 ≤ LinearMap.ker L_a := by rintro _ ⟨v, rfl⟩; exact ha_eq v
      have heq : R3 = LinearMap.ker L_a :=
        Submodule.eq_of_le_of_finrank_eq hle (by rw [hR3_dim, hker_dim])
      intro x hx
      obtain ⟨v, hv⟩ : x ∈ R3 := heq ▸ LinearMap.mem_ker.mpr hx
      exact ⟨v, congrFun hv 0, congrFun hv 1, congrFun hv 2, congrFun hv 3⟩
    by_cases hdet : a 0 * a 3 - a 1 * a 2 ≠ 0
    · exact exists_full_bilinear_2split_h3_rank2 alg hW hh3 hV₀_compl (hV₀_dim.trans hh3)
        bW a hR3_eq_ker hdet
    · exact exists_full_bilinear_2split_h3_rank1 alg hW hh3 hV₀_compl (hV₀_dim.trans hh3)
        bW a ha_ne hR3_eq_ker (not_ne_iff.mp hdet)
  · exact exists_full_bilinear_2split_h4 alg hW hh4

/-- Corollary (Theorem N4 `w_eff = 2` in Branch 1): every `AbsorbAlg` with `dim W = 2` has a
full 2-split (`c = 2`), giving `|X × V^m| ≤ p ^ 4 * #{evalAbsorb = 0}`. -/
theorem absorbAlg_density_of_finrank_two {p : ℕ} [Fact p.Prime] {V W X : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    [AddCommGroup X] [Module (ZMod p) X] [Finite X]
    (alg : AbsorbAlg p V W) (hW : Module.finrank (ZMod p) W = 2)
    (α : X →ₗ[ZMod p] (ZMod p × ZMod p)) (ι : X →ₗ[ZMod p] W)
    {m : ℕ} (b : Fin m → ZMod p) (c : Fin m → Fin m → Fin m → ZMod p) :
    Nat.card (X × (Fin m → V)) ≤ p ^ 4 *
      Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} := by
  obtain ⟨T₀, S₀, hcompl, hT, hS⟩ := exists_full_bilinear_2split_of_finrank_two alg hW
  exact absorbAlg_density_of_partial_split alg
    ⟨T₀, S₀, hcompl, fun a ha b hb c _ => by rw [hT a ha b hb, map_zero],
      Or.inr (Or.inr ⟨rfl, fun a ha b hb c _ => by rw [hS a ha b hb, map_zero]⟩)⟩
    α ι b c

end Lemma24_2

end AmitClass3Rank2
