/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.NoncyclicAbsorbH4Gen
public import AmitClass3Rank2.NoncyclicAbsorbSetup
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `h = 3`, Part (B): `β(V, K) ≠ 0` (all primes `p ≥ 2`)

Closes the `β(V, K) ≠ 0` branch of `absorbAlg_density_of_conjRank_three` (`dim W = 3`, `h = 3`,
`∀ χ ≠ 0, d(χ) ≥ 2`) for every prime `p ≥ 2`:

* **Subcase B1 (`∃ χ₀ ≠ 0, funcRank χ₀ = 2`, Lemmas B1–B4):** Kronecker-free, coordinate-free
  construction of `PartialSplit alg 1`, classified by `finrank U_K ∈ {1, 2, 3}` where
  `U_K = span(β(V, K)) ⊔ W₀`.
* **Subcase B2 (`∀ χ ≠ 0, funcRank χ = 3`, Lemmas B5–B8):** field model `K₃ = AdjoinRoot f`
  for an irreducible cubic `f`, the `M_o` linearity theorem `b x = b 1 * x`, finite-field
  quadratic Schwartz-Zippel, and `(Z, λ)` double counting.
* **Assembly (Theorem B9):** `absorbAlg_density_of_conjRank_three_betaK_ne_zero`.
-/

public section

namespace AmitClass3Rank2

section PartBHelpers

private theorem finrank_range_add_ker_h3b {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) :
    Module.finrank K (LinearMap.range f) + Module.finrank K (LinearMap.ker f) =
      Module.finrank K V := by
  rw [← LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange f)]
  exact Submodule.finrank_quotient_add_finrank (LinearMap.ker f)

private theorem finrank_linearMap_eq_h3b {K V W : Type*} [Field K]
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

private theorem span_singleton_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {v : V} {S : Submodule K V} (hv : v ∈ S) : Submodule.span K {v} ≤ S :=
  Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)

private theorem finrank_pos_of_ne_bot {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    {S : Submodule K V} (h : S ≠ ⊥) : 0 < Module.finrank K S := by
  by_contra h0; push Not at h0
  exact h (Submodule.finrank_eq_zero.mp (Nat.le_zero.mp h0))

private theorem exists_ne_zero_of_finrank_pos {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    {S : Submodule K V} (h : 0 < Module.finrank K S) : ∃ v ∈ S, v ≠ 0 := by
  have hne : S ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at h; omega
  exact Submodule.exists_mem_ne_zero_of_ne_bot hne

private theorem exists_mem_not_mem_of_lt_finrank {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    {A B : Submodule K V} (hlt : Module.finrank K A < Module.finrank K B) :
    ∃ v ∈ B, v ∉ A := by
  by_contra hall
  push Not at hall
  have hle' : B ≤ A := fun v hv => hall v hv
  have hfin := Submodule.finrank_mono hle'
  omega

private theorem sup_span_singleton_finrank_eq {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    {S : Submodule K V} {v : V} (hv : v ∉ S) :
    Module.finrank K (Submodule.span K {v} ⊔ S : Submodule K V) = Module.finrank K S + 1 := by
  have hv0 : v ≠ 0 := fun h => hv (h ▸ S.zero_mem)
  have hdisj : Disjoint (Submodule.span K {v}) S := by
    rw [Submodule.disjoint_def]
    intro x hx1 hx2
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx1
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      have hvS : v ∈ S := by
        have := S.smul_mem c⁻¹ hx2
        rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
      exact hv hvS
  have hsi := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K {v}) S
  rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hv0] at hsi
  omega

private theorem exists_two_gens_sup_eq {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    {N M : Submodule K V} (hle : N ≤ M)
    (hdim : Module.finrank K M = Module.finrank K N + 2) :
    ∃ e₁ e₂ : V, e₁ ∈ M ∧ e₂ ∈ M ∧ Submodule.span K {e₁, e₂} ⊔ N = M := by
  obtain ⟨e₁, he₁M, he₁N⟩ := exists_mem_not_mem_of_lt_finrank (A := N) (B := M) (by omega)
  let M₁ : Submodule K V := Submodule.span K {e₁} ⊔ N
  have hM₁_le : M₁ ≤ M := sup_le (span_singleton_le he₁M) hle
  have hM₁_dim : Module.finrank K M₁ = Module.finrank K N + 1 :=
    sup_span_singleton_finrank_eq he₁N
  obtain ⟨e₂, he₂M, he₂M₁⟩ := exists_mem_not_mem_of_lt_finrank (A := M₁) (B := M) (by omega)
  have hM₂_le : Submodule.span K {e₂} ⊔ M₁ ≤ M :=
    sup_le (span_singleton_le he₂M) hM₁_le
  have hM₂_dim : Module.finrank K (Submodule.span K {e₂} ⊔ M₁ : Submodule K V) =
      Module.finrank K M := by
    rw [sup_span_singleton_finrank_eq he₂M₁, hM₁_dim, hdim]
  have heq := Submodule.eq_of_le_of_finrank_eq hM₂_le hM₂_dim
  refine ⟨e₁, e₂, he₁M, he₂M, ?_⟩
  rw [← heq]
  have hpair : Submodule.span K ({e₁, e₂} : Set V) =
      Submodule.span K {e₂} ⊔ Submodule.span K {e₁} := by
    rw [← Submodule.span_union, Set.singleton_union, Set.pair_comm]
  rw [hpair, sup_assoc]

private theorem span_triple_shift_K {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {N : Submodule K V} {a b c u₁ u₂ : V} (hu₁ : u₁ ∈ N) (hu₂ : u₂ ∈ N)
    (h : Submodule.span K {a, b, c} ⊔ N = ⊤) :
    Submodule.span K {a + u₁, b + u₂, c} ⊔ N = ⊤ := by
  rw [eq_top_iff, ← h]
  refine sup_le (Submodule.span_le.mpr ?_) le_sup_right
  rintro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · have h1 : x + u₁ ∈ Submodule.span K ({x + u₁, b + u₂, c} : Set V) ⊔ N :=
      Submodule.mem_sup_left (Submodule.subset_span (by simp))
    simpa using (Submodule.span K ({x + u₁, b + u₂, c} : Set V) ⊔ N).sub_mem h1
      (Submodule.mem_sup_right hu₁)
  · have h1 : x + u₂ ∈ Submodule.span K ({a + u₁, x + u₂, c} : Set V) ⊔ N :=
      Submodule.mem_sup_left (Submodule.subset_span (by simp))
    simpa using (Submodule.span K ({a + u₁, x + u₂, c} : Set V) ⊔ N).sub_mem h1
      (Submodule.mem_sup_right hu₂)
  · exact Submodule.mem_sup_left (Submodule.subset_span (by simp))

private theorem isCompl_of_triple_sup_actionKer {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W]
    (alg : AbsorbAlg p V W) (hh3 : alg.conjRank = 3) {a b c : V}
    (hspan : Submodule.span (ZMod p) {a, b, c} ⊔ alg.actionKer = ⊤) :
    IsCompl (Submodule.span (ZMod p) (Set.range ![a, b]))
      (Submodule.span (ZMod p) (Set.range ![c]) ⊔ alg.actionKer) := by
  set A := Submodule.span (ZMod p) (Set.range ![a, b])
  set C := Submodule.span (ZMod p) (Set.range ![c])
  have hsup : A ⊔ (C ⊔ alg.actionKer) = ⊤ := by
    rw [eq_top_iff, ← hspan]
    refine sup_le (Submodule.span_le.mpr ?_) (le_sup_right.trans le_sup_right)
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨(0 : Fin 2), rfl⟩)
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨(1 : Fin 2), rfl⟩)
    · exact Submodule.mem_sup_right
        (Submodule.mem_sup_left (Submodule.subset_span ⟨(0 : Fin 1), rfl⟩))
  have hV := finrank_range_add_ker_h3b alg.Γ
  change alg.conjRank + Module.finrank (ZMod p) alg.actionKer = Module.finrank (ZMod p) V at hV
  have hA : Module.finrank (ZMod p) A ≤ 2 :=
    (finrank_range_le_card (R := ZMod p) ![a, b]).trans (by simp)
  have hC : Module.finrank (ZMod p) C ≤ 1 :=
    (finrank_range_le_card (R := ZMod p) ![c]).trans (by simp)
  have hCK := Submodule.finrank_add_le_finrank_add_finrank C alg.actionKer
  have hsi := Submodule.finrank_sup_add_finrank_inf_eq A (C ⊔ alg.actionKer)
  have htop : Module.finrank (ZMod p) (A ⊔ (C ⊔ alg.actionKer) : Submodule (ZMod p) V) =
      Module.finrank (ZMod p) V := by
    rw [hsup, finrank_top]
  have hinf : Module.finrank (ZMod p) (A ⊓ (C ⊔ alg.actionKer) : Submodule (ZMod p) V) = 0 := by
    omega
  exact ⟨disjoint_iff.mpr (Submodule.finrank_eq_zero.mp hinf), codisjoint_iff.mpr hsup⟩

private theorem partialSplit_h3_of_triple_S {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W]
    (alg : AbsorbAlg p V W) (hh3 : alg.conjRank = 3)
    {t₀ t₁ s₀ : V} (hspan : Submodule.span (ZMod p) {t₀, t₁, s₀} ⊔ alg.actionKer = ⊤)
    (hT0 : alg.Γ t₀ (alg.β t₀ t₁) = 0) (hT1 : alg.Γ t₁ (alg.β t₀ t₁) = 0)
    (χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p) (hχ : χ ≠ 0)
    (hSK : ∀ u ∈ alg.actionKer, χ (alg.Γ s₀ (alg.β s₀ u)) = 0) :
    PartialSplit alg 1 := by
  refine ⟨_, _, isCompl_of_triple_sup_actionKer alg hh3 hspan,
    trilin_eq_zero_span_range alg LinearMap.id ![t₀, t₁] ?_,
    Or.inr (Or.inl ⟨rfl, χ, hχ, trilin_eq_zero_span_range_sup alg χ ![s₀] ?_ ?_⟩)⟩
  · intro i j hij l
    fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · fin_cases l <;> simpa using ‹_›
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)
  · intro i j hij
    fin_cases i; fin_cases j; exact absurd hij (lt_irrefl _)
  · intro i l u hu
    fin_cases i; fin_cases l; exact hSK u hu

private theorem partialSplit_h3_of_triple_T {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W]
    (alg : AbsorbAlg p V W) (hh3 : alg.conjRank = 3)
    {t₀ s₀ s₁ : V} (hspan : Submodule.span (ZMod p) {s₀, s₁, t₀} ⊔ alg.actionKer = ⊤)
    (hTK : ∀ u ∈ alg.actionKer, alg.Γ t₀ (alg.β t₀ u) = 0)
    (χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p) (hχ : χ ≠ 0)
    (hS0 : χ (alg.Γ s₀ (alg.β s₀ s₁)) = 0) (hS1 : χ (alg.Γ s₁ (alg.β s₀ s₁)) = 0) :
    PartialSplit alg 1 := by
  refine ⟨_, _, (isCompl_of_triple_sup_actionKer alg hh3 hspan).symm,
    trilin_eq_zero_span_range_sup alg LinearMap.id ![t₀] ?_ ?_,
    Or.inr (Or.inl ⟨rfl, χ, hχ, trilin_eq_zero_span_range alg χ ![s₀, s₁] ?_⟩)⟩
  · intro i j hij
    fin_cases i; fin_cases j; exact absurd hij (lt_irrefl _)
  · intro i l u hu
    fin_cases i; fin_cases l; exact hTK u hu
  · intro i j hij l
    fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · fin_cases l <;> simpa using ‹_›
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)

private theorem exists_killing_chi {p : ℕ} [Fact p.Prime] (d : ZMod p × ZMod p) :
    ∃ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 ∧ χ d = 0 := by
  by_cases hd : d = 0
  · refine ⟨LinearMap.fst (ZMod p) (ZMod p) (ZMod p), fun h0 => ?_, by simp [hd]⟩
    exact one_ne_zero (LinearMap.congr_fun h0 (1, 0))
  · let χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p :=
      { toFun := fun x => d.2 * x.1 - d.1 * x.2
        map_add' := fun _ _ => by simp; ring
        map_smul' := fun _ _ => by simp; ring }
    refine ⟨χ, fun h0 => ?_, by change d.2 * d.1 - d.1 * d.2 = 0; ring⟩
    have h1 : d.2 = 0 := by simpa [χ] using LinearMap.congr_fun h0 (1, 0)
    have h2 : d.1 = 0 := by
      have := LinearMap.congr_fun h0 (0, 1)
      simp only [χ, LinearMap.coe_mk, AddHom.coe_mk, mul_zero, mul_one, zero_sub,
        LinearMap.zero_apply, neg_eq_zero] at this
      exact this
    exact hd (Prod.ext h2 h1)

private theorem finrank_ker_chi_eq_one {p : ℕ} [Fact p.Prime]
    {χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p} (hχ : χ ≠ 0) :
    Module.finrank (ZMod p) (LinearMap.ker χ) = 1 := by
  have hrg_ne : LinearMap.range χ ≠ ⊥ := by
    intro hbot
    apply hχ
    apply LinearMap.ext; intro x
    have hx : χ x ∈ LinearMap.range χ := ⟨x, rfl⟩
    rw [hbot] at hx
    exact (Submodule.mem_bot _).mp hx
  have hrg_pos : 0 < Module.finrank (ZMod p) (LinearMap.range χ) :=
    finrank_pos_of_ne_bot hrg_ne
  have hrg_le : Module.finrank (ZMod p) (LinearMap.range χ) ≤ 1 := by
    simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range χ)
  have h := finrank_range_add_ker_h3b χ
  have h2 : Module.finrank (ZMod p) (ZMod p × ZMod p) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  omega

private theorem basis_two_of_chi_eq_zero_ne_zero {p : ℕ} [Fact p.Prime]
    {χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p} {d₀ d₁ : ZMod p × ZMod p}
    (hd₀ : d₀ ≠ 0) (hχ0 : χ d₀ = 0) (hχ1 : χ d₁ ≠ 0) (y : ZMod p × ZMod p) :
    ∃ α a : ZMod p, y = α • d₁ + a • d₀ := by
  have hχ : χ ≠ 0 := fun h0 => hχ1 (by rw [h0]; rfl)
  have hker_dim : Module.finrank (ZMod p) (LinearMap.ker χ) = 1 := finrank_ker_chi_eq_one hχ
  have hker_eq : Submodule.span (ZMod p) {d₀} = LinearMap.ker χ :=
    Submodule.eq_of_le_of_finrank_eq
      (span_singleton_le (LinearMap.mem_ker.mpr hχ0))
      (by rw [finrank_span_singleton hd₀, hker_dim])
  let α : ZMod p := χ y * (χ d₁)⁻¹
  have hmem : y - α • d₁ ∈ LinearMap.ker χ := by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul]
    dsimp only [α]
    rw [mul_assoc, inv_mul_cancel₀ hχ1, mul_one, sub_self]
  rw [← hker_eq] at hmem
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
  refine ⟨α, a, ?_⟩
  rw [ha]; abel

end PartBHelpers

/-! ### 1. Subcase B1: `∃ χ₀ ≠ 0, alg.funcRank χ₀ = 2` (Lemmas B1–B4) -/

section PartBRank2

/-- **Lemma B1:** When `dim W = 3`, `h = 3`, and `funcRank χ₀ = 2` (`χ₀ ≠ 0`), `funcKer χ₀` is
generated over `actionKer` by a single `v₀ ∉ actionKer`, the common kernel
`W₀ = ⋂_v ker(χ₀ ∘ Γ v)` is 1-dimensional (`span {w₀}`), and `β(v₀, K) ⊆ span {w₀}`. -/
theorem h3_rank2_W0_and_v0 {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W) (hW : Module.finrank (ZMod p) W = 3) (hh3 : alg.conjRank = 3)
    {χ₀ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p} (hrk : alg.funcRank χ₀ = 2) :
    ∃ (v₀ : V) (w₀ : W),
      v₀ ∈ alg.funcKer χ₀ ∧ v₀ ∉ alg.actionKer ∧
      alg.funcKer χ₀ = Submodule.span (ZMod p) {v₀} ⊔ alg.actionKer ∧
      w₀ ≠ 0 ∧
      (⨅ v : V, LinearMap.ker (χ₀.comp (alg.Γ v))) = Submodule.span (ZMod p) {w₀} ∧
      ∀ u ∈ alg.actionKer, alg.β v₀ u ∈ Submodule.span (ZMod p) {w₀} := by
  let Φ : V →ₗ[ZMod p] (W →ₗ[ZMod p] ZMod p) :=
    (LinearMap.llcomp (ZMod p) W (ZMod p × ZMod p) (ZMod p) χ₀).comp alg.Γ
  have hK_le : alg.actionKer ≤ alg.funcKer χ₀ := fun v hv =>
    (alg.mem_funcKer_iff χ₀ v).mpr fun w => by
      rw [LinearMap.mem_ker.mp hv, LinearMap.zero_apply, map_zero]
  have hV_K := finrank_range_add_ker_h3b alg.Γ
  have hV_χ := finrank_range_add_ker_h3b Φ
  change alg.conjRank + Module.finrank (ZMod p) alg.actionKer = Module.finrank (ZMod p) V at hV_K
  change alg.funcRank χ₀ + Module.finrank (ZMod p) (alg.funcKer χ₀) =
    Module.finrank (ZMod p) V at hV_χ
  obtain ⟨v₀, hv₀_mem, hv₀_notK⟩ :=
    exists_mem_not_mem_of_lt_finrank (A := alg.actionKer) (B := alg.funcKer χ₀) (by omega)
  have hKχ_eq : alg.funcKer χ₀ = Submodule.span (ZMod p) {v₀} ⊔ alg.actionKer :=
    (Submodule.eq_of_le_of_finrank_eq
      (sup_le (span_singleton_le hv₀_mem) hK_le)
      (by rw [sup_span_singleton_finrank_eq hv₀_notK]; omega)).symm
  -- Common kernel `W₀ = ⨅ v, ker (χ₀ ∘ Γ v)` via evaluating on two independent generators of `R`.
  let R := LinearMap.range Φ
  have hR_dim : Module.finrank (ZMod p) R = 2 := hrk
  have : Finite (W →ₗ[ZMod p] ZMod p) :=
    Finite.of_injective (fun f : W →ₗ[ZMod p] ZMod p => (f : W → ZMod p)) DFunLike.coe_injective
  obtain ⟨ℓ₀, hℓ₀_R, hℓ₀_ne⟩ := exists_ne_zero_of_finrank_pos
    (by omega : 0 < Module.finrank (ZMod p) R)
  obtain ⟨ℓ₁, hℓ₁_R, hℓ₁_not⟩ := exists_mem_not_mem_of_lt_finrank
    (A := Submodule.span (ZMod p) {ℓ₀}) (B := R)
    (by rw [finrank_span_singleton hℓ₀_ne, hR_dim]; omega)
  have hR_eq : Submodule.span (ZMod p) {ℓ₁} ⊔ Submodule.span (ZMod p) {ℓ₀} = R :=
    Submodule.eq_of_le_of_finrank_eq
      (sup_le (span_singleton_le hℓ₁_R) (span_singleton_le hℓ₀_R))
      (by rw [sup_span_singleton_finrank_eq hℓ₁_not, finrank_span_singleton hℓ₀_ne, hR_dim])
  let ev2 : W →ₗ[ZMod p] (ZMod p × ZMod p) := ℓ₀.prod ℓ₁
  have hker_ev2 : LinearMap.ker ev2 = ⨅ v : V, LinearMap.ker (χ₀.comp (alg.Γ v)) := by
    ext w
    simp only [LinearMap.mem_ker, Submodule.mem_iInf, LinearMap.comp_apply]
    constructor
    · intro hw v
      have hvR : Φ v ∈ Submodule.span (ZMod p) {ℓ₁} ⊔ Submodule.span (ZMod p) {ℓ₀} :=
        hR_eq.symm ▸ ⟨v, rfl⟩
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hvR
      obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp ha
      obtain ⟨c₀, rfl⟩ := Submodule.mem_span_singleton.mp hb
      have h0 : ℓ₀ w = 0 := congrArg Prod.fst hw
      have h1 : ℓ₁ w = 0 := congrArg Prod.snd hw
      change (Φ v) w = 0
      rw [← hab, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        smul_eq_mul, smul_eq_mul, h0, h1, mul_zero, mul_zero, add_zero]
    · intro hw
      obtain ⟨v1, hv1⟩ := hℓ₀_R
      obtain ⟨v2, hv2⟩ := hℓ₁_R
      apply Prod.ext
      · change ℓ₀ w = 0; rw [← hv1]; exact hw v1
      · change ℓ₁ w = 0; rw [← hv2]; exact hw v2
  have hev2_surj : LinearMap.range ev2 = ⊤ := by
    by_contra hne
    have hlt : Module.finrank (ZMod p) (LinearMap.range ev2) < 2 := by
      have hle := Submodule.finrank_le (LinearMap.range ev2)
      rw [Module.finrank_prod, Module.finrank_self] at hle
      have hneq : Module.finrank (ZMod p) (LinearMap.range ev2) ≠ 2 := fun heq =>
        hne (Submodule.eq_top_of_finrank_eq
          (by rw [heq, Module.finrank_prod, Module.finrank_self]))
      omega
    have hex_kill : ∃ c0 c1 : ZMod p, (c0 ≠ 0 ∨ c1 ≠ 0) ∧
        ∀ w : W, c0 * ℓ₀ w + c1 * ℓ₁ w = 0 := by
      by_cases hbot : LinearMap.range ev2 = ⊥
      · refine ⟨1, 0, Or.inl one_ne_zero, fun w => ?_⟩
        have hw' : ev2 w ∈ LinearMap.range ev2 := ⟨w, rfl⟩
        rw [hbot] at hw'
        have h0 : ℓ₀ w = 0 := congrArg Prod.fst ((Submodule.mem_bot _).mp hw')
        simp [h0]
      · obtain ⟨d, hd_mem, hd_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        have hrg_eq : Submodule.span (ZMod p) {d} = LinearMap.range ev2 :=
          Submodule.eq_of_le_of_finrank_eq (span_singleton_le hd_mem)
            (by
              rw [finrank_span_singleton hd_ne]
              have hpos : 0 < Module.finrank (ZMod p) (LinearMap.range ev2) :=
                finrank_pos_of_ne_bot hbot
              omega)
        refine ⟨d.2, -d.1, ?_, fun w => ?_⟩
        · by_contra h0; push Not at h0
          exact hd_ne (Prod.ext (neg_eq_zero.mp h0.2) h0.1)
        · have hw : ev2 w ∈ Submodule.span (ZMod p) {d} := hrg_eq ▸ ⟨w, rfl⟩
          obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hw
          have h1 : ℓ₀ w = t * d.1 := (congrArg Prod.fst ht).symm
          have h2 : ℓ₁ w = t * d.2 := (congrArg Prod.snd ht).symm
          rw [h1, h2]; ring
    obtain ⟨c0, c1, hc_ne, hkill⟩ := hex_kill
    have hlin : c0 • ℓ₀ + c1 • ℓ₁ = 0 := LinearMap.ext fun w => by
      simpa [smul_eq_mul] using hkill w
    by_cases hc1 : c1 = 0
    · have hc0 : c0 ≠ 0 := hc_ne.resolve_right (not_not.mpr hc1)
      rw [hc1, zero_smul, add_zero] at hlin
      exact hℓ₀_ne ((smul_eq_zero.mp hlin).resolve_left hc0)
    · apply hℓ₁_not
      have hℓ₁_eq : ℓ₁ = (-(c1⁻¹ * c0)) • ℓ₀ := by
        have h1 : c1 • ℓ₁ = -(c0 • ℓ₀) := eq_neg_of_add_eq_zero_right hlin
        calc ℓ₁ = c1⁻¹ • (c1 • ℓ₁) := by rw [smul_smul, inv_mul_cancel₀ hc1, one_smul]
          _ = c1⁻¹ • (-(c0 • ℓ₀)) := by rw [h1]
          _ = (-(c1⁻¹ * c0)) • ℓ₀ := by rw [smul_neg, smul_smul, ← neg_smul]
      rw [hℓ₁_eq]; exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
  let W₀ : Submodule (ZMod p) W := ⨅ v : V, LinearMap.ker (χ₀.comp (alg.Γ v))
  have hW₀_dim : Module.finrank (ZMod p) W₀ = 1 := by
    have h := finrank_range_add_ker_h3b ev2
    rw [hev2_surj, finrank_top, Module.finrank_prod, Module.finrank_self, hker_ev2, hW] at h
    change 2 + Module.finrank (ZMod p) W₀ = 3 at h
    omega
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := exists_ne_zero_of_finrank_pos (by omega :
    0 < Module.finrank (ZMod p) W₀)
  have hW₀_eq : W₀ = Submodule.span (ZMod p) {w₀} :=
    (Submodule.eq_of_le_of_finrank_eq (span_singleton_le hw₀_mem)
      (by rw [finrank_span_singleton hw₀_ne, hW₀_dim])).symm
  refine ⟨v₀, w₀, hv₀_mem, hv₀_notK, hKχ_eq, hw₀_ne, hW₀_eq, fun u hu => ?_⟩
  rw [← hW₀_eq, Submodule.mem_iInf]
  intro v
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Γ_β_actionKer_swap alg hu v₀ v]
  exact (alg.mem_funcKer_iff χ₀ v₀).mp hv₀_mem (alg.β v u)

/-- **Lemma B2:** For `w₀ ≠ 0` killed by all `χ₀ ∘ Γ v` (`χ₀ ≠ 0`), the hyperplane
`H₀ = ker(Γ.flip w₀)` contains `actionKer` and has codimension `1` in `V`. -/
theorem h3_rank2_H0 {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W) {χ₀ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p} (hχ₀ : χ₀ ≠ 0)
    {w₀ : W} (hw₀ : w₀ ≠ 0) (hW₀ : ∀ v : V, χ₀ (alg.Γ v w₀) = 0) :
    let H₀ : Submodule (ZMod p) V := LinearMap.ker (alg.Γ.flip w₀)
    alg.actionKer ≤ H₀ ∧ Module.finrank (ZMod p) H₀ + 1 = Module.finrank (ZMod p) V := by
  let H₀ : Submodule (ZMod p) V := LinearMap.ker (alg.Γ.flip w₀)
  have hK_le : alg.actionKer ≤ H₀ := fun v hv => by
    rw [LinearMap.mem_ker, LinearMap.flip_apply, LinearMap.mem_ker.mp hv, LinearMap.zero_apply]
  have hrg_le : LinearMap.range (alg.Γ.flip w₀) ≤ LinearMap.ker χ₀ := by
    rintro _ ⟨v, rfl⟩
    exact LinearMap.mem_ker.mpr (hW₀ v)
  have hrg_ne : LinearMap.range (alg.Γ.flip w₀) ≠ ⊥ := by
    intro hbot
    have hw_mem : w₀ ∈ (⨅ v : V, LinearMap.ker (alg.Γ v)) := by
      rw [Submodule.mem_iInf]
      intro v
      have hv : alg.Γ v w₀ ∈ LinearMap.range (alg.Γ.flip w₀) := ⟨v, rfl⟩
      rw [hbot] at hv
      exact LinearMap.mem_ker.mpr ((Submodule.mem_bot _).mp hv)
    rw [alg.Γ_faith] at hw_mem
    exact hw₀ ((Submodule.mem_bot _).mp hw_mem)
  have hrg_pos : 0 < Module.finrank (ZMod p) (LinearMap.range (alg.Γ.flip w₀)) :=
    finrank_pos_of_ne_bot hrg_ne
  have hrg_le1 : Module.finrank (ZMod p) (LinearMap.range (alg.Γ.flip w₀)) ≤ 1 :=
    (Submodule.finrank_mono hrg_le).trans (finrank_ker_chi_eq_one hχ₀).le
  have hsum := finrank_range_add_ker_h3b (alg.Γ.flip w₀)
  exact ⟨hK_le, by omega⟩

/-- **Lemma B3 (`dim U_K = 3`):** When `span(β(V, K)) ⊔ W₀ = ⊤`, `alg` admits a
`PartialSplit alg 1`. -/
theorem partialSplit_h3_rank2_U2 {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W) (hW : Module.finrank (ZMod p) W = 3) (hh3 : alg.conjRank = 3)
    {χ₀ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p} (hχ₀ : χ₀ ≠ 0) (hrk : alg.funcRank χ₀ = 2)
    {v₀ : V} {w₀ : W}
    (hv₀ : v₀ ∈ alg.funcKer χ₀)
    (hKχ : alg.funcKer χ₀ = Submodule.span (ZMod p) {v₀} ⊔ alg.actionKer)
    (hw₀ : w₀ ≠ 0)
    (hW₀ : (⨅ v : V, LinearMap.ker (χ₀.comp (alg.Γ v))) = Submodule.span (ZMod p) {w₀})
    (hβv₀ : ∀ u ∈ alg.actionKer, alg.β v₀ u ∈ Submodule.span (ZMod p) {w₀})
    (hU : Module.finrank (ZMod p)
      (Submodule.span (ZMod p) {w : W | ∃ v : V, ∃ u ∈ alg.actionKer, alg.β v u = w} ⊔
        Submodule.span (ZMod p) {w₀} : Submodule (ZMod p) W) = 3) :
    PartialSplit alg 1 := by
  have hW₀_kill : ∀ v : V, χ₀ (alg.Γ v w₀) = 0 := fun v => by
    have hm : w₀ ∈ (⨅ x : V, LinearMap.ker (χ₀.comp (alg.Γ x))) := by
      rw [hW₀]; exact Submodule.subset_span rfl
    exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hm v)
  have hU_top : Submodule.span (ZMod p) {w : W | ∃ v : V, ∃ u ∈ alg.actionKer, alg.β v u = w} ⊔
      Submodule.span (ZMod p) {w₀} = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hU.trans hW.symm)
  -- For any `e₁, e₂` with `span {e₁, e₂, v₀} ⊔ K = ⊤`, pick `u₁, u₂ ∈ K` with
  -- `β (e₁ + u₁) (e₂ + u₂) ∈ span {w₀}`.
  have hex_shift : ∀ e₁ e₂ : V, Submodule.span (ZMod p) {e₁, e₂, v₀} ⊔ alg.actionKer = ⊤ →
      ∃ u₁ ∈ alg.actionKer, ∃ u₂ ∈ alg.actionKer,
        alg.β (e₁ + u₁) (e₂ + u₂) ∈ Submodule.span (ZMod p) {w₀} := by
    intro e₁ e₂ hsp
    let Ψ : (alg.actionKer × alg.actionKer) →ₗ[ZMod p] W :=
      { toFun := fun uu => alg.β e₁ uu.2.1 - alg.β e₂ uu.1.1
        map_add' := fun _ _ => by
          simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]
          abel
        map_smul' := fun _ _ => by
          simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, map_smul,
            RingHom.id_apply, smul_sub] }
    have hΨ_top : LinearMap.range Ψ ⊔ Submodule.span (ZMod p) {w₀} = ⊤ := by
      rw [eq_top_iff, ← hU_top]
      refine sup_le (Submodule.span_le.mpr ?_) le_sup_right
      rintro _ ⟨v, u, hu, rfl⟩
      have hv : v ∈ Submodule.span (ZMod p) {e₁, e₂, v₀} ⊔ alg.actionKer := by
        rw [hsp]; trivial
      obtain ⟨e, he, k, hk, rfl⟩ := Submodule.mem_sup.mp hv
      rw [Submodule.mem_span_insert] at he; obtain ⟨c₁, e', he', rfl⟩ := he
      rw [Submodule.mem_span_pair] at he'; obtain ⟨c₂, c₀, rfl⟩ := he'
      have hβ_exp : alg.β (c₁ • e₁ + (c₂ • e₂ + c₀ • v₀) + k) u =
          Ψ (⟨(-c₂) • u, alg.actionKer.smul_mem _ hu⟩, ⟨c₁ • u, alg.actionKer.smul_mem _ hu⟩) +
            c₀ • alg.β v₀ u := by
        change alg.β (c₁ • e₁ + (c₂ • e₂ + c₀ • v₀) + k) u =
          (alg.β e₁ (c₁ • u) - alg.β e₂ ((-c₂) • u)) + c₀ • alg.β v₀ u
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_neg,
          alg.β_actionKer_eq_zero hk hu, add_zero, neg_smul, sub_neg_eq_add]
        abel
      rw [hβ_exp]
      exact Submodule.add_mem_sup ⟨_, rfl⟩ (Submodule.smul_mem _ c₀ (hβv₀ u hu))
    have hmem : -alg.β e₁ e₂ ∈ LinearMap.range Ψ ⊔ Submodule.span (ZMod p) {w₀} := by
      rw [hΨ_top]; trivial
    obtain ⟨_, ⟨⟨u₁, u₂⟩, rfl⟩, w, hw, heq⟩ := Submodule.mem_sup.mp hmem
    refine ⟨u₁.1, u₁.2, u₂.1, u₂.2, ?_⟩
    have hcalc : alg.β (e₁ + u₁.1) (e₂ + u₂.1) = -w := by
      have h1 : alg.β (e₁ + u₁.1) (e₂ + u₂.1) =
          alg.β e₁ e₂ + (alg.β e₁ u₂.1 - alg.β e₂ u₁.1) := by
        simp only [map_add, LinearMap.add_apply, alg.β_actionKer_eq_zero u₁.2 u₂.2, add_zero,
          alg.β_skew u₁.1 e₂, sub_eq_add_neg]
        abel
      rw [h1]
      change alg.β e₁ e₂ + Ψ (u₁, u₂) = -w
      calc alg.β e₁ e₂ + Ψ (u₁, u₂) = -(Ψ (u₁, u₂) + w) + Ψ (u₁, u₂) := by
            rw [heq, neg_neg]
        _ = -w := by abel
    rw [hcalc]
    exact Submodule.neg_mem _ hw
  by_cases hv₀_H0 : alg.Γ v₀ w₀ ≠ 0
  · -- Case 1a: `Γ v₀ w₀ ≠ 0`; pick `e₁, e₂ ∈ H₀` complementing `K` in `H₀`.
    obtain ⟨hK_le_H0, hH0_dim⟩ := h3_rank2_H0 alg hχ₀ hw₀ hW₀_kill
    let H₀ : Submodule (ZMod p) V := LinearMap.ker (alg.Γ.flip w₀)
    have hH0_mem : ∀ v ∈ H₀, alg.Γ v w₀ = 0 := fun v hv => LinearMap.mem_ker.mp hv
    change alg.actionKer ≤ H₀ at hK_le_H0
    change Module.finrank (ZMod p) H₀ + 1 = Module.finrank (ZMod p) V at hH0_dim
    have hV_K := finrank_range_add_ker_h3b alg.Γ
    change alg.conjRank + Module.finrank (ZMod p) alg.actionKer = Module.finrank (ZMod p) V at hV_K
    obtain ⟨e₁, e₂, he₁, he₂, hH0_eq⟩ := exists_two_gens_sup_eq hK_le_H0 (by omega)
    have hv₀_notH0 : v₀ ∉ H₀ := fun h => hv₀_H0 (hH0_mem v₀ h)
    have hsp : Submodule.span (ZMod p) {e₁, e₂, v₀} ⊔ alg.actionKer = ⊤ := by
      have htop : Submodule.span (ZMod p) {v₀} ⊔ H₀ = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [sup_span_singleton_finrank_eq hv₀_notH0, hH0_dim])
      rw [← htop, ← hH0_eq]
      have hset : ({e₁, e₂, v₀} : Set V) = {v₀} ∪ {e₁, e₂} := by
        ext x; simp [or_comm, or_left_comm]
      rw [hset, Submodule.span_union, sup_assoc]
    obtain ⟨u₁, hu₁, u₂, hu₂, hβ_mem⟩ := hex_shift e₁ e₂ hsp
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hβ_mem
    have hkill : ∀ v ∈ H₀, alg.Γ v (alg.β (e₁ + u₁) (e₂ + u₂)) = 0 := fun v hv => by
      rw [← hc, map_smul, hH0_mem v hv, smul_zero]
    exact partialSplit_h3_of_triple_S alg hh3 (span_triple_shift_K hu₁ hu₂ hsp)
      (hkill _ (H₀.add_mem he₁ (hK_le_H0 hu₁)))
      (hkill _ (H₀.add_mem he₂ (hK_le_H0 hu₂)))
      χ₀ hχ₀ fun u hu => by
        rw [Γ_β_actionKer_swap alg hu v₀ v₀]
        exact (alg.mem_funcKer_iff χ₀ v₀).mp hv₀ _
  · -- Case 1b: `Γ v₀ w₀ = 0`; pick any `e₁, e₂` complementing `K_{χ₀}` in `V`.
    push Not at hv₀_H0
    let Φ : V →ₗ[ZMod p] (W →ₗ[ZMod p] ZMod p) :=
      (LinearMap.llcomp (ZMod p) W (ZMod p × ZMod p) (ZMod p) χ₀).comp alg.Γ
    have hV_χ := finrank_range_add_ker_h3b Φ
    change alg.funcRank χ₀ + Module.finrank (ZMod p) (alg.funcKer χ₀) =
      Module.finrank (ZMod p) V at hV_χ
    obtain ⟨e₁, e₂, _, _, htop⟩ := exists_two_gens_sup_eq (le_top : alg.funcKer χ₀ ≤ ⊤)
      (by rw [finrank_top]; omega)
    have hsp : Submodule.span (ZMod p) {e₁, e₂, v₀} ⊔ alg.actionKer = ⊤ := by
      rw [← htop, hKχ]
      have hset : ({e₁, e₂, v₀} : Set V) = {e₁, e₂} ∪ {v₀} := by
        ext x; simp; tauto
      rw [hset, Submodule.span_union, sup_assoc]
    obtain ⟨u₁, hu₁, u₂, hu₂, hβ_mem⟩ := hex_shift e₁ e₂ hsp
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hβ_mem
    exact partialSplit_h3_of_triple_T alg hh3 (span_triple_shift_K hu₁ hu₂ hsp)
      (fun u hu => by
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hβv₀ u hu)
        rw [← hr, map_smul, hv₀_H0, smul_zero])
      χ₀ hχ₀
      (by rw [← hc, map_smul, map_smul, hW₀_kill, smul_zero])
      (by rw [← hc, map_smul, map_smul, hW₀_kill, smul_zero])

/-- **Lemma B3 (`dim U_K = 2`):** When `span(β(V, K)) ⊔ W₀` has dimension `2`, `alg` admits a
`PartialSplit alg 1`. -/
theorem partialSplit_h3_rank2_U1 {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W) (hh3 : alg.conjRank = 3)
    {χ₀ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p} (hχ₀ : χ₀ ≠ 0) (hrk : alg.funcRank χ₀ = 2)
    {v₀ : V} {w₀ : W}
    (hv₀ : v₀ ∈ alg.funcKer χ₀)
    (hKχ : alg.funcKer χ₀ = Submodule.span (ZMod p) {v₀} ⊔ alg.actionKer)
    (hw₀ : w₀ ≠ 0)
    (hW₀ : (⨅ v : V, LinearMap.ker (χ₀.comp (alg.Γ v))) = Submodule.span (ZMod p) {w₀})
    (hβv₀ : ∀ u ∈ alg.actionKer, alg.β v₀ u ∈ Submodule.span (ZMod p) {w₀})
    (hU : Module.finrank (ZMod p)
      (Submodule.span (ZMod p) {w : W | ∃ v : V, ∃ u ∈ alg.actionKer, alg.β v u = w} ⊔
        Submodule.span (ZMod p) {w₀} : Submodule (ZMod p) W) = 2) :
    PartialSplit alg 1 := by
  let U_K : Submodule (ZMod p) W :=
    Submodule.span (ZMod p) {w : W | ∃ v : V, ∃ u ∈ alg.actionKer, alg.β v u = w} ⊔
      Submodule.span (ZMod p) {w₀}
  have hW₀_kill : ∀ v : V, χ₀ (alg.Γ v w₀) = 0 := fun v => by
    have hm : w₀ ∈ (⨅ x : V, LinearMap.ker (χ₀.comp (alg.Γ x))) := by
      rw [hW₀]; exact Submodule.subset_span rfl
    exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hm v)
  have hW₀_le_U : Submodule.span (ZMod p) {w₀} ≤ U_K := le_sup_right
  obtain ⟨w₁, hw₁_U, hw₁_notW₀⟩ := exists_mem_not_mem_of_lt_finrank
    (A := Submodule.span (ZMod p) {w₀}) (B := U_K)
    (by rw [finrank_span_singleton hw₀, hU]; omega)
  have hU_eq : Submodule.span (ZMod p) {w₁} ⊔ Submodule.span (ZMod p) {w₀} = U_K :=
    Submodule.eq_of_le_of_finrank_eq (sup_le (span_singleton_le hw₁_U) hW₀_le_U)
      (by rw [sup_span_singleton_finrank_eq hw₁_notW₀, finrank_span_singleton hw₀, hU])
  -- Hyperplane `M₂ = {m | ∀ w ∈ U_K, χ₀ (Γ m w) = 0} = ker (χ₀ ∘ Γ.flip w₁)`.
  let ψ₁ : V →ₗ[ZMod p] ZMod p := χ₀.comp (alg.Γ.flip w₁)
  let M₂ : Submodule (ZMod p) V := LinearMap.ker ψ₁
  have hψ₁_ne : ψ₁ ≠ 0 := by
    intro h0
    have hm : w₁ ∈ (⨅ v : V, LinearMap.ker (χ₀.comp (alg.Γ v))) := by
      rw [Submodule.mem_iInf]
      intro v
      exact LinearMap.mem_ker.mpr (LinearMap.congr_fun h0 v)
    rw [hW₀] at hm
    exact hw₁_notW₀ hm
  have hM₂_dim : Module.finrank (ZMod p) M₂ + 1 = Module.finrank (ZMod p) V := by
    have hrg_pos : 0 < Module.finrank (ZMod p) (LinearMap.range ψ₁) := by
      have hne : LinearMap.range ψ₁ ≠ ⊥ := fun hb => hψ₁_ne (LinearMap.ext fun v => by
        have hv : ψ₁ v ∈ LinearMap.range ψ₁ := ⟨v, rfl⟩
        rw [hb] at hv
        exact (Submodule.mem_bot _).mp hv)
      exact finrank_pos_of_ne_bot hne
    have hrg_le : Module.finrank (ZMod p) (LinearMap.range ψ₁) ≤ 1 := by
      simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range ψ₁)
    have h := finrank_range_add_ker_h3b ψ₁
    change Module.finrank (ZMod p) (LinearMap.range ψ₁) + Module.finrank (ZMod p) M₂ =
      Module.finrank (ZMod p) V at h
    omega
  have hM₂_iff : ∀ m : V, m ∈ M₂ ↔ ∀ w ∈ U_K, χ₀ (alg.Γ m w) = 0 := fun m => by
    constructor
    · intro hm w hw
      have hm0 : χ₀ (alg.Γ m w₁) = 0 := LinearMap.mem_ker.mp hm
      rw [← hU_eq] at hw
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hw
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hb
      rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul,
        hm0, hW₀_kill, smul_zero, smul_zero, add_zero]
    · intro hm; exact LinearMap.mem_ker.mpr (hm w₁ hw₁_U)
  have hKχ_le_M₂ : alg.funcKer χ₀ ≤ M₂ := fun v hv =>
    (hM₂_iff v).mpr fun w _ => (alg.mem_funcKer_iff χ₀ v).mp hv w
  let Φ : V →ₗ[ZMod p] (W →ₗ[ZMod p] ZMod p) :=
    (LinearMap.llcomp (ZMod p) W (ZMod p × ZMod p) (ZMod p) χ₀).comp alg.Γ
  have hV_χ := finrank_range_add_ker_h3b Φ
  change alg.funcRank χ₀ + Module.finrank (ZMod p) (alg.funcKer χ₀) =
    Module.finrank (ZMod p) V at hV_χ
  -- Every `m ∈ M₂` satisfies `β m u ∈ span {w₀}` for all `u ∈ K`.
  have hM₂_β : ∀ m ∈ M₂, ∀ u ∈ alg.actionKer, alg.β m u ∈ Submodule.span (ZMod p) {w₀} := by
    intro m hm u hu
    rw [← hW₀, Submodule.mem_iInf]
    intro v
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Γ_β_actionKer_swap alg hu m v]
    exact (hM₂_iff m).mp hm (alg.β v u)
      (Submodule.mem_sup_left (Submodule.subset_span ⟨v, u, hu, rfl⟩))
  -- Any `e₁ ∉ M₂` has some `u₀ ∈ K` with `χ₀ (Γ e₁ (β e₁ u₀)) ≠ 0`.
  have hex_u₀ : ∀ e₁ : V, e₁ ∉ M₂ →
      ∃ u₀ ∈ alg.actionKer, χ₀ (alg.Γ e₁ (alg.β e₁ u₀)) ≠ 0 := by
    intro e₁ he₁
    by_contra hall; push Not at hall
    have htop : Submodule.span (ZMod p) {e₁} ⊔ M₂ = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [sup_span_singleton_finrank_eq he₁, hM₂_dim])
    apply he₁
    rw [hM₂_iff]
    intro w hw
    have hle : U_K ≤ LinearMap.ker (χ₀.comp (alg.Γ e₁)) := by
      refine sup_le (Submodule.span_le.mpr ?_)
        (span_singleton_le (LinearMap.mem_ker.mpr (hW₀_kill e₁)))
      rintro _ ⟨v, u, hu, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply]
      have hv : v ∈ Submodule.span (ZMod p) {e₁} ⊔ M₂ := by rw [htop]; trivial
      obtain ⟨a, ha, m, hm, rfl⟩ := Submodule.mem_sup.mp hv
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hM₂_β m hm u hu)
      rw [map_add alg.β, LinearMap.add_apply, map_smul alg.β, LinearMap.smul_apply,
        map_add, map_add, map_smul, map_smul, hall u hu, ← hs, map_smul, map_smul,
        hW₀_kill, smul_zero, smul_zero, add_zero]
    exact LinearMap.mem_ker.mp (hle hw)
  obtain ⟨_, hH0_dim⟩ := h3_rank2_H0 alg hχ₀ hw₀ hW₀_kill
  let H₀ : Submodule (ZMod p) V := LinearMap.ker (alg.Γ.flip w₀)
  have hH0_mem : ∀ v ∈ H₀, alg.Γ v w₀ = 0 := fun v hv => LinearMap.mem_ker.mp hv
  change Module.finrank (ZMod p) H₀ + 1 = Module.finrank (ZMod p) V at hH0_dim
  by_cases hbranch : ¬ (M₂ ⊓ H₀ ≤ alg.funcKer χ₀)
  · -- Sub-branch `r1_H0`: pick `e₂ ∈ (M₂ ⊓ H₀) \ K_{χ₀}` and `e₁ ∉ M₂`.
    have hex_e₂ : ∃ e₂ ∈ M₂ ⊓ H₀, e₂ ∉ alg.funcKer χ₀ := by
      by_contra hall; push Not at hall; exact hbranch fun v hv => hall v hv
    obtain ⟨e₂, ⟨he₂M, he₂H⟩, he₂_notKχ⟩ := hex_e₂
    have hM₂_eq : Submodule.span (ZMod p) {e₂} ⊔ alg.funcKer χ₀ = M₂ :=
      Submodule.eq_of_le_of_finrank_eq (sup_le (span_singleton_le he₂M) hKχ_le_M₂)
        (by rw [sup_span_singleton_finrank_eq he₂_notKχ]; omega)
    obtain ⟨e₁, _, he₁M⟩ := exists_mem_not_mem_of_lt_finrank (A := M₂) (B := ⊤)
      (by rw [finrank_top]; omega)
    have hsp : Submodule.span (ZMod p) {v₀, e₁, e₂} ⊔ alg.actionKer = ⊤ := by
      have htop : Submodule.span (ZMod p) {e₁} ⊔ M₂ = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [sup_span_singleton_finrank_eq he₁M, hM₂_dim])
      rw [← htop, ← hM₂_eq, hKχ]
      have hset : ({v₀, e₁, e₂} : Set V) = {e₁} ∪ ({e₂} ∪ {v₀}) := by
        ext x; simp; tauto
      rw [hset, Submodule.span_union, Submodule.span_union, sup_assoc, sup_assoc]
    obtain ⟨u₀, hu₀, hval_ne⟩ := hex_u₀ e₁ he₁M
    let c : ZMod p := χ₀ (alg.Γ e₁ (alg.β v₀ e₁)) * (χ₀ (alg.Γ e₁ (alg.β e₁ u₀)))⁻¹
    have hsp_c : Submodule.span (ZMod p) {v₀ + c • u₀, e₁, e₂} ⊔ alg.actionKer = ⊤ := by
      simpa only [add_zero] using
        span_triple_shift_K (alg.actionKer.smul_mem c hu₀) alg.actionKer.zero_mem hsp
    refine partialSplit_h3_of_triple_T alg hh3 hsp_c
      (fun u hu => ?_) χ₀ hχ₀ ?_ ?_
    · obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hM₂_β e₂ he₂M u hu)
      rw [← hr, map_smul, hH0_mem e₂ he₂H, smul_zero]
    · have hΓ : alg.Γ (v₀ + c • u₀) = alg.Γ v₀ := by
        rw [map_add, map_smul, LinearMap.mem_ker.mp hu₀, smul_zero, add_zero]
      rw [hΓ]
      exact (alg.mem_funcKer_iff χ₀ v₀).mp hv₀ _
    · have hβ : alg.β (v₀ + c • u₀) e₁ = alg.β v₀ e₁ - c • alg.β e₁ u₀ := by
        rw [map_add alg.β, LinearMap.add_apply, map_smul alg.β, LinearMap.smul_apply,
          alg.β_skew u₀ e₁, smul_neg, sub_eq_add_neg]
      rw [hβ, map_sub, map_sub, map_smul, map_smul, smul_eq_mul]
      dsimp only [c]
      rw [mul_assoc, inv_mul_cancel₀ hval_ne, mul_one, sub_self]
  · -- Sub-branch 2b: `M₂ ⊓ H₀ = K_{χ₀}`.
    push Not at hbranch
    have hinf_dim : Module.finrank (ZMod p) (M₂ ⊓ H₀ : Submodule (ZMod p) V) =
        Module.finrank (ZMod p) (alg.funcKer χ₀) := by
      have hsi := Submodule.finrank_sup_add_finrank_inf_eq M₂ H₀
      have hsup_le := Submodule.finrank_le (M₂ ⊔ H₀ : Submodule (ZMod p) V)
      have hle_k := Submodule.finrank_mono hbranch
      omega
    have hinf_eq : M₂ ⊓ H₀ = alg.funcKer χ₀ := Submodule.eq_of_le_of_finrank_eq hbranch hinf_dim
    have hv₀_H0 : alg.Γ v₀ w₀ = 0 :=
      hH0_mem v₀ ((hinf_eq ▸ hv₀ : v₀ ∈ M₂ ⊓ H₀).2)
    obtain ⟨e₂, he₂M, he₂_notKχ⟩ := exists_mem_not_mem_of_lt_finrank
      (A := alg.funcKer χ₀) (B := M₂) (by omega)
    have he₂_notH0 : e₂ ∉ H₀ := fun h => he₂_notKχ (hinf_eq ▸ ⟨he₂M, h⟩)
    let d₀ : ZMod p × ZMod p := alg.Γ e₂ w₀
    have hd₀_ne : d₀ ≠ 0 := fun h => he₂_notH0 (LinearMap.mem_ker.mpr h)
    obtain ⟨e₁, he₁H, he₁_notKχ⟩ := exists_mem_not_mem_of_lt_finrank
      (A := alg.funcKer χ₀) (B := H₀) (by omega)
    have he₁_notM₂ : e₁ ∉ M₂ := fun h => he₁_notKχ (hinf_eq ▸ ⟨h, he₁H⟩)
    have hM₂_eq : Submodule.span (ZMod p) {e₂} ⊔ alg.funcKer χ₀ = M₂ :=
      Submodule.eq_of_le_of_finrank_eq (sup_le (span_singleton_le he₂M) hKχ_le_M₂)
        (by rw [sup_span_singleton_finrank_eq he₂_notKχ]; omega)
    have hsp_e12v0 : Submodule.span (ZMod p) {e₁, e₂, v₀} ⊔ alg.actionKer = ⊤ := by
      have htop : Submodule.span (ZMod p) {e₁} ⊔ M₂ = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [sup_span_singleton_finrank_eq he₁_notM₂, hM₂_dim])
      rw [← htop, ← hM₂_eq, hKχ]
      have hset : ({e₁, e₂, v₀} : Set V) = {e₁} ∪ ({e₂} ∪ {v₀}) := by ext x; simp; tauto
      rw [hset, Submodule.span_union, Submodule.span_union, sup_assoc, sup_assoc]
    -- `β(v₀, K) = 0` by Jacobi swap with `e₂`.
    have hβv₀_zero : ∀ u ∈ alg.actionKer, alg.β v₀ u = 0 := fun u hu => by
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hβv₀ u hu)
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hM₂_β e₂ he₂M u hu)
      have h1 : r • d₀ = 0 := by
        calc r • d₀ = alg.Γ e₂ (r • w₀) := (map_smul (alg.Γ e₂) r w₀).symm
          _ = alg.Γ e₂ (alg.β v₀ u) := by rw [hr]
          _ = alg.Γ v₀ (alg.β e₂ u) := Γ_β_actionKer_swap alg hu v₀ e₂
          _ = alg.Γ v₀ (s • w₀) := by rw [← hs]
          _ = 0 := by rw [map_smul, hv₀_H0, smul_zero]
      have hr0 : r = 0 := (smul_eq_zero.mp h1).resolve_right hd₀_ne
      rw [← hr, hr0, zero_smul]
    obtain ⟨u₀, hu₀, hval_ne⟩ := hex_u₀ e₁ he₁_notM₂
    let w₁' : W := alg.β e₁ u₀
    let d₁ : ZMod p × ZMod p := alg.Γ e₁ w₁'
    have hΓe₂_w₁' : alg.Γ e₂ w₁' = 0 := by
      dsimp only [w₁']
      rw [Γ_β_actionKer_swap alg hu₀ e₁ e₂]
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hM₂_β e₂ he₂M u₀ hu₀)
      rw [← hs, map_smul, hH0_mem e₁ he₁H, smul_zero]
    by_cases hβe₂ : ∃ u ∈ alg.actionKer, alg.β e₂ u ≠ 0
    · -- Sub-branch `r1_b2_nz`: `∃ u₁ ∈ K, β e₂ u₁ = w₀`.
      obtain ⟨u, hu, hbu_ne⟩ := hβe₂
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hM₂_β e₂ he₂M u hu)
      have hr_ne : r ≠ 0 := fun h0 => hbu_ne (by rw [← hr, h0, zero_smul])
      let u₁ : V := r⁻¹ • u
      have hu₁ : u₁ ∈ alg.actionKer := alg.actionKer.smul_mem _ hu
      have hβe₂_u₁ : alg.β e₂ u₁ = w₀ := by
        dsimp only [u₁]
        rw [map_smul, ← hr, smul_smul, inv_mul_cancel₀ hr_ne, one_smul]
      let b_val : ZMod p := if χ₀ (alg.Γ e₁ (alg.β e₁ e₂)) = 0 then 1 else 0
      let d₁' : ZMod p × ZMod p := alg.Γ e₁ (alg.β e₁ e₂) + b_val • d₁
      have hχd₁' : χ₀ d₁' ≠ 0 := by
        dsimp only [d₁', b_val]
        split_ifs with h0
        · rw [map_add, one_smul, h0, zero_add]; exact hval_ne
        · rw [zero_smul, add_zero]; exact h0
      obtain ⟨α, a_val, hdecomp⟩ :=
        basis_two_of_chi_eq_zero_ne_zero hd₀_ne (hW₀_kill e₂) hχd₁' (alg.Γ e₂ (alg.β e₁ e₂))
      obtain ⟨χ, hχ_ne, hχ_d₁'⟩ := exists_killing_chi d₁'
      have hβ_pair : alg.β (e₁ + a_val • u₁) (e₂ + b_val • u₀) =
          alg.β e₁ e₂ + b_val • w₁' - a_val • w₀ := by
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
          alg.β_actionKer_eq_zero hu₁ hu₀, smul_zero, add_zero, alg.β_skew u₁ e₂,
          hβe₂_u₁, smul_neg, w₁']
        abel
      refine partialSplit_h3_of_triple_T alg hh3
        (span_triple_shift_K (alg.actionKer.smul_mem a_val hu₁)
          (alg.actionKer.smul_mem b_val hu₀) hsp_e12v0)
        (fun u hu => by rw [hβv₀_zero u hu, map_zero]) χ hχ_ne ?_ ?_
      · have hΓ : alg.Γ (e₁ + a_val • u₁) = alg.Γ e₁ := by
          rw [map_add, map_smul, LinearMap.mem_ker.mp hu₁, smul_zero, add_zero]
        rw [hΓ, hβ_pair, map_sub, map_add, map_smul, map_smul, hH0_mem e₁ he₁H,
          smul_zero, sub_zero]
        exact hχ_d₁'
      · have hΓ : alg.Γ (e₂ + b_val • u₀) = alg.Γ e₂ := by
          rw [map_add, map_smul, LinearMap.mem_ker.mp hu₀, smul_zero, add_zero]
        rw [hΓ, hβ_pair, map_sub, map_add, map_smul, map_smul, hΓe₂_w₁', smul_zero, add_zero]
        have hsub : alg.Γ e₂ (alg.β e₁ e₂) - a_val • d₀ = α • d₁' := by
          rw [hdecomp]; abel
        change χ (alg.Γ e₂ (alg.β e₁ e₂) - a_val • d₀) = 0
        rw [hsub, map_smul, hχ_d₁', smul_zero]
    · -- Sub-branch `r1_b2_z`: `∀ u ∈ K, β e₂ u = 0`.
      push Not at hβe₂
      let c_val : ZMod p := χ₀ (alg.Γ e₁ (alg.β e₁ v₀)) * (χ₀ d₁)⁻¹
      have hsp_swap : Submodule.span (ZMod p) {e₁, v₀, e₂} ⊔ alg.actionKer = ⊤ := by
        rw [← hsp_e12v0]
        congr 1; congr 1; ext x; simp [or_comm, or_left_comm]
      have hsp_shift : Submodule.span (ZMod p) {e₁, v₀ - c_val • u₀, e₂} ⊔ alg.actionKer = ⊤ := by
        have h := span_triple_shift_K alg.actionKer.zero_mem
          (alg.actionKer.smul_mem (-c_val) hu₀) hsp_swap
        simpa only [add_zero, neg_smul, ← sub_eq_add_neg] using h
      refine partialSplit_h3_of_triple_T alg hh3 hsp_shift
        (fun u hu => by rw [hβe₂ u hu, map_zero]) χ₀ hχ₀ ?_ ?_
      · rw [map_sub, map_smul, map_sub, map_smul, map_sub, map_smul, smul_eq_mul]
        dsimp only [c_val, d₁, w₁']
        rw [mul_assoc, inv_mul_cancel₀ hval_ne, mul_one, sub_self]
      · have hΓ : alg.Γ (v₀ - c_val • u₀) = alg.Γ v₀ := by
          rw [map_sub, map_smul, LinearMap.mem_ker.mp hu₀, smul_zero, sub_zero]
        rw [hΓ]
        exact (alg.mem_funcKer_iff χ₀ v₀).mp hv₀ _

/-- **Lemma B3 (`dim U_K = 1`):** When `β(V, K) ⊆ span {w₀}` and `β(V, K) ≠ 0`, `alg` admits a
`PartialSplit alg 1`. -/
theorem partialSplit_h3_rank2_U0 {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W) (hh3 : alg.conjRank = 3)
    (hβK : ¬ ∀ v : V, ∀ u ∈ alg.actionKer, alg.β v u = 0)
    {χ₀ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p} (hχ₀ : χ₀ ≠ 0)
    {w₀ : W} (hw₀ : w₀ ≠ 0)
    (hW₀ : (⨅ v : V, LinearMap.ker (χ₀.comp (alg.Γ v))) = Submodule.span (ZMod p) {w₀})
    (hU : Module.finrank (ZMod p)
      (Submodule.span (ZMod p) {w : W | ∃ v : V, ∃ u ∈ alg.actionKer, alg.β v u = w} ⊔
        Submodule.span (ZMod p) {w₀} : Submodule (ZMod p) W) = 1) :
    PartialSplit alg 1 := by
  have hW₀_kill : ∀ v : V, χ₀ (alg.Γ v w₀) = 0 := fun v => by
    have hm : w₀ ∈ (⨅ x : V, LinearMap.ker (χ₀.comp (alg.Γ x))) := by
      rw [hW₀]; exact Submodule.subset_span rfl
    exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hm v)
  have hU_eq : Submodule.span (ZMod p) {w : W | ∃ v : V, ∃ u ∈ alg.actionKer, alg.β v u = w} ⊔
      Submodule.span (ZMod p) {w₀} = Submodule.span (ZMod p) {w₀} :=
    (Submodule.eq_of_le_of_finrank_eq le_sup_right
      (by rw [finrank_span_singleton hw₀, hU])).symm
  have hβ_in_W₀ : ∀ v : V, ∀ u ∈ alg.actionKer, alg.β v u ∈ Submodule.span (ZMod p) {w₀} := by
    intro v u hu
    rw [← hU_eq]
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨v, u, hu, rfl⟩)
  obtain ⟨hK_le_H0, hH0_dim⟩ := h3_rank2_H0 alg hχ₀ hw₀ hW₀_kill
  let H₀ : Submodule (ZMod p) V := LinearMap.ker (alg.Γ.flip w₀)
  have hH0_mem : ∀ v ∈ H₀, alg.Γ v w₀ = 0 := fun v hv => LinearMap.mem_ker.mp hv
  change alg.actionKer ≤ H₀ at hK_le_H0
  change Module.finrank (ZMod p) H₀ + 1 = Module.finrank (ZMod p) V at hH0_dim
  have hV_K := finrank_range_add_ker_h3b alg.Γ
  change alg.conjRank + Module.finrank (ZMod p) alg.actionKer = Module.finrank (ZMod p) V at hV_K
  obtain ⟨h₁, h₂, hh₁H, hh₂H, hH0_eq⟩ := exists_two_gens_sup_eq hK_le_H0 (by omega)
  obtain ⟨e₂, _, he₂_notH0⟩ := exists_mem_not_mem_of_lt_finrank (A := H₀) (B := ⊤)
    (by rw [finrank_top]; omega)
  let d₀ : ZMod p × ZMod p := alg.Γ e₂ w₀
  have hd₀_ne : d₀ ≠ 0 := fun h => he₂_notH0 (LinearMap.mem_ker.mpr h)
  have htop_e2H0 : Submodule.span (ZMod p) {e₂} ⊔ H₀ = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [sup_span_singleton_finrank_eq he₂_notH0, hH0_dim])
  -- `β(H₀, K) = 0`.
  have hβH0 : ∀ h ∈ H₀, ∀ u ∈ alg.actionKer, alg.β h u = 0 := fun h hh u hu => by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hβ_in_W₀ h u hu)
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hβ_in_W₀ e₂ u hu)
    have h1 : r • d₀ = 0 := by
      calc r • d₀ = alg.Γ e₂ (r • w₀) := (map_smul (alg.Γ e₂) r w₀).symm
        _ = alg.Γ e₂ (alg.β h u) := by rw [hr]
        _ = alg.Γ h (alg.β e₂ u) := Γ_β_actionKer_swap alg hu h e₂
        _ = alg.Γ h (s • w₀) := by rw [← hs]
        _ = 0 := by rw [map_smul, hH0_mem h hh, smul_zero]
    have hr0 : r = 0 := (smul_eq_zero.mp h1).resolve_right hd₀_ne
    rw [← hr, hr0, zero_smul]
  -- Pick `u₀ ∈ K` with `β e₂ u₀ = w₀`.
  have hex_u₀ : ∃ u₀ ∈ alg.actionKer, alg.β e₂ u₀ = w₀ := by
    push Not at hβK
    obtain ⟨v, u, hu, hvu_ne⟩ := hβK
    have hv : v ∈ Submodule.span (ZMod p) {e₂} ⊔ H₀ := by rw [htop_e2H0]; trivial
    obtain ⟨a, ha, h, hh, rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
    have hbe₂_ne : alg.β e₂ u ≠ 0 := by
      intro h0
      apply hvu_ne
      rw [map_add alg.β, LinearMap.add_apply, map_smul alg.β, LinearMap.smul_apply, h0,
        smul_zero, hβH0 h hh u hu, add_zero]
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hβ_in_W₀ e₂ u hu)
    have hr_ne : r ≠ 0 := fun h0 => hbe₂_ne (by rw [← hr, h0, zero_smul])
    refine ⟨r⁻¹ • u, alg.actionKer.smul_mem _ hu, ?_⟩
    rw [map_smul, ← hr, smul_smul, inv_mul_cancel₀ hr_ne, one_smul]
  obtain ⟨u₀, hu₀, hβe₂_u₀⟩ := hex_u₀
  by_cases hquad : ∃ s ∈ Submodule.span (ZMod p) {h₁, h₂}, χ₀ (alg.Γ s (alg.β e₂ s)) ≠ 0
  · -- Sub-branch `r0_nz`.
    obtain ⟨s, hs_mem, hs_nz⟩ := hquad
    obtain ⟨a₁, a₂, rfl⟩ := Submodule.mem_span_pair.mp hs_mem
    have ha_ne : a₁ ≠ 0 ∨ a₂ ≠ 0 := by
      by_contra h0; push Not at h0
      exact hs_nz (by simp [h0.1, h0.2])
    let s : V := a₁ • h₁ + a₂ • h₂
    let t : V := if a₁ ≠ 0 then h₂ else h₁
    have ht_H0 : t ∈ H₀ := by dsimp only [t]; split_ifs <;> assumption
    have hs_H0 : s ∈ H₀ := H₀.add_mem (H₀.smul_mem a₁ hh₁H) (H₀.smul_mem a₂ hh₂H)
    have hst_eq : Submodule.span (ZMod p) {s, t} = Submodule.span (ZMod p) {h₁, h₂} := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · intro x hx
        rcases hx with hx | hx
        · rw [hx]; exact Submodule.mem_span_pair.mpr ⟨a₁, a₂, rfl⟩
        · rw [hx]; dsimp only [t]; split_ifs
          · exact Submodule.subset_span (by simp)
          · exact Submodule.subset_span (by simp)
      · intro x hx
        rcases hx with hx | hx
        · rw [hx]
          by_cases h1 : a₁ ≠ 0
          · have ht' : t = h₂ := ite_eq_left h1
            have heq : h₁ = a₁⁻¹ • s + (-(a₁⁻¹ * a₂)) • t := by
              rw [ht']; dsimp only [s]
              rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ h1, one_smul, neg_smul]
              abel
            rw [heq]; exact Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩
          · have ht' : t = h₁ := ite_eq_right h1
            rw [← ht']; exact Submodule.subset_span (by simp)
        · rw [hx]
          by_cases h1 : a₁ ≠ 0
          · have ht' : t = h₂ := ite_eq_left h1
            rw [← ht']; exact Submodule.subset_span (by simp)
          · have h2 : a₂ ≠ 0 := ha_ne.resolve_left h1
            have ha1 : a₁ = 0 := not_not.mp h1
            have heq : h₂ = a₂⁻¹ • s := by
              dsimp only [s]
              rw [ha1, zero_smul, zero_add, smul_smul, inv_mul_cancel₀ h2, one_smul]
            rw [heq]; exact Submodule.mem_span_pair.mpr ⟨a₂⁻¹, 0, by simp⟩
    have hsp : Submodule.span (ZMod p) {e₂, s, t} ⊔ alg.actionKer = ⊤ := by
      rw [← htop_e2H0, ← hH0_eq, ← hst_eq]
      have hset : ({e₂, s, t} : Set V) = {e₂} ∪ {s, t} := by ext x; simp; tauto
      rw [hset, Submodule.span_union, sup_assoc]
    let d₁ : ZMod p × ZMod p := alg.Γ s (alg.β e₂ s)
    obtain ⟨α, c_val, hdecomp⟩ :=
      basis_two_of_chi_eq_zero_ne_zero hd₀_ne (hW₀_kill e₂) hs_nz (alg.Γ e₂ (alg.β e₂ s))
    obtain ⟨χ, hχ_ne, hχ_d₁⟩ := exists_killing_chi d₁
    have hsp_c : Submodule.span (ZMod p) {e₂, s - c_val • u₀, t} ⊔ alg.actionKer = ⊤ := by
      have h := span_triple_shift_K alg.actionKer.zero_mem
        (alg.actionKer.smul_mem (-c_val) hu₀) hsp
      simpa only [add_zero, neg_smul, ← sub_eq_add_neg] using h
    refine partialSplit_h3_of_triple_T alg hh3 hsp_c
      (fun u hu => by rw [hβH0 t ht_H0 u hu, map_zero]) χ hχ_ne ?_ ?_
    · rw [map_sub, map_smul, hβe₂_u₀, map_sub, map_smul]
      have hsub : alg.Γ e₂ (alg.β e₂ s) - c_val • d₀ = α • d₁ := by rw [hdecomp]; abel
      change χ (alg.Γ e₂ (alg.β e₂ s) - c_val • d₀) = 0
      rw [hsub, map_smul, hχ_d₁, smul_zero]
    · have hΓ : alg.Γ (s - c_val • u₀) = alg.Γ s := by
        rw [map_sub, map_smul, LinearMap.mem_ker.mp hu₀, smul_zero, sub_zero]
      rw [hΓ, map_sub, map_smul, hβe₂_u₀, map_sub, map_smul, hH0_mem s hs_H0,
        smul_zero, sub_zero]
      exact hχ_d₁
  · -- Sub-branch `r0_z`: `∀ s ∈ span {h₁, h₂}, χ₀ (Γ s (β e₂ s)) = 0`.
    push Not at hquad
    let c₁ : ZMod p := χ₀ (alg.Γ e₂ (alg.β e₂ h₁))
    let c₂ : ZMod p := χ₀ (alg.Γ e₂ (alg.β e₂ h₂))
    let s : V := if c₁ = 0 then h₁ else (-c₂) • h₁ + c₁ • h₂
    let t : V := if c₁ = 0 then h₂ else h₁
    have hs_mem : s ∈ Submodule.span (ZMod p) {h₁, h₂} := by
      dsimp only [s]; split_ifs
      · exact Submodule.subset_span (by simp)
      · exact Submodule.mem_span_pair.mpr ⟨-c₂, c₁, rfl⟩
    have ht_H0 : t ∈ H₀ := by dsimp only [t]; split_ifs <;> assumption
    have hst_eq : Submodule.span (ZMod p) {s, t} = Submodule.span (ZMod p) {h₁, h₂} := by
      dsimp only [s, t]
      by_cases hc1 : c₁ = 0
      · simp [hc1]
      · simp only [hc1, ↓reduceIte]
        refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
        · intro x hx
          rcases hx with hx | hx
          · rw [hx]; exact Submodule.mem_span_pair.mpr ⟨-c₂, c₁, rfl⟩
          · rw [hx]; exact Submodule.subset_span (by simp)
        · intro x hx
          rcases hx with hx | hx
          · rw [hx]; exact Submodule.subset_span (by simp)
          · rw [hx]
            have heq : h₂ = c₁⁻¹ • ((-c₂) • h₁ + c₁ • h₂) + (c₁⁻¹ * c₂) • h₁ := by
              rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hc1, one_smul, mul_neg, neg_smul]
              abel
            exact Submodule.mem_span_pair.mpr ⟨c₁⁻¹, c₁⁻¹ * c₂, heq.symm⟩
    have hsp : Submodule.span (ZMod p) {e₂, s, t} ⊔ alg.actionKer = ⊤ := by
      rw [← htop_e2H0, ← hH0_eq, ← hst_eq]
      have hset : ({e₂, s, t} : Set V) = {e₂} ∪ {s, t} := by ext x; simp; tauto
      rw [hset, Submodule.span_union, sup_assoc]
    have hS0 : χ₀ (alg.Γ e₂ (alg.β e₂ s)) = 0 := by
      dsimp only [s]
      split_ifs with hc1
      · exact hc1
      · rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
          map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        change (-c₂) * c₁ + c₁ * c₂ = 0; ring
    exact partialSplit_h3_of_triple_T alg hh3 hsp
      (fun u hu => by rw [hβH0 t ht_H0 u hu, map_zero]) χ₀ hχ₀ hS0 (hquad s hs_mem)

/-- **Lemma B4:** Whenever `dim W = 3`, `h = 3`, `β(V, K) ≠ 0`, and some nonzero `χ₀` has
`funcRank χ₀ = 2`, `alg` admits a `PartialSplit alg 1` (all primes `p ≥ 2`). -/
theorem partialSplit_h3_of_funcRank_two_betaK {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W) (hW : Module.finrank (ZMod p) W = 3) (hh3 : alg.conjRank = 3)
    (hβK : ¬ ∀ v : V, ∀ u ∈ alg.actionKer, alg.β v u = 0)
    {χ₀ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p} (hχ₀ : χ₀ ≠ 0) (hrk : alg.funcRank χ₀ = 2) :
    PartialSplit alg 1 := by
  obtain ⟨v₀, w₀, hv₀, _, hKχ, hw₀, hW₀, hβv₀⟩ := h3_rank2_W0_and_v0 alg hW hh3 hrk
  let U_K : Submodule (ZMod p) W :=
    Submodule.span (ZMod p) {w : W | ∃ v : V, ∃ u ∈ alg.actionKer, alg.β v u = w} ⊔
      Submodule.span (ZMod p) {w₀}
  have hge : 1 ≤ Module.finrank (ZMod p) U_K := by
    have h1 := Submodule.finrank_mono (le_sup_right : Submodule.span (ZMod p) {w₀} ≤ U_K)
    rwa [finrank_span_singleton hw₀] at h1
  have hle : Module.finrank (ZMod p) U_K ≤ 3 := (Submodule.finrank_le U_K).trans hW.le
  have hcases : Module.finrank (ZMod p) U_K = 1 ∨ Module.finrank (ZMod p) U_K = 2 ∨
      Module.finrank (ZMod p) U_K = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · exact partialSplit_h3_rank2_U0 alg hh3 hβK hχ₀ hw₀ hW₀ h1
  · exact partialSplit_h3_rank2_U1 alg hh3 hχ₀ hrk hv₀ hKχ hw₀ hW₀ hβv₀ h2
  · exact partialSplit_h3_rank2_U2 alg hW hh3 hχ₀ hrk hv₀ hKχ hw₀ hW₀ hβv₀ h3

end PartBRank2

/-! ### 2. Subcase B2: `∀ χ ≠ 0, alg.funcRank χ = 3` (`irred3`, Lemmas B5–B8) -/

section PartBIrred3

/-- **Lemma B5 (`irred3` field model):** When `dim W = 3`, `h = 3`, and every nonzero `χ` has
`funcRank χ = 3`, there is an irreducible cubic `f ∈ 𝔽_p[X]` and isomorphisms `V₀ ≃ₗ K₃`,
`W ≃ₗ K₃` (`K₃ = AdjoinRoot f`) with `Γ z w = Λ (eV z * eW w)` for a surjective `Λ`. -/
theorem h3_irred3_field_model {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W) (hW : Module.finrank (ZMod p) W = 3) (hh3 : alg.conjRank = 3)
    (hfull : ∀ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 → alg.funcRank χ = 3)
    (V₀ : Submodule (ZMod p) V) (hV₀ : IsCompl V₀ alg.actionKer) :
    ∃ (f : Polynomial (ZMod p)) (_ : Fact (Irreducible f)),
      f.natDegree = 3 ∧
      ∃ (eV : V₀ ≃ₗ[ZMod p] AdjoinRoot f) (eW : W ≃ₗ[ZMod p] AdjoinRoot f)
        (Λ : AdjoinRoot f →ₗ[ZMod p] (ZMod p × ZMod p)),
        Function.Surjective Λ ∧
        ∀ (z : V₀) (w : W), alg.Γ z.1 w = Λ (eV z * eW w) := by
  have hV₀_dim : Module.finrank (ZMod p) V₀ = 3 := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hV₀
    have h2 := finrank_range_add_ker_h3b alg.Γ
    change alg.conjRank + Module.finrank (ZMod p) alg.actionKer = Module.finrank (ZMod p) V at h2
    omega
  have hWdual_dim : Module.finrank (ZMod p) (W →ₗ[ZMod p] ZMod p) = 3 := by
    rw [finrank_linearMap_eq_h3b, hW, Module.finrank_self, mul_one]
  -- For every nonzero `χ`, `z ↦ χ ∘ Γ z` is a linear isomorphism `V₀ ≃ₗ W*`.
  let L : ((ZMod p × ZMod p) →ₗ[ZMod p] ZMod p) → V₀ →ₗ[ZMod p] (W →ₗ[ZMod p] ZMod p) :=
    fun χ => ((LinearMap.llcomp (ZMod p) W (ZMod p × ZMod p) (ZMod p) χ).comp alg.Γ).comp
      V₀.subtype
  have hL_bij : ∀ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 → Function.Bijective (L χ) := by
    intro χ hχ
    let Φ : V →ₗ[ZMod p] (W →ₗ[ZMod p] ZMod p) :=
      (LinearMap.llcomp (ZMod p) W (ZMod p × ZMod p) (ZMod p) χ).comp alg.Γ
    have hrg : LinearMap.range (L χ) = LinearMap.range Φ := by
      ext ℓ; constructor
      · rintro ⟨z, rfl⟩; exact ⟨z.1, rfl⟩
      · rintro ⟨v, rfl⟩
        have hv : v ∈ V₀ ⊔ alg.actionKer := by rw [hV₀.codisjoint.eq_top]; trivial
        obtain ⟨z, hz, k, hk, rfl⟩ := Submodule.mem_sup.mp hv
        refine ⟨⟨z, hz⟩, LinearMap.ext fun w => ?_⟩
        change χ (alg.Γ z w) = χ (alg.Γ (z + k) w)
        rw [map_add alg.Γ, LinearMap.add_apply, LinearMap.mem_ker.mp hk,
          LinearMap.zero_apply, add_zero]
    have hsurj : Function.Surjective (L χ) := LinearMap.range_eq_top.mp (by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [hrg]; change alg.funcRank χ = Module.finrank (ZMod p) (W →ₗ[ZMod p] ZMod p)
      rw [hfull χ hχ, hWdual_dim])
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hV₀_dim.trans hWdual_dim.symm)).mpr hsurj, hsurj⟩
  let χ₁ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p := LinearMap.fst (ZMod p) (ZMod p) (ZMod p)
  let χ₂ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p := LinearMap.snd (ZMod p) (ZMod p) (ZMod p)
  have hχ₁ : χ₁ ≠ 0 := fun h0 => one_ne_zero (LinearMap.congr_fun h0 (1, 0))
  have hχ₂ : χ₂ ≠ 0 := fun h0 => one_ne_zero (LinearMap.congr_fun h0 (0, 1))
  let L₁ : V₀ ≃ₗ[ZMod p] (W →ₗ[ZMod p] ZMod p) := LinearEquiv.ofBijective (L χ₁) (hL_bij χ₁ hχ₁)
  let L₂ : V₀ ≃ₗ[ZMod p] (W →ₗ[ZMod p] ZMod p) := LinearEquiv.ofBijective (L χ₂) (hL_bij χ₂ hχ₂)
  let C : V₀ →ₗ[ZMod p] V₀ := L₁.symm.toLinearMap.comp L₂.toLinearMap
  have hC_rel : ∀ (z : V₀) (w : W), (alg.Γ (C z).1 w).1 = (alg.Γ z.1 w).2 := fun z w => by
    change (L₁ (L₁.symm (L₂ z))) w = (L₂ z) w
    rw [L₁.apply_symm_apply]
  -- `f = C.charpoly` is a monic irreducible cubic over `ZMod p`.
  let f : Polynomial (ZMod p) := C.charpoly
  have hf_monic : f.Monic := LinearMap.charpoly_monic C
  have hf_deg : f.natDegree = 3 := by
    change C.charpoly.natDegree = 3
    rw [LinearMap.charpoly_natDegree, hV₀_dim]
  have hf_no_root : ∀ t : ZMod p, ¬ f.IsRoot t := fun t ht => by
    have hdet : (algebraMap (ZMod p) (Module.End (ZMod p) V₀) t - C).det = 0 := by
      rw [← LinearMap.eval_charpoly C t]; exact ht
    have hker_ne : LinearMap.ker (algebraMap (ZMod p) (Module.End (ZMod p) V₀) t - C) ≠ ⊥ :=
      LinearMap.det_eq_zero_iff_ker_ne_bot.mp hdet
    obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hCz : C z = t • z := by
      have h0 := LinearMap.mem_ker.mp hz_mem
      rw [LinearMap.sub_apply, sub_eq_zero] at h0
      exact h0.symm
    let χt : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p := t • χ₁ - χ₂
    have hχt : χt ≠ 0 := fun h0 => by
      have := LinearMap.congr_fun h0 (0, 1)
      simp [χt, χ₁, χ₂] at this
    have hLz : L χt z = 0 := LinearMap.ext fun w => by
      change t * (alg.Γ z.1 w).1 - (alg.Γ z.1 w).2 = 0
      rw [← hC_rel z w, hCz, Submodule.coe_smul_of_tower, map_smul, LinearMap.smul_apply,
        Prod.smul_fst, smul_eq_mul, sub_self]
    exact hz_ne ((hL_bij χt hχt).1 (hLz.trans (map_zero (L χt)).symm))
  have hf_irr : Irreducible f :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hf_no_root
  let : Fact (Irreducible f) := ⟨hf_irr⟩
  let K₃ := AdjoinRoot f
  let pb := AdjoinRoot.powerBasis hf_monic.ne_zero
  let : Module.Finite (ZMod p) K₃ := hf_monic.finite_adjoinRoot
  have hK₃_dim : Module.finrank (ZMod p) K₃ = 3 := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hf_deg]
  -- Build `eV : V₀ ≃ₗ K₃` intertwining `C` with multiplication by `θ = root f`.
  let act : K₃ →+* Module.End (ZMod p) V₀ :=
    Ideal.Quotient.lift (Ideal.span {f}) (Polynomial.aeval C).toRingHom fun g hg => by
      obtain ⟨h, rfl⟩ := Ideal.mem_span_singleton.mp hg
      change Polynomial.aeval C (f * h) = 0
      rw [map_mul, LinearMap.aeval_self_charpoly, zero_mul]
  have hact_smul : ∀ (r : ZMod p) (x : K₃), act (r • x) = r • act x := fun r x => by
    refine AdjoinRoot.induction_on f x fun g => ?_
    rw [AdjoinRoot.smul_mk]
    change Polynomial.aeval C (r • g) = r • Polynomial.aeval C g
    rw [map_smul]
  have hact_root : act (AdjoinRoot.root f) = C := by
    change Polynomial.aeval C Polynomial.X = C
    exact Polynomial.aeval_X C
  obtain ⟨v₁, hv₁_ne⟩ : ∃ v₁ : V₀, v₁ ≠ 0 := by
    have hpos : 0 < Module.finrank (ZMod p) V₀ := by omega
    obtain ⟨v₁, _, hv₁⟩ := exists_ne_zero_of_finrank_pos
      (by rwa [finrank_top] : 0 < Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) V₀))
    exact ⟨v₁, hv₁⟩
  let φV : K₃ →ₗ[ZMod p] V₀ :=
    { toFun := fun x => act x v₁
      map_add' := fun x y => by rw [map_add, LinearMap.add_apply]
      map_smul' := fun r x => by rw [hact_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have hφV_inj : Function.Injective φV := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    change act x v₁ = 0 at hx
    by_contra hx_ne
    have h1 : v₁ = 0 := by
      calc v₁ = act 1 v₁ := by rw [map_one]; rfl
        _ = act (x⁻¹ * x) v₁ := by rw [inv_mul_cancel₀ hx_ne]
        _ = act x⁻¹ (act x v₁) := by rw [map_mul]; rfl
        _ = act x⁻¹ 0 := by rw [hx]
        _ = 0 := map_zero _
    exact hv₁_ne h1
  have hφV_bij : Function.Bijective φV :=
    ⟨hφV_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hK₃_dim.trans hV₀_dim.symm)).mp hφV_inj⟩
  let eV : V₀ ≃ₗ[ZMod p] K₃ := (LinearEquiv.ofBijective φV hφV_bij).symm
  have heV_C : ∀ z : V₀, eV (C z) = AdjoinRoot.root f * eV z := fun z => by
    apply eV.symm.injective
    rw [eV.symm_apply_apply]
    change C z = act (AdjoinRoot.root f * eV z) v₁
    rw [map_mul, Module.End.mul_apply, hact_root]
    have hz : act (eV z) v₁ = z := eV.symm_apply_apply z
    rw [hz]
  -- Nondegenerate pairing `(x, y) ↦ ℓ (x * y)` via `ℓ = pb.basis.coord 0`.
  let i0 : Fin pb.dim := ⟨0, by rw [AdjoinRoot.powerBasis_dim, hf_deg]; omega⟩
  let i1 : Fin pb.dim := ⟨1, by rw [AdjoinRoot.powerBasis_dim, hf_deg]; omega⟩
  let ℓ : K₃ →ₗ[ZMod p] ZMod p := pb.basis.coord i0
  have hℓ_one : ℓ 1 = 1 := by
    have h0 : pb.basis i0 = 1 := by
      rw [pb.basis_eq_pow]; simp [i0]
    rw [← h0, Module.Basis.coord_apply, pb.basis.repr_self, Finsupp.single_eq_same]
  have hK₃dual_dim : Module.finrank (ZMod p) (K₃ →ₗ[ZMod p] ZMod p) = 3 := by
    rw [finrank_linearMap_eq_h3b, hK₃_dim, Module.finrank_self, mul_one]
  let pair : K₃ →ₗ[ZMod p] (K₃ →ₗ[ZMod p] ZMod p) :=
    { toFun := fun y =>
        { toFun := fun x => ℓ (x * y)
          map_add' := fun x₁ x₂ => by rw [add_mul, map_add]
          map_smul' := fun r x => by rw [smul_mul_assoc, map_smul, RingHom.id_apply] }
      map_add' := fun y₁ y₂ => LinearMap.ext fun x => by
        change ℓ (x * (y₁ + y₂)) = ℓ (x * y₁) + ℓ (x * y₂)
        rw [mul_add, map_add]
      map_smul' := fun r y => LinearMap.ext fun x => by
        change ℓ (x * (r • y)) = r * ℓ (x * y)
        rw [mul_smul_comm, map_smul, smul_eq_mul] }
  have hpair_inj : Function.Injective pair := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    by_contra hy_ne
    have h0 : ℓ (y⁻¹ * y) = 0 := LinearMap.congr_fun hy y⁻¹
    rw [inv_mul_cancel₀ hy_ne, hℓ_one] at h0
    exact one_ne_zero h0
  let ePair : K₃ ≃ₗ[ZMod p] (K₃ →ₗ[ZMod p] ZMod p) :=
    LinearEquiv.ofBijective pair ⟨hpair_inj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (hK₃_dim.trans hK₃dual_dim.symm)).mp hpair_inj⟩
  -- Build `eW : W ≃ₗ K₃` via `w ↦ (x ↦ (Γ (eV⁻¹ x) w).1)`.
  let ψW : W →ₗ[ZMod p] (K₃ →ₗ[ZMod p] ZMod p) :=
    { toFun := fun w =>
        { toFun := fun x => (alg.Γ (eV.symm x).1 w).1
          map_add' := fun x₁ x₂ => by
            rw [map_add, Submodule.coe_add, map_add, LinearMap.add_apply, Prod.fst_add]
          map_smul' := fun r x => by
            rw [map_smul, Submodule.coe_smul_of_tower, map_smul, LinearMap.smul_apply,
              Prod.smul_fst, RingHom.id_apply] }
      map_add' := fun w₁ w₂ => LinearMap.ext fun x => by
        change (alg.Γ (eV.symm x).1 (w₁ + w₂)).1 =
          (alg.Γ (eV.symm x).1 w₁).1 + (alg.Γ (eV.symm x).1 w₂).1
        rw [map_add, Prod.fst_add]
      map_smul' := fun r w => LinearMap.ext fun x => by
        change (alg.Γ (eV.symm x).1 (r • w)).1 = r • (alg.Γ (eV.symm x).1 w).1
        rw [map_smul, Prod.smul_fst] }
  have hψW_inj : Function.Injective ψW := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hall : ∀ μ : W →ₗ[ZMod p] ZMod p, μ w = 0 := fun μ => by
      obtain ⟨z, hz⟩ := L₁.surjective μ
      rw [← hz]
      have h0 := LinearMap.congr_fun hw (eV z)
      simpa [ψW, L₁, L, χ₁] using h0
    let bW := Module.finBasis (ZMod p) W
    apply bW.repr.injective
    ext i
    simpa [Module.Basis.coord_apply] using hall (bW.coord i)
  let eW : W ≃ₗ[ZMod p] K₃ :=
    (LinearEquiv.ofBijective ψW ⟨hψW_inj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (hW.trans hK₃dual_dim.symm)).mp hψW_inj⟩).trans ePair.symm
  let Λ : K₃ →ₗ[ZMod p] (ZMod p × ZMod p) :=
    { toFun := fun x => (ℓ x, ℓ (AdjoinRoot.root f * x))
      map_add' := fun x₁ x₂ => by ext <;> simp [mul_add]
      map_smul' := fun r x => by ext <;> simp }
  have hΛ_surj : Function.Surjective Λ := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    have hlt : Module.finrank (ZMod p) (LinearMap.range Λ) < 2 := by
      have hle := Submodule.finrank_le (LinearMap.range Λ)
      rw [Module.finrank_prod, Module.finrank_self] at hle
      have hneq : Module.finrank (ZMod p) (LinearMap.range Λ) ≠ 2 := fun heq =>
        hne (Submodule.eq_top_of_finrank_eq
          (by rw [heq, Module.finrank_prod, Module.finrank_self]))
      omega
    have hex_ab : ∃ a b : ZMod p, (a ≠ 0 ∨ b ≠ 0) ∧
        ∀ x : K₃, a * ℓ x + b * ℓ (AdjoinRoot.root f * x) = 0 := by
      by_cases hbot : LinearMap.range Λ = ⊥
      · refine ⟨1, 0, Or.inl one_ne_zero, fun x => ?_⟩
        have hx' : Λ x ∈ LinearMap.range Λ := ⟨x, rfl⟩
        rw [hbot] at hx'
        have h1 : ℓ x = 0 := congrArg Prod.fst ((Submodule.mem_bot _).mp hx')
        simp [h1]
      · obtain ⟨d, hd_mem, hd_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        have hrg_eq : Submodule.span (ZMod p) {d} = LinearMap.range Λ :=
          Submodule.eq_of_le_of_finrank_eq (span_singleton_le hd_mem)
            (by
              rw [finrank_span_singleton hd_ne]
              have hpos : 0 < Module.finrank (ZMod p) (LinearMap.range Λ) :=
                finrank_pos_of_ne_bot hbot
              omega)
        refine ⟨d.2, -d.1, ?_, fun x => ?_⟩
        · by_contra h0; push Not at h0
          exact hd_ne (Prod.ext (neg_eq_zero.mp h0.2) h0.1)
        · have hx : Λ x ∈ Submodule.span (ZMod p) {d} := hrg_eq ▸ ⟨x, rfl⟩
          obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hx
          have h1 : ℓ x = t * d.1 := (congrArg Prod.fst ht).symm
          have h2 : ℓ (AdjoinRoot.root f * x) = t * d.2 := (congrArg Prod.snd ht).symm
          rw [h1, h2]; ring
    obtain ⟨a, b, hab_ne, hkill⟩ := hex_ab
    have hy0 : a • (1 : K₃) + b • AdjoinRoot.root f = 0 := by
      apply hpair_inj
      ext x
      change ℓ (x * (a • (1 : K₃) + b • AdjoinRoot.root f)) = ℓ (x * 0)
      rw [mul_zero, map_zero, mul_add, mul_smul_comm, mul_smul_comm, mul_one,
        mul_comm x (AdjoinRoot.root f), map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact hkill x
    have hb0 : pb.basis i0 = 1 := by rw [pb.basis_eq_pow]; simp [i0]
    have hb1 : pb.basis i1 = AdjoinRoot.root f := by rw [pb.basis_eq_pow]; simp [i1, pb]
    rw [← hb0, ← hb1] at hy0
    have hrep := pb.basis.repr.map_eq_zero_iff.mpr hy0
    have hne01 : i0 ≠ i1 := fun h => by
      have := congrArg Fin.val h; simp [i0, i1] at this
    have ha0 : a = 0 := by
      have h0 := congrArg (fun u : Fin pb.dim →₀ ZMod p => u i0) hrep
      simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.coe_add, Finsupp.coe_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hne01, mul_one, mul_zero, add_zero, Finsupp.coe_zero,
        Pi.zero_apply] at h0
      exact h0
    have hb0' : b = 0 := by
      have h1 := congrArg (fun u : Fin pb.dim →₀ ZMod p => u i1) hrep
      simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.coe_add, Finsupp.coe_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hne01.symm, mul_one, mul_zero, zero_add, Finsupp.coe_zero,
        Pi.zero_apply] at h1
      exact h1
    exact hab_ne.elim (fun h => h ha0) (fun h => h hb0')
  have hpair_eq : ∀ (z : V₀) (w : W), alg.Γ z.1 w = Λ (eV z * eW w) := fun z w => by
    have h1 : ∀ z' : V₀, (alg.Γ z'.1 w).1 = ℓ (eV z' * eW w) := fun z' => by
      have h := LinearMap.congr_fun (ePair.apply_symm_apply (ψW w)) (eV z')
      change ℓ (eV z' * eW w) = (alg.Γ (eV.symm (eV z')).1 w).1 at h
      rw [eV.symm_apply_apply] at h
      exact h.symm
    apply Prod.ext
    · exact h1 z
    · rw [← hC_rel z w, h1 (C z), heV_C z, mul_assoc]; rfl
  exact ⟨f, ⟨hf_irr⟩, hf_deg, eV, eW, Λ, hΛ_surj, hpair_eq⟩

/-- **Lemma B6 (`irred3` `M_o` linearity):** On a 3-dimensional `𝔽_p`-field `K₃`, any
`𝔽_p`-linear map `b : K₃ →ₗ K₃` with `a * b c - c * b a ∈ 𝔽_p • δ` (`δ ≠ 0`) for all `a, c`
satisfies `b x = b 1 * x`. -/
theorem h3_irred3_Mo {p : ℕ} [Fact p.Prime] {K₃ : Type*} [Field K₃] [Algebra (ZMod p) K₃]
    (hdim : Module.finrank (ZMod p) K₃ = 3)
    {δ : K₃} (hδ : δ ≠ 0) (b : K₃ →ₗ[ZMod p] K₃)
    (hMo : ∀ a c : K₃, ∃ t : ZMod p, a * b c - c * b a = t • δ) :
    ∀ x : K₃, b x = b 1 * x := by
  have : Module.Finite (ZMod p) K₃ := Module.finite_of_finrank_pos (by omega)
  let g : K₃ →ₗ[ZMod p] K₃ :=
    { toFun := fun x => b x - b 1 * x
      map_add' := fun x y => by rw [map_add, mul_add]; ring
      map_smul' := fun r x => by
        rw [map_smul, RingHom.id_apply, mul_smul_comm, smul_sub] }
  have hg1 : g 1 = 0 := by change b 1 - b 1 * 1 = 0; ring
  have hg_Mo : ∀ a c : K₃, ∃ t : ZMod p, a * g c - c * g a = t • δ := fun a c => by
    obtain ⟨t, ht⟩ := hMo a c
    refine ⟨t, ?_⟩
    calc a * g c - c * g a
        = a * (b c - b 1 * c) - c * (b a - b 1 * a) := rfl
      _ = a * b c - c * b a := by ring
      _ = t • δ := ht
  have hg_span : ∀ c : K₃, ∃ t : ZMod p, g c = t • δ := fun c => by
    obtain ⟨t, ht⟩ := hg_Mo 1 c
    rw [one_mul, hg1, mul_zero, sub_zero] at ht
    exact ⟨t, ht⟩
  choose φ_fun hφ_spec using hg_span
  let φ : K₃ →ₗ[ZMod p] ZMod p :=
    { toFun := φ_fun
      map_add' := fun c₁ c₂ => by
        have h : (φ_fun (c₁ + c₂) - (φ_fun c₁ + φ_fun c₂)) • δ = 0 := by
          rw [sub_smul, add_smul, ← hφ_spec, ← hφ_spec, ← hφ_spec, map_add, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hδ)
      map_smul' := fun r c => by
        have h : (φ_fun (r • c) - r * φ_fun c) • δ = 0 := by
          rw [sub_smul, mul_smul, ← hφ_spec, ← hφ_spec, map_smul, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hδ) }
  have hrel : ∀ a c : K₃, ∃ t : ZMod p, φ c • a - φ a • c = t • (1 : K₃) := fun a c => by
    obtain ⟨t, ht⟩ := hg_Mo a c
    refine ⟨t, ?_⟩
    apply mul_right_cancel₀ hδ
    calc (φ c • a - φ a • c) * δ
        = a * (φ_fun c • δ) - c * (φ_fun a • δ) := by
            change (φ_fun c • a - φ_fun a • c) * δ = _
            rw [sub_mul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
              mul_comm a δ, mul_comm c δ]
      _ = a * g c - c * g a := by rw [← hφ_spec c, ← hφ_spec a]
      _ = t • δ := ht
      _ = (t • (1 : K₃)) * δ := by rw [smul_mul_assoc, one_mul]
  have hφ_zero : φ = 0 := by
    by_contra hφ_ne
    have hrg_pos : 0 < Module.finrank (ZMod p) (LinearMap.range φ) := by
      have hne : LinearMap.range φ ≠ ⊥ := fun hb => hφ_ne (LinearMap.ext fun x => by
        have hx : φ x ∈ LinearMap.range φ := ⟨x, rfl⟩
        rw [hb] at hx
        exact (Submodule.mem_bot _).mp hx)
      exact finrank_pos_of_ne_bot hne
    have hrg_le : Module.finrank (ZMod p) (LinearMap.range φ) ≤ 1 := by
      simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range φ)
    have hker_dim : Module.finrank (ZMod p) (LinearMap.ker φ) = 2 := by
      have h := finrank_range_add_ker_h3b φ; omega
    have hex_c : ∃ c : K₃, φ c = 1 := by
      have hex : ∃ c₀ : K₃, φ c₀ ≠ 0 := by
        by_contra hall; push Not at hall
        exact hφ_ne (LinearMap.ext hall)
      obtain ⟨c₀, hc₀⟩ := hex
      exact ⟨(φ c₀)⁻¹ • c₀, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hc₀]⟩
    obtain ⟨c, hc⟩ := hex_c
    have hex_a : ∃ a ∈ LinearMap.ker φ, a ∉ Submodule.span (ZMod p) {(1 : K₃)} := by
      by_contra hall; push Not at hall
      have hle : LinearMap.ker φ ≤ Submodule.span (ZMod p) {(1 : K₃)} := hall
      have h1 := Submodule.finrank_mono hle
      rw [finrank_span_singleton (one_ne_zero : (1 : K₃) ≠ 0), hker_dim] at h1
      omega
    obtain ⟨a, ha_ker, ha_not⟩ := hex_a
    obtain ⟨t, ht⟩ := hrel a c
    rw [hc, LinearMap.mem_ker.mp ha_ker, one_smul, zero_smul, sub_zero] at ht
    exact ha_not (ht ▸ Submodule.mem_span_singleton.mpr ⟨t, rfl⟩)
  intro x
  have hgx : g x = 0 := by
    rw [hφ_spec x]
    change φ x • δ = 0
    rw [hφ_zero, LinearMap.zero_apply, zero_smul]
  exact sub_eq_zero.mp hgx

private theorem card_quad_roots_le_two {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a b c : F) (ha : a ≠ 0) :
    (Finset.univ.filter (fun t : F => a * t ^ 2 + b * t + c = 0)).card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  have h3 : 2 < Fintype.card {t : F // a * t ^ 2 + b * t + c = 0} := by
    simpa [Fintype.card_subtype] using hgt
  obtain ⟨⟨t1, hr1⟩, ⟨t2, hr2⟩, ⟨t3, hr3⟩, hne12, hne13, hne23⟩ := Fintype.two_lt_card_iff.mp h3
  have h12 : t1 ≠ t2 := fun h => hne12 (Subtype.ext h)
  have h13 : t1 ≠ t3 := fun h => hne13 (Subtype.ext h)
  have h23 : t2 ≠ t3 := fun h => hne23 (Subtype.ext h)
  have hdiff : ∀ x y : F, a * x ^ 2 + b * x + c = 0 → a * y ^ 2 + b * y + c = 0 →
      x ≠ y → a * (x + y) + b = 0 := fun x y hx hy hxy => by
    have hmul : (a * (x + y) + b) * (x - y) = 0 := by
      linear_combination hx - hy
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hxy)
  have h12' := hdiff t1 t2 hr1 hr2 h12
  have h13' := hdiff t1 t3 hr1 hr3 h13
  have hsub : a * (t2 - t3) = 0 := by linear_combination h12' - h13'
  exact h23 (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left ha))

/-- **Lemma B7 (Finite-field quadratic Schwartz-Zippel):** Over any finite field `F`, a nonzero
homogeneous quadratic form `∑ r l, d r l * Z r * Z l` is nonzero on at least
`(|F| - 2) / |F|` of all `Z : Fin m → F`. -/
theorem card_quad_ne_zero_ge {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (d : Fin m → Fin m → F)
    (hP : ∃ Z₀ : Fin m → F, ∑ r, ∑ l, d r l * Z₀ r * Z₀ l ≠ 0) :
    (Fintype.card F - 2) * (Fintype.card F) ^ m ≤
      Fintype.card F *
        Nat.card {Z : Fin m → F // ∑ r, ∑ l, d r l * Z r * Z l ≠ 0} := by
  classical
  let P : (Fin m → F) → F := fun Z => ∑ r, ∑ l, d r l * Z r * Z l
  obtain ⟨Z₀, hZ₀⟩ := hP
  have hline : ∀ W : Fin m → F,
      Fintype.card F - 2 ≤
        Nat.card {t : F // P (fun i => W i + t * Z₀ i) ≠ 0} := fun W => by
    let B : F := ∑ r, ∑ l, d r l * (W r * Z₀ l + Z₀ r * W l)
    have hexp : ∀ t : F, P (fun i => W i + t * Z₀ i) = P Z₀ * t ^ 2 + B * t + P W := fun t => by
      dsimp only [P, B]
      simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => by ring
    have hzero_le :
        (Finset.univ.filter (fun t : F => P (fun i => W i + t * Z₀ i) = 0)).card ≤ 2 := by
      have heq : (Finset.univ.filter (fun t : F => P (fun i => W i + t * Z₀ i) = 0)) =
          Finset.univ.filter (fun t : F => P Z₀ * t ^ 2 + B * t + P W = 0) := by
        ext t; simp [hexp]
      rw [heq]
      exact card_quad_roots_le_two (P Z₀) B (P W) hZ₀
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F))
      (fun t : F => P (fun i => W i + t * Z₀ i) = 0)
    have hne_eq : (Finset.univ.filter (fun t : F => ¬ P (fun i => W i + t * Z₀ i) = 0)) =
        Finset.univ.filter (fun t : F => P (fun i => W i + t * Z₀ i) ≠ 0) := rfl
    rw [Finset.card_univ, hne_eq] at htot
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    omega
  let S := {Wt : (Fin m → F) × F // P (fun i => Wt.1 i + Wt.2 * Z₀ i) ≠ 0}
  have h1 : Nat.card S = Fintype.card F * Nat.card {Z : Fin m → F // P Z ≠ 0} := by
    let e : S ≃ F × {Z : Fin m → F // P Z ≠ 0} :=
      { toFun := fun ⟨⟨W, t⟩, h⟩ => (t, ⟨fun i => W i + t * Z₀ i, h⟩)
        invFun := fun ⟨t, ⟨Z, h⟩⟩ => ⟨(fun i => Z i - t * Z₀ i, t), by
          have : (fun i => Z i - t * Z₀ i + t * Z₀ i) = Z := funext fun i => sub_add_cancel _ _
          rwa [this]⟩
        left_inv := fun ⟨⟨W, t⟩, _⟩ => Subtype.ext (Prod.ext (funext fun i => by simp) rfl)
        right_inv := fun ⟨t, ⟨Z, _⟩⟩ => Prod.ext rfl (Subtype.ext (funext fun i => by simp)) }
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card]
  have h2 : Nat.card S =
      ∑ W : Fin m → F, Nat.card {t : F // P (fun i => W i + t * Z₀ i) ≠ 0} := by
    let e : S ≃ Σ W : Fin m → F, {t : F // P (fun i => W i + t * Z₀ i) ≠ 0} :=
      { toFun := fun ⟨⟨W, t⟩, h⟩ => ⟨W, ⟨t, h⟩⟩
        invFun := fun ⟨W, ⟨t, h⟩⟩ => ⟨(W, t), h⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun W _ => (Nat.card_eq_fintype_card).symm
  rw [← h1, h2]
  calc (Fintype.card F - 2) * (Fintype.card F) ^ m
      = ∑ _W : Fin m → F, (Fintype.card F - 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            smul_eq_mul, mul_comm]
    _ ≤ ∑ W : Fin m → F, Nat.card {t : F // P (fun i => W i + t * Z₀ i) ≠ 0} :=
          Finset.sum_le_sum fun W _ => hline W

private def h3QuadForm {F : Type*} [CommRing F] {m : ℕ} (d : Fin m → Fin m → F)
    (Z : Fin m → F) : F :=
  ∑ r : Fin m, ∑ l : Fin m, d r l * Z r * Z l

private theorem h3_irred3_exists_pair {p : ℕ} [Fact p.Prime] {K₃ : Type*} [Field K₃]
    [Algebra (ZMod p) K₃] {θ : K₃}
    (h1θ_ind : ∀ x y : ZMod p, x • θ + y • (1 : K₃) = 0 → x = 0 ∧ y = 0)
    {m : ℕ} (c : Fin m → Fin m → Fin m → ZMod p) (s₀ : Fin m) (a₀ : Fin m → ZMod p)
    (ha₀_ne : (∑ r : Fin m, ∑ l : Fin m, (c r s₀ l - c s₀ r l) * a₀ r * a₀ l) ≠ 0) :
    let dK : Fin m → Fin m → Fin m → K₃ :=
      fun s r l => algebraMap (ZMod p) K₃ (c r s l - c s r l)
    ∃ (s₁ : Fin m) (Z₀ : Fin m → K₃),
      h3QuadForm (dK s₀) Z₀ ≠ 0 ∧
      ∀ r : ZMod p, h3QuadForm (dK s₁) Z₀ ≠ r • h3QuadForm (dK s₀) Z₀ := by
  classical
  let dK : Fin m → Fin m → Fin m → K₃ :=
    fun s r l => algebraMap (ZMod p) K₃ (c r s l - c s r l)
  let P : Fin m → (Fin m → K₃) → K₃ := fun s Z => h3QuadForm (dK s) Z
  have hEuler : ∀ Z : Fin m → K₃, ∑ s : Fin m, Z s * P s Z = 0 := fun Z => by
    have hexp : ∀ s : Fin m, Z s * P s Z =
        (∑ r : Fin m, ∑ l : Fin m, algebraMap (ZMod p) K₃ (c r s l) * Z r * Z l * Z s) -
        (∑ r : Fin m, ∑ l : Fin m, algebraMap (ZMod p) K₃ (c s r l) * Z r * Z l * Z s) := by
      intro s
      dsimp only [P, h3QuadForm, dK]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => by rw [map_sub]; ring
    simp_rw [hexp, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun l _ => by ring
  let Z₀ : Fin m → K₃ := fun i => if i = s₀ then θ else algebraMap (ZMod p) K₃ (a₀ i)
  have hPZ₀_ne : P s₀ Z₀ ≠ 0 := by
    let A : ZMod p := ∑ r : Fin m, (c r s₀ s₀ - c s₀ r s₀) * a₀ r
    let B : ZMod p :=
      ∑ r : Fin m, ∑ l ∈ Finset.univ.erase s₀, (c r s₀ l - c s₀ r l) * a₀ r * a₀ l
    have hAB_ne : A ≠ 0 ∨ B ≠ 0 := by
      by_contra h0; push Not at h0
      apply ha₀_ne
      have htot : A * a₀ s₀ + B =
          ∑ r : Fin m, ∑ l : Fin m, (c r s₀ l - c s₀ r l) * a₀ r * a₀ l := by
        dsimp only [A, B]
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)]
      rw [← htot, h0.1, h0.2, zero_mul, add_zero]
    have hP_eq : P s₀ Z₀ = A • θ + B • (1 : K₃) := by
      dsimp only [P, h3QuadForm, dK, A, B]
      rw [Algebra.smul_def, Algebra.smul_def, mul_one, map_sum, map_sum, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hrs : r = s₀
      · subst hrs
        simp only [sub_self, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀), map_sum]
        congr 1
        · simp only [Z₀, hrs, ↓reduceIte, map_mul, map_sub]
        · refine Finset.sum_congr rfl fun l hl => ?_
          have hls : l ≠ s₀ := Finset.ne_of_mem_erase hl
          simp only [Z₀, hrs, hls, ↓reduceIte, map_mul, map_sub]
    intro h0
    rw [hP_eq] at h0
    obtain ⟨hA0, hB0⟩ := h1θ_ind A B h0
    exact hAB_ne.elim (fun h => h hA0) (fun h => h hB0)
  have hex_s₁ : ∃ s₁ : Fin m, ∀ r : ZMod p, P s₁ Z₀ ≠ r • P s₀ Z₀ := by
    by_contra hall; push Not at hall
    choose r hr using hall
    have hrs₀ : r s₀ = 1 := by
      have h1 : (r s₀ - 1) • P s₀ Z₀ = 0 := by
        rw [sub_smul, one_smul, ← hr s₀, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hPZ₀_ne)
    have hsum0 : (∑ s : Fin m, r s • Z₀ s) * P s₀ Z₀ = 0 := by
      calc (∑ s : Fin m, r s • Z₀ s) * P s₀ Z₀
          = ∑ s : Fin m, Z₀ s * (r s • P s₀ Z₀) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun s _ => by
                rw [smul_mul_assoc, mul_smul_comm]
        _ = ∑ s : Fin m, Z₀ s * P s Z₀ := Finset.sum_congr rfl fun s _ => by rw [hr s]
        _ = 0 := hEuler Z₀
    have hlin0 : ∑ s : Fin m, r s • Z₀ s = 0 := (mul_eq_zero.mp hsum0).resolve_right hPZ₀_ne
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)] at hlin0
    have hrest : (∑ s ∈ Finset.univ.erase s₀, r s • Z₀ s) =
        (∑ s ∈ Finset.univ.erase s₀, r s * a₀ s) • (1 : K₃) := by
      rw [Algebra.smul_def, mul_one, map_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hne : s ≠ s₀ := Finset.ne_of_mem_erase hs
      simp only [Z₀, hne, ↓reduceIte, Algebra.smul_def, map_mul]
    rw [hrest, hrs₀] at hlin0
    simp only [Z₀, ↓reduceIte] at hlin0
    exact one_ne_zero (h1θ_ind 1 _ hlin0).1
  obtain ⟨s₁, hs₁⟩ := hex_s₁
  exact ⟨s₁, Z₀, hPZ₀_ne, hs₁⟩

private theorem h3_irred3_card_good_G {p : ℕ} [Fact p.Prime] {K₃ : Type*} [Field K₃]
    [Algebra (ZMod p) K₃] [Fintype K₃] (hK₃_dim : Module.finrank (ZMod p) K₃ = 3)
    {δ γ_star : K₃} (hδ_ne : δ ≠ 0) (hγ_star : γ_star ≠ 0)
    {m : ℕ} (d₀ d₁ : Fin m → Fin m → K₃) (Z₀ : Fin m → K₃)
    (hZ₀_ne : h3QuadForm d₀ Z₀ ≠ 0)
    (hZ₀_ind : ∀ r : ZMod p, h3QuadForm d₁ Z₀ ≠ r • h3QuadForm d₀ Z₀) :
    Nat.card (Fin m → K₃) ≤ p ^ 3 *
      Nat.card {Z : Fin m → K₃ //
        (h3QuadForm d₀ Z ≠ 0 ∧ ∀ r : ZMod p, h3QuadForm d₁ Z ≠ r • h3QuadForm d₀ Z) ∧
        δ ∉ Submodule.span (ZMod p) {γ_star * h3QuadForm d₀ Z, γ_star * h3QuadForm d₁ Z}} := by
  classical
  have hp : p.Prime := Fact.out
  let : Module.Finite (ZMod p) K₃ := Module.Finite.of_finite
  have hK₃_card : Fintype.card K₃ = p ^ 3 := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod,
      hK₃_dim]
  let P0 : (Fin m → K₃) → K₃ := h3QuadForm d₀
  let P1 : (Fin m → K₃) → K₃ := h3QuadForm d₁
  let E : Set (Fin m → K₃) := {Z | P0 Z ≠ 0 ∧ ∀ r : ZMod p, P1 Z ≠ r • P0 Z}
  have hE_card : (p ^ 3 - (2 * p + 2)) * (p ^ 3) ^ m ≤
      p ^ 3 * Nat.card {Z : Fin m → K₃ // Z ∈ E} := by
    have hline : ∀ W : Fin m → K₃,
        p ^ 3 - (2 * p + 2) ≤ Nat.card {t : K₃ // (fun i => W i + t * Z₀ i) ∈ E} := fun W => by
      let B0 : K₃ := ∑ r, ∑ l, d₀ r l * (W r * Z₀ l + Z₀ r * W l)
      let B1 : K₃ := ∑ r, ∑ l, d₁ r l * (W r * Z₀ l + Z₀ r * W l)
      have hexp0 : ∀ t : K₃, P0 (fun i => W i + t * Z₀ i) = P0 Z₀ * t ^ 2 + B0 * t + P0 W :=
        fun t => by
          dsimp only [P0, h3QuadForm, B0]
          simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => by ring
      have hexp1 : ∀ t : K₃, P1 (fun i => W i + t * Z₀ i) = P1 Z₀ * t ^ 2 + B1 * t + P1 W :=
        fun t => by
          dsimp only [P1, h3QuadForm, B1]
          simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => by ring
      let S_bad : Finset K₃ :=
        Finset.univ.filter (fun t => (fun i => W i + t * Z₀ i) ∉ E)
      let S0 : Finset K₃ := Finset.univ.filter (fun t => P0 (fun i => W i + t * Z₀ i) = 0)
      let Sr : ZMod p → Finset K₃ := fun r =>
        Finset.univ.filter
          (fun t => P1 (fun i => W i + t * Z₀ i) - r • P0 (fun i => W i + t * Z₀ i) = 0)
      have hsub : S_bad ⊆ S0 ∪ Finset.univ.biUnion Sr := by
        intro t ht
        rw [Finset.mem_filter] at ht
        simp only [E, Set.mem_ofPred_eq, not_and, not_forall, not_not] at ht
        rw [Finset.mem_union, Finset.mem_biUnion]
        by_cases h0 : P0 (fun i => W i + t * Z₀ i) = 0
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h0⟩)
        · obtain ⟨r, hr⟩ := ht.2 h0
          exact Or.inr ⟨r, Finset.mem_univ r,
            Finset.mem_filter.mpr ⟨Finset.mem_univ t, sub_eq_zero.mpr hr⟩⟩
      have hS0_le : S0.card ≤ 2 := by
        have heq : S0 = Finset.univ.filter (fun t : K₃ => P0 Z₀ * t ^ 2 + B0 * t + P0 W = 0) := by
          ext t; simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, hexp0]
        rw [heq]; exact card_quad_roots_le_two (P0 Z₀) B0 (P0 W) hZ₀_ne
      have hSr_le : ∀ r : ZMod p, (Sr r).card ≤ 2 := fun r => by
        have hrew : ∀ t : K₃,
            P1 (fun i => W i + t * Z₀ i) - r • P0 (fun i => W i + t * Z₀ i) =
            (P1 Z₀ - r • P0 Z₀) * t ^ 2 + (B1 - r • B0) * t + (P1 W - r • P0 W) := fun t => by
          rw [hexp0, hexp1, smul_add, smul_add, Algebra.smul_def, Algebra.smul_def,
            Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
          ring
        have heq : Sr r = Finset.univ.filter (fun t : K₃ =>
            (P1 Z₀ - r • P0 Z₀) * t ^ 2 + (B1 - r • B0) * t + (P1 W - r • P0 W) = 0) := by
          ext t; simp only [Sr, Finset.mem_filter, Finset.mem_univ, true_and, hrew]
        rw [heq]
        exact card_quad_roots_le_two (P1 Z₀ - r • P0 Z₀) (B1 - r • B0) (P1 W - r • P0 W)
          (sub_ne_zero.mpr (hZ₀_ind r))
      have hbad_le : S_bad.card ≤ 2 * p + 2 := by
        calc S_bad.card ≤ (S0 ∪ Finset.univ.biUnion Sr).card := Finset.card_le_card hsub
          _ ≤ S0.card + (Finset.univ.biUnion Sr).card := Finset.card_union_le _ _
          _ ≤ S0.card + ∑ r : ZMod p, (Sr r).card :=
                Nat.add_le_add_left Finset.card_biUnion_le _
          _ ≤ 2 + ∑ _r : ZMod p, 2 :=
                Nat.add_le_add hS0_le (Finset.sum_le_sum fun r _ => hSr_le r)
          _ = 2 * p + 2 := by
                rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]; omega
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K₃))
        (fun t : K₃ => (fun i => W i + t * Z₀ i) ∈ E)
      have hbad_eq : Finset.univ.filter (fun t : K₃ => ¬ (fun i => W i + t * Z₀ i) ∈ E) =
          S_bad := rfl
      rw [Finset.card_univ, hK₃_card, hbad_eq] at htot
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      omega
    let S := {Wt : (Fin m → K₃) × K₃ // (fun i => Wt.1 i + Wt.2 * Z₀ i) ∈ E}
    have h1 : Nat.card S = p ^ 3 * Nat.card {Z : Fin m → K₃ // Z ∈ E} := by
      let e : S ≃ K₃ × {Z : Fin m → K₃ // Z ∈ E} :=
        { toFun := fun ⟨⟨W, t⟩, h⟩ => (t, ⟨fun i => W i + t * Z₀ i, h⟩)
          invFun := fun ⟨t, ⟨Z, h⟩⟩ => ⟨(fun i => Z i - t * Z₀ i, t), by
            have : (fun i => Z i - t * Z₀ i + t * Z₀ i) = Z := funext fun i => sub_add_cancel _ _
            rwa [this]⟩
          left_inv := fun ⟨⟨W, t⟩, _⟩ => Subtype.ext (Prod.ext (funext fun i => by simp) rfl)
          right_inv := fun ⟨t, ⟨Z, _⟩⟩ => Prod.ext rfl (Subtype.ext (funext fun i => by simp)) }
      rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, hK₃_card]
    have h2 : Nat.card S =
        ∑ W : Fin m → K₃, Nat.card {t : K₃ // (fun i => W i + t * Z₀ i) ∈ E} := by
      let e : S ≃ Σ W : Fin m → K₃, {t : K₃ // (fun i => W i + t * Z₀ i) ∈ E} :=
        { toFun := fun ⟨⟨W, t⟩, h⟩ => ⟨W, ⟨t, h⟩⟩
          invFun := fun ⟨W, ⟨t, h⟩⟩ => ⟨(W, t), h⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
      exact Finset.sum_congr rfl fun W _ => (Nat.card_eq_fintype_card).symm
    rw [← h1, h2]
    calc (p ^ 3 - (2 * p + 2)) * (p ^ 3) ^ m
        = ∑ _W : Fin m → K₃, (p ^ 3 - (2 * p + 2)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hK₃_card,
              smul_eq_mul, mul_comm]
      _ ≤ ∑ W : Fin m → K₃, Nat.card {t : K₃ // (fun i => W i + t * Z₀ i) ∈ E} :=
            Finset.sum_le_sum fun W _ => hline W
  let G : Set (Fin m → K₃) :=
    {Z | Z ∈ E ∧ δ ∉ Submodule.span (ZMod p) {γ_star * P0 Z, γ_star * P1 Z}}
  have hQ_scale : ∀ (d : Fin m → Fin m → K₃) (lam : K₃) (Z : Fin m → K₃),
      h3QuadForm d (fun i => lam * Z i) = lam ^ 2 * h3QuadForm d Z := fun d lam Z => by
    dsimp only [h3QuadForm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  have hE_scale : ∀ (Z : Fin m → K₃) (lam : K₃), Z ∈ E → lam ≠ 0 →
      (fun i => lam * Z i) ∈ E := fun Z lam hZ hlam => by
    refine ⟨?_, fun r hr => ?_⟩
    · change h3QuadForm d₀ _ ≠ 0
      rw [hQ_scale]; exact mul_ne_zero (pow_ne_zero 2 hlam) hZ.1
    · change h3QuadForm d₁ _ = r • h3QuadForm d₀ _ at hr
      rw [hQ_scale, hQ_scale, ← mul_smul_comm] at hr
      exact hZ.2 r (mul_left_cancel₀ (pow_ne_zero 2 hlam) hr)
  have hS_dim : ∀ Z ∈ E,
      Module.finrank (ZMod p) (Submodule.span (ZMod p) {γ_star * P0 Z, γ_star * P1 Z}) = 2 := by
    intro Z hZ
    have hnot : γ_star * P1 Z ∉ Submodule.span (ZMod p) {γ_star * P0 Z} := by
      intro hm
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hm
      rw [← mul_smul_comm] at hr
      exact hZ.2 r (mul_left_cancel₀ hγ_star hr.symm)
    have hpair : Submodule.span (ZMod p) ({γ_star * P0 Z, γ_star * P1 Z} : Set K₃) =
        Submodule.span (ZMod p) {γ_star * P1 Z} ⊔ Submodule.span (ZMod p) {γ_star * P0 Z} := by
      rw [← Submodule.span_union, Set.singleton_union, Set.pair_comm]
    rw [hpair, sup_span_singleton_finrank_eq hnot,
      finrank_span_singleton (mul_ne_zero hγ_star hZ.1)]
  let K₃nz := {x : K₃ // x ≠ 0}
  have hK₃nz_card : Nat.card K₃nz = p ^ 3 - 1 := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K₃))
      (fun x : K₃ => x = 0)
    have h1 : (Finset.univ.filter (fun x : K₃ => x = 0)).card = 1 := by
      rw [Finset.filter_eq' Finset.univ (0 : K₃)]; simp
    have hne : (Finset.univ.filter (fun x : K₃ => ¬ x = 0)) =
        Finset.univ.filter (fun x : K₃ => x ≠ 0) := rfl
    rw [Finset.card_univ, hK₃_card, h1, hne] at htot
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    omega
  let B_cnt : ℕ := if p = 2 then 4 else p ^ 3 - 2 * p ^ 2 + 1
  have hgood_lam : ∀ Z ∈ E,
      B_cnt ≤ Nat.card {lam : K₃nz // (fun i => lam.1 * Z i) ∈ G} := fun Z hZ => by
    let SZ : Submodule (ZMod p) K₃ := Submodule.span (ZMod p) {γ_star * P0 Z, γ_star * P1 Z}
    have hSZ_card : Nat.card SZ = p ^ 2 := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, hS_dim Z hZ]
    let SZ_nz := {y : SZ // y.1 ≠ 0}
    have hSZ_nz_card : Nat.card SZ_nz = p ^ 2 - 1 := by
      let : Fintype SZ := Fintype.ofFinite SZ
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset SZ))
        (fun y : SZ => y.1 = 0)
      have h1 : (Finset.univ.filter (fun y : SZ => y.1 = 0)).card = 1 := by
        have hsing : Finset.univ.filter (fun y : SZ => y.1 = 0) = {(0 : SZ)} := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Subtype.ext_iff, Submodule.coe_zero]
        rw [hsing, Finset.card_singleton]
      have hne : (Finset.univ.filter (fun y : SZ => ¬ y.1 = 0)) =
          Finset.univ.filter (fun y : SZ => y.1 ≠ 0) := rfl
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hSZ_card, h1, hne] at htot
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      omega
    let BadZ := {lam : K₃nz // (fun i => lam.1 * Z i) ∉ G}
    have hmem_SZ : ∀ lam : BadZ, (lam.1.1 ^ 2)⁻¹ * δ ∈ SZ := fun lam => by
      have hE' := hE_scale Z lam.1.1 hZ lam.1.2
      have hδ_in : δ ∈ Submodule.span (ZMod p)
          {γ_star * P0 (fun i => lam.1.1 * Z i), γ_star * P1 (fun i => lam.1.1 * Z i)} := by
        by_contra hnot
        exact lam.2 ⟨hE', hnot⟩
      obtain ⟨c0, c1, hc⟩ := Submodule.mem_span_pair.mp hδ_in
      change c0 • (γ_star * h3QuadForm d₀ _) + c1 • (γ_star * h3QuadForm d₁ _) = δ at hc
      rw [hQ_scale, hQ_scale] at hc
      have hrew : (lam.1.1 ^ 2)⁻¹ * δ = c0 • (γ_star * P0 Z) + c1 • (γ_star * P1 Z) := by
        have hmul : lam.1.1 ^ 2 * (c0 • (γ_star * P0 Z) + c1 • (γ_star * P1 Z)) = δ := by
          rw [mul_add, mul_smul_comm, mul_smul_comm,
            show lam.1.1 ^ 2 * (γ_star * P0 Z) = γ_star * (lam.1.1 ^ 2 * P0 Z) by ring,
            show lam.1.1 ^ 2 * (γ_star * P1 Z) = γ_star * (lam.1.1 ^ 2 * P1 Z) by ring]
          exact hc
        rw [← hmul, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 lam.1.2), one_mul]
      rw [hrew]; exact Submodule.mem_span_pair.mpr ⟨c0, c1, rfl⟩
    let φ : BadZ → SZ_nz := fun lam =>
      ⟨⟨(lam.1.1 ^ 2)⁻¹ * δ, hmem_SZ lam⟩,
        mul_ne_zero (inv_ne_zero (pow_ne_zero 2 lam.1.2)) hδ_ne⟩
    have hφ_sq : ∀ l1 l2 : BadZ, φ l1 = φ l2 → l1.1.1 ^ 2 = l2.1.1 ^ 2 := fun l1 l2 heq => by
      have h1 : (l1.1.1 ^ 2)⁻¹ * δ = (l2.1.1 ^ 2)⁻¹ * δ :=
        congrArg (fun y : SZ_nz => y.1.1) heq
      exact inv_injective (mul_right_cancel₀ hδ_ne h1)
    have htot : Nat.card BadZ + Nat.card {lam : K₃nz // (fun i => lam.1 * Z i) ∈ G} =
        p ^ 3 - 1 := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K₃nz))
        (fun lam : K₃nz => (fun i => lam.1 * Z i) ∈ G)
      have hnot : (Finset.univ.filter (fun lam : K₃nz => ¬ (fun i => lam.1 * Z i) ∈ G)) =
          Finset.univ.filter (fun lam : K₃nz => (fun i => lam.1 * Z i) ∉ G) := rfl
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hK₃nz_card, hnot] at h
      simp only [BadZ, Nat.card_eq_fintype_card, Fintype.card_subtype]
      omega
    dsimp only [B_cnt]
    split_ifs with hp2
    · have h2zero : (2 : K₃) = 0 := by
        have h : (2 : ZMod p) = 0 := by subst hp2; rfl
        calc (2 : K₃) = algebraMap (ZMod p) K₃ (2 : ZMod p) :=
              (map_ofNat (algebraMap (ZMod p) K₃) 2).symm
          _ = 0 := by rw [h, map_zero]
      have hφ_inj : Function.Injective φ := fun l1 l2 heq => by
        have hsq := hφ_sq l1 l2 heq
        have hdiff : (l1.1.1 - l2.1.1) ^ 2 = 0 := by
          calc (l1.1.1 - l2.1.1) ^ 2
              = l1.1.1 ^ 2 - 2 * l1.1.1 * l2.1.1 + l2.1.1 ^ 2 := by ring
            _ = 2 * l2.1.1 ^ 2 - 2 * l1.1.1 * l2.1.1 := by rw [hsq]; ring
            _ = 0 := by rw [h2zero]; ring
        have h0 : l1.1.1 - l2.1.1 = 0 := mul_self_eq_zero.mp (by rwa [← sq])
        exact Subtype.ext (Subtype.ext (sub_eq_zero.mp h0))
      have hbad : Nat.card BadZ ≤ 3 := by
        have := (Nat.card_le_card_of_injective φ hφ_inj).trans hSZ_nz_card.le
        subst hp2; omega
      subst hp2; omega
    · have hfib_le : ∀ y : SZ_nz, Nat.card {lam : BadZ // φ lam = y} ≤ 2 := fun y => by
        by_contra hgt; push Not at hgt
        have h3 : 2 < Fintype.card {lam : BadZ // φ lam = y} := by
          rwa [← Nat.card_eq_fintype_card]
        obtain ⟨⟨l1, hl1⟩, ⟨l2, hl2⟩, ⟨l3, hl3⟩, hne12, hne13, hne23⟩ :=
          Fintype.two_lt_card_iff.mp h3
        have h12 : l1.1.1 = l2.1.1 ∨ l1.1.1 = -l2.1.1 := by
          have hsq := hφ_sq l1 l2 (hl1.trans hl2.symm)
          have hm : (l1.1.1 - l2.1.1) * (l1.1.1 + l2.1.1) = 0 := by linear_combination hsq
          rcases mul_eq_zero.mp hm with h | h
          · exact Or.inl (sub_eq_zero.mp h)
          · exact Or.inr (eq_neg_of_add_eq_zero_left h)
        have h13 : l1.1.1 = l3.1.1 ∨ l1.1.1 = -l3.1.1 := by
          have hsq := hφ_sq l1 l3 (hl1.trans hl3.symm)
          have hm : (l1.1.1 - l3.1.1) * (l1.1.1 + l3.1.1) = 0 := by linear_combination hsq
          rcases mul_eq_zero.mp hm with h | h
          · exact Or.inl (sub_eq_zero.mp h)
          · exact Or.inr (eq_neg_of_add_eq_zero_left h)
        rcases h12 with h12 | h12
        · exact hne12 (Subtype.ext (Subtype.ext (Subtype.ext h12)))
        · rcases h13 with h13 | h13
          · exact hne13 (Subtype.ext (Subtype.ext (Subtype.ext h13)))
          · exact hne23 (Subtype.ext (Subtype.ext (Subtype.ext
              (neg_injective (h12.symm.trans h13)))))
      let eSig : BadZ ≃ Σ y : SZ_nz, {lam : BadZ // φ lam = y} :=
        { toFun := fun l => ⟨φ l, ⟨l, rfl⟩⟩
          invFun := fun p => p.2.1
          left_inv := fun _ => rfl
          right_inv := fun ⟨y, ⟨l, h⟩⟩ => by subst h; rfl }
      have hbad : Nat.card BadZ ≤ 2 * (p ^ 2 - 1) := by
        rw [Nat.card_congr eSig, Nat.card_eq_fintype_card, Fintype.card_sigma]
        calc ∑ y : SZ_nz, Fintype.card {lam : BadZ // φ lam = y}
            ≤ ∑ _y : SZ_nz, 2 := Finset.sum_le_sum fun y _ => by
                rw [← Nat.card_eq_fintype_card]; exact hfib_le y
          _ = 2 * (p ^ 2 - 1) := by
                rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
                  hSZ_nz_card, smul_eq_mul, mul_comm]
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hcub : 3 * p ^ 2 ≤ p ^ 3 := by
        calc 3 * p ^ 2 ≤ p * p ^ 2 := Nat.mul_le_mul_right _ hp3
          _ = p ^ 3 := by ring
      have hp2_ge : 1 ≤ p ^ 2 := by nlinarith
      omega
  let Pairs := {q : {Z : Fin m → K₃ // Z ∈ E} × K₃nz // (fun i => q.2.1 * q.1.1 i) ∈ G}
  have hP_lb : Nat.card {Z : Fin m → K₃ // Z ∈ E} * B_cnt ≤ Nat.card Pairs := by
    let eL : Pairs ≃ Σ Z : {Z : Fin m → K₃ // Z ∈ E},
        {lam : K₃nz // (fun i => lam.1 * Z.1 i) ∈ G} :=
      { toFun := fun ⟨⟨Z, lam⟩, h⟩ => ⟨Z, ⟨lam, h⟩⟩
        invFun := fun ⟨Z, ⟨lam, h⟩⟩ => ⟨(Z, lam), h⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr eL,
      Nat.card_eq_fintype_card (α := Σ Z : {Z : Fin m → K₃ // Z ∈ E},
        {lam : K₃nz // (fun i => lam.1 * Z.1 i) ∈ G}),
      Fintype.card_sigma]
    calc Nat.card {Z : Fin m → K₃ // Z ∈ E} * B_cnt
        = ∑ _Z : {Z : Fin m → K₃ // Z ∈ E}, B_cnt := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
      _ ≤ ∑ Z : {Z : Fin m → K₃ // Z ∈ E},
            Fintype.card {lam : K₃nz // (fun i => lam.1 * Z.1 i) ∈ G} :=
            Finset.sum_le_sum fun Z _ => by
              rw [← Nat.card_eq_fintype_card]; exact hgood_lam Z.1 Z.2
  have hP_ub : Nat.card Pairs ≤ Nat.card {Z : Fin m → K₃ // Z ∈ G} * (p ^ 3 - 1) := by
    let inj : Pairs → {Z : Fin m → K₃ // Z ∈ G} × K₃nz :=
      fun ⟨⟨Z, lam⟩, h⟩ => (⟨fun i => lam.1 * Z.1 i, h⟩, lam)
    have hinj : Function.Injective inj := by
      rintro ⟨⟨Z1, l1⟩, _⟩ ⟨⟨Z2, l2⟩, _⟩ heq
      have h1 := Prod.mk.inj heq
      have hl : l1 = l2 := h1.2
      subst hl
      have hZ : Z1 = Z2 := Subtype.ext (funext fun i =>
        mul_left_cancel₀ l1.2 (congrFun (Subtype.mk.inj h1.1) i))
      subst hZ; rfl
    simpa only [Nat.card_prod, hK₃nz_card] using Nat.card_le_card_of_injective inj hinj
  have hconst : p ^ 3 - 1 ≤ (p ^ 3 - (2 * p + 2)) * B_cnt := by
    dsimp only [B_cnt]
    split_ifs with hp2
    · subst hp2; omega
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hsq : 3 * p ≤ p ^ 2 := by nlinarith
      have hcub : 3 * p ^ 2 ≤ p ^ 3 := by
        calc 3 * p ^ 2 ≤ p * p ^ 2 := Nat.mul_le_mul_right _ hp3
          _ = p ^ 3 := by ring
      have ha : p ^ 3 - 1 ≤ 2 * (p ^ 3 - (2 * p + 2)) := by omega
      have hb : 2 ≤ p ^ 3 - 2 * p ^ 2 + 1 := by omega
      exact ha.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hb)
  have hmul : (p ^ 3 - 1) * (p ^ 3) ^ m ≤
      (p ^ 3 - 1) * (p ^ 3 * Nat.card {Z : Fin m → K₃ // Z ∈ G}) := by
    calc (p ^ 3 - 1) * (p ^ 3) ^ m
        ≤ ((p ^ 3 - (2 * p + 2)) * B_cnt) * (p ^ 3) ^ m := Nat.mul_le_mul_right _ hconst
      _ = B_cnt * ((p ^ 3 - (2 * p + 2)) * (p ^ 3) ^ m) := by ring
      _ ≤ B_cnt * (p ^ 3 * Nat.card {Z : Fin m → K₃ // Z ∈ E}) :=
            Nat.mul_le_mul_left B_cnt hE_card
      _ = p ^ 3 * (Nat.card {Z : Fin m → K₃ // Z ∈ E} * B_cnt) := by ring
      _ ≤ p ^ 3 * Nat.card Pairs := Nat.mul_le_mul_left _ hP_lb
      _ ≤ p ^ 3 * (Nat.card {Z : Fin m → K₃ // Z ∈ G} * (p ^ 3 - 1)) :=
            Nat.mul_le_mul_left _ hP_ub
      _ = (p ^ 3 - 1) * (p ^ 3 * Nat.card {Z : Fin m → K₃ // Z ∈ G}) := by ring
  have hpos : 0 < p ^ 3 - 1 := by
    have h8 : 2 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp.two_le 3
    omega
  have hfin := Nat.le_of_mul_le_mul_left hmul hpos
  rwa [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, hK₃_card]

private theorem h3_irred3_eval_split {p : ℕ} [Fact p.Prime] {V W X K₃ : Type*}
    [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W]
    [AddCommGroup X] [Module (ZMod p) X]
    [Field K₃] [Algebra (ZMod p) K₃]
    (alg : AbsorbAlg p V W) (V₀ : Submodule (ZMod p) V)
    (eV : V₀ ≃ₗ[ZMod p] K₃) (eW : W ≃ₗ[ZMod p] K₃)
    (Λ : K₃ →ₗ[ZMod p] (ZMod p × ZMod p))
    (hΓ_eq : ∀ (z : V₀) (w : W), alg.Γ z.1 w = Λ (eV z * eW w))
    (γ : alg.actionKer →ₗ[ZMod p] K₃)
    (hβ_K_eq : ∀ (u : alg.actionKer) (x : K₃), eW (alg.β (eV.symm x).1 u.1) = γ u * x)
    (α : X →ₗ[ZMod p] (ZMod p × ZMod p)) (ι : X →ₗ[ZMod p] W)
    {m : ℕ} (b : Fin m → ZMod p) (c : Fin m → Fin m → Fin m → ZMod p)
    (x : X) (Z : Fin m → K₃) (u : Fin m → alg.actionKer) :
    evalAbsorb alg α ι b c x (fun i => (eV.symm (Z i)).1 + (u i).1) =
    evalAbsorb alg α ι b c x (fun i => (eV.symm (Z i)).1) +
      ∑ s : Fin m, Λ (γ (u s) *
        h3QuadForm (fun r l => algebraMap (ZMod p) K₃ (c r s l - c s r l)) Z) := by
  let z0 : Fin m → V₀ := fun i => eV.symm (Z i)
  have hlin : alg.Γ (∑ i : Fin m, b i • ((z0 i).1 + (u i).1)) (ι x) =
      alg.Γ (∑ i : Fin m, b i • (z0 i).1) (ι x) := by
    have hm : (∑ i : Fin m, b i • ((z0 i).1 + (u i).1)) -
        (∑ i : Fin m, b i • (z0 i).1) ∈ alg.actionKer := by
      rw [← Finset.sum_sub_distrib]
      refine alg.actionKer.sum_mem fun i _ => ?_
      have h1 : b i • ((z0 i).1 + (u i).1) - b i • (z0 i).1 = b i • (u i).1 := by
        rw [smul_add]; abel
      rw [h1]; exact alg.actionKer.smul_mem _ (u i).2
    have h0 := LinearMap.mem_ker.mp hm
    rw [map_sub, sub_eq_zero] at h0; rw [h0]
  have hΓβ : ∀ (z₁ z₂ : V₀) (uk : alg.actionKer),
      alg.Γ z₂.1 (alg.β z₁.1 uk.1) = Λ (γ uk * (eV z₁ * eV z₂)) := fun z₁ z₂ uk => by
    rw [hΓ_eq]
    have h1 := hβ_K_eq uk (eV z₁)
    rw [eV.symm_apply_apply] at h1
    rw [h1]; congr 1; ring
  have hterm : ∀ r l s : Fin m,
      c r l s • alg.Γ ((z0 s).1 + (u s).1) (alg.β ((z0 r).1 + (u r).1) ((z0 l).1 + (u l).1)) =
      c r l s • alg.Γ (z0 s).1 (alg.β (z0 r).1 (z0 l).1) +
      c r l s • Λ (γ (u l) * (Z r * Z s)) -
      c r l s • Λ (γ (u r) * (Z l * Z s)) := fun r l s => by
    have hΓs : alg.Γ ((z0 s).1 + (u s).1) = alg.Γ (z0 s).1 := by
      rw [map_add, LinearMap.mem_ker.mp (u s).2, add_zero]
    have hβ : alg.β ((z0 r).1 + (u r).1) ((z0 l).1 + (u l).1) =
        alg.β (z0 r).1 (z0 l).1 + alg.β (z0 r).1 (u l).1 - alg.β (z0 l).1 (u r).1 := by
      calc alg.β ((z0 r).1 + (u r).1) ((z0 l).1 + (u l).1)
          = alg.β (z0 r).1 ((z0 l).1 + (u l).1) + alg.β (u r).1 ((z0 l).1 + (u l).1) := by
              rw [map_add alg.β, LinearMap.add_apply]
        _ = (alg.β (z0 r).1 (z0 l).1 + alg.β (z0 r).1 (u l).1) +
              (alg.β (u r).1 (z0 l).1 + alg.β (u r).1 (u l).1) := by
              rw [map_add (alg.β (z0 r).1), map_add (alg.β (u r).1)]
        _ = alg.β (z0 r).1 (z0 l).1 + alg.β (z0 r).1 (u l).1 - alg.β (z0 l).1 (u r).1 := by
              rw [alg.β_actionKer_eq_zero (u r).2 (u l).2, add_zero,
                alg.β_skew (u r).1 (z0 l).1, sub_eq_add_neg]
    rw [hΓs, hβ, map_sub, map_add, smul_sub, smul_add,
      hΓβ (z0 r) (z0 s) (u l), hΓβ (z0 l) (z0 s) (u r)]
    simp only [z0, eV.apply_symm_apply]
  have htri : (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
        c r l s • alg.Γ ((z0 s).1 + (u s).1)
          (alg.β ((z0 r).1 + (u r).1) ((z0 l).1 + (u l).1))) =
      (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
        c r l s • alg.Γ (z0 s).1 (alg.β (z0 r).1 (z0 l).1)) +
      ∑ s : Fin m, Λ (γ (u s) *
        h3QuadForm (fun r l => algebraMap (ZMod p) K₃ (c r s l - c s r l)) Z) := by
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [add_sub_assoc]; congr 1
    have h1 : (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m, c r l s • Λ (γ (u l) * (Z r * Z s))) =
        ∑ s : Fin m, ∑ r : Fin m, ∑ l : Fin m, c r s l • Λ (γ (u s) * (Z r * Z l)) :=
      Finset.sum_comm
    have h2 : (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m, c r l s • Λ (γ (u r) * (Z l * Z s))) =
        ∑ s : Fin m, ∑ r : Fin m, ∑ l : Fin m, c s r l • Λ (γ (u s) * (Z r * Z l)) := rfl
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only [h3QuadForm]
    rw [Finset.mul_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← sub_smul, ← map_smul Λ]
    congr 1
    rw [Algebra.smul_def]; ring
  unfold evalAbsorb
  rw [hlin, htri]; abel

/-- **Lemma B8 (`irred3` density bound):** When `dim W = 3`, `h = 3`, `∀ χ ≠ 0, funcRank χ = 3`,
and `β(V, K) ≠ 0`, `|X × V^m| ≤ p ^ 5 * #{evalAbsorb = 0}` for every prime `p ≥ 2`. -/
theorem absorbAlg_density_h3_irred3_betaK {p : ℕ} [Fact p.Prime] {V W X : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    [AddCommGroup X] [Module (ZMod p) X] [Finite X]
    (alg : AbsorbAlg p V W) (hW : Module.finrank (ZMod p) W = 3) (hh3 : alg.conjRank = 3)
    (hfull : ∀ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 → alg.funcRank χ = 3)
    (hβK : ¬ ∀ v : V, ∀ u ∈ alg.actionKer, alg.β v u = 0)
    (α : X →ₗ[ZMod p] (ZMod p × ZMod p)) (ι : X →ₗ[ZMod p] W)
    {m : ℕ} (b : Fin m → ZMod p) (c : Fin m → Fin m → Fin m → ZMod p) :
    Nat.card (X × (Fin m → V)) ≤ p ^ 5 *
      Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} := by
  classical
  have hp : p.Prime := Fact.out
  by_cases hQ : ∀ (s : Fin m) (a : Fin m → ZMod p),
      (∑ r : Fin m, ∑ l : Fin m, (c r s l - c s r l) * a r * a l) = 0
  · exact (absorbAlg_density_of_vanishing_Q alg α ι b c hQ).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos (by decide)))
  push Not at hQ
  obtain ⟨s₀, a₀, ha₀_ne⟩ := hQ
  let K := alg.actionKer
  obtain ⟨V₀, hV₀'⟩ := Submodule.exists_isCompl K
  have hV₀ : IsCompl V₀ K := hV₀'.symm
  obtain ⟨f, hf_fact, hf_deg, eV, eW, Λ, hΛ_surj, hΓ_eq⟩ :=
    h3_irred3_field_model alg hW hh3 hfull V₀ hV₀
  let K₃ := AdjoinRoot f
  have hf_ne : f ≠ 0 := hf_fact.out.ne_zero
  let pb := AdjoinRoot.powerBasis hf_ne
  let : Module.Finite (ZMod p) K₃ := Module.Finite.of_basis pb.basis
  have hK₃_dim : Module.finrank (ZMod p) K₃ = 3 := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hf_deg]
  have : Finite K₃ := Finite.of_equiv V₀ eV.toEquiv
  let : Fintype K₃ := Fintype.ofFinite K₃
  let : Fintype X := Fintype.ofFinite X
  let : Fintype V := Fintype.ofFinite V
  let : Fintype K := Fintype.ofFinite K
  -- `ker Λ` is 1-dimensional, spanned by some `δ ≠ 0`.
  have hkerΛ_dim : Module.finrank (ZMod p) (LinearMap.ker Λ) = 1 := by
    have h := finrank_range_add_ker_h3b Λ
    rw [LinearMap.range_eq_top.mpr hΛ_surj, finrank_top, Module.finrank_prod, Module.finrank_self,
      hK₃_dim] at h
    omega
  obtain ⟨δ, hδ_ker, hδ_ne⟩ := exists_ne_zero_of_finrank_pos (by omega :
    0 < Module.finrank (ZMod p) (LinearMap.ker Λ))
  have hkerΛ_eq : LinearMap.ker Λ = Submodule.span (ZMod p) {δ} :=
    (Submodule.eq_of_le_of_finrank_eq (span_singleton_le hδ_ker)
      (by rw [finrank_span_singleton hδ_ne, hkerΛ_dim])).symm
  -- Apply Lemma B6 (`h3_irred3_Mo`) to every `u ∈ K`, giving `γ : K →ₗ K₃`.
  let γ : K →ₗ[ZMod p] K₃ :=
    { toFun := fun u => eW (alg.β (eV.symm 1).1 u.1)
      map_add' := fun u₁ u₂ => by simp [map_add]
      map_smul' := fun r u => by simp [map_smul] }
  have hβ_K_eq : ∀ (u : K) (x : K₃), eW (alg.β (eV.symm x).1 u.1) = γ u * x := fun u => by
    let bu : K₃ →ₗ[ZMod p] K₃ :=
      { toFun := fun x => eW (alg.β (eV.symm x).1 u.1)
        map_add' := fun x₁ x₂ => by
          rw [map_add, Submodule.coe_add, map_add alg.β, LinearMap.add_apply, map_add]
        map_smul' := fun r x => by
          rw [map_smul, Submodule.coe_smul_of_tower, map_smul alg.β, LinearMap.smul_apply,
            map_smul, RingHom.id_apply] }
    exact h3_irred3_Mo hK₃_dim hδ_ne bu fun x₁ x₂ => by
      have hswap := Γ_β_actionKer_swap alg u.2 (eV.symm x₂).1 (eV.symm x₁).1
      rw [hΓ_eq, hΓ_eq, eV.apply_symm_apply, eV.apply_symm_apply] at hswap
      change Λ (x₁ * bu x₂) = Λ (x₂ * bu x₁) at hswap
      have hsub : x₁ * bu x₂ - x₂ * bu x₁ ∈ LinearMap.ker Λ := by
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact hswap
      rw [hkerΛ_eq] at hsub
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hsub
      exact ⟨t, ht.symm⟩
  -- Pick `u_* ∈ K` with `γ_* = γ u_* ≠ 0`.
  have hex_u_star : ∃ u_star : K, γ u_star ≠ 0 := by
    push Not at hβK
    obtain ⟨v, u, hu, hvu_ne⟩ := hβK
    have hv : v ∈ V₀ ⊔ K := by rw [hV₀.codisjoint.eq_top]; trivial
    obtain ⟨z, hz, k, hk, rfl⟩ := Submodule.mem_sup.mp hv
    have hzu_ne : alg.β z u ≠ 0 := fun h0 => hvu_ne (by
      rw [map_add alg.β, LinearMap.add_apply, h0, alg.β_actionKer_eq_zero hk hu, add_zero])
    refine ⟨⟨u, hu⟩, fun h0 => hzu_ne (eW.injective ?_)⟩
    have h1 := hβ_K_eq ⟨u, hu⟩ (eV ⟨z, hz⟩)
    rw [eV.symm_apply_apply, h0, zero_mul] at h1
    exact h1.trans (map_zero eW).symm
  obtain ⟨u_star, hγ_star⟩ := hex_u_star
  let γ_star : K₃ := γ u_star
  -- Linear independence of `1` and `θ = root f`, then find `(s₁, Z₀)` and bound `|G|`.
  let θ : K₃ := AdjoinRoot.root f
  have h1θ_ind : ∀ x y : ZMod p, x • θ + y • (1 : K₃) = 0 → x = 0 ∧ y = 0 := fun x y hxy => by
    let i0 : Fin pb.dim := ⟨0, by rw [AdjoinRoot.powerBasis_dim, hf_deg]; omega⟩
    let i1 : Fin pb.dim := ⟨1, by rw [AdjoinRoot.powerBasis_dim, hf_deg]; omega⟩
    have hb0 : pb.basis i0 = 1 := by rw [pb.basis_eq_pow]; simp [i0]
    have hb1 : pb.basis i1 = θ := by rw [pb.basis_eq_pow]; simp [i1, pb, θ]
    have hne01 : i0 ≠ i1 := fun h => by
      have := congrArg Fin.val h; simp [i0, i1] at this
    rw [← hb1, ← hb0] at hxy
    have hrep := pb.basis.repr.map_eq_zero_iff.mpr hxy
    have hx : x = 0 := by
      have h1 := congrArg (fun u : Fin pb.dim →₀ ZMod p => u i1) hrep
      simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.coe_add, Finsupp.coe_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hne01.symm, mul_one, mul_zero, add_zero, Finsupp.coe_zero,
        Pi.zero_apply] at h1
      exact h1
    have hy : y = 0 := by
      have h0 := congrArg (fun u : Fin pb.dim →₀ ZMod p => u i0) hrep
      simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.coe_add, Finsupp.coe_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hne01, mul_one, mul_zero, zero_add, Finsupp.coe_zero,
        Pi.zero_apply] at h0
      exact h0
    exact ⟨hx, hy⟩
  let dK : Fin m → Fin m → Fin m → K₃ :=
    fun s r l => algebraMap (ZMod p) K₃ (c r s l - c s r l)
  obtain ⟨s₁, Z₀, hZ₀_ne, hZ₀_ind⟩ := h3_irred3_exists_pair h1θ_ind c s₀ a₀ ha₀_ne
  let G : Set (Fin m → K₃) :=
    {Z | (h3QuadForm (dK s₀) Z ≠ 0 ∧
        ∀ r : ZMod p, h3QuadForm (dK s₁) Z ≠ r • h3QuadForm (dK s₀) Z) ∧
      δ ∉ Submodule.span (ZMod p) {γ_star * h3QuadForm (dK s₀) Z, γ_star * h3QuadForm (dK s₁) Z}}
  have hG_card : Nat.card (Fin m → K₃) ≤ p ^ 3 * Nat.card {Z : Fin m → K₃ // Z ∈ G} :=
    h3_irred3_card_good_G hK₃_dim hδ_ne hγ_star (dK s₀) (dK s₁) Z₀ hZ₀_ne hZ₀_ind
  -- Coordinate bijection `V ≃ K₃ × K` and fiber surjectivity on `G`.
  let eVK : K₃ × K ≃ V := Equiv.ofBijective (fun xu => (eV.symm xu.1).1 + xu.2.1) (by
    constructor
    · rintro ⟨x1, u1⟩ ⟨x2, u2⟩ heq
      dsimp only at heq
      have hdiff : (eV.symm x1).1 - (eV.symm x2).1 = u2.1 - u1.1 := by
        calc (eV.symm x1).1 - (eV.symm x2).1
            = ((eV.symm x1).1 + u1.1) - ((eV.symm x2).1 + u2.1) + (u2.1 - u1.1) := by abel
          _ = u2.1 - u1.1 := by rw [heq]; abel
      have hmem : (eV.symm x1).1 - (eV.symm x2).1 ∈ V₀ ⊓ K :=
        ⟨V₀.sub_mem (eV.symm x1).2 (eV.symm x2).2, hdiff ▸ K.sub_mem u2.2 u1.2⟩
      rw [hV₀.disjoint.eq_bot] at hmem
      have hx0 : (eV.symm x1).1 = (eV.symm x2).1 := sub_eq_zero.mp ((Submodule.mem_bot _).mp hmem)
      have hx : x1 = x2 := eV.symm.injective (Subtype.ext hx0)
      subst hx
      exact Prod.ext rfl (Subtype.ext (add_left_cancel heq))
    · intro v
      have hv : v ∈ V₀ ⊔ K := by rw [hV₀.codisjoint.eq_top]; trivial
      obtain ⟨z, hz, k, hk, rfl⟩ := Submodule.mem_sup.mp hv
      exact ⟨(eV ⟨z, hz⟩, ⟨k, hk⟩), by simp⟩)
  let L_Z : (Fin m → K₃) → (Fin m → K) →ₗ[ZMod p] (ZMod p × ZMod p) := fun Z =>
    { toFun := fun u => ∑ s : Fin m, Λ (γ (u s) * h3QuadForm (dK s) Z)
      map_add' := fun u₁ u₂ => by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r u => by
        simp only [Pi.smul_apply, map_smul, smul_mul_assoc, Finset.smul_sum, RingHom.id_apply] }
  have hfiber : ∀ (x : X) (Z : Fin m → K₃), Z ∈ G →
      Nat.card (Fin m → K) = p ^ 2 *
        Nat.card {u : Fin m → K // evalAbsorb alg α ι b c x (fun i => eVK (Z i, u i)) = 0} := by
    intro x Z hZ
    let SZ : Submodule (ZMod p) K₃ :=
      Submodule.span (ZMod p) {γ_star * h3QuadForm (dK s₀) Z, γ_star * h3QuadForm (dK s₁) Z}
    have hSZ_dim : Module.finrank (ZMod p) SZ = 2 := by
      have hnot : γ_star * h3QuadForm (dK s₁) Z ∉
          Submodule.span (ZMod p) {γ_star * h3QuadForm (dK s₀) Z} := by
        intro hm
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hm
        rw [← mul_smul_comm] at hr
        exact hZ.1.2 r (mul_left_cancel₀ hγ_star hr.symm)
      have hpair : SZ = Submodule.span (ZMod p) {γ_star * h3QuadForm (dK s₁) Z} ⊔
          Submodule.span (ZMod p) {γ_star * h3QuadForm (dK s₀) Z} := by
        rw [← Submodule.span_union, Set.singleton_union, Set.pair_comm]
      rw [hpair, sup_span_singleton_finrank_eq hnot,
        finrank_span_singleton (mul_ne_zero hγ_star hZ.1.1)]
    have hdisj : Disjoint SZ (LinearMap.ker Λ) := by
      rw [Submodule.disjoint_def]
      intro y hyS hyK
      rw [hkerΛ_eq] at hyK
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hyK
      by_cases hr : r = 0
      · simp [hr]
      · exfalso
        have hδS : δ ∈ SZ := by
          have := SZ.smul_mem r⁻¹ hyS
          rwa [smul_smul, inv_mul_cancel₀ hr, one_smul] at this
        exact hZ.2 hδS
    have hmap_dim : Module.finrank (ZMod p) (SZ.map Λ) = 2 := by
      let g : SZ →ₗ[ZMod p] SZ.map Λ :=
        (Λ.comp SZ.subtype).codRestrict (SZ.map Λ) fun y => Submodule.mem_map_of_mem y.2
      have hbij : Function.Bijective g := by
        constructor
        · rw [injective_iff_map_eq_zero]
          intro y hy
          have h0 : Λ y.1 = 0 := congrArg Subtype.val hy
          have hm : y.1 ∈ SZ ⊓ LinearMap.ker Λ := ⟨y.2, LinearMap.mem_ker.mpr h0⟩
          rw [hdisj.eq_bot] at hm
          exact Subtype.ext ((Submodule.mem_bot _).mp hm)
        · rintro ⟨_, ⟨y, hy, rfl⟩⟩; exact ⟨⟨y, hy⟩, Subtype.ext rfl⟩
      rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective g hbij), hSZ_dim]
    have hmap_top : SZ.map Λ = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (by rw [hmap_dim, Module.finrank_prod, Module.finrank_self])
    have hLZ_surj : Function.Surjective (L_Z Z) := by
      rw [← LinearMap.range_eq_top, eq_top_iff, ← hmap_top, Submodule.map_le_iff_le_comap]
      refine Submodule.span_le.mpr ?_
      rintro _ (rfl | rfl)
      · refine ⟨(Pi.single s₀ u_star : Fin m → K), ?_⟩
        change (∑ s : Fin m, Λ (γ ((Pi.single s₀ u_star : Fin m → K) s) * h3QuadForm (dK s) Z)) =
          Λ (γ_star * h3QuadForm (dK s₀) Z)
        rw [Finset.sum_eq_single s₀]
        · simp [γ_star]
        · intro s _ hs; simp [Pi.single_eq_of_ne hs]
        · exact fun h => absurd (Finset.mem_univ s₀) h
      · refine ⟨(Pi.single s₁ u_star : Fin m → K), ?_⟩
        change (∑ s : Fin m, Λ (γ ((Pi.single s₁ u_star : Fin m → K) s) * h3QuadForm (dK s) Z)) =
          Λ (γ_star * h3QuadForm (dK s₁) Z)
        rw [Finset.sum_eq_single s₁]
        · simp [γ_star]
        · intro s _ hs; simp [Pi.single_eq_of_ne hs]
        · exact fun h => absurd (Finset.mem_univ s₁) h
    obtain ⟨u_part, hu_part⟩ :=
      hLZ_surj (-evalAbsorb alg α ι b c x (fun i => (eV.symm (Z i)).1))
    have hiff : ∀ u : Fin m → K,
        evalAbsorb alg α ι b c x (fun i => eVK (Z i, u i)) = 0 ↔
        u - u_part ∈ LinearMap.ker (L_Z Z) := fun u => by
      change evalAbsorb alg α ι b c x (fun i => (eV.symm (Z i)).1 + (u i).1) = 0 ↔ _
      rw [h3_irred3_eval_split alg V₀ eV eW Λ hΓ_eq γ hβ_K_eq α ι b c x Z u,
        LinearMap.mem_ker, map_sub, hu_part, sub_neg_eq_add, add_comm]
      rfl
    have hcard_eq : Nat.card {u : Fin m → K //
          evalAbsorb alg α ι b c x (fun i => eVK (Z i, u i)) = 0} =
        Nat.card (LinearMap.ker (L_Z Z)) :=
      Nat.card_congr
        { toFun := fun u => ⟨u.1 - u_part, (hiff u.1).mp u.2⟩
          invFun := fun k => ⟨k.1 + u_part, (hiff (k.1 + u_part)).mpr (by simp [k.2])⟩
          left_inv := fun u => Subtype.ext (sub_add_cancel _ _)
          right_inv := fun k => Subtype.ext (add_sub_cancel_right _ _) }
    rw [hcard_eq]
    have hquot : Nat.card ((Fin m → K) ⧸ LinearMap.ker (L_Z Z)) = p ^ 2 := by
      have he := LinearMap.quotKerEquivOfSurjective (L_Z Z) hLZ_surj
      rw [Nat.card_congr he.toEquiv, Nat.card_prod, Nat.card_zmod, sq]
    rw [← hquot,
      Module.natCard_eq_pow_finrank (K := ZMod p) (V := Fin m → K),
      Module.natCard_eq_pow_finrank (K := ZMod p) (V := (Fin m → K) ⧸ LinearMap.ker (L_Z Z)),
      Module.natCard_eq_pow_finrank (K := ZMod p) (V := LinearMap.ker (L_Z Z)),
      Nat.card_zmod, ← pow_add, Submodule.finrank_quotient_add_finrank]
  -- Reassemble over `X × (Fin m → K₃) × (Fin m → K) ≃ X × (Fin m → V)`.
  let eAll : X × (Fin m → K₃) × (Fin m → K) ≃ X × (Fin m → V) :=
    { toFun := fun ⟨x, Z, u⟩ => (x, fun i => eVK (Z i, u i))
      invFun := fun ⟨x, z⟩ => (x, fun i => (eVK.symm (z i)).1, fun i => (eVK.symm (z i)).2)
      left_inv := fun ⟨x, Z, u⟩ => Prod.ext rfl (Prod.ext
        (funext fun i => by simp [eVK.symm_apply_apply])
        (funext fun i => by simp [eVK.symm_apply_apply]))
      right_inv := fun ⟨x, z⟩ => Prod.ext rfl (funext fun i => eVK.apply_symm_apply (z i)) }
  let Good := X × {Z : Fin m → K₃ // Z ∈ G}
  let inj : (Σ g : Good, {u : Fin m → K //
        evalAbsorb alg α ι b c g.1 (fun i => eVK (g.2.1 i, u i)) = 0}) →
      {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} :=
    fun ⟨⟨x, Z⟩, ⟨u, h0⟩⟩ => ⟨eAll (x, Z.1, u), h0⟩
  have hinj : Function.Injective inj := by
    rintro ⟨⟨x1, Z1⟩, ⟨u1, _⟩⟩ ⟨⟨x2, Z2⟩, ⟨u2, _⟩⟩ heq
    have h1 := Prod.mk.inj (eAll.injective (Subtype.mk.inj heq))
    have h2 := Prod.mk.inj h1.2
    have hx : x1 = x2 := h1.1
    have hZ : Z1 = Z2 := Subtype.ext h2.1
    have hu : u1 = u2 := h2.2
    subst hx; subst hZ; subst hu; rfl
  have hsum_ge : Nat.card X * Nat.card {Z : Fin m → K₃ // Z ∈ G} * Nat.card (Fin m → K) ≤
      p ^ 2 * Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} := by
    have hle_sig := Nat.card_le_card_of_injective inj hinj
    have hcard_sig : p ^ 2 * Nat.card (Σ g : Good, {u : Fin m → K //
          evalAbsorb alg α ι b c g.1 (fun i => eVK (g.2.1 i, u i)) = 0}) =
        Nat.card Good * Nat.card (Fin m → K) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Finset.mul_sum]
      calc ∑ g : Good, p ^ 2 * Fintype.card {u : Fin m → K //
              evalAbsorb alg α ι b c g.1 (fun i => eVK (g.2.1 i, u i)) = 0}
          = ∑ _g : Good, Nat.card (Fin m → K) := Finset.sum_congr rfl fun g _ => by
              rw [← Nat.card_eq_fintype_card, ← hfiber g.1 g.2.1 g.2.2]
        _ = Nat.card Good * Nat.card (Fin m → K) := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    calc Nat.card X * Nat.card {Z : Fin m → K₃ // Z ∈ G} * Nat.card (Fin m → K)
        = Nat.card Good * Nat.card (Fin m → K) := by simp only [Good, Nat.card_prod]
      _ = p ^ 2 * Nat.card (Σ g : Good, {u : Fin m → K //
            evalAbsorb alg α ι b c g.1 (fun i => eVK (g.2.1 i, u i)) = 0}) := hcard_sig.symm
      _ ≤ p ^ 2 * Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} :=
            Nat.mul_le_mul_left _ hle_sig
  calc Nat.card (X × (Fin m → V))
      = Nat.card X * Nat.card (Fin m → K₃) * Nat.card (Fin m → K) := by
          rw [← Nat.card_congr eAll]; simp only [Nat.card_prod]; ring
    _ ≤ Nat.card X * (p ^ 3 * Nat.card {Z : Fin m → K₃ // Z ∈ G}) * Nat.card (Fin m → K) := by
          gcongr
    _ = p ^ 3 * (Nat.card X * Nat.card {Z : Fin m → K₃ // Z ∈ G} * Nat.card (Fin m → K)) := by
          ring
    _ ≤ p ^ 3 * (p ^ 2 * Nat.card {xz : X × (Fin m → V) //
          evalAbsorb alg α ι b c xz.1 xz.2 = 0}) := Nat.mul_le_mul_left _ hsum_ge
    _ = p ^ 5 * Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} := by
          ring

end PartBIrred3

/-! ### 3. Theorem B9: Top-level Part (B) assembly -/

section PartBAssembly

/-- **Theorem B9 (`h = 3`, Part B, all primes `p ≥ 2`):**
When `dim W = 3`, `h = 3`, `∀ χ ≠ 0, d(χ) ≥ 2`, and `β(V, K) ≠ 0`, Eq. (R13.1) of the appendix satisfies
`|X × V^m| ≤ p ^ 5 * #{evalAbsorb = 0}`. -/
theorem absorbAlg_density_of_conjRank_three_betaK_ne_zero {p : ℕ} [Fact p.Prime]
    {V W X : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    [AddCommGroup X] [Module (ZMod p) X] [Finite X]
    (alg : AbsorbAlg p V W) (hW : Module.finrank (ZMod p) W = 3)
    (hh3 : alg.conjRank = 3)
    (hd2 : ∀ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 → 2 ≤ alg.funcRank χ)
    (hβK : ¬ ∀ v : V, ∀ k ∈ alg.actionKer, alg.β v k = 0)
    (α : X →ₗ[ZMod p] (ZMod p × ZMod p)) (ι : X →ₗ[ZMod p] W)
    {m : ℕ} (b : Fin m → ZMod p) (c : Fin m → Fin m → Fin m → ZMod p) :
    Nat.card (X × (Fin m → V)) ≤ p ^ 5 *
      Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} := by
  by_cases hfull : ∀ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 → alg.funcRank χ = 3
  · exact absorbAlg_density_h3_irred3_betaK alg hW hh3 hfull hβK α ι b c
  · push Not at hfull
    obtain ⟨χ₀, hχ₀, hne3⟩ := hfull
    have hge2 : 2 ≤ alg.funcRank χ₀ := hd2 χ₀ hχ₀
    have hle3 : alg.funcRank χ₀ ≤ 3 := by
      have h1 := Submodule.finrank_le
        (LinearMap.range ((LinearMap.llcomp (ZMod p) W (ZMod p × ZMod p) (ZMod p) χ₀).comp alg.Γ))
      rwa [finrank_linearMap_eq_h3b, hW, Module.finrank_self, mul_one] at h1
    have hrk : alg.funcRank χ₀ = 2 := by omega
    have hsplit : PartialSplit alg 1 :=
      partialSplit_h3_of_funcRank_two_betaK alg hW hh3 hβK hχ₀ hrk
    exact absorbAlg_density_of_partial_split alg hsplit α ι b c

end PartBAssembly

end AmitClass3Rank2
