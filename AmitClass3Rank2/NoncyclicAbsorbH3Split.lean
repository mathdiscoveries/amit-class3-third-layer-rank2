/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.NoncyclicAbsorbH4Gen
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Case `h = 3` of Eq. (R13.1) of the appendix: eigenvector splits and Proposition N8c

For `conjRank = 3` choose `e : Fin 3 → V` spanning a complement of `K = ker Γ`
(`exists_compl_ker_of_finrank_range`).  When `β(V, K) = 0`, `W` is spanned by
`β(e₁, e₂), β(e₂, e₀), β(e₀, e₁)` and `Γ ∘ β` is the trace-free pencil
`χ ↦ h3Pencil alg e χ` (`h3Pencil_trace`, from Jacobi).  This module proves:

* `partialSplit_of_eigen`: if some `χ ≠ 0` has an eigenvector `n ≠ 0` of its pencil matrix,
  then `PartialSplit alg 1` (`T₀ = 𝔽_p e_i`, `S₀ = ker(n) ⊕ K`), for every prime `p`;
* `exists_pencil_eigen_three` (Proposition N8c). For trace-free `3 × 3` matrices `A,B` over `𝔽₃`,
  some `(a,b) ≠ (0,0)` gives a matrix `aA + bB` with an eigenvector over `𝔽₃`.
* `partialSplit_of_conjRank_three_p3`: hence `PartialSplit alg 1` when `p = 3`,
  `conjRank = 3` and `β(V, K) = 0`.
-/

public section

namespace AmitClass3Rank2

open Matrix

section H3Coords

variable {K V U : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
  [AddCommGroup U] [Module K U]

/-- Preimages of a basis of `range f` span a complement of `ker f`. -/
theorem exists_compl_ker_of_finrank_range (f : V →ₗ[K] U) {h : ℕ}
    (hr : Module.finrank K (LinearMap.range f) = h) :
    ∃ e : Fin h → V, LinearIndependent K e ∧
      IsCompl (Submodule.span K (Set.range e)) (LinearMap.ker f) := by
  have : Module.Finite K (LinearMap.range f) := inferInstance
  let b := Module.finBasisOfFinrankEq K (LinearMap.range f) hr
  choose e he using fun i => (LinearMap.mem_range.mp (b i).2)
  have hzero : ∀ x : Fin h → K, f (∑ i, x i • e i) = 0 → x = 0 := by
    intro x hx
    have hx' : ∑ i, x i • b i = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, ← he, ← map_smul, ← map_sum]
      exact hx
    funext i
    exact Fintype.linearIndependent_iff.mp b.linearIndependent x hx' i
  have he_ind : LinearIndependent K e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := hzero g (by rw [hg, map_zero])
    exact fun i => congrFun h0 i
  have hdisj : Disjoint (Submodule.span K (Set.range e)) (LinearMap.ker f) := by
    rw [Submodule.disjoint_def]
    intro v hv hk
    obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hv
    rw [LinearMap.mem_ker] at hk
    rw [hzero x hk]
    simp
  have hspan : Module.finrank K (Submodule.span K (Set.range e)) = h := by
    rw [finrank_span_eq_card he_ind, Fintype.card_fin]
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span K (Set.range e)) (LinearMap.ker f)
  rw [hdisj.eq_bot] at hsup
  simp only [finrank_bot, add_zero] at hsup
  have htop : Submodule.span K (Set.range e) ⊔ LinearMap.ker f = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by omega)
  exact ⟨e, he_ind, hdisj, codisjoint_iff.mpr htop⟩

end H3Coords

section H3Eigen

variable {p : ℕ} [Fact p.Prime] {V W : Type*}
  [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]

/-- `h3wN e n = n₀ β(e₁, e₂) + n₁ β(e₂, e₀) + n₂ β(e₀, e₁)`. -/
@[expose] def h3wN (alg : AbsorbAlg p V W) (e : Fin 3 → V) (n : Fin 3 → ZMod p) : W :=
  n 0 • alg.β (e 1) (e 2) + n 1 • alg.β (e 2) (e 0) + n 2 • alg.β (e 0) (e 1)

/-- Eigenvector split, `n₀ ≠ 0`: `T₀ = 𝔽_p e₀`, `S₀ = ker(n) ⊕ K`. -/
theorem partialSplit_of_eigen_zero [Module.Finite (ZMod p) V] (alg : AbsorbAlg p V W)
    (hβK : ∀ v, ∀ k ∈ alg.actionKer, alg.β v k = 0) {e : Fin 3 → V}
    (he : LinearIndependent (ZMod p) e)
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer)
    {χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p} (hχ : χ ≠ 0) {n : Fin 3 → ZMod p} {μ : ZMod p}
    (hn0 : n 0 ≠ 0) (heig : ∀ j, χ (alg.Γ (e j) (h3wN alg e n)) = μ * n j) :
    PartialSplit alg 1 := by
  let t : Fin 1 → V := ![e 0]
  let s : Fin 2 → V := ![-n 1 • e 0 + n 0 • e 1, -n 2 • e 0 + n 0 • e 2]
  have hs0 : s 0 = -n 1 • e 0 + n 0 • e 1 := rfl
  have hs1 : s 1 = -n 2 • e 0 + n 0 • e 2 := rfl
  have hβs : alg.β (s 0) (s 1) = n 0 • h3wN alg e n := by
    rw [hs0, hs1]
    simp only [h3wN, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, alg.β_self,
      smul_zero, zero_add]
    rw [alg.β_skew (e 0) (e 2), alg.β_skew (e 1) (e 0)]
    module
  have hχs : ∀ l, χ (alg.Γ (s l) (h3wN alg e n)) = 0 := by
    rw [Fin.forall_fin_two, hs0, hs1]
    constructor <;>
    · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        heig]
      ring
  have hS : ∀ i j : Fin 2, i < j → ∀ l, χ (alg.Γ (s l) (alg.β (s i) (s j))) = 0 := by
    intro i j hij l
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd hij (by decide)
      | (show χ (alg.Γ (s l) (alg.β (s 0) (s 1))) = 0
         rw [hβs, map_smul, map_smul, hχs l, smul_zero])
  have hSK : ∀ i l : Fin 2, ∀ u ∈ alg.actionKer, χ (alg.Γ (s l) (alg.β (s i) u)) = 0 := by
    intro i l u hu
    rw [hβK _ u hu, map_zero, map_zero]
  have hT : ∀ i j : Fin 1, i < j → ∀ l, alg.Γ (t l) (alg.β (t i) (t j)) = 0 := by
    intro i j hij
    exact absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl j)
  set M := Submodule.span (ZMod p) (Set.range t) ⊔
    (Submodule.span (ZMod p) (Set.range s) ⊔ alg.actionKer) with hM
  have ht0 : e 0 ∈ Submodule.span (ZMod p) (Set.range t) :=
    Submodule.subset_span ⟨0, rfl⟩
  have hgen1 : ∀ (l : Fin 2) (i : Fin 3), n 0 • e i = n i • e 0 + s l → e i ∈ M := by
    intro l i hi
    have hmem : n 0 • e i ∈ M := by
      rw [hi]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ ht0)
        (Submodule.mem_sup_left (Submodule.subset_span ⟨l, rfl⟩))
    have := M.smul_mem (n 0)⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hn0, one_smul] at this
  have hgen : ∀ i, e i ∈ M := by
    intro i
    fin_cases i
    · exact Submodule.mem_sup_left ht0
    · exact hgen1 0 1 (by rw [hs0, neg_smul]; abel)
    · exact hgen1 1 2 (by rw [hs1, neg_smul]; abel)
  exact ⟨_, _, isCompl_span_range_of_gens (K := ZMod p) he hc t s rfl hgen,
    trilin_eq_zero_span_range alg LinearMap.id t hT,
    Or.inr (Or.inl ⟨rfl, χ, hχ, trilin_eq_zero_span_range_sup alg χ s hS hSK⟩)⟩

/-- Eigenvector split for any `n ≠ 0` (rotate a nonzero coordinate to the front). -/
theorem partialSplit_of_eigen [Module.Finite (ZMod p) V] (alg : AbsorbAlg p V W)
    (hβK : ∀ v, ∀ k ∈ alg.actionKer, alg.β v k = 0) {e : Fin 3 → V}
    (he : LinearIndependent (ZMod p) e)
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer)
    {χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p} (hχ : χ ≠ 0) {n : Fin 3 → ZMod p} {μ : ZMod p}
    (hn : n ≠ 0) (heig : ∀ j, χ (alg.Γ (e j) (h3wN alg e n)) = μ * n j) :
    PartialSplit alg 1 := by
  have rot : ∀ σ : Fin 3 → Fin 3, Function.Bijective σ →
      h3wN alg (e ∘ σ) (n ∘ σ) = h3wN alg e n → n (σ 0) ≠ 0 → PartialSplit alg 1 := by
    intro σ hσ hw h0
    refine partialSplit_of_eigen_zero alg hβK (he.comp σ hσ.1) ?_ hχ (n := n ∘ σ) (μ := μ) h0 ?_
    · rw [hσ.2.range_comp]; exact hc
    · intro j; rw [hw]; exact heig (σ j)
  by_cases h0 : n 0 = 0
  · by_cases h1 : n 1 = 0
    · have h2 : n 2 ≠ 0 := by
        intro h2; apply hn; funext i; fin_cases i <;> simp [h0, h1, h2]
      exact rot ![2, 0, 1] (by decide) (by simp [h3wN]; abel) h2
    · exact rot ![1, 2, 0] (by decide) (by simp [h3wN]; abel) h1
  · exact partialSplit_of_eigen_zero alg hβK he hc hχ h0 heig

/-- `h3wB e = (β(e₁, e₂), β(e₂, e₀), β(e₀, e₁))`. -/
@[expose] def h3wB (alg : AbsorbAlg p V W) (e : Fin 3 → V) : Fin 3 → W :=
  ![alg.β (e 1) (e 2), alg.β (e 2) (e 0), alg.β (e 0) (e 1)]

/-- The pencil matrix `M_χ (j, i) = χ(Γ(e_j)(β(e_{i+1}, e_{i+2})))`. -/
@[expose] def h3Pencil (alg : AbsorbAlg p V W) (e : Fin 3 → V)
    (χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p) :
    Matrix (Fin 3) (Fin 3) (ZMod p) :=
  Matrix.of fun j i => χ (alg.Γ (e j) (h3wB alg e i))

theorem h3Pencil_mulVec (alg : AbsorbAlg p V W) (e : Fin 3 → V)
    (χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p) (n : Fin 3 → ZMod p) (j : Fin 3) :
    (h3Pencil alg e χ *ᵥ n) j = χ (alg.Γ (e j) (h3wN alg e n)) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h3Pencil, h3wB, h3wN, Matrix.of_apply,
    map_add, map_smul, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Jacobi makes every pencil matrix trace-free. -/
theorem h3Pencil_trace (alg : AbsorbAlg p V W) (e : Fin 3 → V)
    (χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p) : (h3Pencil alg e χ).trace = 0 := by
  have h := congrArg χ (alg.Γ_jacobi (e 1) (e 2) (e 0))
  rw [map_add, map_add, map_zero] at h
  rw [Matrix.trace_fin_three]
  simpa only [h3Pencil, h3wB, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using h

theorem h3Pencil_add_smul (alg : AbsorbAlg p V W) (e : Fin 3 → V)
    (χ₁ χ₂ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p) (a b : ZMod p) :
    h3Pencil alg e (a • χ₁ + b • χ₂) = a • h3Pencil alg e χ₁ + b • h3Pencil alg e χ₂ := by
  ext j i
  simp [h3Pencil]

end H3Eigen

section N8c

variable {R : Type*} [CommRing R]

/-- Sum of the principal `2 × 2` minors of a `3 × 3` matrix. -/
@[expose] def minor2Sum (M : Matrix (Fin 3) (Fin 3) R) : R :=
  M 0 0 * M 1 1 - M 0 1 * M 1 0 + M 0 0 * M 2 2 - M 0 2 * M 2 0 +
    M 1 1 * M 2 2 - M 1 2 * M 2 1

theorem minor2Sum_add_two_smul (A B : Matrix (Fin 3) (Fin 3) R) :
    minor2Sum (A + (2 : R) • B) = 2 * minor2Sum (A + B) - minor2Sum A + 2 * minor2Sum B := by
  simp only [minor2Sum, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Over `𝔽₃`, a trace-free `M` with `1 + q(M) ≠ 0` has an eigenvector:
`χ_M(x) = x³ + q x - det = (1 + q) x - det` on `𝔽₃`. -/
theorem exists_eigen_of_minor2Sum (M : Matrix (Fin 3) (Fin 3) (ZMod 3)) (htr : M.trace = 0)
    (hq : 1 + minor2Sum M ≠ 0) : ∃ n ≠ 0, ∃ μ : ZMod 3, M *ᵥ n = μ • n := by
  set μ := M.det / (1 + minor2Sum M) with hμdef
  have hμ : μ * (1 + minor2Sum M) = M.det := div_mul_cancel₀ _ hq
  have hμ3 : μ ^ 3 = μ := ZMod.pow_card μ
  have hdet : (M - μ • (1 : Matrix (Fin 3) (Fin 3) (ZMod 3))).det = 0 := by
    rw [Matrix.det_fin_three] at hμ ⊢
    rw [Matrix.trace_fin_three] at htr
    simp only [minor2Sum] at hμ
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, mul_one, mul_zero, sub_zero]
    linear_combination (-1 : ZMod 3) * hμ3 + μ ^ 2 * htr - hμ
  obtain ⟨n, hn, hMn⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨n, hn, μ, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hMn
  exact hMn

/-- **N8c (matrix form).** The nonvanishing requirement concerns the coefficient pair
`(a,b)`. The combination `aA + bB` may be the zero matrix. -/
theorem exists_pencil_eigen_three (A B : Matrix (Fin 3) (Fin 3) (ZMod 3))
    (hA : A.trace = 0) (hB : B.trace = 0) :
    ∃ a b : ZMod 3, ¬ (a = 0 ∧ b = 0) ∧ ∃ n ≠ 0, ∃ μ : ZMod 3, (a • A + b • B) *ᵥ n = μ • n := by
  have htr : ∀ a b : ZMod 3, (a • A + b • B).trace = 0 := by
    intro a b
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hA, hB, smul_zero, smul_zero,
      add_zero]
  by_contra hcon
  have hz : ∀ a b : ZMod 3, ¬ (a = 0 ∧ b = 0) → 1 + minor2Sum (a • A + b • B) = 0 :=
    fun a b hab => by_contra fun hq => hcon ⟨a, b, hab, exists_eigen_of_minor2Sum _ (htr a b) hq⟩
  have h1 := hz 1 0 (by decide)
  have h2 := hz 0 1 (by decide)
  have h3 := hz 1 1 (by decide)
  have h4 := hz 1 2 (by decide)
  simp only [one_smul, zero_smul, add_zero, zero_add] at h1 h2 h3 h4
  rw [minor2Sum_add_two_smul] at h4
  have h33 : (3 : ZMod 3) = 0 := by decide
  exact one_ne_zero (by linear_combination h4 - 2 * h3 + h1 - 2 * h2 + h33 : (1 : ZMod 3) = 0)

end N8c

section H3P3

variable {V W : Type*}
  [AddCommGroup V] [Module (ZMod 3) V] [Module.Finite (ZMod 3) V]
  [AddCommGroup W] [Module (ZMod 3) W]

/-- **N8c.** At `p = 3`, `h = 3` with `β(V, K) = 0` admits `PartialSplit alg 1`. -/
theorem partialSplit_h3_p3_of_coords (alg : AbsorbAlg 3 V W)
    (hβK : ∀ v, ∀ k ∈ alg.actionKer, alg.β v k = 0) {e : Fin 3 → V}
    (he : LinearIndependent (ZMod 3) e)
    (hc : IsCompl (Submodule.span (ZMod 3) (Set.range e)) alg.actionKer) :
    PartialSplit alg 1 := by
  let f₁ : (ZMod 3 × ZMod 3) →ₗ[ZMod 3] ZMod 3 := LinearMap.fst _ _ _
  let f₂ : (ZMod 3 × ZMod 3) →ₗ[ZMod 3] ZMod 3 := LinearMap.snd _ _ _
  obtain ⟨a, b, hab, n, hn, μ, hμ⟩ :=
    exists_pencil_eigen_three (h3Pencil alg e f₁) (h3Pencil alg e f₂) (h3Pencil_trace alg e f₁)
      (h3Pencil_trace alg e f₂)
  have hχ : a • f₁ + b • f₂ ≠ 0 := by
    intro h
    apply hab
    have h1 := LinearMap.congr_fun h (1, 0)
    have h2 := LinearMap.congr_fun h (0, 1)
    simp [f₁, f₂] at h1 h2
    exact ⟨h1, h2⟩
  refine partialSplit_of_eigen alg hβK he hc hχ hn (μ := μ) fun j => ?_
  rw [← h3Pencil_mulVec, h3Pencil_add_smul, hμ]
  rfl

end H3P3

section H3P3Rank

/-- **Proposition N8c** (`p = 3`, `h = 3`, `β(V, K) = 0`): `PartialSplit alg 1`. -/
theorem partialSplit_of_conjRank_three_p3 {V W : Type*}
    [AddCommGroup V] [Module (ZMod 3) V] [Finite V]
    [AddCommGroup W] [Module (ZMod 3) W]
    (alg : AbsorbAlg 3 V W) (hh3 : alg.conjRank = 3)
    (hβK : ∀ v, ∀ k ∈ alg.actionKer, alg.β v k = 0) :
    PartialSplit alg 1 := by
  have : Module.Finite (ZMod 3) V := Module.Finite.of_finite
  obtain ⟨e, he, hc⟩ := exists_compl_ker_of_finrank_range alg.Γ hh3
  exact partialSplit_h3_p3_of_coords alg hβK he hc

end H3P3Rank

end AmitClass3Rank2
