/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.NoncyclicAbsorbH4Diag
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# `h = 4`, Section 3: the `irred` orbit

In the `irred c₁ c₂` normal form (`orbits/SECTION3-PLAN.md`; `t² + c₂ t + c₁` has no root in
`𝔽_p`) the `Γ`-table is `χ₀ Γ(x) = (x₀, x₁, x₂)` and `χ₁ Γ(x) = (-c₁ x₁, x₀ - c₂ x₁, x₃)` on
`(w₀, w₁, w₂)` (`irredTab`, the `.irred` case of `H4Orbit.gam`). Write
`μ(k) = (ℓ₀ β(e₀, k), ℓ₁ β(e₀, k))` for `k ∈ K` and `N(μ) = μ₁² + c₂ μ₀ μ₁ + c₁ μ₀²`.
This module proves:

* algebra over `𝔽_p`: `irred_norm_ne_zero` (`N` is anisotropic), `irred_solve`,
  `irred_cramer`, `irred_ker`, and `irred_norm_onto` (norm surjectivity: for `τ ≠ 0`,
  `τ N(x) + α x₀ + β x₁ + γ` has a zero; `FiniteField.exists_root_sum_quadratic` for odd `p`,
  `decide` for `p = 2`);
* `irred_jacobi`, `irred_kforms`: the eight structure-constant relations and the `K`-forms;
* `irred_zeroK`: `μ ≡ 0` on `K` forces `β(V, K) = 0`;
* `irred_t0`: the isotropic pair built from `k ∈ K` with `μ(k) ≠ 0`;
* rules `irred_R2a` (`ℓ₂ β(e₂, e₃) = 0`), `irred_R2b` (`μ(K) = 𝔽_p²`, `ℓ₂ β(e₂, e₃) ≠ 0`),
  and `irred_R1a`, `irred_R1b`, `irred_R1c` (`μ(K)` of rank one), each giving
  `PartialSplit alg 1`;
* `h4_irred_split`: `PartialSplit alg 1 ∨ β(V, K) = 0` for the `irred` orbit.

All statements hold for every prime `p`.
-/

public section

namespace AmitClass3Rank2

section IrredAlg

variable {p : ℕ} [Fact p.Prime]

/-- The norm form `μ₁² + c₂ μ₀ μ₁ + c₁ μ₀²` of a rootless `t² + c₂ t + c₁` is anisotropic. -/
theorem irred_norm_ne_zero {c₁ c₂ : ZMod p} (hirr : ∀ t : ZMod p, t ^ 2 + c₂ * t + c₁ ≠ 0)
    {μ₀ μ₁ : ZMod p} (h : μ₀ ≠ 0 ∨ μ₁ ≠ 0) : μ₁ ^ 2 + c₂ * μ₀ * μ₁ + c₁ * μ₀ ^ 2 ≠ 0 := by
  by_cases h0 : μ₀ = 0
  · have h1 : μ₁ ≠ 0 := h.resolve_left (not_not.mpr h0)
    rw [h0]
    simpa using h1
  · intro hN
    have hi : μ₀ * μ₀⁻¹ = 1 := mul_inv_cancel₀ h0
    apply hirr (μ₁ * μ₀⁻¹)
    linear_combination μ₀⁻¹ ^ 2 * hN - (c₂ * μ₁ * μ₀⁻¹ + c₁ * (μ₀ * μ₀⁻¹ + 1)) * hi

/-- Solving `m₁ μ₀ - m₀ μ₁ = r₀`, `m₁ μ₁ + m₀ (c₁ μ₀ + c₂ μ₁) = r₁` when the norm is nonzero. -/
theorem irred_solve {c₁ c₂ μ₀ μ₁ : ZMod p} (hN : μ₁ ^ 2 + c₂ * μ₀ * μ₁ + c₁ * μ₀ ^ 2 ≠ 0)
    (r₀ r₁ : ZMod p) :
    ∃ m₀ m₁ : ZMod p, m₁ * μ₀ - m₀ * μ₁ = r₀ ∧ m₁ * μ₁ + m₀ * (c₁ * μ₀ + c₂ * μ₁) = r₁ := by
  have hi := mul_inv_cancel₀ hN
  refine ⟨(μ₀ * r₁ - μ₁ * r₀) * (μ₁ ^ 2 + c₂ * μ₀ * μ₁ + c₁ * μ₀ ^ 2)⁻¹,
    (μ₁ * r₁ + (c₁ * μ₀ + c₂ * μ₁) * r₀) * (μ₁ ^ 2 + c₂ * μ₀ * μ₁ + c₁ * μ₀ ^ 2)⁻¹, ?_, ?_⟩
  · linear_combination r₀ * hi
  · linear_combination r₁ * hi

/-- Cramer's rule for a `2 × 2` system with nonzero determinant. -/
theorem irred_cramer {a₀ a₁ b₀ b₁ : ZMod p} (hdet : a₀ * b₁ - a₁ * b₀ ≠ 0) (v₀ v₁ : ZMod p) :
    ∃ s t : ZMod p, s * a₀ + t * b₀ = v₀ ∧ s * a₁ + t * b₁ = v₁ := by
  have hi := mul_inv_cancel₀ hdet
  refine ⟨(v₀ * b₁ - v₁ * b₀) * (a₀ * b₁ - a₁ * b₀)⁻¹,
    (a₀ * v₁ - a₁ * v₀) * (a₀ * b₁ - a₁ * b₀)⁻¹, ?_, ?_⟩
  · linear_combination v₀ * hi
  · linear_combination v₁ * hi

/-- A singular `2 × 2` matrix has zero first column or a kernel vector `(s, 1)`. -/
theorem irred_ker {a b c d : ZMod p} (h : a * d - b * c = 0) :
    (a = 0 ∧ c = 0) ∨ ∃ s : ZMod p, a * s + b = 0 ∧ c * s + d = 0 := by
  by_cases ha : a = 0
  · by_cases hc : c = 0
    · exact Or.inl ⟨ha, hc⟩
    · have hb : b = 0 := by
        have hbc : b * c = 0 := by rw [ha] at h; linear_combination -h
        exact (mul_eq_zero.mp hbc).resolve_right hc
      have hi := mul_inv_cancel₀ hc
      refine Or.inr ⟨-d * c⁻¹, by rw [ha, hb]; ring, by linear_combination (-d) * hi⟩
  · have hi := mul_inv_cancel₀ ha
    exact Or.inr ⟨-b * a⁻¹, by linear_combination (-b) * hi,
      by linear_combination a⁻¹ * h - d * hi⟩

/-- **Norm surjectivity:** `τ N(x) + α x₀ + β x₁ + γ` has a zero when `τ ≠ 0`. -/
theorem irred_norm_onto {c₁ c₂ : ZMod p} (hirr : ∀ t : ZMod p, t ^ 2 + c₂ * t + c₁ ≠ 0)
    {τ : ZMod p} (hτ : τ ≠ 0) (α β γ : ZMod p) :
    ∃ x₀ x₁ : ZMod p, τ * (x₁ ^ 2 + c₂ * x₀ * x₁ + c₁ * x₀ ^ 2) + α * x₀ + β * x₁ + γ = 0 := by
  rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | hodd
  · revert hirr hτ
    revert c₁ c₂ τ α β γ
    decide +revert
  · have hcard : Fintype.card (ZMod p) % 2 = 1 := by rw [ZMod.card]; exact hodd
    have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)
    have hi : 2 * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2
    have hd : c₁ - c₂ ^ 2 * (2 : ZMod p)⁻¹ ^ 2 ≠ 0 := by
      intro hd0
      apply hirr (-c₂ * (2 : ZMod p)⁻¹)
      linear_combination hd0 + c₂ ^ 2 * (2 : ZMod p)⁻¹ * hi
    have hf := Polynomial.degree_quadratic (b := β) (c := γ) hτ
    have hg := Polynomial.degree_quadratic (b := α - β * c₂ * (2 : ZMod p)⁻¹) (c := 0)
      (mul_ne_zero hτ hd)
    obtain ⟨z, x₀, h⟩ := FiniteField.exists_root_sum_quadratic hf hg hcard
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X] at h
    refine ⟨x₀, z - c₂ * (2 : ZMod p)⁻¹ * x₀, ?_⟩
    linear_combination h + τ * (c₂ ^ 2 * x₀ ^ 2 * (2 : ZMod p)⁻¹ - c₂ * x₀ * z) * hi

end IrredAlg

section H4Irred

variable {p : ℕ} [Fact p.Prime] {V W : Type*}
  [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]

/-- The `irred` normal-form table: `χ_a(Γ(∑ xᵢ eᵢ)(w_j)) = irredTab c₁ c₂ x a j`. -/
@[expose] def irredTab (c₁ c₂ : ZMod p) (x : Fin 4 → ZMod p) : Fin 2 → Fin 3 → ZMod p :=
  ![![x 0, x 1, x 2], ![-c₁ * x 1, x 0 - c₂ * x 1, x 3]]

/-- The eight Jacobi relations of the `irred` table. -/
theorem irred_jacobi (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p} {c₁ c₂ : ZMod p}
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, irredTab c₁ c₂ x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k) :
    ℓ 2 (alg.β (e 0) (e 1)) - ℓ 1 (alg.β (e 0) (e 2)) + ℓ 0 (alg.β (e 1) (e 2)) = 0 ∧
      c₁ * ℓ 0 (alg.β (e 0) (e 2)) + c₂ * ℓ 1 (alg.β (e 0) (e 2)) +
        ℓ 1 (alg.β (e 1) (e 2)) = 0 ∧
      ℓ 0 (alg.β (e 1) (e 3)) - ℓ 1 (alg.β (e 0) (e 3)) = 0 ∧
      ℓ 2 (alg.β (e 0) (e 1)) + c₁ * ℓ 0 (alg.β (e 0) (e 3)) +
        c₂ * ℓ 1 (alg.β (e 0) (e 3)) + ℓ 1 (alg.β (e 1) (e 3)) = 0 ∧
      ℓ 0 (alg.β (e 2) (e 3)) - ℓ 2 (alg.β (e 0) (e 3)) = 0 ∧
      ℓ 2 (alg.β (e 0) (e 2)) + ℓ 1 (alg.β (e 2) (e 3)) = 0 ∧
      ℓ 1 (alg.β (e 2) (e 3)) - ℓ 2 (alg.β (e 1) (e 3)) = 0 ∧
      ℓ 2 (alg.β (e 1) (e 2)) - c₁ * ℓ 0 (alg.β (e 2) (e 3)) -
        c₂ * ℓ 1 (alg.β (e 2) (e 3)) = 0 := by
  have z : (0 : V) ∈ alg.actionKer := alg.actionKer.zero_mem
  have J : ∀ (x₁ x₂ x₃ : Fin 4 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (gv e x₃ 0) (alg.β (gv e x₁ 0) (gv e x₂ 0))) +
        χ a (alg.Γ (gv e x₁ 0) (alg.β (gv e x₂ 0) (gv e x₃ 0))) +
          χ a (alg.Γ (gv e x₂ 0) (alg.β (gv e x₃ 0) (gv e x₁ 0))) = 0 := by
    intro x₁ x₂ x₃ a
    rw [← map_add, ← map_add, alg.Γ_jacobi, map_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := J ![1, 0, 0, 0] ![0, 1, 0, 0] ![0, 0, 1, 0] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z z z, irredTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero] at h
    linear_combination h
  · have h := J ![1, 0, 0, 0] ![0, 1, 0, 0] ![0, 0, 1, 0] 1
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z z z, irredTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero] at h
    linear_combination h
  · have h := J ![1, 0, 0, 0] ![0, 1, 0, 0] ![0, 0, 0, 1] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z z z, irredTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero] at h
    linear_combination h
  · have h := J ![1, 0, 0, 0] ![0, 1, 0, 0] ![0, 0, 0, 1] 1
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z z z, irredTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero] at h
    linear_combination h
  · have h := J ![1, 0, 0, 0] ![0, 0, 1, 0] ![0, 0, 0, 1] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z z z, irredTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero] at h
    linear_combination h
  · have h := J ![1, 0, 0, 0] ![0, 0, 1, 0] ![0, 0, 0, 1] 1
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z z z, irredTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero] at h
    linear_combination h
  · have h := J ![0, 1, 0, 0] ![0, 0, 1, 0] ![0, 0, 0, 1] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z z z, irredTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero] at h
    linear_combination h
  · have h := J ![0, 1, 0, 0] ![0, 0, 1, 0] ![0, 0, 0, 1] 1
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z z z, irredTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero] at h
    linear_combination h

/-- The `K`-forms of the `irred` table: `β(e₀, k)` lies in `X`, `β(e₁, k)` is its companion
image, and `β(e₂, k) = β(e₃, k) = 0`. -/
theorem irred_kforms (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p} {c₁ c₂ : ZMod p}
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, irredTab c₁ c₂ x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k)
    {k : V} (hk : k ∈ alg.actionKer) :
    ℓ 2 (alg.β (e 0) k) = 0 ∧ ℓ 0 (alg.β (e 1) k) = ℓ 1 (alg.β (e 0) k) ∧
      ℓ 1 (alg.β (e 1) k) = -c₁ * ℓ 0 (alg.β (e 0) k) - c₂ * ℓ 1 (alg.β (e 0) k) ∧
      ℓ 2 (alg.β (e 1) k) = 0 ∧ alg.β (e 2) k = 0 ∧ alg.β (e 3) k = 0 := by
  have z : (0 : V) ∈ alg.actionKer := alg.actionKer.zero_mem
  have KF : ∀ (x₁ x₃ : Fin 4 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (gv e x₃ 0) (alg.β (gv e x₁ 0) (gv e (0 : Fin 4 → ZMod p) k))) =
        χ a (alg.Γ (gv e x₁ 0) (alg.β (gv e x₃ 0) (gv e (0 : Fin 4 → ZMod p) k))) := by
    intro x₁ x₃ a
    have h0 : gv e (0 : Fin 4 → ZMod p) k = k := by simp [gv]
    rw [h0, Γ_β_actionKer_swap alg hk]
  have h30 : ℓ 0 (alg.β (e 3) k) = 0 := by
    have h := KF ![1, 0, 0, 0] ![0, 0, 0, 1] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, irredTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination -h
  have h31 : ℓ 1 (alg.β (e 3) k) = 0 := by
    have h := KF ![0, 1, 0, 0] ![0, 0, 0, 1] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, irredTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination -h
  have h32 : ℓ 2 (alg.β (e 3) k) = 0 := by
    have h := KF ![0, 0, 1, 0] ![0, 0, 0, 1] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, irredTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination -h
  have h21 : ℓ 1 (alg.β (e 2) k) = 0 := by
    have h := KF ![1, 0, 0, 0] ![0, 0, 1, 0] 1
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, irredTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination -h
  have h22 : ℓ 2 (alg.β (e 2) k) = 0 := by
    have h := KF ![0, 0, 1, 0] ![0, 0, 0, 1] 1
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, irredTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination h
  have h02 : ℓ 2 (alg.β (e 0) k) = 0 := by
    have h := KF ![1, 0, 0, 0] ![0, 0, 0, 1] 1
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, irredTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination h + h31
  have h20 : ℓ 0 (alg.β (e 2) k) = 0 := by
    have h := KF ![1, 0, 0, 0] ![0, 0, 1, 0] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, irredTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination -h + h02
  have h12 : ℓ 2 (alg.β (e 1) k) = 0 := by
    have h := KF ![0, 1, 0, 0] ![0, 0, 1, 0] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, irredTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination h + h21
  have h10 : ℓ 0 (alg.β (e 1) k) = ℓ 1 (alg.β (e 0) k) := by
    have h := KF ![1, 0, 0, 0] ![0, 1, 0, 0] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, irredTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination -h
  have h11 : ℓ 1 (alg.β (e 1) k) = -c₁ * ℓ 0 (alg.β (e 0) k) - c₂ * ℓ 1 (alg.β (e 0) k) := by
    have h := KF ![1, 0, 0, 0] ![0, 1, 0, 0] 1
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, irredTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination -h
  have hz : ∀ i, ℓ 0 (alg.β (e i) k) = 0 → ℓ 1 (alg.β (e i) k) = 0 →
      ℓ 2 (alg.β (e i) k) = 0 → alg.β (e i) k = 0 := by
    intro i c₀ c₁ c₂
    rw [hℓ (alg.β (e i) k), Fin.sum_univ_three, c₀, c₁, c₂, zero_smul, zero_smul, zero_smul,
      add_zero, add_zero]
  exact ⟨h02, h10, h11, h12, hz 2 h20 h21 h22, hz 3 h30 h31 h32⟩

/-- `χ₀ Γ(∑ xᵢ eᵢ + u) d` in coordinates. -/
theorem irred_Γ0 (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p} {c₁ c₂ : ZMod p}
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, irredTab c₁ c₂ x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k)
    (x : Fin 4 → ZMod p) {u : V} (hu : u ∈ alg.actionKer) (d : W) :
    χ 0 (alg.Γ (gv e x u) d) = x 0 * ℓ 0 d + x 1 * ℓ 1 d + x 2 * ℓ 2 d := by
  rw [chi_Γ_gv alg htab hℓ x hu d 0, Fin.sum_univ_three]
  rfl

/-- `χ₁ Γ(∑ xᵢ eᵢ + u) d` in coordinates. -/
theorem irred_Γ1 (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p} {c₁ c₂ : ZMod p}
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, irredTab c₁ c₂ x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k)
    (x : Fin 4 → ZMod p) {u : V} (hu : u ∈ alg.actionKer) (d : W) :
    χ 1 (alg.Γ (gv e x u) d) = -c₁ * x 1 * ℓ 0 d + (x 0 - c₂ * x 1) * ℓ 1 d + x 3 * ℓ 2 d := by
  rw [chi_Γ_gv alg htab hℓ x hu d 1, Fin.sum_univ_three]
  rfl

/-- A coordinate of `β` on two generators `∑ xᵢ eᵢ + uᵢ`, using `β(e₂, K) = β(e₃, K) = 0`. -/
theorem irred_lβ (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p} {c₁ c₂ : ZMod p}
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, irredTab c₁ c₂ x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k)
    (j : Fin 3) (x₁ x₂ : Fin 4 → ZMod p) {u₁ u₂ : V} (hu₁ : u₁ ∈ alg.actionKer)
    (hu₂ : u₂ ∈ alg.actionKer) :
    ℓ j (alg.β (gv e x₁ u₁) (gv e x₂ u₂)) =
      (x₁ 0 * x₂ 1 - x₁ 1 * x₂ 0) * ℓ j (alg.β (e 0) (e 1)) +
        (x₁ 0 * x₂ 2 - x₁ 2 * x₂ 0) * ℓ j (alg.β (e 0) (e 2)) +
        (x₁ 0 * x₂ 3 - x₁ 3 * x₂ 0) * ℓ j (alg.β (e 0) (e 3)) +
        (x₁ 1 * x₂ 2 - x₁ 2 * x₂ 1) * ℓ j (alg.β (e 1) (e 2)) +
        (x₁ 1 * x₂ 3 - x₁ 3 * x₂ 1) * ℓ j (alg.β (e 1) (e 3)) +
        (x₁ 2 * x₂ 3 - x₁ 3 * x₂ 2) * ℓ j (alg.β (e 2) (e 3)) +
        (x₁ 0 * ℓ j (alg.β (e 0) u₂) + x₁ 1 * ℓ j (alg.β (e 1) u₂) -
          x₂ 0 * ℓ j (alg.β (e 0) u₁) - x₂ 1 * ℓ j (alg.β (e 1) u₁)) := by
  obtain ⟨-, -, -, -, h12, h13⟩ := irred_kforms alg htab hℓ hu₁
  obtain ⟨-, -, -, -, h22, h23⟩ := irred_kforms alg htab hℓ hu₂
  rw [lin_β_gv alg e (ℓ j) x₁ x₂ hu₁ hu₂, Fin.sum_univ_four, h12, h13, h22, h23, map_zero]
  ring

/-- **`irred`, no rule fires:** `β(e₀, K) ⊆ ⟨w₂⟩` forces `β(V, K) = 0`. -/
theorem irred_zeroK (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p} {c₁ c₂ : ZMod p}
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer)
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, irredTab c₁ c₂ x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k)
    (h0 : ∀ k ∈ alg.actionKer, ℓ 0 (alg.β (e 0) k) = 0 ∧ ℓ 1 (alg.β (e 0) k) = 0) :
    ∀ v, ∀ k ∈ alg.actionKer, alg.β v k = 0 := by
  intro v k hk
  obtain ⟨κ02, κ10, κ11, κ12, κ2, κ3⟩ := irred_kforms alg htab hℓ hk
  obtain ⟨μ0, μ1⟩ := h0 k hk
  have hz : ∀ i, ℓ 0 (alg.β (e i) k) = 0 → ℓ 1 (alg.β (e i) k) = 0 →
      ℓ 2 (alg.β (e i) k) = 0 → alg.β (e i) k = 0 := by
    intro i c₀ c₁ c₂
    rw [hℓ (alg.β (e i) k), Fin.sum_univ_three, c₀, c₁, c₂, zero_smul, zero_smul, zero_smul,
      add_zero, add_zero]
  have hker : ∀ i, alg.β (e i) k = 0 := by
    intro i
    fin_cases i
    exacts [hz 0 μ0 μ1 κ02, hz 1 (by rw [κ10, μ1]) (by rw [κ11, μ0, μ1]; ring) κ12, κ2, κ3]
  have hle : Submodule.span (ZMod p) (Set.range e) ⊔ alg.actionKer ≤
      LinearMap.ker (alg.β.flip k) := by
    refine sup_le (Submodule.span_le.mpr ?_) fun u hu => ?_
    · rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.flip_apply]
      exact hker i
    · rw [LinearMap.mem_ker, LinearMap.flip_apply]
      exact alg.β_actionKer_eq_zero hu hk
  have hv : v ∈ Submodule.span (ZMod p) (Set.range e) ⊔ alg.actionKer := by
    rw [hc.sup_eq_top]
    exact Submodule.mem_top
  have hv' := hle hv
  rw [LinearMap.mem_ker, LinearMap.flip_apply] at hv'
  exact hv'

/-- **`irred` isotropic pair:** for `k ∈ K` with `μ(k) ≠ 0`, the pair
`t₀ = ∑ x₀ᵢ eᵢ + m₀ k`, `t₁ = ∑ x₁ᵢ eᵢ + m₁ k` (`x₀ = (1, 0, a₂, a₃)`,
`x₁ = (0, 1, a₃, -c₁ a₂ - c₂ a₃)`) satisfies `Γ(tᵢ) β(t₀, t₁) = 0` for suitable `m₀, m₁`. -/
theorem irred_t0 (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p} {c₁ c₂ : ZMod p}
    (hsep : ∀ d : ZMod p × ZMod p, (∀ a, χ a d = 0) → d = 0)
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, irredTab c₁ c₂ x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k)
    {k : V} (hk : k ∈ alg.actionKer)
    (hN : ℓ 1 (alg.β (e 0) k) ^ 2 + c₂ * ℓ 0 (alg.β (e 0) k) * ℓ 1 (alg.β (e 0) k) +
      c₁ * ℓ 0 (alg.β (e 0) k) ^ 2 ≠ 0)
    (x₀ x₁ : Fin 4 → ZMod p) (h₀ : x₀ 0 = 1) (h₁ : x₀ 1 = 0) (h₂ : x₁ 0 = 0) (h₃ : x₁ 1 = 1)
    (h₄ : x₁ 2 = x₀ 3) (h₅ : x₁ 3 = -c₁ * x₀ 2 - c₂ * x₀ 3) :
    ∃ m₀ m₁ : ZMod p,
      alg.Γ (gv e x₀ (m₀ • k)) (alg.β (gv e x₀ (m₀ • k)) (gv e x₁ (m₁ • k))) = 0 ∧
        alg.Γ (gv e x₁ (m₁ • k)) (alg.β (gv e x₀ (m₀ • k)) (gv e x₁ (m₁ • k))) = 0 := by
  have z : (0 : V) ∈ alg.actionKer := alg.actionKer.zero_mem
  obtain ⟨κ02, κ10, κ11, κ12, -, -⟩ := irred_kforms alg htab hℓ hk
  obtain ⟨m₀, m₁, e₀, e₁⟩ := irred_solve hN
    (-x₀ 2 * ℓ 2 (alg.β (gv e x₀ 0) (gv e x₁ 0)) - ℓ 0 (alg.β (gv e x₀ 0) (gv e x₁ 0)))
    (-x₀ 3 * ℓ 2 (alg.β (gv e x₀ 0) (gv e x₁ 0)) - ℓ 1 (alg.β (gv e x₀ 0) (gv e x₁ 0)))
  have hu₀ : m₀ • k ∈ alg.actionKer := alg.actionKer.smul_mem m₀ hk
  have hu₁ : m₁ • k ∈ alg.actionKer := alg.actionKer.smul_mem m₁ hk
  have hD : ∀ j, ℓ j (alg.β (gv e x₀ (m₀ • k)) (gv e x₁ (m₁ • k))) =
      ℓ j (alg.β (gv e x₀ 0) (gv e x₁ 0)) + m₁ * ℓ j (alg.β (e 0) k) -
        m₀ * ℓ j (alg.β (e 1) k) := by
    intro j
    rw [irred_lβ alg htab hℓ j x₀ x₁ hu₀ hu₁, irred_lβ alg htab hℓ j x₀ x₁ z z]
    simp only [map_smul, map_zero, smul_eq_mul, h₀, h₁, h₂, h₃]
    ring
  refine ⟨m₀, m₁, hsep _ (Fin.forall_fin_two.mpr ⟨?_, ?_⟩),
    hsep _ (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
  · rw [irred_Γ0 alg htab hℓ x₀ hu₀, hD, hD, hD, h₀, h₁]
    linear_combination e₀ - m₀ * κ10 + x₀ 2 * m₁ * κ02 - x₀ 2 * m₀ * κ12
  · rw [irred_Γ1 alg htab hℓ x₀ hu₀, hD, hD, hD, h₀, h₁]
    linear_combination e₁ - m₀ * κ11 + x₀ 3 * m₁ * κ02 - x₀ 3 * m₀ * κ12
  · rw [irred_Γ0 alg htab hℓ x₁ hu₁, hD, hD, hD, h₂, h₃, h₄]
    linear_combination e₁ - m₀ * κ11 + x₀ 3 * m₁ * κ02 - x₀ 3 * m₀ * κ12
  · rw [irred_Γ1 alg htab hℓ x₁ hu₁, hD, hD, hD, h₂, h₃, h₅]
    linear_combination -c₁ * (e₀ - m₀ * κ10 + x₀ 2 * m₁ * κ02 - x₀ 2 * m₀ * κ12) -
      c₂ * (e₁ - m₀ * κ11 + x₀ 3 * m₁ * κ02 - x₀ 3 * m₀ * κ12)

end H4Irred

section H4IrredRules

variable {p : ℕ} [Fact p.Prime] {V W : Type*}
  [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]

/-- The combined functional `μ₁ χ₀ - μ₀ χ₁` on `Γ(∑ xᵢ eᵢ + u) d`. -/
theorem irred_Γc (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p} {c₁ c₂ : ZMod p}
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, irredTab c₁ c₂ x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k)
    (μ₀ μ₁ : ZMod p) (x : Fin 4 → ZMod p) {u : V} (hu : u ∈ alg.actionKer) (d : W) :
    (μ₁ • χ 0 + (-μ₀) • χ 1) (alg.Γ (gv e x u) d) =
      μ₁ * (x 0 * ℓ 0 d + x 1 * ℓ 1 d + x 2 * ℓ 2 d) -
        μ₀ * (-c₁ * x 1 * ℓ 0 d + (x 0 - c₂ * x 1) * ℓ 1 d + x 3 * ℓ 2 d) := by
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    irred_Γ0 alg htab hℓ x hu d, irred_Γ1 alg htab hℓ x hu d]
  ring

/-- A coordinate of `β(∑ xᵢ eᵢ + u', u)` for `u, u' ∈ K`. -/
theorem irred_lβK (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p} {c₁ c₂ : ZMod p}
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, irredTab c₁ c₂ x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k)
    (j : Fin 3) (x : Fin 4 → ZMod p) {u' u : V} (hu' : u' ∈ alg.actionKer)
    (hu : u ∈ alg.actionKer) :
    ℓ j (alg.β (gv e x u') u) = x 0 * ℓ j (alg.β (e 0) u) + x 1 * ℓ j (alg.β (e 1) u) := by
  have h := irred_lβ alg htab hℓ j x 0 hu' hu
  have h0 : gv e (0 : Fin 4 → ZMod p) u = u := by simp [gv]
  rw [h0] at h
  rw [h]
  simp only [Pi.zero_apply]
  ring


/-- `β(e₀, K)` fills `⟨w₀, w₁⟩` once two `μ`-vectors are independent. -/
theorem irred_onto (alg : AbsorbAlg p V W) {e : Fin 4 → V}
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} {k k' : V} (hk : k ∈ alg.actionKer)
    (hk' : k' ∈ alg.actionKer)
    (hdet : ℓ 0 (alg.β (e 0) k) * ℓ 1 (alg.β (e 0) k') -
      ℓ 1 (alg.β (e 0) k) * ℓ 0 (alg.β (e 0) k') ≠ 0) (v₀ v₁ : ZMod p) :
    ∃ m ∈ alg.actionKer, ℓ 0 (alg.β (e 0) m) = v₀ ∧ ℓ 1 (alg.β (e 0) m) = v₁ := by
  obtain ⟨a, b, h₀, h₁⟩ := irred_cramer hdet v₀ v₁
  refine ⟨a • k + b • k', add_mem (alg.actionKer.smul_mem a hk) (alg.actionKer.smul_mem b hk'),
    ?_, ?_⟩
  · simp only [map_add, map_smul, smul_eq_mul]
    linear_combination h₀
  · simp only [map_add, map_smul, smul_eq_mul]
    linear_combination h₁

/-- Membership in `(⟨t₀⟩ ⊔ K) ⊔ ⟨s₀, s₁, s₂⟩` from an explicit combination. -/
theorem irred_mem_T (alg : AbsorbAlg p V W) {t₀ v : V} {s : Fin 3 → V} (a b₀ b₁ b₂ : ZMod p)
    {u : V} (hu : u ∈ alg.actionKer)
    (hv : v = a • t₀ + u + (b₀ • s 0 + b₁ • s 1 + b₂ • s 2)) :
    v ∈ (Submodule.span (ZMod p) (Set.range ![t₀]) ⊔ alg.actionKer) ⊔
      Submodule.span (ZMod p) (Set.range s) := by
  rw [hv]
  refine add_mem (Submodule.mem_sup_left (add_mem (Submodule.mem_sup_left
    (Submodule.smul_mem _ a (Submodule.subset_span ⟨0, rfl⟩))) (Submodule.mem_sup_right hu)))
    (Submodule.mem_sup_right (add_mem (add_mem ?_ ?_) ?_))
  · exact Submodule.smul_mem _ b₀ (Submodule.subset_span ⟨0, rfl⟩)
  · exact Submodule.smul_mem _ b₁ (Submodule.subset_span ⟨1, rfl⟩)
  · exact Submodule.smul_mem _ b₂ (Submodule.subset_span ⟨2, rfl⟩)

/-- `R2b`, pair `(s₀, s₁)`: `β(e₀ - x₀ e₂, e₁ - x₁ e₂ + m)` lies on the line `(x₀, x₁, 1)`. -/
theorem irred_E01 (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p} {c₁ c₂ : ZMod p}
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, irredTab c₁ c₂ x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k)
    (x₀ x₁ : ZMod p) {m : V} (hm : m ∈ alg.actionKer)
    (h0 : ℓ 0 (alg.β (e 0) m) =
      x₀ * ℓ 2 (alg.β (gv e ![1, 0, -x₀, 0] 0) (gv e ![0, 1, -x₁, 0] 0)) -
        ℓ 0 (alg.β (gv e ![1, 0, -x₀, 0] 0) (gv e ![0, 1, -x₁, 0] 0)))
    (h1 : ℓ 1 (alg.β (e 0) m) =
      x₁ * ℓ 2 (alg.β (gv e ![1, 0, -x₀, 0] 0) (gv e ![0, 1, -x₁, 0] 0)) -
        ℓ 1 (alg.β (gv e ![1, 0, -x₀, 0] 0) (gv e ![0, 1, -x₁, 0] 0))) :
    ℓ 0 (alg.β (gv e ![1, 0, -x₀, 0] 0) (gv e ![0, 1, -x₁, 0] m)) =
        x₀ * ℓ 2 (alg.β (gv e ![1, 0, -x₀, 0] 0) (gv e ![0, 1, -x₁, 0] m)) ∧
      ℓ 1 (alg.β (gv e ![1, 0, -x₀, 0] 0) (gv e ![0, 1, -x₁, 0] m)) =
        x₁ * ℓ 2 (alg.β (gv e ![1, 0, -x₀, 0] 0) (gv e ![0, 1, -x₁, 0] m)) := by
  have z : (0 : V) ∈ alg.actionKer := alg.actionKer.zero_mem
  have κ := (irred_kforms alg htab hℓ hm).1
  have H : ∀ j, ℓ j (alg.β (gv e ![1, 0, -x₀, 0] 0) (gv e ![0, 1, -x₁, 0] m)) =
      ℓ j (alg.β (gv e ![1, 0, -x₀, 0] 0) (gv e ![0, 1, -x₁, 0] 0)) + ℓ j (alg.β (e 0) m) := by
    intro j
    rw [irred_lβ alg htab hℓ j _ _ z hm, irred_lβ alg htab hℓ j _ _ z z]
    simp only [Matrix.cons_val, map_zero]
    ring
  simp only [H]
  exact ⟨by linear_combination h0 - x₀ * κ, by linear_combination h1 - x₁ * κ⟩

/-- `R2b`, pair `(s₀, s₂)`: `β(e₀ - x₀ e₂, e₃ + k₁)` lies on the line `(x₀, x₁, 1)`. -/
theorem irred_E02 (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p} {c₁ c₂ : ZMod p}
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, irredTab c₁ c₂ x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k)
    (x₀ x₁ : ZMod p) {k₁ : V} (hk₁ : k₁ ∈ alg.actionKer)
    (h0 : ℓ 0 (alg.β (e 0) k₁) =
      x₀ * ℓ 2 (alg.β (gv e ![1, 0, -x₀, 0] 0) (gv e (![0, 0, 0, 1] : Fin 4 → ZMod p) 0)) -
        ℓ 0 (alg.β (gv e ![1, 0, -x₀, 0] 0) (gv e (![0, 0, 0, 1] : Fin 4 → ZMod p) 0)))
    (h1 : ℓ 1 (alg.β (e 0) k₁) =
      x₁ * ℓ 2 (alg.β (gv e ![1, 0, -x₀, 0] 0) (gv e (![0, 0, 0, 1] : Fin 4 → ZMod p) 0)) -
        ℓ 1 (alg.β (gv e ![1, 0, -x₀, 0] 0) (gv e (![0, 0, 0, 1] : Fin 4 → ZMod p) 0))) :
    ℓ 0 (alg.β (gv e ![1, 0, -x₀, 0] 0) (gv e (![0, 0, 0, 1] : Fin 4 → ZMod p) k₁)) =
        x₀ * ℓ 2 (alg.β (gv e ![1, 0, -x₀, 0] 0) (gv e (![0, 0, 0, 1] : Fin 4 → ZMod p) k₁)) ∧
      ℓ 1 (alg.β (gv e ![1, 0, -x₀, 0] 0) (gv e (![0, 0, 0, 1] : Fin 4 → ZMod p) k₁)) =
        x₁ * ℓ 2 (alg.β (gv e ![1, 0, -x₀, 0] 0) (gv e (![0, 0, 0, 1] : Fin 4 → ZMod p) k₁)) := by
  have z : (0 : V) ∈ alg.actionKer := alg.actionKer.zero_mem
  have κ := (irred_kforms alg htab hℓ hk₁).1
  have H : ∀ j, ℓ j (alg.β (gv e ![1, 0, -x₀, 0] 0) (gv e (![0, 0, 0, 1] : Fin 4 → ZMod p) k₁)) =
      ℓ j (alg.β (gv e ![1, 0, -x₀, 0] 0) (gv e (![0, 0, 0, 1] : Fin 4 → ZMod p) 0)) +
        ℓ j (alg.β (e 0) k₁) := by
    intro j
    rw [irred_lβ alg htab hℓ j _ _ z hk₁, irred_lβ alg htab hℓ j _ _ z z]
    simp only [Matrix.cons_val, map_zero]
    ring
  simp only [H]
  exact ⟨by linear_combination h0 - x₀ * κ, by linear_combination h1 - x₁ * κ⟩

/-- `R2b`, pair `(s₁, s₂)`: `β(e₁ - x₁ e₂ + m, e₃ + k₁)` lies on the line `(x₀, x₁, 1)`, by
the Jacobi relations and the choice of `(x₀, x₁)` on the norm conic. -/
theorem irred_E12 (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p} {c₁ c₂ : ZMod p}
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, irredTab c₁ c₂ x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k)
    (x₀ x₁ : ZMod p) {m k₁ : V} (hm : m ∈ alg.actionKer) (hk₁ : k₁ ∈ alg.actionKer)
    (h0 : ℓ 0 (alg.β (e 0) k₁) =
      x₀ * ℓ 2 (alg.β (gv e ![1, 0, -x₀, 0] 0) (gv e (![0, 0, 0, 1] : Fin 4 → ZMod p) 0)) -
        ℓ 0 (alg.β (gv e ![1, 0, -x₀, 0] 0) (gv e (![0, 0, 0, 1] : Fin 4 → ZMod p) 0)))
    (h1 : ℓ 1 (alg.β (e 0) k₁) =
      x₁ * ℓ 2 (alg.β (gv e ![1, 0, -x₀, 0] 0) (gv e (![0, 0, 0, 1] : Fin 4 → ZMod p) 0)) -
        ℓ 1 (alg.β (gv e ![1, 0, -x₀, 0] 0) (gv e (![0, 0, 0, 1] : Fin 4 → ZMod p) 0)))
    (hx : ℓ 2 (alg.β (e 2) (e 3)) * (x₁ ^ 2 + c₂ * x₀ * x₁ + c₁ * x₀ ^ 2) +
      (-2 * c₁ * ℓ 0 (alg.β (e 2) (e 3)) - c₂ * ℓ 1 (alg.β (e 2) (e 3))) * x₀ +
      (-c₂ * ℓ 0 (alg.β (e 2) (e 3)) - 2 * ℓ 1 (alg.β (e 2) (e 3))) * x₁ +
      (c₁ * ℓ 0 (alg.β (e 0) (e 3)) + c₂ * ℓ 0 (alg.β (e 1) (e 3)) +
        ℓ 1 (alg.β (e 1) (e 3))) = 0) :
    ℓ 0 (alg.β (gv e ![0, 1, -x₁, 0] m) (gv e (![0, 0, 0, 1] : Fin 4 → ZMod p) k₁)) =
        x₀ * ℓ 2 (alg.β (gv e ![0, 1, -x₁, 0] m) (gv e (![0, 0, 0, 1] : Fin 4 → ZMod p) k₁)) ∧
      ℓ 1 (alg.β (gv e ![0, 1, -x₁, 0] m) (gv e (![0, 0, 0, 1] : Fin 4 → ZMod p) k₁)) =
        x₁ * ℓ 2 (alg.β (gv e ![0, 1, -x₁, 0] m) (gv e (![0, 0, 0, 1] : Fin 4 → ZMod p) k₁)) := by
  have z : (0 : V) ∈ alg.actionKer := alg.actionKer.zero_mem
  obtain ⟨-, -, J3, -, J5, -, J7, -⟩ := irred_jacobi alg htab hℓ
  obtain ⟨-, κ10, κ11, κ12, -, -⟩ := irred_kforms alg htab hℓ hk₁
  simp only [irred_lβ alg htab hℓ _ _ _ z z, Matrix.cons_val, map_zero] at h0 h1
  simp only [irred_lβ alg htab hℓ _ _ _ hm hk₁, Matrix.cons_val]
  constructor
  · linear_combination h1 + J3 - x₁ * J5 + x₀ * J7 + κ10 - x₀ * κ12
  · linear_combination hx + x₁ * J7 + (c₁ * x₀ + c₂ * x₁) * J5 - c₂ * J3 + κ11 - c₁ * h0 -
      c₂ * h1 - x₁ * κ12

end H4IrredRules

section H4IrredRuleProofs

variable {p : ℕ} [Fact p.Prime] {V W : Type*}
  [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
  [AddCommGroup W] [Module (ZMod p) W]

/-- **`irred`, rule R2a** (`ℓ₂ β(e₂, e₃) = 0`, `μ(k) ≠ 0`): `T₀` the isotropic pair of
`irred_t0`, `S₀ = ⟨e₂, e₃⟩ ⊕ K`, split by `χ₀`. -/
theorem irred_R2a (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p} {c₁ c₂ : ZMod p}
    (he : LinearIndependent (ZMod p) e)
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer)
    (hsep : ∀ d : ZMod p × ZMod p, (∀ a, χ a d = 0) → d = 0)
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, irredTab c₁ c₂ x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k)
    {k : V} (hk : k ∈ alg.actionKer)
    (hN : ℓ 1 (alg.β (e 0) k) ^ 2 + c₂ * ℓ 0 (alg.β (e 0) k) * ℓ 1 (alg.β (e 0) k) +
      c₁ * ℓ 0 (alg.β (e 0) k) ^ 2 ≠ 0)
    (hτ : ℓ 2 (alg.β (e 2) (e 3)) = 0) : PartialSplit alg 1 := by
  have z : (0 : V) ∈ alg.actionKer := alg.actionKer.zero_mem
  obtain ⟨m₀, m₁, hT₀, hT₁⟩ := irred_t0 alg hsep htab hℓ hk hN ![1, 0, 0, 0] ![0, 1, 0, 0]
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hu₀ : m₀ • k ∈ alg.actionKer := alg.actionKer.smul_mem m₀ hk
  have hu₁ : m₁ • k ∈ alg.actionKer := alg.actionKer.smul_mem m₁ hk
  refine partialSplit_one_of_two_two alg he hc (gv e ![1, 0, 0, 0] (m₀ • k))
    (gv e ![0, 1, 0, 0] (m₁ • k)) (gv e (![0, 0, 1, 0] : Fin 4 → ZMod p) 0)
    (gv e (![0, 0, 0, 1] : Fin 4 → ZMod p) 0)
    (forall_fin_four.mpr ⟨⟨1, 0, 0, 0, -(m₀ • k), neg_mem hu₀, ?_⟩,
      ⟨0, 1, 0, 0, -(m₁ • k), neg_mem hu₁, ?_⟩, ⟨0, 0, 1, 0, 0, z, ?_⟩,
      ⟨0, 0, 0, 1, 0, z, ?_⟩⟩)
    hT₀ hT₁ (χ 0) (sep_ne_zero hsep 0) ?_ ?_ fun u hu => ⟨?_, ?_, ?_⟩
  rotate_left 4
  · simp only [irred_Γ0 alg htab hℓ _ z, irred_lβ alg htab hℓ _ _ _ z z, Matrix.cons_val,
      map_zero]
    linear_combination hτ
  · simp only [irred_Γ0 alg htab hℓ _ z, Matrix.cons_val]
    ring
  all_goals first
    | (simp only [irred_Γ0 alg htab hℓ _ z, irred_lβK alg htab hℓ _ _ z hu, Matrix.cons_val]
       ring)
    | (simp only [gv, Fin.sum_univ_four, Matrix.cons_val]
       module)


/-- **`irred`, rule R1a** (`μ(K)` of rank one, `det ≠ 0`): `T₀` the isotropic pair of
`irred_t0`, `S₀ = ⟨e₂ + w₁ e₀, e₃ - w₀ e₀⟩ ⊕ K`, split by `μ₁ χ₀ - μ₀ χ₁`. -/
theorem irred_R1a (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p} {c₁ c₂ : ZMod p}
    (he : LinearIndependent (ZMod p) e)
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer)
    (hsep : ∀ d : ZMod p × ZMod p, (∀ a, χ a d = 0) → d = 0)
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, irredTab c₁ c₂ x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k)
    {k : V} (hk : k ∈ alg.actionKer) {μ₀ μ₁ : ZMod p}
    (hμ₀ : ℓ 0 (alg.β (e 0) k) = μ₀) (hμ₁ : ℓ 1 (alg.β (e 0) k) = μ₁)
    (hN : μ₁ ^ 2 + c₂ * μ₀ * μ₁ + c₁ * μ₀ ^ 2 ≠ 0) (hχ : μ₁ • χ 0 + (-μ₀) • χ 1 ≠ 0)
    (hrank : ∀ u ∈ alg.actionKer, μ₀ * ℓ 1 (alg.β (e 0) u) - μ₁ * ℓ 0 (alg.β (e 0) u) = 0)
    (hdet : ℓ 2 (alg.β (e 0) (e 2)) *
        (μ₁ * ℓ 0 (alg.β (e 0) (e 3)) - μ₀ * ℓ 1 (alg.β (e 0) (e 3))) -
      (μ₁ * ℓ 0 (alg.β (e 0) (e 2)) - μ₀ * ℓ 1 (alg.β (e 0) (e 2))) *
        ℓ 2 (alg.β (e 0) (e 3)) ≠ 0) : PartialSplit alg 1 := by
  have z : (0 : V) ∈ alg.actionKer := alg.actionKer.zero_mem
  rw [← hμ₀, ← hμ₁] at hN
  obtain ⟨m₀, m₁, hT₀, hT₁⟩ := irred_t0 alg hsep htab hℓ hk hN ![1, 0, 0, 0] ![0, 1, 0, 0]
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨w₀, w₁, hw₀, hw₁⟩ := irred_cramer hdet (-ℓ 2 (alg.β (e 2) (e 3)))
    (-(μ₁ * ℓ 0 (alg.β (e 2) (e 3)) - μ₀ * ℓ 1 (alg.β (e 2) (e 3))))
  have hu₀ : m₀ • k ∈ alg.actionKer := alg.actionKer.smul_mem m₀ hk
  have hu₁ : m₁ • k ∈ alg.actionKer := alg.actionKer.smul_mem m₁ hk
  refine partialSplit_one_of_two_two alg he hc (gv e ![1, 0, 0, 0] (m₀ • k))
    (gv e ![0, 1, 0, 0] (m₁ • k)) (gv e ![w₁, 0, 1, 0] 0) (gv e ![-w₀, 0, 0, 1] 0)
    (forall_fin_four.mpr ⟨⟨1, 0, 0, 0, -(m₀ • k), neg_mem hu₀, ?_⟩,
      ⟨0, 1, 0, 0, -(m₁ • k), neg_mem hu₁, ?_⟩,
      ⟨-w₁, 0, 1, 0, (w₁ * m₀) • k, alg.actionKer.smul_mem _ hk, ?_⟩,
      ⟨w₀, 0, 0, 1, -((w₀ * m₀) • k), neg_mem (alg.actionKer.smul_mem _ hk), ?_⟩⟩)
    hT₀ hT₁ (μ₁ • χ 0 + (-μ₀) • χ 1) hχ ?_ ?_ fun u hu => ⟨?_, ?_, ?_⟩
  rotate_left 4
  · simp only [irred_Γc alg htab hℓ _ _ _ z, irred_lβ alg htab hℓ _ _ _ z z, Matrix.cons_val,
      map_zero]
    linear_combination w₁ * hw₁ + μ₁ * hw₀
  · simp only [irred_Γc alg htab hℓ _ _ _ z, irred_lβ alg htab hℓ _ _ _ z z, Matrix.cons_val,
      map_zero]
    linear_combination -w₀ * hw₁ - μ₀ * hw₀
  · have κ := (irred_kforms alg htab hℓ hu).1
    simp only [irred_Γc alg htab hℓ _ _ _ z, irred_lβK alg htab hℓ _ _ z hu, Matrix.cons_val]
    linear_combination -w₁ ^ 2 * hrank u hu + μ₁ * w₁ * κ
  · have κ := (irred_kforms alg htab hℓ hu).1
    simp only [irred_Γc alg htab hℓ _ _ _ z, irred_lβK alg htab hℓ _ _ z hu, Matrix.cons_val]
    linear_combination w₁ * w₀ * hrank u hu - μ₁ * w₀ * κ
  · have κ := (irred_kforms alg htab hℓ hu).1
    simp only [irred_Γc alg htab hℓ _ _ _ z, irred_lβK alg htab hℓ _ _ z hu, Matrix.cons_val]
    linear_combination -w₀ ^ 2 * hrank u hu + μ₀ * w₀ * κ
  all_goals
    simp only [gv, Fin.sum_univ_four, Matrix.cons_val]
    module

/-- **`irred`, rule R1b** (`μ(K)` of rank one, `det = 0`, kernel `(s, 1)`): `T₀` the isotropic
pair of `irred_t0` for `(1, 0, 1, 0)`, `S₀ = ⟨e₀, s e₂ + e₃⟩ ⊕ K`, split by `μ₁ χ₀ - μ₀ χ₁`. -/
theorem irred_R1b (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p} {c₁ c₂ : ZMod p}
    (he : LinearIndependent (ZMod p) e)
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer)
    (hsep : ∀ d : ZMod p × ZMod p, (∀ a, χ a d = 0) → d = 0)
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, irredTab c₁ c₂ x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k)
    {k : V} (hk : k ∈ alg.actionKer) {μ₀ μ₁ : ZMod p}
    (hμ₀ : ℓ 0 (alg.β (e 0) k) = μ₀) (hμ₁ : ℓ 1 (alg.β (e 0) k) = μ₁)
    (hN : μ₁ ^ 2 + c₂ * μ₀ * μ₁ + c₁ * μ₀ ^ 2 ≠ 0) (hχ : μ₁ • χ 0 + (-μ₀) • χ 1 ≠ 0)
    (hrank : ∀ u ∈ alg.actionKer, μ₀ * ℓ 1 (alg.β (e 0) u) - μ₁ * ℓ 0 (alg.β (e 0) u) = 0)
    (s : ZMod p) (hs₀ : ℓ 2 (alg.β (e 0) (e 2)) * s + ℓ 2 (alg.β (e 0) (e 3)) = 0)
    (hs₁ : (μ₁ * ℓ 0 (alg.β (e 0) (e 2)) - μ₀ * ℓ 1 (alg.β (e 0) (e 2))) * s +
      (μ₁ * ℓ 0 (alg.β (e 0) (e 3)) - μ₀ * ℓ 1 (alg.β (e 0) (e 3))) = 0) :
    PartialSplit alg 1 := by
  have z : (0 : V) ∈ alg.actionKer := alg.actionKer.zero_mem
  rw [← hμ₀, ← hμ₁] at hN
  obtain ⟨m₀, m₁, hT₀, hT₁⟩ := irred_t0 alg hsep htab hℓ hk hN ![1, 0, 1, 0] ![0, 1, 0, -c₁]
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hu₀ : m₀ • k ∈ alg.actionKer := alg.actionKer.smul_mem m₀ hk
  have hu₁ : m₁ • k ∈ alg.actionKer := alg.actionKer.smul_mem m₁ hk
  refine partialSplit_one_of_two_two alg he hc (gv e ![1, 0, 1, 0] (m₀ • k))
    (gv e ![0, 1, 0, -c₁] (m₁ • k)) (gv e (![1, 0, 0, 0] : Fin 4 → ZMod p) 0)
    (gv e ![0, 0, s, 1] 0)
    (forall_fin_four.mpr ⟨⟨0, 0, 1, 0, 0, z, ?_⟩,
      ⟨-(c₁ * s), 1, c₁ * s, c₁, (c₁ * s * m₀) • k - m₁ • k,
        sub_mem (alg.actionKer.smul_mem _ hk) hu₁, ?_⟩,
      ⟨1, 0, -1, 0, -(m₀ • k), neg_mem hu₀, ?_⟩,
      ⟨-s, 0, s, 1, (s * m₀) • k, alg.actionKer.smul_mem _ hk, ?_⟩⟩)
    hT₀ hT₁ (μ₁ • χ 0 + (-μ₀) • χ 1) hχ ?_ ?_ fun u hu => ⟨?_, ?_, ?_⟩
  rotate_left 4
  · simp only [irred_Γc alg htab hℓ _ _ _ z, irred_lβ alg htab hℓ _ _ _ z z, Matrix.cons_val,
      map_zero]
    linear_combination hs₁
  · simp only [irred_Γc alg htab hℓ _ _ _ z, irred_lβ alg htab hℓ _ _ _ z z, Matrix.cons_val,
      map_zero]
    linear_combination (μ₁ * s - μ₀) * hs₀
  · simp only [irred_Γc alg htab hℓ _ _ _ z, irred_lβK alg htab hℓ _ _ z hu, Matrix.cons_val]
    linear_combination -hrank u hu
  · simp only [irred_Γc alg htab hℓ _ _ _ z, irred_lβK alg htab hℓ _ _ z hu, Matrix.cons_val]
    ring
  · simp only [irred_Γc alg htab hℓ _ _ _ z, irred_lβK alg htab hℓ _ _ z hu, Matrix.cons_val]
    ring
  all_goals
    simp only [gv, Fin.sum_univ_four, Matrix.cons_val]
    module

/-- **`irred`, rule R1c** (`μ(K)` of rank one, `β(e₀, e₂)` killed by `ℓ₂` and
`μ₁ ℓ₀ - μ₀ ℓ₁`): `T₀` the isotropic pair of `irred_t0` for `(1, 0, 0, 1)`,
`S₀ = ⟨e₀, e₂⟩ ⊕ K`, split by `μ₁ χ₀ - μ₀ χ₁`. -/
theorem irred_R1c (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p} {c₁ c₂ : ZMod p}
    (he : LinearIndependent (ZMod p) e)
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer)
    (hsep : ∀ d : ZMod p × ZMod p, (∀ a, χ a d = 0) → d = 0)
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, irredTab c₁ c₂ x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k)
    {k : V} (hk : k ∈ alg.actionKer) {μ₀ μ₁ : ZMod p}
    (hμ₀ : ℓ 0 (alg.β (e 0) k) = μ₀) (hμ₁ : ℓ 1 (alg.β (e 0) k) = μ₁)
    (hN : μ₁ ^ 2 + c₂ * μ₀ * μ₁ + c₁ * μ₀ ^ 2 ≠ 0) (hχ : μ₁ • χ 0 + (-μ₀) • χ 1 ≠ 0)
    (hrank : ∀ u ∈ alg.actionKer, μ₀ * ℓ 1 (alg.β (e 0) u) - μ₁ * ℓ 0 (alg.β (e 0) u) = 0)
    (h02 : ℓ 2 (alg.β (e 0) (e 2)) = 0)
    (hχ02 : μ₁ * ℓ 0 (alg.β (e 0) (e 2)) - μ₀ * ℓ 1 (alg.β (e 0) (e 2)) = 0) :
    PartialSplit alg 1 := by
  have z : (0 : V) ∈ alg.actionKer := alg.actionKer.zero_mem
  rw [← hμ₀, ← hμ₁] at hN
  obtain ⟨m₀, m₁, hT₀, hT₁⟩ := irred_t0 alg hsep htab hℓ hk hN ![1, 0, 0, 1] ![0, 1, 1, -c₂]
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hu₀ : m₀ • k ∈ alg.actionKer := alg.actionKer.smul_mem m₀ hk
  have hu₁ : m₁ • k ∈ alg.actionKer := alg.actionKer.smul_mem m₁ hk
  refine partialSplit_one_of_two_two alg he hc (gv e ![1, 0, 0, 1] (m₀ • k))
    (gv e ![0, 1, 1, -c₂] (m₁ • k)) (gv e (![1, 0, 0, 0] : Fin 4 → ZMod p) 0)
    (gv e (![0, 0, 1, 0] : Fin 4 → ZMod p) 0)
    (forall_fin_four.mpr ⟨⟨0, 0, 1, 0, 0, z, ?_⟩,
      ⟨c₂, 1, -c₂, -1, -((c₂ * m₀) • k) - m₁ • k,
        sub_mem (neg_mem (alg.actionKer.smul_mem _ hk)) hu₁, ?_⟩,
      ⟨0, 0, 0, 1, 0, z, ?_⟩, ⟨1, 0, -1, 0, -(m₀ • k), neg_mem hu₀, ?_⟩⟩)
    hT₀ hT₁ (μ₁ • χ 0 + (-μ₀) • χ 1) hχ ?_ ?_ fun u hu => ⟨?_, ?_, ?_⟩
  rotate_left 4
  · simp only [irred_Γc alg htab hℓ _ _ _ z, irred_lβ alg htab hℓ _ _ _ z z, Matrix.cons_val,
      map_zero]
    linear_combination hχ02
  · simp only [irred_Γc alg htab hℓ _ _ _ z, irred_lβ alg htab hℓ _ _ _ z z, Matrix.cons_val,
      map_zero]
    linear_combination μ₁ * h02
  · simp only [irred_Γc alg htab hℓ _ _ _ z, irred_lβK alg htab hℓ _ _ z hu, Matrix.cons_val]
    linear_combination -hrank u hu
  · simp only [irred_Γc alg htab hℓ _ _ _ z, irred_lβK alg htab hℓ _ _ z hu, Matrix.cons_val]
    ring
  · simp only [irred_Γc alg htab hℓ _ _ _ z, irred_lβK alg htab hℓ _ _ z hu, Matrix.cons_val]
    ring
  all_goals
    simp only [gv, Fin.sum_univ_four, Matrix.cons_val]
    module


/-- **`irred`, rule R2b** (`ℓ₂ β(e₂, e₃) ≠ 0`, `μ(K) = 𝔽_p²`): `T₀ = ⟨e₂⟩ ⊕ K`,
`S₀ = ⟨e₀ - x₀ e₂, e₁ - x₁ e₂ + m, e₃ + k₁⟩` with `(x₀, x₁)` on the norm conic, split by
`χ₀`. -/
theorem irred_R2b (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p} {c₁ c₂ : ZMod p}
    (he : LinearIndependent (ZMod p) e)
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer)
    (hsep : ∀ d : ZMod p × ZMod p, (∀ a, χ a d = 0) → d = 0)
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, irredTab c₁ c₂ x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k)
    (hirr : ∀ t : ZMod p, t ^ 2 + c₂ * t + c₁ ≠ 0)
    {k k' : V} (hk : k ∈ alg.actionKer) (hk' : k' ∈ alg.actionKer)
    (hdet : ℓ 0 (alg.β (e 0) k) * ℓ 1 (alg.β (e 0) k') -
      ℓ 1 (alg.β (e 0) k) * ℓ 0 (alg.β (e 0) k') ≠ 0)
    (hτ : ℓ 2 (alg.β (e 2) (e 3)) ≠ 0) : PartialSplit alg 1 := by
  have z : (0 : V) ∈ alg.actionKer := alg.actionKer.zero_mem
  obtain ⟨x₀, x₁, hx⟩ := irred_norm_onto hirr hτ
    (-2 * c₁ * ℓ 0 (alg.β (e 2) (e 3)) - c₂ * ℓ 1 (alg.β (e 2) (e 3)))
    (-c₂ * ℓ 0 (alg.β (e 2) (e 3)) - 2 * ℓ 1 (alg.β (e 2) (e 3)))
    (c₁ * ℓ 0 (alg.β (e 0) (e 3)) + c₂ * ℓ 0 (alg.β (e 1) (e 3)) + ℓ 1 (alg.β (e 1) (e 3)))
  obtain ⟨m, hm, hm0, hm1⟩ := irred_onto alg hk hk' hdet
    (x₀ * ℓ 2 (alg.β (gv e ![1, 0, -x₀, 0] 0) (gv e ![0, 1, -x₁, 0] 0)) -
      ℓ 0 (alg.β (gv e ![1, 0, -x₀, 0] 0) (gv e ![0, 1, -x₁, 0] 0)))
    (x₁ * ℓ 2 (alg.β (gv e ![1, 0, -x₀, 0] 0) (gv e ![0, 1, -x₁, 0] 0)) -
      ℓ 1 (alg.β (gv e ![1, 0, -x₀, 0] 0) (gv e ![0, 1, -x₁, 0] 0)))
  obtain ⟨k₁, hk₁, h0, h1⟩ := irred_onto alg hk hk' hdet
    (x₀ * ℓ 2 (alg.β (gv e ![1, 0, -x₀, 0] 0) (gv e (![0, 0, 0, 1] : Fin 4 → ZMod p) 0)) -
      ℓ 0 (alg.β (gv e ![1, 0, -x₀, 0] 0) (gv e (![0, 0, 0, 1] : Fin 4 → ZMod p) 0)))
    (x₁ * ℓ 2 (alg.β (gv e ![1, 0, -x₀, 0] 0) (gv e (![0, 0, 0, 1] : Fin 4 → ZMod p) 0)) -
      ℓ 1 (alg.β (gv e ![1, 0, -x₀, 0] 0) (gv e (![0, 0, 0, 1] : Fin 4 → ZMod p) 0)))
  have E01 := irred_E01 alg htab hℓ x₀ x₁ hm hm0 hm1
  have E02 := irred_E02 alg htab hℓ x₀ x₁ hk₁ h0 h1
  have E12 := irred_E12 alg htab hℓ x₀ x₁ hm hk₁ h0 h1 (by linear_combination hx)
  have HS : ∀ d : W, ℓ 0 d = x₀ * ℓ 2 d → ℓ 1 d = x₁ * ℓ 2 d →
      ∀ l, χ 0 (alg.Γ (![gv e ![1, 0, -x₀, 0] 0, gv e ![0, 1, -x₁, 0] m,
        gv e (![0, 0, 0, 1] : Fin 4 → ZMod p) k₁] l) d) = 0 := by
    intro d hd0 hd1 l
    have g0 : χ 0 (alg.Γ (gv e ![1, 0, -x₀, 0] 0) d) = 0 := by
      rw [irred_Γ0 alg htab hℓ _ z]
      simp only [Matrix.cons_val]
      linear_combination hd0
    have g1 : χ 0 (alg.Γ (gv e ![0, 1, -x₁, 0] m) d) = 0 := by
      rw [irred_Γ0 alg htab hℓ _ hm]
      simp only [Matrix.cons_val]
      linear_combination hd1
    have g2 : χ 0 (alg.Γ (gv e (![0, 0, 0, 1] : Fin 4 → ZMod p) k₁) d) = 0 := by
      rw [irred_Γ0 alg htab hℓ _ hk₁]
      simp only [Matrix.cons_val]
      ring
    fin_cases l
    exacts [g0, g1, g2]
  refine partialSplit_one_of_gens_T alg he hc ![e 2]
    ![gv e ![1, 0, -x₀, 0] 0, gv e ![0, 1, -x₁, 0] m, gv e (![0, 0, 0, 1] : Fin 4 → ZMod p) k₁]
    rfl (forall_fin_four.mpr ⟨irred_mem_T alg x₀ 1 0 0 z ?_,
      irred_mem_T alg x₁ 0 1 0 (neg_mem hm) ?_, irred_mem_T alg 1 0 0 0 z ?_,
      irred_mem_T alg 0 0 0 1 (neg_mem hk₁) ?_⟩) ?_ ?_ (χ 0) (sep_ne_zero hsep 0) ?_
  rotate_left 4
  · intro i j hij
    rw [Subsingleton.elim i j] at hij
    exact absurd hij (lt_irrefl j)
  · intro i l u hu
    rw [Subsingleton.elim i 0, Subsingleton.elim l 0]
    show alg.Γ (e 2) (alg.β (e 2) u) = 0
    rw [(irred_kforms alg htab hℓ hu).2.2.2.2.1, map_zero]
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals try exact absurd hij (by decide)
    exacts [HS _ E01.1 E01.2, HS _ E02.1 E02.2, HS _ E12.1 E12.2]
  all_goals
    simp only [gv, Fin.sum_univ_four, Matrix.cons_val]
    module

end H4IrredRuleProofs

section H4IrredSplit

variable {p : ℕ} [Fact p.Prime] {V W : Type*}
  [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]

/-- **`irred` orbit (`h = 4`):** a partial split, or `β(V, K) = 0`. -/
theorem h4_irred_split [Module.Finite (ZMod p) V] (alg : AbsorbAlg p V W)
    {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p} {c₁ c₂ : ZMod p}
    (hirr : ∀ t : ZMod p, t ^ 2 + c₂ * t + c₁ ≠ 0)
    (he : LinearIndependent (ZMod p) e)
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer)
    (hw : LinearIndependent (ZMod p) w) (hW : Module.finrank (ZMod p) W = 3)
    (hsep : ∀ d : ZMod p × ZMod p, (∀ a, χ a d = 0) → d = 0)
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, irredTab c₁ c₂ x a j * y j) :
    PartialSplit alg 1 ∨ ∀ v, ∀ k ∈ alg.actionKer, alg.β v k = 0 := by
  obtain ⟨ℓ, hℓ⟩ := exists_coord_three hw hW
  by_cases h0 : ∃ k ∈ alg.actionKer, ℓ 0 (alg.β (e 0) k) ≠ 0 ∨ ℓ 1 (alg.β (e 0) k) ≠ 0
  swap
  · push Not at h0
    exact Or.inr (irred_zeroK alg hc htab hℓ h0)
  obtain ⟨k, hk, hμ⟩ := h0
  have hN := irred_norm_ne_zero hirr hμ
  refine Or.inl ?_
  by_cases hτ : ℓ 2 (alg.β (e 2) (e 3)) = 0
  · exact irred_R2a alg he hc hsep htab hℓ hk hN hτ
  by_cases h2 : ∃ k' ∈ alg.actionKer, ℓ 0 (alg.β (e 0) k) * ℓ 1 (alg.β (e 0) k') -
      ℓ 1 (alg.β (e 0) k) * ℓ 0 (alg.β (e 0) k') ≠ 0
  · obtain ⟨k', hk', hdet⟩ := h2
    exact irred_R2b alg he hc hsep htab hℓ hirr hk hk' hdet hτ
  push Not at h2
  have hχ := sep_comb_ne_zero hsep (hμ.symm.imp id neg_ne_zero.mpr)
  by_cases hF : ℓ 2 (alg.β (e 0) (e 2)) *
        (ℓ 1 (alg.β (e 0) k) * ℓ 0 (alg.β (e 0) (e 3)) -
          ℓ 0 (alg.β (e 0) k) * ℓ 1 (alg.β (e 0) (e 3))) -
      (ℓ 1 (alg.β (e 0) k) * ℓ 0 (alg.β (e 0) (e 2)) -
          ℓ 0 (alg.β (e 0) k) * ℓ 1 (alg.β (e 0) (e 2))) *
        ℓ 2 (alg.β (e 0) (e 3)) = 0
  · have hF' : ℓ 2 (alg.β (e 0) (e 2)) *
          (ℓ 1 (alg.β (e 0) k) * ℓ 0 (alg.β (e 0) (e 3)) -
            ℓ 0 (alg.β (e 0) k) * ℓ 1 (alg.β (e 0) (e 3))) -
        ℓ 2 (alg.β (e 0) (e 3)) *
          (ℓ 1 (alg.β (e 0) k) * ℓ 0 (alg.β (e 0) (e 2)) -
            ℓ 0 (alg.β (e 0) k) * ℓ 1 (alg.β (e 0) (e 2))) = 0 := by
      linear_combination hF
    rcases irred_ker hF' with ⟨h02, hχ02⟩ | ⟨s, hs₀, hs₁⟩
    · exact irred_R1c alg he hc hsep htab hℓ hk rfl rfl hN hχ h2 h02 hχ02
    · exact irred_R1b alg he hc hsep htab hℓ hk rfl rfl hN hχ h2 s hs₀ hs₁
  · exact irred_R1a alg he hc hsep htab hℓ hk rfl rfl hN hχ h2 hF

end H4IrredSplit

end AmitClass3Rank2
