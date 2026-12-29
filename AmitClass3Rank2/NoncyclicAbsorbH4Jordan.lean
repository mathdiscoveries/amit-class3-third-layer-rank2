/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.NoncyclicAbsorbH4L1m1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# `h = 4`, Section 3: the `jordan` orbit

In the `jordan` normal form (`orbits/SECTION3-PLAN.md`) the `Γ`-table is
`χ₀ Γ(x) = x₀ ℓ₀ + x₁ ℓ₁ + x₂ ℓ₂` and `χ₁ Γ(x) = x₀ ℓ₁ + x₃ ℓ₂` (`jordanTab`, the `.jordan`
case of `H4Orbit.gam`). Write `bᵢⱼ = β(eᵢ, eⱼ)`. This module proves:

* `jordan_jacobi`: the eight Jacobi relations `ℓ₁ b₁₂ = ℓ₂ b₁₂ = 0`, `ℓ₁ b₀₃ = ℓ₀ b₁₃`,
  `ℓ₂ b₀₁ = -ℓ₁ b₁₃`, `ℓ₂ b₀₃ = ℓ₀ b₂₃`, `ℓ₂ b₀₂ = -ℓ₁ b₂₃`, `ℓ₂ b₁₃ = ℓ₁ b₂₃` and
  `ℓ₁ b₀₂ = ℓ₀ b₁₂ - ℓ₁ b₁₃`;
* `jordan_kforms`: for `k ∈ K = ker Γ`, `β(e₀, k) = (b₀, b₁, 0)`, `β(e₁, k) = (b₁, 0, 0)` and
  `β(e₂, k) = β(e₃, k) = 0` in the `ℓ`-coordinates;
* rule `jordan_A` (`ℓ₁ b₂₃ = ℓ₂ b₂₃ = 0`): `T₀ = ⟨e₀⟩`, `S₀ = ⟨e₁, e₂, e₃⟩ ⊕ K`;
* rule `jordan_T` (`β(t₀, t₁) = 0`): `T₀ = ⟨e₀ + a e₁ + b e₂ + g k, e₃ + d e₁ + f e₂ + g' k⟩`,
  `S₀ = ⟨e₁, e₂⟩ ⊕ K`;
* rule `jordan_C` (`b₁ ≡ 0` on `K`, a left kernel vector `x`): `T₀ = ⟨e₃⟩`,
  `S₀ = ⟨e₀ + x e₃, e₁, e₂⟩ ⊕ K`;
* `jordan_zeroK`: `b₀ ≡ b₁ ≡ 0` on `K` gives `β(V, K) = 0`;
* `h4_jordan_split`: `PartialSplit alg 1 ∨ β(V, K) = 0` for the `jordan` orbit.

Every split is by `χ₁`, which vanishes on `Γ(e₁)` and `Γ(e₂)`. All statements hold for every
prime `p`.
-/

public section

namespace AmitClass3Rank2

section H4JordanAux

variable {p : ℕ} [Fact p.Prime] {V W : Type*}
  [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]

theorem forall_fin_three {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i => by
    fin_cases i
    exacts [h0, h1, h2]⟩

/-- Expand `ℓ β` of two frame vectors with zero `K` part in terms of `ℓ (β(eᵢ, eⱼ))` for `i < j`. -/
theorem lin_β_gv_zero (alg : AbsorbAlg p V W) (e : Fin 4 → V) (ℓ : W →ₗ[ZMod p] ZMod p)
    (x₁ x₂ : Fin 4 → ZMod p) :
    ℓ (alg.β (gv e x₁ 0) (gv e x₂ 0)) =
      (x₁ 0 * x₂ 1 - x₁ 1 * x₂ 0) * ℓ (alg.β (e 0) (e 1)) +
        (x₁ 0 * x₂ 2 - x₁ 2 * x₂ 0) * ℓ (alg.β (e 0) (e 2)) +
        (x₁ 0 * x₂ 3 - x₁ 3 * x₂ 0) * ℓ (alg.β (e 0) (e 3)) +
        (x₁ 1 * x₂ 2 - x₁ 2 * x₂ 1) * ℓ (alg.β (e 1) (e 2)) +
        (x₁ 1 * x₂ 3 - x₁ 3 * x₂ 1) * ℓ (alg.β (e 1) (e 3)) +
        (x₁ 2 * x₂ 3 - x₁ 3 * x₂ 2) * ℓ (alg.β (e 2) (e 3)) := by
  have z : (0 : V) ∈ alg.actionKer := alg.actionKer.zero_mem
  rw [lin_β_gv alg e _ _ _ z z]
  simp only [map_zero, mul_zero, sub_self, Finset.sum_const_zero, add_zero]

end H4JordanAux

section H4Jordan

variable {p : ℕ} [Fact p.Prime] {V W : Type*}
  [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]

/-- The `jordan` normal-form table: `χ_a(Γ(∑ xᵢ eᵢ)(w_j)) = jordanTab x a j`. -/
@[expose] def jordanTab (x : Fin 4 → ZMod p) : Fin 2 → Fin 3 → ZMod p :=
  ![![x 0, x 1, x 2], ![0, x 0, x 3]]

/-- The two coordinate functionals `χ₀ Γ` and `χ₁ Γ` of a generator under `jordanTab`. -/
theorem jordan_chi (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p}
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, jordanTab x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k)
    (x : Fin 4 → ZMod p) {u : V} (hu : u ∈ alg.actionKer) (d : W) :
    χ 0 (alg.Γ (gv e x u) d) = x 0 * ℓ 0 d + x 1 * ℓ 1 d + x 2 * ℓ 2 d ∧
      χ 1 (alg.Γ (gv e x u) d) = x 0 * ℓ 1 d + x 3 * ℓ 2 d := by
  refine ⟨?_, ?_⟩
  · rw [chi_Γ_gv alg htab hℓ x hu d 0]
    simp only [jordanTab, Fin.sum_univ_three, Matrix.cons_val]
  · rw [chi_Γ_gv alg htab hℓ x hu d 1]
    simp only [jordanTab, Fin.sum_univ_three, Matrix.cons_val, zero_mul, zero_add]

/-- The eight Jacobi relations of the `jordan` table used by the rules. -/
theorem jordan_jacobi (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p}
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, jordanTab x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k) :
    ℓ 1 (alg.β (e 1) (e 2)) = 0 ∧ ℓ 2 (alg.β (e 1) (e 2)) = 0 ∧
      ℓ 1 (alg.β (e 0) (e 3)) = ℓ 0 (alg.β (e 1) (e 3)) ∧
      ℓ 2 (alg.β (e 0) (e 1)) = -ℓ 1 (alg.β (e 1) (e 3)) ∧
      ℓ 2 (alg.β (e 0) (e 3)) = ℓ 0 (alg.β (e 2) (e 3)) ∧
      ℓ 2 (alg.β (e 0) (e 2)) = -ℓ 1 (alg.β (e 2) (e 3)) ∧
      ℓ 2 (alg.β (e 1) (e 3)) = ℓ 1 (alg.β (e 2) (e 3)) ∧
      ℓ 1 (alg.β (e 0) (e 2)) = ℓ 0 (alg.β (e 1) (e 2)) - ℓ 1 (alg.β (e 1) (e 3)) := by
  have z : (0 : V) ∈ alg.actionKer := alg.actionKer.zero_mem
  have J : ∀ (x₁ x₂ x₃ : Fin 4 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (gv e x₃ 0) (alg.β (gv e x₁ 0) (gv e x₂ 0))) +
        χ a (alg.Γ (gv e x₁ 0) (alg.β (gv e x₂ 0) (gv e x₃ 0))) +
          χ a (alg.Γ (gv e x₂ 0) (alg.β (gv e x₃ 0) (gv e x₁ 0))) = 0 := by
    intro x₁ x₂ x₃ a
    rw [← map_add, ← map_add, alg.Γ_jacobi, map_zero]
  have j12a : ℓ 1 (alg.β (e 1) (e 2)) = 0 := by
    have h := J ![1, 0, 0, 0] ![0, 1, 0, 0] ![0, 0, 1, 0] 1
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z z z, jordanTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero] at h
    linear_combination h
  have j12b : ℓ 2 (alg.β (e 1) (e 2)) = 0 := by
    have h := J ![0, 1, 0, 0] ![0, 0, 1, 0] ![0, 0, 0, 1] 1
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z z z, jordanTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero] at h
    linear_combination h
  have j03a : ℓ 1 (alg.β (e 0) (e 3)) = ℓ 0 (alg.β (e 1) (e 3)) := by
    have h := J ![1, 0, 0, 0] ![0, 1, 0, 0] ![0, 0, 0, 1] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z z z, jordanTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero] at h
    linear_combination -h
  have j01b : ℓ 2 (alg.β (e 0) (e 1)) = -ℓ 1 (alg.β (e 1) (e 3)) := by
    have h := J ![1, 0, 0, 0] ![0, 1, 0, 0] ![0, 0, 0, 1] 1
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z z z, jordanTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero] at h
    linear_combination h
  have j03b : ℓ 2 (alg.β (e 0) (e 3)) = ℓ 0 (alg.β (e 2) (e 3)) := by
    have h := J ![1, 0, 0, 0] ![0, 0, 1, 0] ![0, 0, 0, 1] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z z z, jordanTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero] at h
    linear_combination -h
  have j02b : ℓ 2 (alg.β (e 0) (e 2)) = -ℓ 1 (alg.β (e 2) (e 3)) := by
    have h := J ![1, 0, 0, 0] ![0, 0, 1, 0] ![0, 0, 0, 1] 1
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z z z, jordanTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero] at h
    linear_combination h
  have j13b : ℓ 2 (alg.β (e 1) (e 3)) = ℓ 1 (alg.β (e 2) (e 3)) := by
    have h := J ![0, 1, 0, 0] ![0, 0, 1, 0] ![0, 0, 0, 1] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z z z, jordanTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero] at h
    linear_combination -h
  have j02a : ℓ 1 (alg.β (e 0) (e 2)) = ℓ 0 (alg.β (e 1) (e 2)) - ℓ 1 (alg.β (e 1) (e 3)) := by
    have h := J ![1, 0, 0, 0] ![0, 1, 0, 0] ![0, 0, 1, 0] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z z z, jordanTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero] at h
    linear_combination -h + j01b
  exact ⟨j12a, j12b, j03a, j01b, j03b, j02b, j13b, j02a⟩

/-- The `K`-forms of the `jordan` table: `β(e₀, k) = (b₀, b₁, 0)`, `β(e₁, k) = (b₁, 0, 0)`,
`β(e₂, k) = β(e₃, k) = 0`. -/
theorem jordan_kforms (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p}
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, jordanTab x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k)
    {k : V} (hk : k ∈ alg.actionKer) :
    ℓ 1 (alg.β (e 0) k) = ℓ 0 (alg.β (e 1) k) ∧ ℓ 2 (alg.β (e 0) k) = 0 ∧
      ℓ 1 (alg.β (e 1) k) = 0 ∧ ℓ 2 (alg.β (e 1) k) = 0 ∧
      (∀ m, ℓ m (alg.β (e 2) k) = 0) ∧ ∀ m, ℓ m (alg.β (e 3) k) = 0 := by
  have z : (0 : V) ∈ alg.actionKer := alg.actionKer.zero_mem
  have KF : ∀ (x₁ x₃ : Fin 4 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (gv e x₃ 0) (alg.β (gv e x₁ 0) (gv e (0 : Fin 4 → ZMod p) k))) =
        χ a (alg.Γ (gv e x₁ 0) (alg.β (gv e x₃ 0) (gv e (0 : Fin 4 → ZMod p) k))) := by
    intro x₁ x₃ a
    have h0 : gv e (0 : Fin 4 → ZMod p) k = k := by simp [gv]
    rw [h0, Γ_β_actionKer_swap alg hk]
  have h30 : ℓ 0 (alg.β (e 3) k) = 0 := by
    have h := KF ![0, 0, 0, 1] ![1, 0, 0, 0] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, jordanTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination h
  have h31 : ℓ 1 (alg.β (e 3) k) = 0 := by
    have h := KF ![0, 0, 0, 1] ![0, 1, 0, 0] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, jordanTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination h
  have h32 : ℓ 2 (alg.β (e 3) k) = 0 := by
    have h := KF ![0, 0, 0, 1] ![0, 0, 1, 0] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, jordanTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination h
  have h11 : ℓ 1 (alg.β (e 1) k) = 0 := by
    have h := KF ![0, 1, 0, 0] ![1, 0, 0, 0] 1
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, jordanTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination h
  have h21 : ℓ 1 (alg.β (e 2) k) = 0 := by
    have h := KF ![0, 0, 1, 0] ![1, 0, 0, 0] 1
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, jordanTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination h
  have h12 : ℓ 2 (alg.β (e 1) k) = 0 := by
    have h := KF ![0, 1, 0, 0] ![0, 0, 0, 1] 1
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, jordanTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination h
  have h22 : ℓ 2 (alg.β (e 2) k) = 0 := by
    have h := KF ![0, 0, 1, 0] ![0, 0, 0, 1] 1
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, jordanTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination h
  have h02 : ℓ 2 (alg.β (e 0) k) = 0 := by
    have h := KF ![1, 0, 0, 0] ![0, 0, 0, 1] 1
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, jordanTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination h + h31
  have h20 : ℓ 0 (alg.β (e 2) k) = 0 := by
    have h := KF ![0, 0, 1, 0] ![1, 0, 0, 0] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, jordanTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination h + h02
  have h01 : ℓ 1 (alg.β (e 0) k) = ℓ 0 (alg.β (e 1) k) := by
    have h := KF ![1, 0, 0, 0] ![0, 1, 0, 0] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, jordanTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination h
  exact ⟨h01, h02, h11, h12, forall_fin_three.mpr ⟨h20, h21, h22⟩,
    forall_fin_three.mpr ⟨h30, h31, h32⟩⟩

/-- **`jordan`, no rule fires:** `b₀ = b₁ = 0` on `K` forces `β(V, K) = 0`. -/
theorem jordan_zeroK (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p}
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer)
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, jordanTab x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k)
    (h0 : ∀ k ∈ alg.actionKer, ℓ 0 (alg.β (e 0) k) = 0)
    (h1 : ∀ k ∈ alg.actionKer, ℓ 1 (alg.β (e 0) k) = 0) :
    ∀ v, ∀ k ∈ alg.actionKer, alg.β v k = 0 := by
  intro v k hk
  obtain ⟨κ01, κ02, κ11, κ12, κ2, κ3⟩ := jordan_kforms alg htab hℓ hk
  have hz : ∀ i, (∀ m, ℓ m (alg.β (e i) k) = 0) → alg.β (e i) k = 0 := by
    intro i hm
    rw [hℓ (alg.β (e i) k), Fin.sum_univ_three, hm 0, hm 1, hm 2, zero_smul, zero_smul,
      zero_smul, add_zero, add_zero]
  have h10 : ℓ 0 (alg.β (e 1) k) = 0 := by
    rw [← κ01]
    exact h1 k hk
  have hall : ∀ i, alg.β (e i) k = 0 :=
    forall_fin_four.mpr ⟨hz 0 (forall_fin_three.mpr ⟨h0 k hk, h1 k hk, κ02⟩),
      hz 1 (forall_fin_three.mpr ⟨h10, κ11, κ12⟩), hz 2 κ2, hz 3 κ3⟩
  exact eq_zero_of_frame_compl hc (alg.β.flip k) hall (fun u hu => alg.β_actionKer_eq_zero hu hk) v

/-- Under `jordanTab`, `χ₁ Γ(x₃)(β(x₁, u)) = x₃₀ x₁₀ b₁(u)` for `u ∈ K`. -/
theorem jordan_SK (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p}
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, jordanTab x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k)
    (x₁ x₃ : Fin 4 → ZMod p) {u : V} (hu : u ∈ alg.actionKer) :
    χ 1 (alg.Γ (gv e x₃ 0) (alg.β (gv e x₁ 0) u)) = x₃ 0 * x₁ 0 * ℓ 1 (alg.β (e 0) u) := by
  have z : (0 : V) ∈ alg.actionKer := alg.actionKer.zero_mem
  obtain ⟨-, κ02, κ11, κ12, κ2, κ3⟩ := jordan_kforms alg htab hℓ hu
  have h := chi_Γ_β_gv alg htab hℓ x₁ 0 x₃ z hu z 1
  have hg : gv e (0 : Fin 4 → ZMod p) u = u := by simp [gv]
  rw [hg] at h
  rw [h]
  simp only [jordanTab, Fin.sum_univ_three, Fin.sum_univ_four, Matrix.cons_val, map_zero,
    Pi.zero_apply, κ02, κ11, κ12, κ2, κ3]
  ring

theorem jordan_chi1_eq_zero (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p}
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, jordanTab x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k)
    (x : Fin 4 → ZMod p) (h0 : x 0 = 0) (h3 : x 3 = 0) (d : W) :
    χ 1 (alg.Γ (gv e x 0) d) = 0 := by
  rw [(jordan_chi alg htab hℓ x alg.actionKer.zero_mem d).2, h0, h3, zero_mul, zero_mul,
    add_zero]

theorem jordan_SK_eq_zero (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p}
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, jordanTab x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k)
    (x₁ x₃ : Fin 4 → ZMod p) (h0 : x₃ 0 = 0) {u : V} (hu : u ∈ alg.actionKer) :
    χ 1 (alg.Γ (gv e x₃ 0) (alg.β (gv e x₁ 0) u)) = 0 := by
  rw [jordan_SK alg htab hℓ x₁ x₃ hu, h0]
  ring

end H4Jordan

section H4JordanRules

variable {p : ℕ} [Fact p.Prime] {V W : Type*}
  [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
  [AddCommGroup W] [Module (ZMod p) W]

/-- **`jordan`, rule A** (`β(e₂, e₃)₁ = β(e₂, e₃)₂ = 0`): `T₀ = ⟨e₀⟩`,
`S₀ = ⟨e₁, e₂, e₃⟩ ⊕ K`, split by `χ₁`. -/
theorem jordan_A (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p}
    (he : LinearIndependent (ZMod p) e)
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer)
    (hsep : ∀ d : ZMod p × ZMod p, (∀ a, χ a d = 0) → d = 0)
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, jordanTab x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k)
    (h1 : ℓ 1 (alg.β (e 2) (e 3)) = 0) (h2 : ℓ 2 (alg.β (e 2) (e 3)) = 0) :
    PartialSplit alg 1 := by
  have z : (0 : V) ∈ alg.actionKer := alg.actionKer.zero_mem
  obtain ⟨-, j12b, -, -, -, -, j13b, -⟩ := jordan_jacobi alg htab hℓ
  have hΓ1 : ∀ (xx : Fin 4 → ZMod p) (dd : W),
      χ 1 (alg.Γ (gv e xx 0) dd) = xx 0 * ℓ 1 dd + xx 3 * ℓ 2 dd :=
    fun xx dd => (jordan_chi alg htab hℓ xx z dd).2
  have hz := jordan_chi1_eq_zero alg htab hℓ
  have hK := jordan_SK_eq_zero alg htab hℓ
  refine partialSplit_one_of_one_three alg he hc (gv e (![1, 0, 0, 0] : Fin 4 → ZMod p) 0)
    (gv e (![0, 1, 0, 0] : Fin 4 → ZMod p) 0) (gv e (![0, 0, 1, 0] : Fin 4 → ZMod p) 0)
    (gv e (![0, 0, 0, 1] : Fin 4 → ZMod p) 0)
    (forall_fin_four.mpr ⟨⟨1, 0, 0, 0, 0, z, by simp [gv, Fin.sum_univ_four]⟩,
      ⟨0, 1, 0, 0, 0, z, by simp [gv, Fin.sum_univ_four]⟩,
      ⟨0, 0, 1, 0, 0, z, by simp [gv, Fin.sum_univ_four]⟩,
      ⟨0, 0, 0, 1, 0, z, by simp [gv, Fin.sum_univ_four]⟩⟩)
    (χ 1) (sep_ne_zero hsep 1)
    ⟨hz _ rfl rfl _, hz _ rfl rfl _, hz _ rfl rfl _⟩
    ⟨hz _ rfl rfl _, hz _ rfl rfl _, hz _ rfl rfl _⟩ ⟨?_, ?_, ?_⟩
    fun u hu => ⟨hK _ _ rfl hu, hK _ _ rfl hu, hK _ _ rfl hu, hK _ _ rfl hu, hK _ _ rfl hu,
      hK _ _ rfl hu⟩
  · rw [hΓ1, lin_β_gv_zero, lin_β_gv_zero]
    simp only [Matrix.cons_val]
    linear_combination j12b
  · rw [hΓ1, lin_β_gv_zero, lin_β_gv_zero]
    simp only [Matrix.cons_val]
    linear_combination j13b + h1
  · rw [hΓ1, lin_β_gv_zero, lin_β_gv_zero]
    simp only [Matrix.cons_val]
    linear_combination h2

/-- **`jordan`, rule T** (`β(t₀, t₁) = 0`): `T₀ = ⟨e₀ + a e₁ + bb e₂ + g k,
e₃ + d e₁ + f e₂ + g' k⟩`, `S₀ = ⟨e₁, e₂⟩ ⊕ K`, split by `χ₁`; the three hypotheses are the
coordinates of `β(t₀, t₁)` after the Jacobi relations and the `K`-forms. -/
theorem jordan_T (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p}
    (he : LinearIndependent (ZMod p) e)
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer)
    (hsep : ∀ d : ZMod p × ZMod p, (∀ a, χ a d = 0) → d = 0)
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, jordanTab x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k)
    {k : V} (hk : k ∈ alg.actionKer) (a bb d f g g' : ZMod p)
    (hY0 : d * ℓ 0 (alg.β (e 0) (e 1)) + f * ℓ 0 (alg.β (e 0) (e 2)) +
      ℓ 0 (alg.β (e 0) (e 3)) + (a * f - bb * d) * ℓ 0 (alg.β (e 1) (e 2)) +
      a * ℓ 0 (alg.β (e 1) (e 3)) + bb * ℓ 0 (alg.β (e 2) (e 3)) +
      g' * (ℓ 0 (alg.β (e 0) k) + a * ℓ 1 (alg.β (e 0) k)) - g * d * ℓ 1 (alg.β (e 0) k) = 0)
    (hY1 : d * ℓ 1 (alg.β (e 0) (e 1)) +
      f * (ℓ 0 (alg.β (e 1) (e 2)) - ℓ 1 (alg.β (e 1) (e 3))) + ℓ 0 (alg.β (e 1) (e 3)) +
      a * ℓ 1 (alg.β (e 1) (e 3)) + bb * ℓ 1 (alg.β (e 2) (e 3)) +
      g' * ℓ 1 (alg.β (e 0) k) = 0)
    (hY2 : ℓ 0 (alg.β (e 2) (e 3)) + a * ℓ 1 (alg.β (e 2) (e 3)) +
      bb * ℓ 2 (alg.β (e 2) (e 3)) - d * ℓ 1 (alg.β (e 1) (e 3)) -
      f * ℓ 1 (alg.β (e 2) (e 3)) = 0) :
    PartialSplit alg 1 := by
  have z : (0 : V) ∈ alg.actionKer := alg.actionKer.zero_mem
  obtain ⟨j12a, j12b, j03a, j01b, j03b, j02b, j13b, j02a⟩ := jordan_jacobi alg htab hℓ
  obtain ⟨κ01, κ02, κ11, κ12, κ2, κ3⟩ := jordan_kforms alg htab hℓ hk
  have hu₁ : g • k ∈ alg.actionKer := alg.actionKer.smul_mem g hk
  have hu₂ : g' • k ∈ alg.actionKer := alg.actionKer.smul_mem g' hk
  have hm0 : ℓ 0 (alg.β (gv e ![1, a, bb, 0] (g • k)) (gv e ![0, d, f, 1] (g' • k))) = 0 := by
    rw [lin_β_gv alg e _ _ _ hu₁ hu₂]
    simp only [Fin.sum_univ_four, Matrix.cons_val, map_smul, smul_eq_mul, κ2, κ3]
    linear_combination hY0 - (a * g' - d * g) * κ01
  have hm1 : ℓ 1 (alg.β (gv e ![1, a, bb, 0] (g • k)) (gv e ![0, d, f, 1] (g' • k))) = 0 := by
    rw [lin_β_gv alg e _ _ _ hu₁ hu₂]
    simp only [Fin.sum_univ_four, Matrix.cons_val, map_smul, smul_eq_mul, κ11, κ2, κ3]
    linear_combination hY1 + f * j02a + j03a + (a * f - bb * d) * j12a
  have hm2 : ℓ 2 (alg.β (gv e ![1, a, bb, 0] (g • k)) (gv e ![0, d, f, 1] (g' • k))) = 0 := by
    rw [lin_β_gv alg e _ _ _ hu₁ hu₂]
    simp only [Fin.sum_univ_four, Matrix.cons_val, map_smul, smul_eq_mul, κ02, κ12, κ2, κ3]
    linear_combination hY2 + d * j01b + f * j02b + j03b + (a * f - bb * d) * j12b + a * j13b
  have hβ0 : alg.β (gv e ![1, a, bb, 0] (g • k)) (gv e ![0, d, f, 1] (g' • k)) = 0 := by
    rw [hℓ (alg.β (gv e ![1, a, bb, 0] (g • k)) (gv e ![0, d, f, 1] (g' • k))),
      Fin.sum_univ_three, hm0, hm1, hm2, zero_smul, zero_smul, zero_smul, add_zero, add_zero]
  have hz := jordan_chi1_eq_zero alg htab hℓ
  have hK := jordan_SK_eq_zero alg htab hℓ
  refine partialSplit_one_of_two_two alg he hc (gv e ![1, a, bb, 0] (g • k))
    (gv e ![0, d, f, 1] (g' • k)) (gv e (![0, 1, 0, 0] : Fin 4 → ZMod p) 0)
    (gv e (![0, 0, 1, 0] : Fin 4 → ZMod p) 0)
    (forall_fin_four.mpr ⟨⟨1, 0, -a, -bb, -(g • k), neg_mem hu₁, ?_⟩,
      ⟨0, 0, 1, 0, 0, z, by simp [gv, Fin.sum_univ_four]⟩,
      ⟨0, 0, 0, 1, 0, z, by simp [gv, Fin.sum_univ_four]⟩,
      ⟨0, 1, -d, -f, -(g' • k), neg_mem hu₂, ?_⟩⟩)
    (by rw [hβ0, map_zero]) (by rw [hβ0, map_zero]) (χ 1) (sep_ne_zero hsep 1)
    (hz _ rfl rfl _) (hz _ rfl rfl _) fun u hu => ⟨hK _ _ rfl hu, hK _ _ rfl hu, hK _ _ rfl hu⟩
  · simp only [gv, Fin.sum_univ_four, Matrix.cons_val, one_smul, zero_smul, add_zero, zero_add,
      neg_smul]
    abel
  · simp only [gv, Fin.sum_univ_four, Matrix.cons_val, one_smul, zero_smul, add_zero, zero_add,
      neg_smul]
    abel

/-- **`jordan`, rule C** (`b₁ ≡ 0` on `K` and `x` kills the four columns): `T₀ = ⟨e₃⟩`,
`S₀ = ⟨e₀ + x e₃, e₁, e₂⟩ ⊕ K`, split by `χ₁`. -/
theorem jordan_C (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p}
    (he : LinearIndependent (ZMod p) e)
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer)
    (hsep : ∀ d : ZMod p × ZMod p, (∀ a, χ a d = 0) → d = 0)
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, jordanTab x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k) (x : ZMod p)
    (hb1 : ∀ u ∈ alg.actionKer, ℓ 1 (alg.β (e 0) u) = 0)
    (A1 : x * ℓ 1 (alg.β (e 2) (e 3)) + ℓ 1 (alg.β (e 1) (e 3)) = 0)
    (A2 : x * ℓ 2 (alg.β (e 2) (e 3)) + ℓ 1 (alg.β (e 2) (e 3)) = 0)
    (A3 : -x * ℓ 1 (alg.β (e 1) (e 3)) + ℓ 1 (alg.β (e 0) (e 1)) = 0)
    (A4 : -x * ℓ 1 (alg.β (e 2) (e 3)) + (ℓ 0 (alg.β (e 1) (e 2)) - ℓ 1 (alg.β (e 1) (e 3))) =
      0) :
    PartialSplit alg 1 := by
  have z : (0 : V) ∈ alg.actionKer := alg.actionKer.zero_mem
  obtain ⟨j12a, j12b, -, j01b, -, j02b, j13b, j02a⟩ := jordan_jacobi alg htab hℓ
  have hΓ1 : ∀ (xx : Fin 4 → ZMod p) (dd : W),
      χ 1 (alg.Γ (gv e xx 0) dd) = xx 0 * ℓ 1 dd + xx 3 * ℓ 2 dd :=
    fun xx dd => (jordan_chi alg htab hℓ xx z dd).2
  have hz := jordan_chi1_eq_zero alg htab hℓ
  have hK : ∀ x₁ x₃ : Fin 4 → ZMod p, ∀ u ∈ alg.actionKer,
      χ 1 (alg.Γ (gv e x₃ 0) (alg.β (gv e x₁ 0) u)) = 0 := fun x₁ x₃ u hu => by
    rw [jordan_SK alg htab hℓ x₁ x₃ hu, hb1 u hu, mul_zero]
  refine partialSplit_one_of_one_three alg he hc (gv e (![0, 0, 0, 1] : Fin 4 → ZMod p) 0)
    (gv e ![1, 0, 0, x] 0) (gv e (![0, 1, 0, 0] : Fin 4 → ZMod p) 0)
    (gv e (![0, 0, 1, 0] : Fin 4 → ZMod p) 0)
    (forall_fin_four.mpr ⟨⟨-x, 1, 0, 0, 0, z, ?_⟩,
      ⟨0, 0, 1, 0, 0, z, by simp [gv, Fin.sum_univ_four]⟩,
      ⟨0, 0, 0, 1, 0, z, by simp [gv, Fin.sum_univ_four]⟩,
      ⟨1, 0, 0, 0, 0, z, by simp [gv, Fin.sum_univ_four]⟩⟩)
    (χ 1) (sep_ne_zero hsep 1) ⟨?_, ?_, ?_⟩
    ⟨hz _ rfl rfl _, hz _ rfl rfl _, hz _ rfl rfl _⟩
    ⟨hz _ rfl rfl _, hz _ rfl rfl _, hz _ rfl rfl _⟩
    fun u hu => ⟨hK _ _ u hu, hK _ _ u hu, hK _ _ u hu, hK _ _ u hu, hK _ _ u hu, hK _ _ u hu⟩
  · simp only [gv, Fin.sum_univ_four, Matrix.cons_val, one_smul, zero_smul, add_zero, zero_add,
      neg_smul]
    abel
  · rw [hΓ1, lin_β_gv_zero, lin_β_gv_zero]
    simp only [Matrix.cons_val]
    linear_combination A3 + x * j01b - x * A1 - x ^ 2 * j13b
  · rw [hΓ1, lin_β_gv_zero, lin_β_gv_zero]
    simp only [Matrix.cons_val]
    linear_combination j02a + A4 + x * j02b - x * A2
  · rw [hΓ1, lin_β_gv_zero, lin_β_gv_zero]
    simp only [Matrix.cons_val]
    linear_combination j12a + x * j12b

/-- **`jordan` orbit (`h = 4`):** a partial split, or `β(V, K) = 0`. -/
theorem h4_jordan_split (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p}
    (he : LinearIndependent (ZMod p) e)
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer)
    (hw : LinearIndependent (ZMod p) w) (hW : Module.finrank (ZMod p) W = 3)
    (hsep : ∀ d : ZMod p × ZMod p, (∀ a, χ a d = 0) → d = 0)
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, jordanTab x a j * y j) :
    PartialSplit alg 1 ∨ ∀ v, ∀ k ∈ alg.actionKer, alg.β v k = 0 := by
  obtain ⟨ℓ, hℓ⟩ := exists_coord_three hw hW
  by_cases hA : ℓ 1 (alg.β (e 2) (e 3)) = 0 ∧ ℓ 2 (alg.β (e 2) (e 3)) = 0
  · exact Or.inl (jordan_A alg he hc hsep htab hℓ hA.1 hA.2)
  by_cases hB1 : ∃ k ∈ alg.actionKer, ℓ 1 (alg.β (e 0) k) ≠ 0
  · obtain ⟨k, hk, hκ⟩ := hB1
    obtain ⟨a, bb, hab⟩ : ∃ a bb : ZMod p, ℓ 0 (alg.β (e 2) (e 3)) +
        a * ℓ 1 (alg.β (e 2) (e 3)) + bb * ℓ 2 (alg.β (e 2) (e 3)) -
        ℓ 1 (alg.β (e 1) (e 3)) = 0 := by
      by_cases hs1 : ℓ 1 (alg.β (e 2) (e 3)) = 0
      · have hs2 : ℓ 2 (alg.β (e 2) (e 3)) ≠ 0 := fun h => hA ⟨hs1, h⟩
        obtain ⟨bb, hbb⟩ : ∃ bb : ZMod p, bb * ℓ 2 (alg.β (e 2) (e 3)) =
            ℓ 1 (alg.β (e 1) (e 3)) - ℓ 0 (alg.β (e 2) (e 3)) :=
          ⟨_, div_mul_cancel₀ _ hs2⟩
        exact ⟨0, bb, by linear_combination hbb⟩
      · obtain ⟨a, ha⟩ : ∃ a : ZMod p, a * ℓ 1 (alg.β (e 2) (e 3)) =
            ℓ 1 (alg.β (e 1) (e 3)) - ℓ 0 (alg.β (e 2) (e 3)) :=
          ⟨_, div_mul_cancel₀ _ hs1⟩
        exact ⟨a, 0, by linear_combination ha⟩
    obtain ⟨g', hg'⟩ : ∃ g' : ZMod p, g' * ℓ 1 (alg.β (e 0) k) =
        -(ℓ 0 (alg.β (e 1) (e 3)) + ℓ 1 (alg.β (e 0) (e 1)) + a * ℓ 1 (alg.β (e 1) (e 3)) +
          bb * ℓ 1 (alg.β (e 2) (e 3))) :=
      ⟨_, div_mul_cancel₀ _ hκ⟩
    obtain ⟨g, hg⟩ : ∃ g : ZMod p, g * ℓ 1 (alg.β (e 0) k) =
        ℓ 0 (alg.β (e 0) (e 1)) + ℓ 0 (alg.β (e 0) (e 3)) - bb * ℓ 0 (alg.β (e 1) (e 2)) +
          a * ℓ 0 (alg.β (e 1) (e 3)) + bb * ℓ 0 (alg.β (e 2) (e 3)) +
          g' * (ℓ 0 (alg.β (e 0) k) + a * ℓ 1 (alg.β (e 0) k)) :=
      ⟨_, div_mul_cancel₀ _ hκ⟩
    exact Or.inl (jordan_T alg he hc hsep htab hℓ hk a bb 1 0 g g'
      (by linear_combination -hg) (by linear_combination hg') (by linear_combination hab))
  push Not at hB1
  by_cases hB2 : ∃ k ∈ alg.actionKer, ℓ 0 (alg.β (e 0) k) ≠ 0
  swap
  · push Not at hB2
    exact Or.inr (jordan_zeroK alg hc htab hℓ hB2 hB1)
  obtain ⟨k, hk, hκ⟩ := hB2
  refine Or.inl ?_
  rcases two_by_four_solve_or_annihilate
      ![(ℓ 1 (alg.β (e 2) (e 3)), ℓ 1 (alg.β (e 1) (e 3))),
        (ℓ 2 (alg.β (e 2) (e 3)), ℓ 1 (alg.β (e 2) (e 3))),
        (-ℓ 1 (alg.β (e 1) (e 3)), ℓ 1 (alg.β (e 0) (e 1))),
        (-ℓ 1 (alg.β (e 2) (e 3)), ℓ 0 (alg.β (e 1) (e 2)) - ℓ 1 (alg.β (e 1) (e 3)))]
      (-ℓ 0 (alg.β (e 2) (e 3)), -ℓ 0 (alg.β (e 1) (e 3))) with ⟨y, hy⟩ | ⟨x, hx⟩ | hx
  · simp only [Fin.sum_univ_four, Matrix.cons_val] at hy
    have h0 := congrArg Prod.fst hy
    have h1 := congrArg Prod.snd hy
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h0 h1
    obtain ⟨g', hg'⟩ : ∃ g' : ZMod p, g' * ℓ 0 (alg.β (e 0) k) =
        -(y 2 * ℓ 0 (alg.β (e 0) (e 1)) + y 3 * ℓ 0 (alg.β (e 0) (e 2)) +
          ℓ 0 (alg.β (e 0) (e 3)) + (y 0 * y 3 - y 1 * y 2) * ℓ 0 (alg.β (e 1) (e 2)) +
          y 0 * ℓ 0 (alg.β (e 1) (e 3)) + y 1 * ℓ 0 (alg.β (e 2) (e 3))) :=
      ⟨_, div_mul_cancel₀ _ hκ⟩
    exact jordan_T alg he hc hsep htab hℓ hk (y 0) (y 1) (y 2) (y 3) 0 g'
      (by linear_combination hg' + g' * y 0 * hB1 k hk) (by linear_combination h1 + g' * hB1 k hk)
      (by linear_combination h0)
  · have a0 := hx 0
    have a1 := hx 1
    have a2 := hx 2
    have a3 := hx 3
    simp only [Matrix.cons_val] at a0 a1 a2 a3
    exact jordan_C alg he hc hsep htab hℓ x hB1 (by linear_combination a0)
      (by linear_combination a1) (by linear_combination a2) (by linear_combination a3)
  · have a0 := hx 0
    have a1 := hx 1
    simp only [Matrix.cons_val] at a0 a1
    exact absurd ⟨a0, a1⟩ hA

end H4JordanRules

end AmitClass3Rank2
