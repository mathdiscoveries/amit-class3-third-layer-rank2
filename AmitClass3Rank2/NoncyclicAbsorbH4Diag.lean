/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.NoncyclicAbsorbH4Gen
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# `h = 4`, Section 3: the `diag` orbit

In the `diag` normal form (`orbits/SECTION3-PLAN.md`) the `Γ`-table is
`χ₀ Γ(e₀) = ℓ₀`, `χ₀ Γ(e₂) = ℓ₂`, `χ₁ Γ(e₁) = ℓ₁`, `χ₁ Γ(e₃) = ℓ₂`, all other entries `0`
(`diagTab`, the `.diag` case of `H4Orbit.gam`). This module proves:

* `diag_jacobi`: the four structure-constant relations
  `ℓ₀ β(e₁, e₃) = ℓ₂ β(e₁, e₃) = ℓ₁ β(e₀, e₂) = ℓ₂ β(e₀, e₂) = 0`;
* `diag_kforms`: for `k ∈ K = ker Γ`, every `ℓ_m β(eᵢ, k)` vanishes except
  `ℓ₀ β(e₀, k)` and `ℓ₁ β(e₁, k)`;
* `partialSplit_one_of_two_two`: the generic two-plus-two assembly
  `T₀ = ⟨t₀, t₁⟩`, `S₀ = ⟨s₀, s₁⟩ ⊕ K`;
* rules `diag_D1` (`ℓ₁ β(e₁, k) ≠ 0`) and `diag_D2` (`ℓ₀ β(e₀, k) ≠ 0`), each giving
  `PartialSplit alg 1`, and `diag_zeroK`: otherwise `β(V, K) = 0`;
* `h4_diag_split`: `PartialSplit alg 1 ∨ β(V, K) = 0` for the `diag` orbit.

All statements hold for every prime `p`.
-/

public section

namespace AmitClass3Rank2

section H4Diag

variable {p : ℕ} [Fact p.Prime] {V W : Type*}
  [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]

/-- The `diag` normal-form table: `χ_a(Γ(∑ xᵢ eᵢ)(w_j)) = diagTab x a j`. -/
@[expose] def diagTab (x : Fin 4 → ZMod p) : Fin 2 → Fin 3 → ZMod p :=
  ![![x 0, 0, x 2], ![0, x 1, x 3]]

/-- The four Jacobi relations of the `diag` table used by the rules. -/
theorem diag_jacobi (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p}
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, diagTab x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k) :
    ℓ 0 (alg.β (e 1) (e 3)) = 0 ∧ ℓ 2 (alg.β (e 1) (e 3)) = 0 ∧
      ℓ 1 (alg.β (e 0) (e 2)) = 0 ∧ ℓ 2 (alg.β (e 0) (e 2)) = 0 := by
  have z : (0 : V) ∈ alg.actionKer := alg.actionKer.zero_mem
  have J : ∀ (x₁ x₂ x₃ : Fin 4 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (gv e x₃ 0) (alg.β (gv e x₁ 0) (gv e x₂ 0))) +
        χ a (alg.Γ (gv e x₁ 0) (alg.β (gv e x₂ 0) (gv e x₃ 0))) +
          χ a (alg.Γ (gv e x₂ 0) (alg.β (gv e x₃ 0) (gv e x₁ 0))) = 0 := by
    intro x₁ x₂ x₃ a
    rw [← map_add, ← map_add, alg.Γ_jacobi, map_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := J ![1, 0, 0, 0] ![0, 1, 0, 0] ![0, 0, 0, 1] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z z z, diagTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero] at h
    linear_combination h
  · have h := J ![0, 1, 0, 0] ![0, 0, 1, 0] ![0, 0, 0, 1] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z z z, diagTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero] at h
    linear_combination -h
  · have h := J ![1, 0, 0, 0] ![0, 1, 0, 0] ![0, 0, 1, 0] 1
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z z z, diagTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero] at h
    linear_combination -h
  · have h := J ![1, 0, 0, 0] ![0, 0, 1, 0] ![0, 0, 0, 1] 1
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z z z, diagTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero] at h
    linear_combination h

/-- The `K`-forms of the `diag` table: only `ℓ₀ β(e₀, k)` and `ℓ₁ β(e₁, k)` survive. -/
theorem diag_kforms (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p}
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, diagTab x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k)
    {k : V} (hk : k ∈ alg.actionKer) :
    ℓ 1 (alg.β (e 0) k) = 0 ∧ ℓ 2 (alg.β (e 0) k) = 0 ∧
      ℓ 0 (alg.β (e 1) k) = 0 ∧ ℓ 2 (alg.β (e 1) k) = 0 ∧
      ℓ 0 (alg.β (e 2) k) = 0 ∧ ℓ 1 (alg.β (e 2) k) = 0 ∧ ℓ 2 (alg.β (e 2) k) = 0 ∧
      ℓ 0 (alg.β (e 3) k) = 0 ∧ ℓ 1 (alg.β (e 3) k) = 0 ∧ ℓ 2 (alg.β (e 3) k) = 0 := by
  have z : (0 : V) ∈ alg.actionKer := alg.actionKer.zero_mem
  have KF : ∀ (x₁ x₃ : Fin 4 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (gv e x₃ 0) (alg.β (gv e x₁ 0) (gv e (0 : Fin 4 → ZMod p) k))) =
        χ a (alg.Γ (gv e x₁ 0) (alg.β (gv e x₃ 0) (gv e (0 : Fin 4 → ZMod p) k))) := by
    intro x₁ x₃ a
    have h0 : gv e (0 : Fin 4 → ZMod p) k = k := by simp [gv]
    rw [h0, Γ_β_actionKer_swap alg hk]
  have h01 : ℓ 1 (alg.β (e 0) k) = 0 := by
    have h := KF ![0, 1, 0, 0] ![1, 0, 0, 0] 1
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, diagTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination -h
  have h02 : ℓ 2 (alg.β (e 0) k) = 0 := by
    have h := KF ![0, 0, 0, 1] ![1, 0, 0, 0] 1
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, diagTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination -h
  have h10 : ℓ 0 (alg.β (e 1) k) = 0 := by
    have h := KF ![1, 0, 0, 0] ![0, 1, 0, 0] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, diagTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination -h
  have h12 : ℓ 2 (alg.β (e 1) k) = 0 := by
    have h := KF ![0, 0, 1, 0] ![0, 1, 0, 0] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, diagTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination -h
  have h20 : ℓ 0 (alg.β (e 2) k) = 0 := by
    have h := KF ![0, 0, 1, 0] ![1, 0, 0, 0] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, diagTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination h + h02
  have h21 : ℓ 1 (alg.β (e 2) k) = 0 := by
    have h := KF ![0, 1, 0, 0] ![0, 0, 1, 0] 1
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, diagTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination -h
  have h22 : ℓ 2 (alg.β (e 2) k) = 0 := by
    have h := KF ![0, 0, 0, 1] ![0, 0, 1, 0] 1
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, diagTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination -h
  have h30 : ℓ 0 (alg.β (e 3) k) = 0 := by
    have h := KF ![1, 0, 0, 0] ![0, 0, 0, 1] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, diagTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination -h
  have h31 : ℓ 1 (alg.β (e 3) k) = 0 := by
    have h := KF ![0, 0, 0, 1] ![0, 1, 0, 0] 1
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, diagTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination h + h12
  have h32 : ℓ 2 (alg.β (e 3) k) = 0 := by
    have h := KF ![0, 0, 1, 0] ![0, 0, 0, 1] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, diagTab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination -h
  exact ⟨h01, h02, h10, h12, h20, h21, h22, h30, h31, h32⟩

/-- A coordinate functional `ℓ` of `β` on two generators `∑ xᵢ eᵢ + uᵢ`, `uᵢ ∈ K`. -/
theorem lin_β_gv (alg : AbsorbAlg p V W) (e : Fin 4 → V) (ℓ : W →ₗ[ZMod p] ZMod p)
    (x₁ x₂ : Fin 4 → ZMod p) {u₁ u₂ : V} (hu₁ : u₁ ∈ alg.actionKer)
    (hu₂ : u₂ ∈ alg.actionKer) :
    ℓ (alg.β (gv e x₁ u₁) (gv e x₂ u₂)) =
      (x₁ 0 * x₂ 1 - x₁ 1 * x₂ 0) * ℓ (alg.β (e 0) (e 1)) +
        (x₁ 0 * x₂ 2 - x₁ 2 * x₂ 0) * ℓ (alg.β (e 0) (e 2)) +
        (x₁ 0 * x₂ 3 - x₁ 3 * x₂ 0) * ℓ (alg.β (e 0) (e 3)) +
        (x₁ 1 * x₂ 2 - x₁ 2 * x₂ 1) * ℓ (alg.β (e 1) (e 2)) +
        (x₁ 1 * x₂ 3 - x₁ 3 * x₂ 1) * ℓ (alg.β (e 1) (e 3)) +
        (x₁ 2 * x₂ 3 - x₁ 3 * x₂ 2) * ℓ (alg.β (e 2) (e 3)) +
        ∑ i, (x₁ i * ℓ (alg.β (e i) u₂) - x₂ i * ℓ (alg.β (e i) u₁)) := by
  rw [β_gv alg e x₁ x₂ hu₁ hu₂]
  have hf := sum_four_alt (fun i j => ℓ (alg.β (e i) (e j)))
    (fun i => by simp only [alg.β_self, map_zero])
    (fun i j => by simp only [alg.β_skew (e j) (e i), map_neg]) x₁ x₂
  simp only [map_add, map_sum, map_smul, map_sub, smul_eq_mul] at hf ⊢
  rw [hf]

/-- **`diag`, no rule fires:** `ℓ₀ β(e₀, K) = ℓ₁ β(e₁, K) = 0` forces `β(V, K) = 0`. -/
theorem diag_zeroK (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p}
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer)
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, diagTab x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k)
    (h0 : ∀ k ∈ alg.actionKer, ℓ 0 (alg.β (e 0) k) = 0)
    (h1 : ∀ k ∈ alg.actionKer, ℓ 1 (alg.β (e 1) k) = 0) :
    ∀ v, ∀ k ∈ alg.actionKer, alg.β v k = 0 := by
  intro v k hk
  obtain ⟨h01, h02, h10, h12, h20, h21, h22, h30, h31, h32⟩ := diag_kforms alg htab hℓ hk
  have hz : ∀ i, ℓ 0 (alg.β (e i) k) = 0 → ℓ 1 (alg.β (e i) k) = 0 →
      ℓ 2 (alg.β (e i) k) = 0 → alg.β (e i) k = 0 := by
    intro i c₀ c₁ c₂
    rw [hℓ (alg.β (e i) k), Fin.sum_univ_three, c₀, c₁, c₂, zero_smul, zero_smul, zero_smul,
      add_zero, add_zero]
  have hker : ∀ i, alg.β (e i) k = 0 := by
    intro i
    fin_cases i
    exacts [hz 0 (h0 k hk) h01 h02, hz 1 h10 (h1 k hk) h12, hz 2 h20 h21 h22,
      hz 3 h30 h31 h32]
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

end H4Diag

section H4DiagRules

variable {p : ℕ} [Fact p.Prime] {V W : Type*}
  [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
  [AddCommGroup W] [Module (ZMod p) W]

/-- `∀` over `Fin 4` as four conjuncts. -/
theorem forall_fin_four {P : Fin 4 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i => by
    fin_cases i
    exacts [h0, h1, h2, h3]⟩

/-- **Two-plus-two rule** (`K ⊆ S₀`): `T₀ = ⟨t₀, t₁⟩`, `S₀ = ⟨s₀, s₁⟩ ⊕ K`, split by `χ`. -/
theorem partialSplit_one_of_two_two (alg : AbsorbAlg p V W) {e : Fin 4 → V}
    (he : LinearIndependent (ZMod p) e)
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer)
    (t₀ t₁ s₀ s₁ : V)
    (hgen : ∀ i, ∃ a b c d : ZMod p, ∃ u ∈ alg.actionKer,
      e i = a • t₀ + b • t₁ + c • s₀ + d • s₁ + u)
    (hT₀ : alg.Γ t₀ (alg.β t₀ t₁) = 0) (hT₁ : alg.Γ t₁ (alg.β t₀ t₁) = 0)
    (χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p) (hχ : χ ≠ 0)
    (hS₀ : χ (alg.Γ s₀ (alg.β s₀ s₁)) = 0) (hS₁ : χ (alg.Γ s₁ (alg.β s₀ s₁)) = 0)
    (hSK : ∀ u ∈ alg.actionKer, χ (alg.Γ s₀ (alg.β s₀ u)) = 0 ∧
      χ (alg.Γ s₀ (alg.β s₁ u)) = 0 ∧ χ (alg.Γ s₁ (alg.β s₁ u)) = 0) :
    PartialSplit alg 1 := by
  have h01 : ∀ i j : Fin 2, i < j → i = 0 ∧ j = 1 := by decide
  refine partialSplit_one_of_gens_S alg he hc ![t₀, t₁] ![s₀, s₁] rfl (fun i => ?_)
    (fun i j hij l => ?_) χ hχ (fun i j hij l => ?_) (fun i l u hu => ?_)
  · obtain ⟨a, b, c, d, u, hu, hi⟩ := hgen i
    rw [hi]
    refine add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_
    · exact Submodule.mem_sup_left (Submodule.smul_mem _ a (Submodule.subset_span ⟨0, rfl⟩))
    · exact Submodule.mem_sup_left (Submodule.smul_mem _ b (Submodule.subset_span ⟨1, rfl⟩))
    · exact Submodule.mem_sup_right
        (Submodule.mem_sup_left (Submodule.smul_mem _ c (Submodule.subset_span ⟨0, rfl⟩)))
    · exact Submodule.mem_sup_right
        (Submodule.mem_sup_left (Submodule.smul_mem _ d (Submodule.subset_span ⟨1, rfl⟩)))
    · exact Submodule.mem_sup_right (Submodule.mem_sup_right hu)
  · obtain ⟨rfl, rfl⟩ := h01 i j hij
    fin_cases l
    exacts [hT₀, hT₁]
  · obtain ⟨rfl, rfl⟩ := h01 i j hij
    fin_cases l
    exacts [hS₀, hS₁]
  · obtain ⟨k00, k01, k11⟩ := hSK u hu
    fin_cases i <;> fin_cases l
    · exact k00
    · show χ (alg.Γ s₁ (alg.β s₀ u)) = 0
      rw [Γ_β_actionKer_swap alg hu]
      exact k01
    · exact k01
    · exact k11

/-- **`diag`, rule D1** (`ℓ₁ β(e₁, k) ≠ 0`): `T₀ = ⟨e₁, e₃ + g k⟩`, `S₀ = ⟨e₀, e₂⟩ ⊕ K`,
split by `χ₁`. -/
theorem diag_D1 (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p}
    (he : LinearIndependent (ZMod p) e)
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer)
    (hsep : ∀ d : ZMod p × ZMod p, (∀ a, χ a d = 0) → d = 0)
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, diagTab x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k)
    {k : V} (hk : k ∈ alg.actionKer) (hκ : ℓ 1 (alg.β (e 1) k) ≠ 0) :
    PartialSplit alg 1 := by
  have z : (0 : V) ∈ alg.actionKer := alg.actionKer.zero_mem
  obtain ⟨b0, b2, -, -⟩ := diag_jacobi alg htab hℓ
  obtain ⟨-, -, κ0, κ2, -, -, -, -, -, -⟩ := diag_kforms alg htab hℓ hk
  obtain ⟨g, hgk⟩ : ∃ g : ZMod p, g * ℓ 1 (alg.β (e 1) k) = -ℓ 1 (alg.β (e 1) (e 3)) :=
    ⟨_, div_mul_cancel₀ _ hκ⟩
  have hu : g • k ∈ alg.actionKer := alg.actionKer.smul_mem g hk
  have L : ∀ m, ℓ m (alg.β (e 1) (e 3 + g • k)) =
      ℓ m (alg.β (e 1) (e 3)) + g * ℓ m (alg.β (e 1) k) := fun m => by
    simp only [map_add, map_smul, smul_eq_mul]
  have c1 : ℓ 1 (alg.β (e 1) (e 3)) + g * ℓ 1 (alg.β (e 1) k) = 0 := by
    linear_combination hgk
  have hβ : alg.β (e 1) (e 3 + g • k) = 0 := by
    rw [hℓ (alg.β (e 1) (e 3 + g • k)), Fin.sum_univ_three, L 0, L 1, L 2, b0, b2, κ0, κ2, c1]
    simp
  have hz0 : ∀ d, χ 1 (alg.Γ (e 0) d) = 0 := fun d => by
    simpa [gv, diagTab, Fin.sum_univ_four, Fin.sum_univ_three] using
      chi_Γ_gv alg htab hℓ ![1, 0, 0, 0] z d 1
  have hz2 : ∀ d, χ 1 (alg.Γ (e 2) d) = 0 := fun d => by
    simpa [gv, diagTab, Fin.sum_univ_four, Fin.sum_univ_three] using
      chi_Γ_gv alg htab hℓ ![0, 0, 1, 0] z d 1
  refine partialSplit_one_of_two_two alg he hc (e 1) (e 3 + g • k) (e 0) (e 2)
    (forall_fin_four.mpr ⟨⟨0, 0, 1, 0, 0, z, by simp⟩, ⟨1, 0, 0, 0, 0, z, by simp⟩,
      ⟨0, 0, 0, 1, 0, z, by simp⟩, ⟨0, 1, 0, 0, -(g • k), neg_mem hu, by simp⟩⟩)
    (by rw [hβ, map_zero]) (by rw [hβ, map_zero]) (χ 1) (sep_ne_zero hsep 1) (hz0 _) (hz2 _)
    fun u _ => ⟨hz0 _, hz0 _, hz2 _⟩

/-- **`diag`, rule D2** (`ℓ₀ β(e₀, k) ≠ 0`): `T₀ = ⟨e₀, e₂ + g k⟩`, `S₀ = ⟨e₁, e₃⟩ ⊕ K`,
split by `χ₀`. -/
theorem diag_D2 (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p}
    (he : LinearIndependent (ZMod p) e)
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer)
    (hsep : ∀ d : ZMod p × ZMod p, (∀ a, χ a d = 0) → d = 0)
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, diagTab x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k)
    {k : V} (hk : k ∈ alg.actionKer) (hκ : ℓ 0 (alg.β (e 0) k) ≠ 0) :
    PartialSplit alg 1 := by
  have z : (0 : V) ∈ alg.actionKer := alg.actionKer.zero_mem
  obtain ⟨-, -, b1, b2⟩ := diag_jacobi alg htab hℓ
  obtain ⟨κ1, κ2, -, -, -, -, -, -, -, -⟩ := diag_kforms alg htab hℓ hk
  obtain ⟨g, hgk⟩ : ∃ g : ZMod p, g * ℓ 0 (alg.β (e 0) k) = -ℓ 0 (alg.β (e 0) (e 2)) :=
    ⟨_, div_mul_cancel₀ _ hκ⟩
  have hu : g • k ∈ alg.actionKer := alg.actionKer.smul_mem g hk
  have L : ∀ m, ℓ m (alg.β (e 0) (e 2 + g • k)) =
      ℓ m (alg.β (e 0) (e 2)) + g * ℓ m (alg.β (e 0) k) := fun m => by
    simp only [map_add, map_smul, smul_eq_mul]
  have c0 : ℓ 0 (alg.β (e 0) (e 2)) + g * ℓ 0 (alg.β (e 0) k) = 0 := by
    linear_combination hgk
  have hβ : alg.β (e 0) (e 2 + g • k) = 0 := by
    rw [hℓ (alg.β (e 0) (e 2 + g • k)), Fin.sum_univ_three, L 0, L 1, L 2, b1, b2, κ1, κ2, c0]
    simp
  have hz1 : ∀ d, χ 0 (alg.Γ (e 1) d) = 0 := fun d => by
    simpa [gv, diagTab, Fin.sum_univ_four, Fin.sum_univ_three] using
      chi_Γ_gv alg htab hℓ ![0, 1, 0, 0] z d 0
  have hz3 : ∀ d, χ 0 (alg.Γ (e 3) d) = 0 := fun d => by
    simpa [gv, diagTab, Fin.sum_univ_four, Fin.sum_univ_three] using
      chi_Γ_gv alg htab hℓ ![0, 0, 0, 1] z d 0
  refine partialSplit_one_of_two_two alg he hc (e 0) (e 2 + g • k) (e 1) (e 3)
    (forall_fin_four.mpr ⟨⟨1, 0, 0, 0, 0, z, by simp⟩, ⟨0, 0, 1, 0, 0, z, by simp⟩,
      ⟨0, 1, 0, 0, -(g • k), neg_mem hu, by simp⟩, ⟨0, 0, 0, 1, 0, z, by simp⟩⟩)
    (by rw [hβ, map_zero]) (by rw [hβ, map_zero]) (χ 0) (sep_ne_zero hsep 0) (hz1 _) (hz3 _)
    fun u _ => ⟨hz1 _, hz1 _, hz3 _⟩

/-- **`diag` orbit (`h = 4`):** a partial split, or `β(V, K) = 0`. -/
theorem h4_diag_split (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p}
    (he : LinearIndependent (ZMod p) e)
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer)
    (hw : LinearIndependent (ZMod p) w) (hW : Module.finrank (ZMod p) W = 3)
    (hsep : ∀ d : ZMod p × ZMod p, (∀ a, χ a d = 0) → d = 0)
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, diagTab x a j * y j) :
    PartialSplit alg 1 ∨ ∀ v, ∀ k ∈ alg.actionKer, alg.β v k = 0 := by
  obtain ⟨ℓ, hℓ⟩ := exists_coord_three hw hW
  by_cases h1 : ∃ k ∈ alg.actionKer, ℓ 1 (alg.β (e 1) k) ≠ 0
  · obtain ⟨k, hk, hκ⟩ := h1
    exact Or.inl (diag_D1 alg he hc hsep htab hℓ hk hκ)
  by_cases h0 : ∃ k ∈ alg.actionKer, ℓ 0 (alg.β (e 0) k) ≠ 0
  · obtain ⟨k, hk, hκ⟩ := h0
    exact Or.inl (diag_D2 alg he hc hsep htab hℓ hk hκ)
  push Not at h0 h1
  exact Or.inr (diag_zeroK alg hc htab hℓ h0 h1)

end H4DiagRules

end AmitClass3Rank2
