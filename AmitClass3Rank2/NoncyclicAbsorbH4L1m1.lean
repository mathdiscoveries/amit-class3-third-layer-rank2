/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.NoncyclicAbsorbH4Diag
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
# `h = 4`, Section 3: the `l1m1` orbit

In the `l1m1` normal form (`orbits/SECTION3-PLAN.md`) the `Γ`-table is
`χ₀ Γ(x) = x₀ ℓ₀ + x₁ ℓ₂` and `χ₁ Γ(x) = x₂ ℓ₀ + x₃ ℓ₁ + x₀ ℓ₂` (`l1m1Tab`, the `.l1m1` case
of `H4Orbit.gam`). This module proves:

* `l1m1_jacobi`: `ℓ₀ β(e₂, e₃) = ℓ₂ β(e₂, e₃) = 0`;
* `l1m1_kforms`, `l1m1_K02`: for `k ∈ K = ker Γ`, `ℓ₀ β(V, k) = ℓ₂ β(V, k) = 0` and
  `ℓ₁ β(eᵢ, k) = 0` for `i ≤ 2`;
* `two_by_four_solve_or_annihilate`: a `2 × 4` system over `𝔽_p` is solvable or has a
  nonzero left kernel vector;
* `partialSplit_one_of_one_three`: the generic one-plus-three assembly
  `T₀ = ⟨t₀⟩`, `S₀ = ⟨s₀, s₁, s₂⟩ ⊕ K`;
* rules `l1m1_A` (the system is solvable) and `l1m1_B` (it is not), each giving
  `PartialSplit alg 1` when `ℓ₁ β(e₃, k) ≠ 0` for some `k ∈ K`, and `l1m1_zeroK`:
  otherwise `β(V, K) = 0`;
* `h4_l1m1_split`: `PartialSplit alg 1 ∨ β(V, K) = 0` for the `l1m1` orbit.

All statements hold for every prime `p`.
-/

public section

namespace AmitClass3Rank2

section H4L1m1Aux

variable {p : ℕ} [Fact p.Prime]

/-- A linear map vanishing on the frame `e` and on a complement `K` of `span e` is zero. -/
theorem eq_zero_of_frame_compl {V M : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup M]
    [Module (ZMod p) M] {e : Fin 4 → V} {K : Submodule (ZMod p) V}
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) K) (f : V →ₗ[ZMod p] M)
    (he : ∀ i, f (e i) = 0) (hK : ∀ u ∈ K, f u = 0) (v : V) : f v = 0 := by
  have hle : Submodule.span (ZMod p) (Set.range e) ⊔ K ≤ LinearMap.ker f :=
    sup_le (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact LinearMap.mem_ker.mpr (he i)))
      fun u hu => LinearMap.mem_ker.mpr (hK u hu)
  exact LinearMap.mem_ker.mp (hle (by rw [hc.sup_eq_top]; exact Submodule.mem_top))

/-- A `2 × 4` system over `𝔽_p` is solvable, or its columns are killed by `(x, 1)` or
by `(1, 0)`. -/
theorem two_by_four_solve_or_annihilate (c : Fin 4 → ZMod p × ZMod p) (r : ZMod p × ZMod p) :
    (∃ z : Fin 4 → ZMod p, ∑ i, z i • c i = r) ∨
      (∃ x : ZMod p, ∀ i, x * (c i).1 + (c i).2 = 0) ∨ ∀ i, (c i).1 = 0 := by
  by_cases hS : Submodule.span (ZMod p) (Set.range c) = ⊤
  · left
    exact (Submodule.mem_span_range_iff_exists_fun (ZMod p)).mp
      (by rw [hS]; exact Submodule.mem_top)
  right
  obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hS)
  have hv : ∀ v : ZMod p × ZMod p, φ v = v.1 * φ (1, 0) + v.2 * φ (0, 1) := by
    intro v
    have hv' : v = v.1 • ((1, 0) : ZMod p × ZMod p) + v.2 • ((0, 1) : ZMod p × ZMod p) := by
      ext <;> simp
    conv_lhs => rw [hv']
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hi : ∀ i, (c i).1 * φ (1, 0) + (c i).2 * φ (0, 1) = 0 := fun i =>
    (hv (c i)).symm.trans (LinearMap.mem_ker.mp (hle (Submodule.subset_span ⟨i, rfl⟩)))
  by_cases h01 : φ (0, 1) = 0
  · right
    have h10 : φ (1, 0) ≠ 0 := by
      intro h10
      exact hφ (LinearMap.ext fun v => by rw [hv, h10, h01, LinearMap.zero_apply]; ring)
    intro i
    have h := hi i
    rw [h01, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right h10
  · left
    obtain ⟨x, hx⟩ : ∃ x : ZMod p, x * φ (0, 1) = φ (1, 0) := ⟨_, div_mul_cancel₀ _ h01⟩
    refine ⟨x, fun i => mul_right_cancel₀ h01 ?_⟩
    linear_combination hi i + (c i).1 * hx

end H4L1m1Aux

section H4L1m1

variable {p : ℕ} [Fact p.Prime] {V W : Type*}
  [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]

/-- The `l1m1` normal-form table: `χ_a(Γ(∑ xᵢ eᵢ)(w_j)) = l1m1Tab x a j`. -/
@[expose] def l1m1Tab (x : Fin 4 → ZMod p) : Fin 2 → Fin 3 → ZMod p :=
  ![![x 0, 0, x 1], ![x 2, x 3, x 0]]

/-- The two coordinate functionals `χ₀ Γ` and `χ₁ Γ` of a generator under `l1m1Tab`. -/
theorem l1m1_chi (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p}
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, l1m1Tab x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k)
    (x : Fin 4 → ZMod p) {u : V} (hu : u ∈ alg.actionKer) (d : W) :
    χ 0 (alg.Γ (gv e x u) d) = x 0 * ℓ 0 d + x 1 * ℓ 2 d ∧
      χ 1 (alg.Γ (gv e x u) d) = x 2 * ℓ 0 d + x 3 * ℓ 1 d + x 0 * ℓ 2 d := by
  refine ⟨?_, ?_⟩
  · rw [chi_Γ_gv alg htab hℓ x hu d 0]
    simp only [l1m1Tab, Fin.sum_univ_three, Matrix.cons_val]
    linear_combination
  · rw [chi_Γ_gv alg htab hℓ x hu d 1]
    simp only [l1m1Tab, Fin.sum_univ_three, Matrix.cons_val]

/-- The two Jacobi relations of the `l1m1` table used by the rules. -/
theorem l1m1_jacobi (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p}
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, l1m1Tab x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k) :
    ℓ 0 (alg.β (e 2) (e 3)) = 0 ∧ ℓ 2 (alg.β (e 2) (e 3)) = 0 := by
  have z : (0 : V) ∈ alg.actionKer := alg.actionKer.zero_mem
  have J : ∀ (x₁ x₂ x₃ : Fin 4 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (gv e x₃ 0) (alg.β (gv e x₁ 0) (gv e x₂ 0))) +
        χ a (alg.Γ (gv e x₁ 0) (alg.β (gv e x₂ 0) (gv e x₃ 0))) +
          χ a (alg.Γ (gv e x₂ 0) (alg.β (gv e x₃ 0) (gv e x₁ 0))) = 0 := by
    intro x₁ x₂ x₃ a
    rw [← map_add, ← map_add, alg.Γ_jacobi, map_zero]
  refine ⟨?_, ?_⟩
  · have h := J ![1, 0, 0, 0] ![0, 0, 1, 0] ![0, 0, 0, 1] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z z z, l1m1Tab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero] at h
    linear_combination h
  · have h := J ![0, 1, 0, 0] ![0, 0, 1, 0] ![0, 0, 0, 1] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z z z, l1m1Tab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero] at h
    linear_combination h

/-- The `K`-forms of the `l1m1` table: only `ℓ₁ β(e₃, k)` survives. -/
theorem l1m1_kforms (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p}
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, l1m1Tab x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k)
    {k : V} (hk : k ∈ alg.actionKer) :
    (∀ i, ℓ 0 (alg.β (e i) k) = 0) ∧ (∀ i, ℓ 2 (alg.β (e i) k) = 0) ∧
      ℓ 1 (alg.β (e 0) k) = 0 ∧ ℓ 1 (alg.β (e 1) k) = 0 ∧ ℓ 1 (alg.β (e 2) k) = 0 := by
  have z : (0 : V) ∈ alg.actionKer := alg.actionKer.zero_mem
  have KF : ∀ (x₁ x₃ : Fin 4 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (gv e x₃ 0) (alg.β (gv e x₁ 0) (gv e (0 : Fin 4 → ZMod p) k))) =
        χ a (alg.Γ (gv e x₁ 0) (alg.β (gv e x₃ 0) (gv e (0 : Fin 4 → ZMod p) k))) := by
    intro x₁ x₃ a
    have h0 : gv e (0 : Fin 4 → ZMod p) k = k := by simp [gv]
    rw [h0, Γ_β_actionKer_swap alg hk]
  have h20 : ℓ 0 (alg.β (e 2) k) = 0 := by
    have h := KF ![0, 0, 1, 0] ![1, 0, 0, 0] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, l1m1Tab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination h
  have h30 : ℓ 0 (alg.β (e 3) k) = 0 := by
    have h := KF ![0, 0, 0, 1] ![1, 0, 0, 0] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, l1m1Tab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination h
  have h22 : ℓ 2 (alg.β (e 2) k) = 0 := by
    have h := KF ![0, 0, 1, 0] ![0, 1, 0, 0] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, l1m1Tab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination h
  have h32 : ℓ 2 (alg.β (e 3) k) = 0 := by
    have h := KF ![0, 0, 0, 1] ![0, 1, 0, 0] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, l1m1Tab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination h
  have h10 : ℓ 0 (alg.β (e 1) k) = 0 := by
    have h := KF ![0, 1, 0, 0] ![0, 0, 1, 0] 1
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, l1m1Tab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination h
  have h11 : ℓ 1 (alg.β (e 1) k) = 0 := by
    have h := KF ![0, 1, 0, 0] ![0, 0, 0, 1] 1
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, l1m1Tab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination h
  have h12 : ℓ 2 (alg.β (e 1) k) = 0 := by
    have h := KF ![0, 1, 0, 0] ![1, 0, 0, 0] 1
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, l1m1Tab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination h
  have h00 : ℓ 0 (alg.β (e 0) k) = 0 := by
    have h := KF ![1, 0, 0, 0] ![0, 0, 1, 0] 1
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, l1m1Tab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination h + h22
  have h01 : ℓ 1 (alg.β (e 0) k) = 0 := by
    have h := KF ![1, 0, 0, 0] ![0, 0, 0, 1] 1
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, l1m1Tab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination h + h32
  have h02 : ℓ 2 (alg.β (e 0) k) = 0 := by
    have h := KF ![1, 0, 0, 0] ![0, 1, 0, 0] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, l1m1Tab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination h + h10
  have h21 : ℓ 1 (alg.β (e 2) k) = 0 := by
    have h := KF ![0, 0, 1, 0] ![0, 0, 0, 1] 1
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, l1m1Tab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination h + h30
  exact ⟨forall_fin_four.mpr ⟨h00, h10, h20, h30⟩, forall_fin_four.mpr ⟨h02, h12, h22, h32⟩,
    h01, h11, h21⟩

/-- Under `l1m1Tab`, `ℓ₀ β(V, K) = ℓ₂ β(V, K) = 0`. -/
theorem l1m1_K02 (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p}
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer)
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, l1m1Tab x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k)
    {u : V} (hu : u ∈ alg.actionKer) (v : V) :
    ℓ 0 (alg.β v u) = 0 ∧ ℓ 2 (alg.β v u) = 0 := by
  obtain ⟨hK0, hK2, -, -, -⟩ := l1m1_kforms alg htab hℓ hu
  have hKK : ∀ m, ∀ u' ∈ alg.actionKer, ((ℓ m).comp (alg.β.flip u)) u' = 0 := fun m u' hu' => by
    rw [LinearMap.comp_apply, LinearMap.flip_apply, alg.β_actionKer_eq_zero hu' hu, map_zero]
  exact ⟨eq_zero_of_frame_compl hc ((ℓ 0).comp (alg.β.flip u)) hK0 (hKK 0) v,
    eq_zero_of_frame_compl hc ((ℓ 2).comp (alg.β.flip u)) hK2 (hKK 2) v⟩

/-- **`l1m1`, no rule fires:** `ℓ₁ β(e₃, K) = 0` forces `β(V, K) = 0`. -/
theorem l1m1_zeroK (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p}
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer)
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, l1m1Tab x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k)
    (h3 : ∀ k ∈ alg.actionKer, ℓ 1 (alg.β (e 3) k) = 0) :
    ∀ v, ∀ k ∈ alg.actionKer, alg.β v k = 0 := by
  intro v k hk
  obtain ⟨hK0, hK2, h01, h11, h21⟩ := l1m1_kforms alg htab hℓ hk
  have hz : ∀ i, ℓ 1 (alg.β (e i) k) = 0 → alg.β (e i) k = 0 := by
    intro i c₁
    rw [hℓ (alg.β (e i) k), Fin.sum_univ_three, hK0 i, c₁, hK2 i, zero_smul, zero_smul,
      zero_smul, add_zero, add_zero]
  have hall : ∀ i, alg.β (e i) k = 0 :=
    forall_fin_four.mpr ⟨hz 0 h01, hz 1 h11, hz 2 h21, hz 3 (h3 k hk)⟩
  exact eq_zero_of_frame_compl hc (alg.β.flip k) hall (fun u hu => alg.β_actionKer_eq_zero hu hk) v

end H4L1m1

section H4L1m1Rules

variable {p : ℕ} [Fact p.Prime] {V W : Type*}
  [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
  [AddCommGroup W] [Module (ZMod p) W]

/-- **One-plus-three rule** (`K ⊆ S₀`): `T₀ = ⟨t₀⟩`, `S₀ = ⟨s₀, s₁, s₂⟩ ⊕ K`, split by `χ`. -/
theorem partialSplit_one_of_one_three (alg : AbsorbAlg p V W) {e : Fin 4 → V}
    (he : LinearIndependent (ZMod p) e)
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer)
    (t₀ s₀ s₁ s₂ : V)
    (hgen : ∀ i, ∃ a b c d : ZMod p, ∃ u ∈ alg.actionKer,
      e i = a • t₀ + b • s₀ + c • s₁ + d • s₂ + u)
    (χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p) (hχ : χ ≠ 0)
    (hS₀ : χ (alg.Γ s₀ (alg.β s₀ s₁)) = 0 ∧ χ (alg.Γ s₀ (alg.β s₀ s₂)) = 0 ∧
      χ (alg.Γ s₀ (alg.β s₁ s₂)) = 0)
    (hS₁ : χ (alg.Γ s₁ (alg.β s₀ s₁)) = 0 ∧ χ (alg.Γ s₁ (alg.β s₀ s₂)) = 0 ∧
      χ (alg.Γ s₁ (alg.β s₁ s₂)) = 0)
    (hS₂ : χ (alg.Γ s₂ (alg.β s₀ s₁)) = 0 ∧ χ (alg.Γ s₂ (alg.β s₀ s₂)) = 0 ∧
      χ (alg.Γ s₂ (alg.β s₁ s₂)) = 0)
    (hSK : ∀ u ∈ alg.actionKer, χ (alg.Γ s₀ (alg.β s₀ u)) = 0 ∧
      χ (alg.Γ s₀ (alg.β s₁ u)) = 0 ∧ χ (alg.Γ s₀ (alg.β s₂ u)) = 0 ∧
      χ (alg.Γ s₁ (alg.β s₁ u)) = 0 ∧ χ (alg.Γ s₁ (alg.β s₂ u)) = 0 ∧
      χ (alg.Γ s₂ (alg.β s₂ u)) = 0) :
    PartialSplit alg 1 := by
  have h1 : ∀ i j : Fin 1, ¬i < j := by decide
  have h3 : ∀ i j : Fin 3, i < j → (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by
    decide
  refine partialSplit_one_of_gens_S alg he hc ![t₀] ![s₀, s₁, s₂] rfl (fun i => ?_)
    (fun i j hij => absurd hij (h1 i j)) χ hχ (fun i j hij l => ?_) (fun i l u hu => ?_)
  · obtain ⟨a, b, c, d, u, hu, hi⟩ := hgen i
    rw [hi]
    refine add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_
    · exact Submodule.mem_sup_left (Submodule.smul_mem _ a (Submodule.subset_span ⟨0, rfl⟩))
    · exact Submodule.mem_sup_right
        (Submodule.mem_sup_left (Submodule.smul_mem _ b (Submodule.subset_span ⟨0, rfl⟩)))
    · exact Submodule.mem_sup_right
        (Submodule.mem_sup_left (Submodule.smul_mem _ c (Submodule.subset_span ⟨1, rfl⟩)))
    · exact Submodule.mem_sup_right
        (Submodule.mem_sup_left (Submodule.smul_mem _ d (Submodule.subset_span ⟨2, rfl⟩)))
    · exact Submodule.mem_sup_right (Submodule.mem_sup_right hu)
  · rcases h3 i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases l
    exacts [hS₀.1, hS₁.1, hS₂.1, hS₀.2.1, hS₁.2.1, hS₂.2.1, hS₀.2.2, hS₁.2.2, hS₂.2.2]
  · obtain ⟨k00, k01, k02, k11, k12, k22⟩ := hSK u hu
    have sw := Γ_β_actionKer_swap alg hu
    fin_cases i <;> fin_cases l
    · exact k00
    · show χ (alg.Γ s₁ (alg.β s₀ u)) = 0
      rw [sw]
      exact k01
    · show χ (alg.Γ s₂ (alg.β s₀ u)) = 0
      rw [sw]
      exact k02
    · exact k01
    · exact k11
    · show χ (alg.Γ s₂ (alg.β s₁ u)) = 0
      rw [sw]
      exact k12
    · exact k02
    · exact k12
    · exact k22

/-- **`l1m1`, rule A** (the `2 × 4` system is solved by `(d, f, a, bb)`):
`T₀ = ⟨e₀ + a e₂ + bb e₃ + g k, e₁ + d e₂ + f e₃ + h k⟩`, `S₀ = ⟨e₂, e₃⟩ ⊕ K`, split by `χ₀`. -/
theorem l1m1_A (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p}
    (he : LinearIndependent (ZMod p) e)
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer)
    (hsep : ∀ d : ZMod p × ZMod p, (∀ a, χ a d = 0) → d = 0)
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, l1m1Tab x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k)
    {k : V} (hk : k ∈ alg.actionKer) (hκ : ℓ 1 (alg.β (e 3) k) ≠ 0) (a bb d f : ZMod p)
    (h0 : ℓ 0 (alg.β (e 0) (e 1)) + d * ℓ 0 (alg.β (e 0) (e 2)) +
      f * ℓ 0 (alg.β (e 0) (e 3)) - a * ℓ 0 (alg.β (e 1) (e 2)) -
        bb * ℓ 0 (alg.β (e 1) (e 3)) = 0)
    (h2 : ℓ 2 (alg.β (e 0) (e 1)) + d * ℓ 2 (alg.β (e 0) (e 2)) +
      f * ℓ 2 (alg.β (e 0) (e 3)) - a * ℓ 2 (alg.β (e 1) (e 2)) -
        bb * ℓ 2 (alg.β (e 1) (e 3)) = 0) :
    PartialSplit alg 1 := by
  have z : (0 : V) ∈ alg.actionKer := alg.actionKer.zero_mem
  obtain ⟨j0, j2⟩ := l1m1_jacobi alg htab hℓ
  obtain ⟨hK0, hK2, κ0, κ1, κ2⟩ := l1m1_kforms alg htab hℓ hk
  obtain ⟨Y, hYd⟩ : ∃ Y : ZMod p, ℓ 1 (alg.β (e 0) (e 1)) + d * ℓ 1 (alg.β (e 0) (e 2)) +
      f * ℓ 1 (alg.β (e 0) (e 3)) - a * ℓ 1 (alg.β (e 1) (e 2)) -
        bb * ℓ 1 (alg.β (e 1) (e 3)) + (a * f - bb * d) * ℓ 1 (alg.β (e 2) (e 3)) = Y :=
    ⟨_, rfl⟩
  obtain ⟨g, h, hgh⟩ : ∃ g h : ZMod p, (bb = 0 ∧ f = 0) ∨
      Y + ℓ 1 (alg.β (e 3) k) * (bb * h - f * g) = 0 := by
    by_cases hb : bb = 0
    · by_cases hf : f = 0
      · exact ⟨0, 0, Or.inl ⟨hb, hf⟩⟩
      · obtain ⟨g, hg⟩ : ∃ g : ZMod p, g * (f * ℓ 1 (alg.β (e 3) k)) = Y :=
          ⟨_, div_mul_cancel₀ _ (mul_ne_zero hf hκ)⟩
        exact ⟨g, 0, Or.inr (by linear_combination -hg)⟩
    · obtain ⟨h, hh⟩ : ∃ h : ZMod p, h * (bb * ℓ 1 (alg.β (e 3) k)) = -Y :=
        ⟨_, div_mul_cancel₀ _ (mul_ne_zero hb hκ)⟩
      exact ⟨0, h, Or.inr (by linear_combination hh)⟩
  have hu₁ : g • k ∈ alg.actionKer := alg.actionKer.smul_mem g hk
  have hu₂ : h • k ∈ alg.actionKer := alg.actionKer.smul_mem h hk
  have hY0 : ℓ 0 (alg.β (gv e ![1, 0, a, bb] (g • k)) (gv e ![0, 1, d, f] (h • k))) = 0 := by
    rw [lin_β_gv alg e _ _ _ hu₁ hu₂]
    simp only [Fin.sum_univ_four, Matrix.cons_val, map_smul, smul_eq_mul, hK0]
    linear_combination h0 + (a * f - bb * d) * j0
  have hY2 : ℓ 2 (alg.β (gv e ![1, 0, a, bb] (g • k)) (gv e ![0, 1, d, f] (h • k))) = 0 := by
    rw [lin_β_gv alg e _ _ _ hu₁ hu₂]
    simp only [Fin.sum_univ_four, Matrix.cons_val, map_smul, smul_eq_mul, hK2]
    linear_combination h2 + (a * f - bb * d) * j2
  have hY1 : ℓ 1 (alg.β (gv e ![1, 0, a, bb] (g • k)) (gv e ![0, 1, d, f] (h • k))) =
      Y + ℓ 1 (alg.β (e 3) k) * (bb * h - f * g) := by
    rw [lin_β_gv alg e _ _ _ hu₁ hu₂]
    simp only [Fin.sum_univ_four, Matrix.cons_val, map_smul, smul_eq_mul, κ0, κ1, κ2]
    linear_combination hYd
  have hYY : bb * ℓ 1 (alg.β (gv e ![1, 0, a, bb] (g • k)) (gv e ![0, 1, d, f] (h • k))) = 0 ∧
      f * ℓ 1 (alg.β (gv e ![1, 0, a, bb] (g • k)) (gv e ![0, 1, d, f] (h • k))) = 0 := by
    rw [hY1]
    rcases hgh with ⟨hb, hf⟩ | hz
    · rw [hb, hf]
      exact ⟨zero_mul _, zero_mul _⟩
    · rw [hz]
      exact ⟨mul_zero _, mul_zero _⟩
  have hT₀ : alg.Γ (gv e ![1, 0, a, bb] (g • k))
      (alg.β (gv e ![1, 0, a, bb] (g • k)) (gv e ![0, 1, d, f] (h • k))) = 0 := by
    refine hsep _ (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · rw [(l1m1_chi alg htab hℓ ![1, 0, a, bb] hu₁ _).1]
      simp only [Matrix.cons_val]
      linear_combination hY0
    · rw [(l1m1_chi alg htab hℓ ![1, 0, a, bb] hu₁ _).2]
      simp only [Matrix.cons_val]
      linear_combination a * hY0 + hYY.1 + hY2
  have hT₁ : alg.Γ (gv e ![0, 1, d, f] (h • k))
      (alg.β (gv e ![1, 0, a, bb] (g • k)) (gv e ![0, 1, d, f] (h • k))) = 0 := by
    refine hsep _ (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · rw [(l1m1_chi alg htab hℓ ![0, 1, d, f] hu₂ _).1]
      simp only [Matrix.cons_val]
      linear_combination hY2
    · rw [(l1m1_chi alg htab hℓ ![0, 1, d, f] hu₂ _).2]
      simp only [Matrix.cons_val]
      linear_combination d * hY0 + hYY.2
  have hz2 : ∀ dd, χ 0 (alg.Γ (e 2) dd) = 0 := fun dd => by
    simpa [gv, l1m1Tab, Fin.sum_univ_four, Fin.sum_univ_three] using
      chi_Γ_gv alg htab hℓ ![0, 0, 1, 0] z dd 0
  have hz3 : ∀ dd, χ 0 (alg.Γ (e 3) dd) = 0 := fun dd => by
    simpa [gv, l1m1Tab, Fin.sum_univ_four, Fin.sum_univ_three] using
      chi_Γ_gv alg htab hℓ ![0, 0, 0, 1] z dd 0
  refine partialSplit_one_of_two_two alg he hc (gv e ![1, 0, a, bb] (g • k))
    (gv e ![0, 1, d, f] (h • k)) (e 2) (e 3)
    (forall_fin_four.mpr ⟨⟨1, 0, -a, -bb, -(g • k), neg_mem hu₁, ?_⟩,
      ⟨0, 1, -d, -f, -(h • k), neg_mem hu₂, ?_⟩, ⟨0, 0, 1, 0, 0, z, by simp⟩,
      ⟨0, 0, 0, 1, 0, z, by simp⟩⟩)
    hT₀ hT₁ (χ 0) (sep_ne_zero hsep 0) (hz2 _) (hz3 _) fun u _ => ⟨hz2 _, hz2 _, hz3 _⟩
  · simp only [gv, Fin.sum_univ_four, Matrix.cons_val, one_smul, zero_smul, add_zero,
      neg_smul]
    abel
  · simp only [gv, Fin.sum_univ_four, Matrix.cons_val, one_smul, zero_smul, add_zero,
      zero_add, neg_smul]
    abel

/-- **`l1m1`, rule B** (`(x, y)` kills the four columns): `T₀ = ⟨t₀⟩`,
`S₀ = ⟨x e₀ + y e₁, e₂, e₃⟩ ⊕ K`, split by `χ₀`. -/
theorem l1m1_B (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p}
    (he : LinearIndependent (ZMod p) e)
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer)
    (hsep : ∀ d : ZMod p × ZMod p, (∀ a, χ a d = 0) → d = 0)
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, l1m1Tab x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k)
    (x y : ZMod p) (t₀ : V)
    (hA : x * ℓ 0 (alg.β (e 0) (e 2)) + y * ℓ 2 (alg.β (e 0) (e 2)) = 0 ∧
      x * ℓ 0 (alg.β (e 0) (e 3)) + y * ℓ 2 (alg.β (e 0) (e 3)) = 0 ∧
      x * ℓ 0 (alg.β (e 1) (e 2)) + y * ℓ 2 (alg.β (e 1) (e 2)) = 0 ∧
      x * ℓ 0 (alg.β (e 1) (e 3)) + y * ℓ 2 (alg.β (e 1) (e 3)) = 0)
    (hg0 : ∃ a b : ZMod p, e 0 = a • t₀ + b • gv e ![x, y, 0, 0] 0)
    (hg1 : ∃ a b : ZMod p, e 1 = a • t₀ + b • gv e ![x, y, 0, 0] 0) :
    PartialSplit alg 1 := by
  have z : (0 : V) ∈ alg.actionKer := alg.actionKer.zero_mem
  obtain ⟨j0, j2⟩ := l1m1_jacobi alg htab hℓ
  obtain ⟨A1, A2, A3, A4⟩ := hA
  have hΓ0 : ∀ (xx : Fin 4 → ZMod p) (dd : W),
      χ 0 (alg.Γ (gv e xx 0) dd) = xx 0 * ℓ 0 dd + xx 1 * ℓ 2 dd :=
    fun xx dd => (l1m1_chi alg htab hℓ xx z dd).1
  have hβ : ∀ (m : Fin 3) (x₁ x₂ : Fin 4 → ZMod p), ℓ m (alg.β (gv e x₁ 0) (gv e x₂ 0)) =
      (x₁ 0 * x₂ 1 - x₁ 1 * x₂ 0) * ℓ m (alg.β (e 0) (e 1)) +
        (x₁ 0 * x₂ 2 - x₁ 2 * x₂ 0) * ℓ m (alg.β (e 0) (e 2)) +
        (x₁ 0 * x₂ 3 - x₁ 3 * x₂ 0) * ℓ m (alg.β (e 0) (e 3)) +
        (x₁ 1 * x₂ 2 - x₁ 2 * x₂ 1) * ℓ m (alg.β (e 1) (e 2)) +
        (x₁ 1 * x₂ 3 - x₁ 3 * x₂ 1) * ℓ m (alg.β (e 1) (e 3)) +
        (x₁ 2 * x₂ 3 - x₁ 3 * x₂ 2) * ℓ m (alg.β (e 2) (e 3)) := fun m x₁ x₂ => by
    rw [lin_β_gv alg e _ _ _ z z]
    simp only [map_zero, mul_zero, sub_self, Finset.sum_const_zero, add_zero]
  have hz : ∀ xx : Fin 4 → ZMod p, xx 0 = 0 → xx 1 = 0 → ∀ dd,
      χ 0 (alg.Γ (gv e xx 0) dd) = 0 := fun xx h0 h1 dd => by
    rw [hΓ0, h0, h1, zero_mul, zero_mul, add_zero]
  have hSK : ∀ (xx : Fin 4 → ZMod p) (v : V), ∀ u ∈ alg.actionKer,
      χ 0 (alg.Γ (gv e xx 0) (alg.β v u)) = 0 := fun xx v u hu => by
    obtain ⟨k0, k2⟩ := l1m1_K02 alg hc htab hℓ hu v
    rw [hΓ0, k0, k2, mul_zero, mul_zero, add_zero]
  obtain ⟨a₀, b₀, e₀⟩ := hg0
  obtain ⟨a₁, b₁, e₁⟩ := hg1
  refine partialSplit_one_of_one_three alg he hc t₀ (gv e ![x, y, 0, 0] 0)
    (gv e (![0, 0, 1, 0] : Fin 4 → ZMod p) 0) (gv e (![0, 0, 0, 1] : Fin 4 → ZMod p) 0)
    (forall_fin_four.mpr ⟨⟨a₀, b₀, 0, 0, 0, z, ?_⟩, ⟨a₁, b₁, 0, 0, 0, z, ?_⟩,
      ⟨0, 0, 1, 0, 0, z, by simp [gv, Fin.sum_univ_four]⟩,
      ⟨0, 0, 0, 1, 0, z, by simp [gv, Fin.sum_univ_four]⟩⟩)
    (χ 0) (sep_ne_zero hsep 0) ⟨?_, ?_, ?_⟩
    ⟨hz _ rfl rfl _, hz _ rfl rfl _, hz _ rfl rfl _⟩
    ⟨hz _ rfl rfl _, hz _ rfl rfl _, hz _ rfl rfl _⟩
    fun u hu => ⟨hSK _ _ u hu, hSK _ _ u hu, hSK _ _ u hu, hSK _ _ u hu, hSK _ _ u hu,
      hSK _ _ u hu⟩
  · rw [zero_smul, zero_smul, add_zero, add_zero, add_zero]
    exact e₀
  · rw [zero_smul, zero_smul, add_zero, add_zero, add_zero]
    exact e₁
  · rw [hΓ0, hβ, hβ]
    simp only [Matrix.cons_val]
    linear_combination x * A1 + y * A3
  · rw [hΓ0, hβ, hβ]
    simp only [Matrix.cons_val]
    linear_combination x * A2 + y * A4
  · rw [hΓ0, hβ, hβ]
    simp only [Matrix.cons_val]
    linear_combination x * j0 + y * j2

/-- **`l1m1` orbit (`h = 4`):** a partial split, or `β(V, K) = 0`. -/
theorem h4_l1m1_split (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p}
    (he : LinearIndependent (ZMod p) e)
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer)
    (hw : LinearIndependent (ZMod p) w) (hW : Module.finrank (ZMod p) W = 3)
    (hsep : ∀ d : ZMod p × ZMod p, (∀ a, χ a d = 0) → d = 0)
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, l1m1Tab x a j * y j) :
    PartialSplit alg 1 ∨ ∀ v, ∀ k ∈ alg.actionKer, alg.β v k = 0 := by
  obtain ⟨ℓ, hℓ⟩ := exists_coord_three hw hW
  by_cases h3 : ∃ k ∈ alg.actionKer, ℓ 1 (alg.β (e 3) k) ≠ 0
  swap
  · push Not at h3
    exact Or.inr (l1m1_zeroK alg hc htab hℓ h3)
  obtain ⟨k, hk, hκ⟩ := h3
  refine Or.inl ?_
  rcases two_by_four_solve_or_annihilate
      ![(ℓ 0 (alg.β (e 0) (e 2)), ℓ 2 (alg.β (e 0) (e 2))),
        (ℓ 0 (alg.β (e 0) (e 3)), ℓ 2 (alg.β (e 0) (e 3))),
        (-ℓ 0 (alg.β (e 1) (e 2)), -ℓ 2 (alg.β (e 1) (e 2))),
        (-ℓ 0 (alg.β (e 1) (e 3)), -ℓ 2 (alg.β (e 1) (e 3)))]
      (-ℓ 0 (alg.β (e 0) (e 1)), -ℓ 2 (alg.β (e 0) (e 1))) with ⟨c, hz⟩ | ⟨x, hx⟩ | hx
  · simp only [Fin.sum_univ_four, Matrix.cons_val] at hz
    have h0 := congrArg Prod.fst hz
    have h2 := congrArg Prod.snd hz
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h0 h2
    exact l1m1_A alg he hc hsep htab hℓ hk hκ (c 2) (c 3) (c 0) (c 1)
      (by linear_combination h0) (by linear_combination h2)
  · have a0 := hx 0
    have a1 := hx 1
    have a2 := hx 2
    have a3 := hx 3
    simp only [Matrix.cons_val] at a0 a1 a2 a3
    refine l1m1_B alg he hc hsep htab hℓ x 1 (gv e (![1, 0, 0, 0] : Fin 4 → ZMod p) 0)
      ⟨by linear_combination a0, by linear_combination a1, by linear_combination -a2,
        by linear_combination -a3⟩
      ⟨1, 0, by simp [gv, Fin.sum_univ_four]⟩ ⟨-x, 1, ?_⟩
    simp only [gv, Fin.sum_univ_four, Matrix.cons_val, one_smul, zero_smul, add_zero,
      neg_smul]
    abel
  · have a0 := hx 0
    have a1 := hx 1
    have a2 := hx 2
    have a3 := hx 3
    simp only [Matrix.cons_val] at a0 a1 a2 a3
    exact l1m1_B alg he hc hsep htab hℓ 1 0 (gv e (![0, 1, 0, 0] : Fin 4 → ZMod p) 0)
      ⟨by linear_combination a0, by linear_combination a1, by linear_combination -a2,
        by linear_combination -a3⟩
      ⟨0, 1, by simp [gv, Fin.sum_univ_four]⟩ ⟨1, 0, by simp [gv, Fin.sum_univ_four]⟩

end H4L1m1Rules

end AmitClass3Rank2
