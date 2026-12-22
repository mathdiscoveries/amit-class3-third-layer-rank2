/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.NoncyclicAbsorbH4Jordan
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
# `h = 4`, Section 3: the `l2` orbit

In the `l2` normal form (`orbits/SECTION3-PLAN.md`) the `Γ`-table is
`χ₀ Γ(x) = x₀ ℓ₀ + x₁ ℓ₁ + x₂ ℓ₂` and `χ₁ Γ(x) = x₃ ℓ₀ + x₀ ℓ₁ + x₁ ℓ₂` (`l2Tab`, the `.l2`
case of `H4Orbit.gam`). This module proves:

* `l2_kforms`: for `k ∈ K = ker Γ`, every coordinate `ℓ_m β(eᵢ, k)` vanishes (twelve
  instances of `Γ_β_actionKer_swap`);
* `l2_zeroK`: hence `β(V, K) = 0`;
* `h4_l2_split`: `PartialSplit alg 1 ∨ β(V, K) = 0` for the `l2` orbit (always the right
  disjunct).

All statements hold for every prime `p`.
-/

public section

namespace AmitClass3Rank2

section H4L2

variable {p : ℕ} [Fact p.Prime] {V W : Type*}
  [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]

/-- The `l2` normal-form table: `χ_a(Γ(∑ xᵢ eᵢ)(w_j)) = l2Tab x a j`. -/
@[expose] def l2Tab (x : Fin 4 → ZMod p) : Fin 2 → Fin 3 → ZMod p :=
  ![![x 0, x 1, x 2], ![x 3, x 0, x 1]]

/-- The `K`-forms of the `l2` table all vanish: `β(eᵢ, k) = 0` for `k ∈ K`. -/
theorem l2_kforms (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p}
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, l2Tab x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k)
    {k : V} (hk : k ∈ alg.actionKer) : ∀ i m, ℓ m (alg.β (e i) k) = 0 := by
  have z : (0 : V) ∈ alg.actionKer := alg.actionKer.zero_mem
  have KF : ∀ (x₁ x₃ : Fin 4 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (gv e x₃ 0) (alg.β (gv e x₁ 0) (gv e (0 : Fin 4 → ZMod p) k))) =
        χ a (alg.Γ (gv e x₁ 0) (alg.β (gv e x₃ 0) (gv e (0 : Fin 4 → ZMod p) k))) := by
    intro x₁ x₃ a
    have h0 : gv e (0 : Fin 4 → ZMod p) k = k := by simp [gv]
    rw [h0, Γ_β_actionKer_swap alg hk]
  have h30 : ℓ 0 (alg.β (e 3) k) = 0 := by
    have h := KF ![0, 0, 0, 1] ![1, 0, 0, 0] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, l2Tab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination h
  have h31 : ℓ 1 (alg.β (e 3) k) = 0 := by
    have h := KF ![0, 0, 0, 1] ![0, 1, 0, 0] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, l2Tab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination h
  have h32 : ℓ 2 (alg.β (e 3) k) = 0 := by
    have h := KF ![0, 0, 0, 1] ![0, 0, 1, 0] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, l2Tab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination h
  have h21 : ℓ 1 (alg.β (e 2) k) = 0 := by
    have h := KF ![0, 0, 1, 0] ![1, 0, 0, 0] 1
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, l2Tab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination h
  have h22 : ℓ 2 (alg.β (e 2) k) = 0 := by
    have h := KF ![0, 0, 1, 0] ![0, 1, 0, 0] 1
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, l2Tab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination h
  have h20 : ℓ 0 (alg.β (e 2) k) = 0 := by
    have h := KF ![0, 0, 1, 0] ![0, 0, 0, 1] 1
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, l2Tab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination h
  have h02 : ℓ 2 (alg.β (e 0) k) = 0 := by
    have h := KF ![1, 0, 0, 0] ![0, 0, 1, 0] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, l2Tab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination h + h20
  have h12 : ℓ 2 (alg.β (e 1) k) = 0 := by
    have h := KF ![0, 1, 0, 0] ![0, 0, 1, 0] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, l2Tab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination h + h21
  have h11 : ℓ 1 (alg.β (e 1) k) = 0 := by
    have h := KF ![1, 0, 0, 0] ![0, 1, 0, 0] 1
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, l2Tab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination -h + h02
  have h00 : ℓ 0 (alg.β (e 0) k) = 0 := by
    have h := KF ![1, 0, 0, 0] ![0, 0, 0, 1] 1
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, l2Tab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination h + h31
  have h10 : ℓ 0 (alg.β (e 1) k) = 0 := by
    have h := KF ![0, 1, 0, 0] ![0, 0, 0, 1] 1
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, l2Tab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination h + h32
  have h01 : ℓ 1 (alg.β (e 0) k) = 0 := by
    have h := KF ![1, 0, 0, 0] ![0, 1, 0, 0] 0
    simp only [chi_Γ_β_gv alg htab hℓ _ _ _ z hk z, l2Tab, Fin.sum_univ_three,
      Fin.sum_univ_four, Matrix.cons_val, map_zero, Pi.zero_apply] at h
    linear_combination h + h10
  exact forall_fin_four.mpr ⟨forall_fin_three.mpr ⟨h00, h01, h02⟩,
    forall_fin_three.mpr ⟨h10, h11, h12⟩, forall_fin_three.mpr ⟨h20, h21, h22⟩,
    forall_fin_three.mpr ⟨h30, h31, h32⟩⟩

/-- **`l2` orbit (`h = 4`):** `β(V, K) = 0`. -/
theorem l2_zeroK (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p}
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer)
    (hw : LinearIndependent (ZMod p) w) (hW : Module.finrank (ZMod p) W = 3)
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, l2Tab x a j * y j) :
    ∀ v, ∀ k ∈ alg.actionKer, alg.β v k = 0 := by
  obtain ⟨ℓ, hℓ⟩ := exists_coord_three hw hW
  intro v k hk
  have hm := l2_kforms alg htab hℓ hk
  have hall : ∀ i, alg.β (e i) k = 0 := fun i => by
    rw [hℓ (alg.β (e i) k), Fin.sum_univ_three, hm i 0, hm i 1, hm i 2, zero_smul, zero_smul,
      zero_smul, add_zero, add_zero]
  exact eq_zero_of_frame_compl hc (alg.β.flip k) hall (fun u hu => alg.β_actionKer_eq_zero hu hk) v

/-- **`l2` orbit (`h = 4`)**, in the shape of the other orbit lemmas. -/
theorem h4_l2_split (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p}
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer)
    (hw : LinearIndependent (ZMod p) w) (hW : Module.finrank (ZMod p) W = 3)
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, l2Tab x a j * y j) :
    PartialSplit alg 1 ∨ ∀ v, ∀ k ∈ alg.actionKer, alg.β v k = 0 :=
  Or.inr (l2_zeroK alg hc hw hW htab)

end H4L2

end AmitClass3Rank2
