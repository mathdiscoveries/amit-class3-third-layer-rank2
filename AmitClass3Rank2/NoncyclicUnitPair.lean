/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.NoncyclicSetup

import AmitClass3Rank2.AbelianSampling
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Branch 2 for `D ≅ C_p × C_p`: unit residual pair (`p ∣ W.n`, `¬ p ∣ diag 0`, `w_eff ≥ 2`)

Closes the entire unit-pair branch for elementary abelian rank-two third layer `D ≅ C_p × C_p`
at all primes `p ≥ 2` and all arities `k ≥ 1` (assuming `w_eff ≥ 2`; `w_eff = 1` is treated
universally across all branches in `NoncyclicWeffOne`):

1. `zpow_mul_mod_thirdLayer`: class-two collection `(x * y) ^ n ≡ x ^ n * y ^ n * [y, x] ^ C(n,2)`
   modulo `D = thirdLayer ⊤`.
2. `fibreBoundWF_of_unit_pair_of_good_le_p` (Theorem N10) uses `|G| ≤ p * #{g | [g, A] = D}`
   for a Smith form with a unit leading pair and `p ∣ W.n`. For nontrivial `G` the proof constructs
   `H` with `[H : A] = p`. Corollary N10a gives the density bound for odd primes when `w_eff ≥ 2`.
3. `fibreBoundWF_of_unit_pair_two`: Section 25.2 binary quadratic count (`4 ≤ I * M`, `4 ρ ≥ 1`),
   closing `p = 2` for all arities and exponents when `w_eff ≥ 2`.
4. `fibreBoundWF_of_noncyclic_unit_pair`: unified Branch 2 entry point for all primes `p ≥ 2`.
-/

public section

namespace AmitClass3Rank2

open scoped commutatorElement

/-! ### 1. Helper lemmas: class-two collection and Smith-form splitting -/

section Helpers

variable {G : Type*} [Group G] (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
include h3

omit [Group G] h3 in
private theorem comm_shift_aux' {A : Type*} [CommGroup A] (b e s t : A) :
    b * (e * s) * t = b * e * t * s := by ac_rfl

/-- In `G ⧸ thirdLayer ⊤` (class `≤ 2`), `(x * y) ^ n = x ^ n * y ^ n * [y, x] ^ C(n,2)`. -/
theorem zpow_mul_mod_thirdLayer (x y : G) (n : ℤ) :
    let := thirdLayer_normal h3
    QuotientGroup.mk' (thirdLayer (⊤ : Subgroup G)) ((x * y) ^ n) =
      QuotientGroup.mk' (thirdLayer (⊤ : Subgroup G)) (x ^ n * y ^ n * ⁅y, x⁆ ^ choose2 n) := by
  let := thirdLayer_normal h3
  let D := thirdLayer (⊤ : Subgroup G)
  let π : G →* G ⧸ D := QuotientGroup.mk' D
  have hcen : ∀ a b c : G, π ⁅a, b⁆ * π c = π c * π ⁅a, b⁆ := fun a b c => by
    rw [← map_mul, ← map_mul]
    apply (QuotientGroup.eq_iff_div_mem (N := D)).mpr
    rw [div_eq_mul_inv]
    have hcomm : ⁅a, b⁆ * c * (c * ⁅a, b⁆)⁻¹ = ⁅⁅a, b⁆, c⁆ := by
      simp only [commutatorElement_def, mul_inv_rev, mul_assoc]
    rw [hcomm]
    exact Subgroup.commutator_mem_commutator (bracket_mem a b) (Subgroup.mem_top c)
  have hcomm_br : ∀ a b : G, ∀ c : G ⧸ D, π ⁅a, b⁆ * c = c * π ⁅a, b⁆ := fun a b c => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective D c
    exact hcen a b g
  have hswap : ∀ a b : G, π b * π a = π a * π b * π ⁅b, a⁆ := fun a b => by
    rw [← hcomm_br b a (π a * π b), ← map_mul, ← map_mul, ← map_mul]
    congr 1
    simp only [commutatorElement_def]
    group
  have hswap_zpow : ∀ (a b : G) (k : ℤ),
      π b ^ k * π a = π a * π b ^ k * π ⁅b, a⁆ ^ k := fun a b k => by
    induction k using Int.induction_on with
    | zero => simp
    | succ m ih =>
      have hcb : π ⁅b, a⁆ ^ (m : ℤ) * π b = π b * π ⁅b, a⁆ ^ (m : ℤ) :=
        Commute.zpow_left (hcomm_br b a (π b)) _
      calc π b ^ ((m : ℤ) + 1) * π a
          = π b ^ (m : ℤ) * (π b * π a) := by rw [zpow_add_one, mul_assoc]
        _ = π b ^ (m : ℤ) * (π a * π b * π ⁅b, a⁆) := by rw [hswap]
        _ = (π b ^ (m : ℤ) * π a) * π b * π ⁅b, a⁆ := by group
        _ = (π a * π b ^ (m : ℤ) * π ⁅b, a⁆ ^ (m : ℤ)) * π b * π ⁅b, a⁆ := by rw [ih]
        _ = π a * π b ^ (m : ℤ) * (π ⁅b, a⁆ ^ (m : ℤ) * π b) * π ⁅b, a⁆ := by group
        _ = π a * π b ^ (m : ℤ) * (π b * π ⁅b, a⁆ ^ (m : ℤ)) * π ⁅b, a⁆ := by rw [hcb]
        _ = π a * (π b ^ (m : ℤ) * π b) * (π ⁅b, a⁆ ^ (m : ℤ) * π ⁅b, a⁆) := by group
        _ = π a * π b ^ ((m : ℤ) + 1) * π ⁅b, a⁆ ^ ((m : ℤ) + 1) := by
              rw [← zpow_add_one, ← zpow_add_one]
    | pred m ih =>
      apply mul_right_cancel (b := π b * π ⁅b, a⁆)
      have hcb : π ⁅b, a⁆ ^ (-(m : ℤ) - 1) * π b = π b * π ⁅b, a⁆ ^ (-(m : ℤ) - 1) :=
        Commute.zpow_left (hcomm_br b a (π b)) _
      calc π b ^ (-(m : ℤ) - 1) * π a * (π b * π ⁅b, a⁆)
          = π b ^ (-(m : ℤ) - 1) * (π a * π b * π ⁅b, a⁆) := by group
        _ = π b ^ (-(m : ℤ) - 1) * (π b * π a) := by rw [← hswap]
        _ = (π b ^ (-(m : ℤ) - 1) * π b) * π a := by group
        _ = π b ^ (-(m : ℤ)) * π a := by
              rw [← zpow_add_one, show -(m : ℤ) - 1 + 1 = -(m : ℤ) by ring]
        _ = π a * π b ^ (-(m : ℤ)) * π ⁅b, a⁆ ^ (-(m : ℤ)) := ih
        _ = π a * (π b ^ (-(m : ℤ) - 1) * π b) * (π ⁅b, a⁆ ^ (-(m : ℤ) - 1) * π ⁅b, a⁆) := by
              rw [← zpow_add_one, ← zpow_add_one, show -(m : ℤ) - 1 + 1 = -(m : ℤ) by ring]
        _ = π a * π b ^ (-(m : ℤ) - 1) * (π b * π ⁅b, a⁆ ^ (-(m : ℤ) - 1)) * π ⁅b, a⁆ := by group
        _ = π a * π b ^ (-(m : ℤ) - 1) * (π ⁅b, a⁆ ^ (-(m : ℤ) - 1) * π b) * π ⁅b, a⁆ := by
              rw [← hcb]
        _ = π a * π b ^ (-(m : ℤ) - 1) * π ⁅b, a⁆ ^ (-(m : ℤ) - 1) * (π b * π ⁅b, a⁆) := by group
  change π ((x * y) ^ n) = π (x ^ n * y ^ n * ⁅y, x⁆ ^ choose2 n)
  rw [map_zpow, map_mul, map_mul, map_mul, map_zpow, map_zpow, map_zpow]
  induction n using Int.induction_on with
  | zero => simp [choose2_zero]
  | succ k ih =>
    rw [zpow_add_one, ih, choose2_add_one, zpow_add_one, zpow_add_one, zpow_add]
    have h1 : Commute (π ⁅y, x⁆) (π x) := hcomm_br y x (π x)
    have h2 : Commute (π ⁅y, x⁆) (π y) := hcomm_br y x (π y)
    have hc1 : π ⁅y, x⁆ ^ choose2 k * π x = π x * π ⁅y, x⁆ ^ choose2 k := h1.zpow_left _
    have hc2 : π ⁅y, x⁆ ^ (k : ℤ) * π y = π y * π ⁅y, x⁆ ^ (k : ℤ) := h2.zpow_left _
    have hc3 : π ⁅y, x⁆ ^ choose2 k * π y = π y * π ⁅y, x⁆ ^ choose2 k := h2.zpow_left _
    calc π x ^ (k : ℤ) * π y ^ (k : ℤ) * π ⁅y, x⁆ ^ choose2 k * (π x * π y)
        = π x ^ (k : ℤ) * (π y ^ (k : ℤ) * π x) * π ⁅y, x⁆ ^ choose2 k * π y := by
            rw [← mul_assoc _ (π x), mul_assoc (π x ^ (k : ℤ) * π y ^ (k : ℤ)), hc1]; group
      _ = π x ^ (k : ℤ) * (π x * π y ^ (k : ℤ) * π ⁅y, x⁆ ^ (k : ℤ)) *
            π ⁅y, x⁆ ^ choose2 k * π y := by rw [hswap_zpow]
      _ = π x ^ (k : ℤ) * π x * π y ^ (k : ℤ) *
            (π ⁅y, x⁆ ^ (k : ℤ) * (π ⁅y, x⁆ ^ choose2 k * π y)) := by group
      _ = π x ^ (k : ℤ) * π x * π y ^ (k : ℤ) *
            (π ⁅y, x⁆ ^ (k : ℤ) * (π y * π ⁅y, x⁆ ^ choose2 k)) := by rw [hc3]
      _ = π x ^ (k : ℤ) * π x * π y ^ (k : ℤ) *
            ((π ⁅y, x⁆ ^ (k : ℤ) * π y) * π ⁅y, x⁆ ^ choose2 k) := by group
      _ = π x ^ (k : ℤ) * π x * π y ^ (k : ℤ) *
            ((π y * π ⁅y, x⁆ ^ (k : ℤ)) * π ⁅y, x⁆ ^ choose2 k) := by rw [hc2]
      _ = π x ^ (k : ℤ) * π x * (π y ^ (k : ℤ) * π y) *
            (π ⁅y, x⁆ ^ (k : ℤ) * π ⁅y, x⁆ ^ choose2 k) := by group
      _ = π x ^ (k : ℤ) * π x * (π y ^ (k : ℤ) * π y) *
            (π ⁅y, x⁆ ^ choose2 k * π ⁅y, x⁆ ^ (k : ℤ)) := by
              congr 1; rw [← zpow_add, add_comm (k : ℤ), zpow_add]
      _ = _ := by group
  | pred k ih =>
    have h1 : Commute (π ⁅y, x⁆) (π x) := hcomm_br y x (π x)
    have h2 : Commute (π ⁅y, x⁆) (π y) := hcomm_br y x (π y)
    have hsucc := congrArg (· * (π x * π y)⁻¹) ih
    have hL : (π x * π y) ^ (-(k : ℤ)) * (π x * π y)⁻¹ = (π x * π y) ^ (-(k : ℤ) - 1) := by
      rw [zpow_sub_one]
    rw [hL] at hsucc
    rw [hsucc, choose2_sub_one, zpow_sub_one (π x), zpow_sub_one (π y), zpow_sub]
    have hinv_y : π ⁅y, x⁆ ^ choose2 (-(k : ℤ)) * (π y)⁻¹ =
        (π y)⁻¹ * π ⁅y, x⁆ ^ choose2 (-(k : ℤ)) := (h2.inv_right).zpow_left _
    have hinv_x : π ⁅y, x⁆ ^ choose2 (-(k : ℤ)) * (π x)⁻¹ =
        (π x)⁻¹ * π ⁅y, x⁆ ^ choose2 (-(k : ℤ)) := (h1.inv_right).zpow_left _
    have hswap_inv : π y ^ (-(k : ℤ) - 1) * (π x)⁻¹ =
        (π x)⁻¹ * π y ^ (-(k : ℤ) - 1) * (π ⁅y, x⁆ ^ (-(k : ℤ) - 1))⁻¹ := by
      apply mul_right_cancel (b := π x)
      have hcx : (π ⁅y, x⁆ ^ (-(k : ℤ) - 1))⁻¹ * π x =
          π x * (π ⁅y, x⁆ ^ (-(k : ℤ) - 1))⁻¹ := (h1.zpow_left _).inv_left
      calc π y ^ (-(k : ℤ) - 1) * (π x)⁻¹ * π x
          = π y ^ (-(k : ℤ) - 1) := by group
        _ = (π x)⁻¹ * (π x * π y ^ (-(k : ℤ) - 1) * π ⁅y, x⁆ ^ (-(k : ℤ) - 1)) *
              (π ⁅y, x⁆ ^ (-(k : ℤ) - 1))⁻¹ := by group
        _ = (π x)⁻¹ * (π y ^ (-(k : ℤ) - 1) * π x) * (π ⁅y, x⁆ ^ (-(k : ℤ) - 1))⁻¹ := by
              rw [← hswap_zpow x y]
        _ = (π x)⁻¹ * π y ^ (-(k : ℤ) - 1) * (π x * (π ⁅y, x⁆ ^ (-(k : ℤ) - 1))⁻¹) := by group
        _ = (π x)⁻¹ * π y ^ (-(k : ℤ) - 1) * ((π ⁅y, x⁆ ^ (-(k : ℤ) - 1))⁻¹ * π x) := by rw [← hcx]
        _ = (π x)⁻¹ * π y ^ (-(k : ℤ) - 1) * (π ⁅y, x⁆ ^ (-(k : ℤ) - 1))⁻¹ * π x := by group
    calc π x ^ (-(k : ℤ)) * π y ^ (-(k : ℤ)) * π ⁅y, x⁆ ^ choose2 (-(k : ℤ)) * (π x * π y)⁻¹
        = π x ^ (-(k : ℤ)) * π y ^ (-(k : ℤ)) * (π ⁅y, x⁆ ^ choose2 (-(k : ℤ)) * (π y)⁻¹) *
            (π x)⁻¹ := by rw [mul_inv_rev]; group
      _ = π x ^ (-(k : ℤ)) * π y ^ (-(k : ℤ)) * ((π y)⁻¹ * π ⁅y, x⁆ ^ choose2 (-(k : ℤ))) *
            (π x)⁻¹ := by rw [hinv_y]
      _ = π x ^ (-(k : ℤ)) * (π y ^ (-(k : ℤ)) * (π y)⁻¹) *
            (π ⁅y, x⁆ ^ choose2 (-(k : ℤ)) * (π x)⁻¹) := by group
      _ = π x ^ (-(k : ℤ)) * (π y ^ (-(k : ℤ)) * (π y)⁻¹) *
            ((π x)⁻¹ * π ⁅y, x⁆ ^ choose2 (-(k : ℤ))) := by rw [hinv_x]
      _ = π x ^ (-(k : ℤ)) * (π y ^ (-(k : ℤ) - 1) * (π x)⁻¹) *
            π ⁅y, x⁆ ^ choose2 (-(k : ℤ)) := by rw [← zpow_sub_one]; group
      _ = π x ^ (-(k : ℤ)) *
            ((π x)⁻¹ * π y ^ (-(k : ℤ) - 1) * (π ⁅y, x⁆ ^ (-(k : ℤ) - 1))⁻¹) *
            π ⁅y, x⁆ ^ choose2 (-(k : ℤ)) := by rw [hswap_inv]
      _ = π x ^ (-(k : ℤ)) * (π x)⁻¹ * (π y ^ (-(k : ℤ)) * (π y)⁻¹) *
            ((π ⁅y, x⁆ ^ (-(k : ℤ) - 1))⁻¹ * π ⁅y, x⁆ ^ choose2 (-(k : ℤ))) := by
              rw [zpow_sub_one (π y)]; group
      _ = π x ^ (-(k : ℤ)) * (π x)⁻¹ * (π y ^ (-(k : ℤ)) * (π y)⁻¹) *
            (π ⁅y, x⁆ ^ choose2 (-(k : ℤ)) * (π ⁅y, x⁆ ^ (-(k : ℤ) - 1))⁻¹) := by
              congr 1; rw [← zpow_neg, ← zpow_add, add_comm, zpow_add, zpow_neg]

omit h3 in
/-- In a Smith-form `WordForm`, the pair product reduces to the `q` diagonal pairs. -/
theorem smith_pair_prod {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {W : WordForm m}
    (hsmith : IsSmithForm W q hq diag) (y : Fin m → G)
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) :
    let := derivedCommGroup h3
    (∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
      pairOf (y i) (y j) ^ W.e i j) =
    ∏ k : Fin q,
      pairOf (y ⟨2 * k.val, by omega⟩) (y ⟨2 * k.val + 1, by omega⟩) ^ diag k := by
  let := derivedCommGroup h3
  dsimp only
  rw [Finset.prod_sigma']
  have hsupp : ∀ p ∈ (Finset.univ.sigma fun i : Fin m =>
        Finset.univ.filter (fun j : Fin m => i < j)),
      p ∉ Finset.univ.image (fun k : Fin q =>
        (⟨⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩⟩ : Σ _ : Fin m, Fin m)) →
      pairOf (y p.1) (y p.2) ^ W.e p.1 p.2 = 1 := by
    rintro ⟨i, j⟩ hp hnot
    have hij : i < j := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
    rw [hsmith.2.2.1 i j hij]
    by_cases hc : i.val % 2 = 0 ∧ j.val = i.val + 1 ∧ i.val / 2 < q
    · exfalso; apply hnot
      refine Finset.mem_image.mpr ⟨⟨i.val / 2, hc.2.2⟩, Finset.mem_univ _, ?_⟩
      refine Sigma.ext (Fin.ext (by dsimp; omega)) (heq_of_eq (Fin.ext (by dsimp; omega)))
    · simp [hc]
  rw [← Finset.prod_subset (s₁ := Finset.univ.image fun k : Fin q =>
        (⟨⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩⟩ : Σ _ : Fin m, Fin m))
        (by
          intro p hp
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
          exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp only; omega)⟩⟩)
        hsupp]
  rw [Finset.prod_image (fun k₁ _ k₂ _ heq => by
    have := congrArg (fun p : Σ _ : Fin m, Fin m => p.1.val) heq
    dsimp at this; exact Fin.ext (by omega))]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hlt : (⟨2 * k.val, by omega⟩ : Fin m) < ⟨2 * k.val + 1, by omega⟩ :=
    Fin.lt_def.mpr (by dsimp only; omega)
  rw [hsmith.2.2.1 _ _ hlt]
  have hc : (2 * k.val) % 2 = 0 ∧ 2 * k.val + 1 = 2 * k.val + 1 ∧ (2 * k.val) / 2 < q := by omega
  exact congrArg _ ((dite_eq_left hc).trans (congrArg diag (Fin.ext (by dsimp only; omega))))

/-- Shifting partner `v 0` by `a ∈ commutator G` shifts `W.eval` by `[u 0, a] ^ diag 0`. -/
theorem eval_shift_first_partner {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {W : WordForm m}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q) (x : G)
    (u : {i : Fin m // ¬ (i.val < 2 * q ∧ i.val % 2 = 1)} → G)
    (v : Fin q → G) (a : commutator G) :
    let U_idx := {i : Fin m // ¬ (i.val < 2 * q ∧ i.val % 2 = 1)}
    let merge : (U_idx → G) → (Fin q → G) → (Fin m → G) := fun u v i =>
      if h : i.val < 2 * q ∧ i.val % 2 = 1 then v ⟨i.val / 2, by omega⟩ else u ⟨i, h⟩
    let k0 : Fin q := ⟨0, hq_pos⟩
    let u0 : G := u ⟨⟨0, by omega⟩, fun h => by dsimp at h; omega⟩
    W.eval h3 x (merge u (Function.update v k0 (v k0 * a.1))) =
      W.eval h3 x (merge u v) * (rightBracketHom h3 u0 (a ^ diag k0) : G) := by
  let := derivedCommGroup h3
  let A := commutator G
  let U_idx := {i : Fin m // ¬ (i.val < 2 * q ∧ i.val % 2 = 1)}
  let merge : (U_idx → G) → (Fin q → G) → (Fin m → G) := fun u v i =>
    if h : i.val < 2 * q ∧ i.val % 2 = 1 then v ⟨i.val / 2, by omega⟩ else u ⟨i, h⟩
  let k0 : Fin q := ⟨0, hq_pos⟩
  let idx0 : U_idx := ⟨⟨0, by omega⟩, fun h => by dsimp at h; omega⟩
  let u0 : G := u idx0
  have hmerge_even : ∀ (v' : Fin q → G) (k : Fin q),
      merge u v' ⟨2 * k.val, by omega⟩ = u ⟨⟨2 * k.val, by omega⟩, fun h => by
        have := h.2; dsimp at this; omega⟩ := fun v' k => dite_eq_right (by dsimp; omega)
  have hmerge_odd : ∀ (v' : Fin q → G) (k : Fin q),
      merge u v' ⟨2 * k.val + 1, by omega⟩ = v' k := fun v' k => by
    have hcond : (2 * k.val + 1) < 2 * q ∧ (2 * k.val + 1) % 2 = 1 := by omega
    exact (dite_eq_left hcond).trans (congrArg v' (Fin.ext (by dsimp only; omega)))
  have hb_prod : ∀ v' : Fin q → G,
      (∏ i : Fin m, pairOf x (merge u v' i) ^ W.b i) =
      ∏ i : U_idx, pairOf x (u i) ^ W.b i.1 := fun v' => by
    have hpart : (∏ i : Fin m, pairOf x (merge u v' i) ^ W.b i) =
        (∏ i ∈ Finset.univ.filter (fun i : Fin m => ¬ (i.val < 2 * q ∧ i.val % 2 = 1)),
          pairOf x (merge u v' i) ^ W.b i) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val < 2 * q ∧ i.val % 2 = 1),
          pairOf x (merge u v' i) ^ W.b i) :=
      ((mul_comm _ _).trans (Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun i : Fin m => i.val < 2 * q ∧ i.val % 2 = 1) _)).symm
    rw [hpart]
    have hone : (∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val < 2 * q ∧ i.val % 2 = 1),
        pairOf x (merge u v' i) ^ W.b i) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hcond := (Finset.mem_filter.mp hi).2
      have hk := hsmith.2.2.2 ⟨i.val / 2, by omega⟩
      have hi_eq : (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
      rw [hi_eq] at hk
      rw [hk, zpow_zero]
    rw [hone, mul_one]
    refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun i _ => ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
      (fun i hi => by simp [merge, (Finset.mem_filter.mp hi).2])
  have hmerge_shift : ∀ i : Fin m,
      merge u (Function.update v k0 (v k0 * a.1)) i =
        if i = ⟨1, by omega⟩ then merge u v i * a.1 else merge u v i := by
    intro i
    dsimp only [merge]
    by_cases h : i.val < 2 * q ∧ i.val % 2 = 1
    · rw [dite_eq_left h, dite_eq_left h]
      by_cases hi1 : i = ⟨1, by omega⟩
      · have hk : (⟨i.val / 2, by omega⟩ : Fin q) = k0 :=
          Fin.ext (by have h1 : i.val = 1 := congrArg Fin.val hi1; change i.val / 2 = 0; omega)
        rw [ite_eq_left hi1, hk, Function.update_self]
      · have hk : (⟨i.val / 2, by omega⟩ : Fin q) ≠ k0 := fun h' => hi1 (Fin.ext (by
          have h0 : i.val / 2 = 0 := congrArg Fin.val h'; change i.val = 1; omega))
        rw [ite_eq_right hi1, Function.update_of_ne hk]
    · have hi1 : i ≠ ⟨1, by omega⟩ := fun h' => h (by subst h'; dsimp; omega)
      simp [h, hi1]
  have htri_eq : ∀ q' : Fin (m + 1) × Fin (m + 1) × Fin (m + 1),
      tripleOf ((Fin.cons x (merge u (Function.update v k0 (v k0 * a.1))) :
          Fin (m + 1) → G) q'.1)
        ((Fin.cons x (merge u (Function.update v k0 (v k0 * a.1))) :
          Fin (m + 1) → G) q'.2.1)
        ((Fin.cons x (merge u (Function.update v k0 (v k0 * a.1))) :
          Fin (m + 1) → G) q'.2.2) =
      tripleOf ((Fin.cons x (merge u v) : Fin (m + 1) → G) q'.1)
        ((Fin.cons x (merge u v) : Fin (m + 1) → G) q'.2.1)
        ((Fin.cons x (merge u v) : Fin (m + 1) → G) q'.2.2) := by
    intro q'
    have hslot : ∀ r : Fin (m + 1), ∃ c : G, c ∈ A ∧
        (Fin.cons x (merge u (Function.update v k0 (v k0 * a.1))) : Fin (m + 1) → G) r =
          (Fin.cons x (merge u v) : Fin (m + 1) → G) r * c := by
      intro r
      cases r using Fin.cases with
      | zero => exact ⟨1, one_mem A, by simp⟩
      | succ i =>
        simp only [Fin.cons_succ, hmerge_shift]
        split_ifs
        · exact ⟨a.1, a.2, rfl⟩
        · exact ⟨1, one_mem A, by simp⟩
    obtain ⟨c₁, hc₁, h1⟩ := hslot q'.1
    obtain ⟨c₂, hc₂, h2⟩ := hslot q'.2.1
    obtain ⟨c₃, hc₃, h3'⟩ := hslot q'.2.2
    rw [h1, h2, h3', tripleOf_mul_commutator_left h3 _ hc₁,
      tripleOf_mul_commutator_mid h3 _ _ hc₂, tripleOf_mul_commutator_right h3 _ _ _ hc₃]
  have hpair_shift :
      (∏ k : Fin q,
        pairOf (merge u (Function.update v k0 (v k0 * a.1)) ⟨2 * k.val, by omega⟩)
          (merge u (Function.update v k0 (v k0 * a.1)) ⟨2 * k.val + 1, by omega⟩) ^ diag k) =
      (∏ k : Fin q,
        pairOf (merge u v ⟨2 * k.val, by omega⟩)
          (merge u v ⟨2 * k.val + 1, by omega⟩) ^ diag k) *
        pairOf u0 a.1 ^ diag k0 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0)]
    have hrest : (∏ k ∈ Finset.univ.erase k0,
        pairOf (merge u (Function.update v k0 (v k0 * a.1)) ⟨2 * k.val, by omega⟩)
          (merge u (Function.update v k0 (v k0 * a.1)) ⟨2 * k.val + 1, by omega⟩) ^ diag k) =
      ∏ k ∈ Finset.univ.erase k0,
        pairOf (merge u v ⟨2 * k.val, by omega⟩)
          (merge u v ⟨2 * k.val + 1, by omega⟩) ^ diag k := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hne : k ≠ k0 := (Finset.mem_erase.mp hk).1
      rw [hmerge_even, hmerge_even, hmerge_odd, hmerge_odd, Function.update_of_ne hne]
    rw [hrest, hmerge_even, hmerge_even, hmerge_odd, hmerge_odd, Function.update_self,
      pairOf_mul_commutator_right h3 _ _ a.2, mul_zpow]
    exact mul_right_comm _ _ _
  show W.eval h3 x (merge u (Function.update v k0 (v k0 * a.1))) =
    W.eval h3 x (merge u v) * (rightBracketHom h3 u0 (a ^ diag k0) : G)
  unfold WordForm.eval
  rw [hb_prod, hb_prod, smith_pair_prod hsmith _ h3, smith_pair_prod hsmith _ h3]
  simp_rw [htri_eq]
  rw [hpair_shift]
  have hLcoe : (rightBracketHom h3 u0 (a ^ diag k0) : G) = (pairOf u0 a.1 ^ diag k0 : A).1 := by
    rw [map_zpow, Subgroup.coe_zpow, Subgroup.coe_zpow, coe_rightBracketHom, coe_pairOf]
  rw [hLcoe]
  have hre : ∀ B E s T : A, ((B * (E * s) * T : A) : G) = ((B * E * T : A) : G) * (s : G) :=
    fun B E s T => congrArg Subtype.val (comm_shift_aux' B E s T)
  exact (congrArg _ (hre _ _ _ _)).trans (mul_assoc _ _ _).symm

/-- When `(rightBracketHom h3 u0).range = ⊤` and `¬ p ∣ d0` in a finite `p`-group, the shift
homomorphism `a ↦ [u0, a ^ d0]` has image `thirdLayer ⊤`. -/
theorem range_rightBracketHom_zpow_eq_thirdLayer {p : ℕ} [Fact p.Prime] [Finite G]
    (hP : IsPGroup p G) {u0 : G} (hgood : (rightBracketHom h3 u0).range = ⊤)
    {d0 : ℤ} (hunit : ¬ (p : ℤ) ∣ d0) :
    let := derivedCommGroup h3
    (((thirdLayer (⊤ : Subgroup G)).subtype.comp (rightBracketHom h3 u0)).comp
      (zpowGroupHom d0)).range = thirdLayer (⊤ : Subgroup G) := by
  let := derivedCommGroup h3
  dsimp only
  have hp : p.Prime := Fact.out
  let D := thirdLayer (⊤ : Subgroup G)
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩; exact (rightBracketHom h3 u0 (a ^ d0)).2
  · intro d hd
    have hDP : IsPGroup p D := hP.to_subgroup D
    obtain ⟨d', hd'⟩ := isPGroup_surjective_zpow hDP hunit ⟨d, hd⟩
    have hmem : d' ∈ (rightBracketHom h3 u0).range := hgood ▸ Subgroup.mem_top d'
    obtain ⟨a, ha⟩ := hmem
    refine ⟨a, ?_⟩
    change (rightBracketHom h3 u0 (a ^ d0) : G) = d
    rw [map_zpow, ha, hd']

end Helpers

/-! ### 2. Theorem N10: expanded slice for odd primes `p ≥ 3` -/

section OddUnitPair

/-- **Theorem N10 (generalized expanded slice for odd primes `p ≥ 3`):**
For any finite `p`-group of class `≤ 3` (`p ≥ 3`) with `p ∣ W.n`, `¬ p ∣ diag 0`, and
`|G| ≤ p * #{g | [g, A] = D}`, `FibreBoundWF G h3 W` holds. -/
theorem fibreBoundWF_of_unit_pair_of_good_le_p {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {W : WordForm m}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    (hpn : (p : ℤ) ∣ W.n) (hunit : ¬ (p : ℤ) ∣ diag ⟨0, hq_pos⟩)
    (hgood_dens : Nat.card G ≤ p * Nat.card {g : G // (rightBracketHom h3 g).range = ⊤}) :
    FibreBoundWF G h3 W := by
  classical
  have hp : p.Prime := Fact.out
  have := Fintype.ofFinite G
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (commutator G ⧸ derivedThirdLayer G) := derivedThirdQuotCommGroup h3
  let := thirdLayer_normal h3
  let A := commutator G
  let D := thirdLayer (⊤ : Subgroup G)
  let Wg := commutator G ⧸ derivedThirdLayer G
  by_cases hG1 : Fintype.card G ≤ 1
  · have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp hG1
    have : Unique G := ⟨⟨1⟩, fun _ => Subsingleton.elim _ _⟩
    unfold FibreBoundWF
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_unique, one_pow]
    exact Fintype.card_pos_iff.mpr ⟨⟨(1, fun _ => 1), Subsingleton.elim _ _⟩⟩
  have hG_gt : 1 < Fintype.card G := by omega
  have hGA_gt : 1 < Fintype.card (G ⧸ A) := by
    by_contra hle
    have : Subsingleton (G ⧸ A) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hA_top : A = ⊤ := eq_top_iff.mpr fun g _ =>
      (QuotientGroup.eq_one_iff g).mp (Subsingleton.elim _ _)
    have hcomm : ∀ x y : G, x * y = y * x := fun x y => by
      have hx : x ∈ A := hA_top ▸ Subgroup.mem_top x
      have hy : y ∈ A := hA_top ▸ Subgroup.mem_top y
      exact congrArg Subtype.val (mul_comm (⟨x, hx⟩ : A) ⟨y, hy⟩)
    have hA_bot : A = ⊥ := eq_bot_iff.mpr (Subgroup.commutator_le.mpr fun x _ y _ => by
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]; exact hcomm x y)
    have hcard1 : Fintype.card G = 1 := by
      rw [← Nat.card_eq_fintype_card, ← Subgroup.card_top, ← hA_top, hA_bot, Subgroup.card_bot]
    omega
  -- Pick `H ≤ G` with `A ≤ H`, `[H : A] = p`, `[H, H] ≤ D`, and `∀ x ∈ H, x ^ W.n ∈ A`.
  have hGA_P : IsPGroup p (G ⧸ A) := hP.to_quotient A
  have hex_c : ∃ c : G ⧸ A, orderOf c = p := by
    have hex1 : ∃ x : G ⧸ A, x ≠ 1 := by
      by_contra hall; push Not at hall
      have : Subsingleton (G ⧸ A) := ⟨fun a b => by rw [hall a, hall b]⟩
      have := Fintype.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton (G ⧸ A))
      omega
    obtain ⟨x, hx⟩ := hex1
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hGA_P
    obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow hp).mp (hk ▸ orderOf_dvd_natCard x)
    have he1 : 1 ≤ e := by
      by_contra hlt; have he0 : e = 0 := by omega
      rw [he0, pow_zero] at he; exact hx (orderOf_eq_one_iff.mp he)
    refine ⟨x ^ (p ^ (e - 1)), ?_⟩
    rw [orderOf_pow' x (pow_ne_zero _ hp.ne_zero), he,
      Nat.gcd_eq_right (pow_dvd_pow p (by omega : e - 1 ≤ e)),
      Nat.pow_div (by omega : e - 1 ≤ e) hp.pos, show e - (e - 1) = 1 by omega, pow_one]
  obtain ⟨c, hc_ord⟩ := hex_c
  let C : Subgroup (G ⧸ A) := Subgroup.zpowers c
  let H : Subgroup G := C.comap (QuotientGroup.mk' A)
  have hcardH : Nat.card H = p * Nat.card A := by
    let φH : H →* C := ((QuotientGroup.mk' A).comp H.subtype).codRestrict C fun x => x.2
    have hsurj : Function.Surjective φH := fun y => by
      obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective A y.1
      exact ⟨⟨g, show QuotientGroup.mk' A g ∈ C by rw [hg]; exact y.2⟩, Subtype.ext hg⟩
    have hker : Nat.card φH.ker = Nat.card A :=
      Nat.card_congr
        { toFun := fun x => ⟨x.1.1, (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val x.2)⟩
          invFun := fun a => ⟨⟨a.1, by
              have ha1 : QuotientGroup.mk' A a.1 = 1 := (QuotientGroup.eq_one_iff a.1).mpr a.2
              change QuotientGroup.mk' A a.1 ∈ C
              rw [ha1]; exact one_mem C⟩,
            Subtype.ext ((QuotientGroup.eq_one_iff a.1).mpr a.2)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φH hsurj).toEquiv
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup φH.ker, hq, hker, Nat.card_zpowers,
      hc_ord]
  have hH_zpow_mem : ∀ x : H, x.1 ^ W.n ∈ A := fun x => by
    obtain ⟨k, hk⟩ := hpn
    have hcp : (QuotientGroup.mk' A x.1) ^ p = 1 := by
      obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp x.2
      rw [← ht, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hc_ord,
        pow_orderOf_eq_one, one_zpow]
    refine (QuotientGroup.eq_one_iff _).mp ?_
    change QuotientGroup.mk' A (x.1 ^ W.n) = 1
    rw [hk, zpow_mul, show x.1 ^ (p : ℤ) = x.1 ^ (p : ℕ) from zpow_natCast x.1 p, map_zpow,
      map_pow, hcp, one_zpow]
  have hH_brD : ∀ x y : H, ⁅x.1, y.1⁆ ∈ D := fun x y => by
    obtain ⟨g0, hg0⟩ := QuotientGroup.mk'_surjective A c
    obtain ⟨tx, htx⟩ := Subgroup.mem_zpowers_iff.mp x.2
    obtain ⟨ty, hty⟩ := Subgroup.mem_zpowers_iff.mp y.2
    have hax : (g0 ^ tx)⁻¹ * x.1 ∈ A := (QuotientGroup.eq_one_iff _).mp (by
      change QuotientGroup.mk' A ((g0 ^ tx)⁻¹ * x.1) = 1
      rw [map_mul, map_inv, map_zpow, hg0, htx, inv_mul_cancel])
    have hay : (g0 ^ ty)⁻¹ * y.1 ∈ A := (QuotientGroup.eq_one_iff _).mp (by
      change QuotientGroup.mk' A ((g0 ^ ty)⁻¹ * y.1) = 1
      rw [map_mul, map_inv, map_zpow, hg0, hty, inv_mul_cancel])
    have hx_eq : x.1 = g0 ^ tx * ((g0 ^ tx)⁻¹ * x.1) := (mul_inv_cancel_left _ _).symm
    have hy_eq : y.1 = g0 ^ ty * ((g0 ^ ty)⁻¹ * y.1) := (mul_inv_cancel_left _ _).symm
    have h1 : pairOf (g0 ^ tx * ((g0 ^ tx)⁻¹ * x.1)) (g0 ^ ty * ((g0 ^ ty)⁻¹ * y.1)) =
        pairOf (g0 ^ tx) (g0 ^ ty) * pairOf (g0 ^ tx) ((g0 ^ ty)⁻¹ * y.1) *
          (pairOf ((g0 ^ tx)⁻¹ * x.1) (g0 ^ ty) *
            pairOf ((g0 ^ tx)⁻¹ * x.1) ((g0 ^ ty)⁻¹ * y.1)) := by
      rw [pairOf_mul_commutator_left h3 _ hax, pairOf_mul_commutator_right h3 _ _ hay,
        pairOf_mul_commutator_right h3 _ _ hay]
    have hself : pairOf (g0 ^ tx) (g0 ^ ty) = 1 := Subtype.ext (by
      rw [coe_pairOf, Subgroup.coe_one, commutatorElement_eq_one_iff_mul_comm]
      exact ((Commute.refl g0).zpow_left tx).zpow_right ty)
    have hm1 : (pairOf (g0 ^ tx) ((g0 ^ ty)⁻¹ * y.1) : G) ∈ D :=
      bracket_commutator_mem_thirdLayer _ hay
    have hm2 : (pairOf ((g0 ^ tx)⁻¹ * x.1) (g0 ^ ty) : G) ∈ D := by
      rw [coe_pairOf, ← commutatorElement_inv]
      exact inv_mem (bracket_commutator_mem_thirdLayer _ hax)
    have hm3 : (pairOf ((g0 ^ tx)⁻¹ * x.1) ((g0 ^ ty)⁻¹ * y.1) : G) ∈ D :=
      bracket_commutator_mem_thirdLayer _ hay
    have hcoe := congrArg Subtype.val h1
    rw [hself, one_mul, coe_pairOf] at hcoe
    rw [hx_eq, hy_eq, hcoe]
    exact mul_mem hm1 (mul_mem hm2 hm3)
  have hD_eq : ∀ a b : A, QuotientGroup.mk' (derivedThirdLayer G) a =
      QuotientGroup.mk' (derivedThirdLayer G) b ↔
      QuotientGroup.mk' D (a : G) = QuotientGroup.mk' D (b : G) := fun a b => by
    change QuotientGroup.mk a = QuotientGroup.mk b ↔
      QuotientGroup.mk (a : G) = QuotientGroup.mk (b : G)
    rw [QuotientGroup.eq_iff_div_mem, QuotientGroup.eq_iff_div_mem]
    rfl
  have hD_one : ∀ a : A, QuotientGroup.mk' (derivedThirdLayer G) a = 1 ↔ (a : G) ∈ D := fun a =>
    QuotientGroup.eq_one_iff a
  let powH : H →* Wg :=
    { toFun := fun x => QuotientGroup.mk' (derivedThirdLayer G) ⟨x.1 ^ W.n, hH_zpow_mem x⟩
      map_one' := by
        have h1 : (⟨((1 : H) : G) ^ W.n, hH_zpow_mem 1⟩ : A) = 1 :=
          Subtype.ext (by change (1 : G) ^ W.n = 1; exact one_zpow W.n)
        rw [h1, map_one]
      map_mul' := fun x y => by
        rw [← map_mul, hD_eq]
        change QuotientGroup.mk' D ((x.1 * y.1) ^ W.n) =
          QuotientGroup.mk' D (x.1 ^ W.n * y.1 ^ W.n)
        rw [zpow_mul_mod_thirdLayer h3 x.1 y.1 W.n, map_mul, map_zpow]
        have hbr1 : QuotientGroup.mk' D ⁅y.1, x.1⁆ = 1 :=
          (QuotientGroup.eq_one_iff _).mpr (hH_brD y x)
        rw [hbr1, one_zpow, mul_one] }
  have hcard_Wg : Nat.card D * Nat.card Wg = Nat.card A := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (derivedThirdLayer G)
    have h2 : Nat.card (derivedThirdLayer G) = Nat.card D :=
      Nat.card_congr
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun d => ⟨⟨d.1, thirdLayer_le_commutator d.2⟩, d.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [h2, mul_comm] at h1
    exact h1.symm
  let U_idx := {i : Fin m // ¬ (i.val < 2 * q ∧ i.val % 2 = 1)}
  let merge : (U_idx → G) → (Fin q → G) → (Fin m → G) := fun u v i =>
    if h : i.val < 2 * q ∧ i.val % 2 = 1 then v ⟨i.val / 2, by omega⟩ else u ⟨i, h⟩
  let splitY : (Fin m → G) ≃ (U_idx → G) × (Fin q → G) :=
    { toFun := fun y => (fun i => y i.1, fun k => y ⟨2 * k.val + 1, by omega⟩)
      invFun := fun p => merge p.1 p.2
      left_inv := fun y => funext fun i => by
        dsimp only [merge]
        by_cases h : i.val < 2 * q ∧ i.val % 2 = 1
        · rw [dite_eq_left h]; exact congrArg y (Fin.ext (by dsimp only; omega))
        · rw [dite_eq_right h]
      right_inv := fun ⟨u, v⟩ => Prod.ext (funext fun i => dite_eq_right i.2) (funext fun i => by
        have hcond : (2 * i.val + 1) < 2 * q ∧ (2 * i.val + 1) % 2 = 1 := by omega
        exact (dite_eq_left hcond).trans (congrArg v (Fin.ext (by dsimp only; omega)))) }
  let evenU : Fin q → U_idx := fun k => ⟨⟨2 * k.val, by omega⟩, fun h => by
    have := h.2; dsimp at this; omega⟩
  have hmerge_even : ∀ (u : U_idx → G) (v : Fin q → G) (k : Fin q),
      merge u v ⟨2 * k.val, by omega⟩ = u (evenU k) := fun u v k => dite_eq_right (evenU k).2
  have hmerge_odd : ∀ (u : U_idx → G) (v : Fin q → G) (k : Fin q),
      merge u v ⟨2 * k.val + 1, by omega⟩ = v k := fun u v k => by
    have hcond : (2 * k.val + 1) < 2 * q ∧ (2 * k.val + 1) % 2 = 1 := by omega
    exact (dite_eq_left hcond).trans (congrArg v (Fin.ext (by dsimp only; omega)))
  have hb_prod_indep : ∀ (x : G) (u : U_idx → G) (v : Fin q → G),
      (∏ i : Fin m, pairOf x (merge u v i) ^ W.b i) =
      ∏ i : U_idx, pairOf x (u i) ^ W.b i.1 := fun x u v => by
    have hpart : (∏ i : Fin m, pairOf x (merge u v i) ^ W.b i) =
        (∏ i ∈ Finset.univ.filter (fun i : Fin m => ¬ (i.val < 2 * q ∧ i.val % 2 = 1)),
          pairOf x (merge u v i) ^ W.b i) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val < 2 * q ∧ i.val % 2 = 1),
          pairOf x (merge u v i) ^ W.b i) :=
      ((mul_comm _ _).trans (Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun i : Fin m => i.val < 2 * q ∧ i.val % 2 = 1) _)).symm
    rw [hpart]
    have hone : (∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val < 2 * q ∧ i.val % 2 = 1),
        pairOf x (merge u v i) ^ W.b i) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hcond := (Finset.mem_filter.mp hi).2
      have hk := hsmith.2.2.2 ⟨i.val / 2, by omega⟩
      have hi_eq : (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
      rw [hi_eq] at hk; rw [hk, zpow_zero]
    rw [hone, mul_one]
    refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun i _ => ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
      (fun i hi => by simp [merge, (Finset.mem_filter.mp hi).2])
  let k0 : Fin q := ⟨0, hq_pos⟩
  let idx0 : U_idx := evenU k0
  have hper_u : ∀ u : U_idx → G, (rightBracketHom h3 (u idx0)).range = ⊤ →
      p * Fintype.card G ^ q ≤
        (Finset.univ.filter fun xv : H × (Fin q → G) =>
          W.eval h3 xv.1.1 (merge u xv.2) = 1).card := by
    intro u hu_good
    let φ : H × (Fin q → G) →* Wg :=
      { toFun := fun xv =>
          powH xv.1 *
          (∏ i : U_idx,
            pairW h3 (QuotientGroup.mk' A xv.1.1) (QuotientGroup.mk' A (u i)) ^ W.b i.1) *
          ∏ k : Fin q,
            pairW h3 (QuotientGroup.mk' A (u (evenU k))) (QuotientGroup.mk' A (xv.2 k)) ^ diag k
        map_one' := by
          simp only [Prod.fst_one, Prod.snd_one, Subgroup.coe_one, Pi.one_apply, map_one,
            MonoidHom.one_apply, one_zpow, Finset.prod_const_one, one_mul]
        map_mul' := fun xv yw => by
          dsimp only
          have h1 : (∏ i : U_idx,
              pairW h3 (QuotientGroup.mk' A (xv.1.1 * yw.1.1))
                (QuotientGroup.mk' A (u i)) ^ W.b i.1) =
            (∏ i : U_idx,
              pairW h3 (QuotientGroup.mk' A xv.1.1) (QuotientGroup.mk' A (u i)) ^ W.b i.1) *
            (∏ i : U_idx,
              pairW h3 (QuotientGroup.mk' A yw.1.1) (QuotientGroup.mk' A (u i)) ^ W.b i.1) := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun i _ => by
              rw [map_mul, map_mul (pairW h3), MonoidHom.mul_apply, mul_zpow]
          have h2 : (∏ k : Fin q, pairW h3 (QuotientGroup.mk' A (u (evenU k)))
              (QuotientGroup.mk' A (xv.2 k * yw.2 k)) ^ diag k) =
            (∏ k : Fin q, pairW h3 (QuotientGroup.mk' A (u (evenU k)))
              (QuotientGroup.mk' A (xv.2 k)) ^ diag k) *
            (∏ k : Fin q, pairW h3 (QuotientGroup.mk' A (u (evenU k)))
              (QuotientGroup.mk' A (yw.2 k)) ^ diag k) := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun k _ => by rw [map_mul, map_mul, mul_zpow]
          simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, Pi.mul_apply]
          rw [map_mul powH, h1, h2]
          ac_rfl }
    have hval : ∀ (x : H) (v : Fin q → G),
        W.eval h3 x.1 (merge u v) ∈ D ↔ φ (x, v) = 1 := by
      intro x v
      have hWeval_A : W.eval h3 x.1 (merge u v) ∈ A := by
        unfold WordForm.eval; exact mul_mem (hH_zpow_mem x) (Subtype.property _)
      have h1 : (⟨W.eval h3 x.1 (merge u v), hWeval_A⟩ : A) =
          ⟨x.1 ^ W.n, hH_zpow_mem x⟩ *
            ((∏ i : U_idx, pairOf x.1 (u i) ^ W.b i.1) *
             (∏ k : Fin q, pairOf (u (evenU k)) (v k) ^ diag k) *
             (∏ r : Fin (m + 1) × Fin (m + 1) × Fin (m + 1),
               tripleOf ((Fin.cons x.1 (merge u v) : Fin (m + 1) → G) r.1)
                 ((Fin.cons x.1 (merge u v) : Fin (m + 1) → G) r.2.1)
                 ((Fin.cons x.1 (merge u v) : Fin (m + 1) → G) r.2.2) ^ W.c r)) := by
        apply Subtype.ext
        change W.eval h3 x.1 (merge u v) = _
        unfold WordForm.eval
        rw [hb_prod_indep, smith_pair_prod hsmith _ h3]
        simp_rw [hmerge_even, hmerge_odd]
        rfl
      have hWeval_mk : QuotientGroup.mk' (derivedThirdLayer G)
            ⟨W.eval h3 x.1 (merge u v), hWeval_A⟩ = φ (x, v) := by
        rw [h1, map_mul, map_mul, map_mul]
        have htri1 : QuotientGroup.mk' (derivedThirdLayer G)
            (∏ r : Fin (m + 1) × Fin (m + 1) × Fin (m + 1),
              tripleOf ((Fin.cons x.1 (merge u v) : Fin (m + 1) → G) r.1)
                ((Fin.cons x.1 (merge u v) : Fin (m + 1) → G) r.2.1)
                ((Fin.cons x.1 (merge u v) : Fin (m + 1) → G) r.2.2) ^ W.c r) = 1 := by
          rw [map_prod]
          refine Finset.prod_eq_one fun r _ =>
            (QuotientGroup.eq_one_iff _).mpr (zpow_mem
              (Subgroup.commutator_mem_commutator (bracket_mem _ _) (Subgroup.mem_top _)) _)
        have hb_mk : QuotientGroup.mk' (derivedThirdLayer G)
              (∏ i : U_idx, pairOf x.1 (u i) ^ W.b i.1) =
            ∏ i : U_idx,
              pairW h3 (QuotientGroup.mk' A x.1) (QuotientGroup.mk' A (u i)) ^ W.b i.1 := by
          rw [map_prod]
          exact Finset.prod_congr rfl fun i _ => by rw [map_zpow, ← pairW_mk h3]
        have hp_mk : QuotientGroup.mk' (derivedThirdLayer G)
              (∏ k : Fin q, pairOf (u (evenU k)) (v k) ^ diag k) =
            ∏ k : Fin q,
              pairW h3 (QuotientGroup.mk' A (u (evenU k)))
                (QuotientGroup.mk' A (v k)) ^ diag k := by
          rw [map_prod]
          exact Finset.prod_congr rfl fun k _ => by rw [map_zpow, ← pairW_mk h3]
        rw [htri1, mul_one, hb_mk, hp_mk]
        dsimp only [φ, powH, MonoidHom.coe_mk, OneHom.coe_mk]
        ac_rfl
      rw [← hD_one ⟨W.eval h3 x.1 (merge u v), hWeval_A⟩, hWeval_mk]
    set S := Finset.univ.filter fun xv : H × (Fin q → G) => W.eval h3 xv.1.1 (merge u xv.2) ∈ D
    have hS_eq : S.card = Nat.card φ.ker := by
      rw [← Fintype.card_subtype, Nat.card_eq_fintype_card]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun xv => hval xv.1 xv.2)
    have hS_ge : Nat.card H * Fintype.card G ^ q ≤ Nat.card Wg * S.card := by
      rw [hS_eq]
      have hlag : Nat.card (H × (Fin q → G)) = Nat.card φ.range * Nat.card φ.ker := by
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
        have h2 : Nat.card ((H × (Fin q → G)) ⧸ φ.ker) = Nat.card φ.range :=
          Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
        rw [h2] at h1; exact h1
      have hdom : Nat.card (H × (Fin q → G)) = Nat.card H * Fintype.card G ^ q := by
        rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin q → G), Fintype.card_fun,
          Fintype.card_fin]
      rw [← hdom, hlag]
      exact Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective _ φ.range.subtype_injective)
    let u0 : G := u idx0
    let shift : (H × (Fin q → G)) → A → (H × (Fin q → G)) := fun xv a =>
      (xv.1, Function.update xv.2 k0 (xv.2 k0 * a.1))
    let Lhom : A →* G := (D.subtype.comp (rightBracketHom h3 u0)).comp (zpowGroupHom (diag k0))
    have hbij : ∀ a : A, Function.Bijective (fun xv => shift xv a) := fun a =>
      Function.bijective_iff_has_inverse.mpr ⟨fun xv => shift xv a⁻¹,
        fun ⟨x, v⟩ => Prod.ext rfl (funext fun k => by
          dsimp only [shift]; by_cases hk : k = k0 <;> simp [hk]),
        fun ⟨x, v⟩ => Prod.ext rfl (funext fun k => by
          dsimp only [shift]; by_cases hk : k = k0 <;> simp [hk])⟩
    have hshift_eval : ∀ (xv : H × (Fin q → G)) (a : A),
        W.eval h3 (shift xv a).1.1 (merge u (shift xv a).2) =
          W.eval h3 xv.1.1 (merge u xv.2) * Lhom a := fun ⟨x, v⟩ a =>
      eval_shift_first_partner h3 hsmith hq_pos x.1 u v a
    have hLrange : Lhom.range = D :=
      range_rightBracketHom_zpow_eq_thirdLayer h3 hP hu_good hunit
    have hshift_bound := card_filter_le_mul_card_zeros_of_shift
      (F := fun xv : H × (Fin q → G) => W.eval h3 xv.1.1 (merge u xv.2))
      (shift := shift) (L := fun _ => Lhom) (S := S) (M := D)
      hbij hshift_eval (fun xv hxv => ⟨by
        rw [hLrange]; exact (Finset.mem_filter.mp hxv).2, hLrange.le⟩)
    have hmul : Nat.card A * (p * Fintype.card G ^ q) ≤
        Nat.card A * (Finset.univ.filter fun xv : H × (Fin q → G) =>
          W.eval h3 xv.1.1 (merge u xv.2) = 1).card := by
      calc Nat.card A * (p * Fintype.card G ^ q)
          = Nat.card H * Fintype.card G ^ q := by rw [hcardH]; ring
        _ ≤ Nat.card Wg * S.card := hS_ge
        _ ≤ Nat.card Wg * (Nat.card D * (Finset.univ.filter fun xv : H × (Fin q → G) =>
              W.eval h3 xv.1.1 (merge u xv.2) = 1).card) := Nat.mul_le_mul_left _ hshift_bound
        _ = Nat.card A * (Finset.univ.filter fun xv : H × (Fin q → G) =>
              W.eval h3 xv.1.1 (merge u xv.2) = 1).card := by
              rw [← mul_assoc, mul_comm (Nat.card Wg), hcard_Wg]
    exact Nat.le_of_mul_le_mul_left hmul Nat.card_pos
  -- Sum over all good `u : U_idx → G`.
  let GoodU : Finset (U_idx → G) :=
    Finset.univ.filter fun u : U_idx → G => (rightBracketHom h3 (u idx0)).range = ⊤
  have hcard_Uidx : Fintype.card U_idx = m - q := by
    have h1 : Fintype.card (Fin m → G) = Fintype.card (U_idx → G) * Fintype.card (Fin q → G) := by
      rw [← Fintype.card_prod]; exact Fintype.card_congr splitY
    simp only [Fintype.card_fun, Fintype.card_fin] at h1
    rw [← pow_add] at h1
    have hsum : Fintype.card U_idx + q = m := (Nat.pow_right_injective hG_gt) h1.symm
    omega
  have hGoodU_ge : Fintype.card G ^ (m - q) ≤ p * GoodU.card := by
    let eU : (U_idx → G) ≃ G × ({i : U_idx // i ≠ idx0} → G) :=
      { toFun := fun u => (u idx0, fun i => u i.1)
        invFun := fun p i => if h : i = idx0 then p.1 else p.2 ⟨i, h⟩
        left_inv := fun u => funext fun i => by by_cases h : i = idx0 <;> simp [h]
        right_inv := fun ⟨g, r⟩ => Prod.ext (by simp) (funext fun i => by simp [i.2]) }
    have hcard_rest : Fintype.card {i : U_idx // i ≠ idx0} = m - q - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard_Uidx]
    have hGoodU_prod : GoodU.card =
        (Finset.univ.filter fun g : G => (rightBracketHom h3 g).range = ⊤).card *
          Fintype.card G ^ (m - q - 1) := by
      have hbij : GoodU.card =
          ((Finset.univ.filter fun g : G => (rightBracketHom h3 g).range = ⊤) ×ˢ
            (Finset.univ : Finset ({i : U_idx // i ≠ idx0} → G))).card := by
        refine Finset.card_bij (fun u _ => eU u)
          (fun u hu => Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => eU.injective h)
          (fun p hp => ⟨eU.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
            simpa [eU] using h1⟩, eU.apply_symm_apply p⟩)
      rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, hcard_rest]
    rw [hGoodU_prod, ← mul_assoc]
    have hgood0 : Fintype.card G ≤
        p * (Finset.univ.filter fun g : G => (rightBracketHom h3 g).range = ⊤).card := by
      rw [← Nat.card_eq_fintype_card, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact hgood_dens
    calc Fintype.card G ^ (m - q)
        = Fintype.card G * Fintype.card G ^ (m - q - 1) := by
            rw [← pow_succ', show m - q - 1 + 1 = m - q by omega]
      _ ≤ (p * (Finset.univ.filter fun g : G => (rightBracketHom h3 g).range = ⊤).card) *
            Fintype.card G ^ (m - q - 1) := Nat.mul_le_mul_right _ hgood0
  unfold FibreBoundWF
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsum_le : (∑ u ∈ GoodU,
      (Finset.univ.filter fun xv : H × (Fin q → G) =>
        W.eval h3 xv.1.1 (merge u xv.2) = 1).card) ≤
      (Finset.univ.filter fun p : G × (Fin m → G) => W.eval h3 p.1 p.2 = 1).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun s => (s.2.1.1, merge s.1 s.2.2)) ?_ ?_
    · rintro ⟨u, ⟨x, v⟩⟩ hs
      have hmem := (Finset.mem_sigma.mp (Finset.mem_coe.mp hs)).2
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem).2⟩)
    · rintro ⟨u₁, ⟨x₁, v₁⟩⟩ _ ⟨u₂, ⟨x₂, v₂⟩⟩ _ heq
      have hx : x₁ = x₂ := Subtype.ext (congrArg Prod.fst heq)
      have hm : merge u₁ v₁ = merge u₂ v₂ := congrArg Prod.snd heq
      have huv : (u₁, v₁) = (u₂, v₂) := by
        have h := congrArg splitY hm
        exact (splitY.right_inv (u₁, v₁)).symm.trans (h.trans (splitY.right_inv (u₂, v₂)))
      have hu : u₁ = u₂ := congrArg Prod.fst huv
      have hv : v₁ = v₂ := congrArg Prod.snd huv
      subst hu hx hv; rfl
  have hlow : GoodU.card * (p * Fintype.card G ^ q) ≤
      ∑ u ∈ GoodU, (Finset.univ.filter fun xv : H × (Fin q → G) =>
        W.eval h3 xv.1.1 (merge u xv.2) = 1).card := by
    calc GoodU.card * (p * Fintype.card G ^ q)
        = ∑ _u ∈ GoodU, (p * Fintype.card G ^ q) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun u hu => hper_u u (Finset.mem_filter.mp hu).2
  calc Fintype.card G ^ m
      = Fintype.card G ^ (m - q) * Fintype.card G ^ q := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
    _ ≤ (p * GoodU.card) * Fintype.card G ^ q := Nat.mul_le_mul_right _ hGoodU_ge
    _ = GoodU.card * (p * Fintype.card G ^ q) := by ring
    _ ≤ _ := hlow.trans hsum_le

end OddUnitPair

/-! ### 3. Section 25.2: binary quadratic partner-image count (`p = 2`) -/

section BinaryUnitPair

/-- For a quadratic map `q : V → R` into a finite 2-group `R` on an elementary abelian 2-group
`V` of dimension `≥ 3` (`|V| ≥ 8`) with `q(1) = 1` and bihomomorphism polar `B`,
`4 ≤ |R| * #{v ∈ V | q v = 1}`. -/
theorem four_le_card_mul_zeros_binary_quad {V R : Type*} [CommGroup V] [CommGroup R]
    [Finite V] [Finite R] (hV2 : ∀ v : V, v ^ 2 = 1) (hV8 : 8 ≤ Nat.card V)
    (hRP : IsPGroup 2 R) (q : V → R) (B : V →* V →* R)
    (hq1 : q 1 = 1) (hpolar : ∀ x y : V, q (x * y) = q x * q y * B x y) :
    4 ≤ Nat.card R * Nat.card {v : V // q v = 1} := by
  classical
  have hM1 : 1 ≤ Nat.card {v : V // q v = 1} :=
    Nat.card_pos_iff.mpr ⟨⟨1, hq1⟩, inferInstance⟩
  obtain ⟨e, he⟩ := IsPGroup.iff_card.mp hRP
  by_cases he2 : 2 ≤ e
  · have hR4 : 4 ≤ Nat.card R := by
      rw [he]; exact (by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) he2)
    exact hR4.trans (Nat.le_mul_of_pos_right _ hM1)
  · by_cases he0 : e = 0
    · have hR1 : Nat.card R = 1 := by rw [he, he0, pow_zero]
      have hsub : Subsingleton R := (Nat.card_eq_one_iff_unique.mp hR1).1
      have hM_eq : Nat.card {v : V // q v = 1} = Nat.card V :=
        Nat.card_congr (Equiv.subtypeUnivEquiv fun v => Subsingleton.elim (q v) 1)
      rw [hR1, one_mul, hM_eq]
      omega
    · have he1 : e = 1 := by omega
      have hR2 : Nat.card R = 2 := by rw [he, he1, pow_one]
      have hRsq : ∀ r : R, r * r = 1 := fun r => by
        rw [← sq, ← hR2]; exact pow_card_eq_one'
      -- Since `V` is an `𝔽_2`-vector space with `|V| ≥ 8`, `finrank ≥ 3`.
      let : Module (ZMod 2) (Additive V) := AddCommGroup.zmodModule (n := 2) fun x =>
        congrArg Additive.ofMul (hV2 x.toMul)
      have : Finite (Additive V) := ‹Finite V›
      have hV_fin : Nat.card V = 2 ^ Module.finrank (ZMod 2) (Additive V) := by
        have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Additive V)
        rwa [Nat.card_zmod] at h
      have hd3 : 3 ≤ Module.finrank (ZMod 2) (Additive V) := by
        by_contra hlt
        have hd2 : Module.finrank (ZMod 2) (Additive V) ≤ 2 := by omega
        have hle4 : Nat.card V ≤ 4 := by
          rw [hV_fin]
          exact (Nat.pow_le_pow_right (by norm_num) hd2).trans (by norm_num)
        omega
      let b := Module.finBasis (ZMod 2) (Additive V)
      let a : V := (b ⟨0, by omega⟩).toMul
      let c : V := (b ⟨1, by omega⟩).toMul
      let d : V := (b ⟨2, by omega⟩).toMul
      have hne1 : ∀ (x₀ x₁ x₂ : ZMod 2), (x₀ ≠ 0 ∨ x₁ ≠ 0 ∨ x₂ ≠ 0) →
          a ^ x₀.val * c ^ x₁.val * d ^ x₂.val ≠ 1 := fun x₀ x₁ x₂ hnz h1 => by
        have hsum : x₀ • b ⟨0, by omega⟩ + x₁ • b ⟨1, by omega⟩ + x₂ • b ⟨2, by omega⟩ = 0 := by
          have hadd := congrArg Additive.ofMul h1
          have hpow_smul : ∀ (z : ZMod 2) (i : Fin (Module.finrank (ZMod 2) (Additive V))),
              Additive.ofMul ((b i).toMul ^ z.val) = z • b i := fun z i => by
            rw [ofMul_pow, ← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_zmod_val]; rfl
          rw [ofMul_mul, ofMul_mul, hpow_smul, hpow_smul, hpow_smul] at hadd
          exact hadd
        have hrep : ∀ i : Fin 3, (b.repr (x₀ • b ⟨0, by omega⟩ + x₁ • b ⟨1, by omega⟩ +
            x₂ • b ⟨2, by omega⟩)) ⟨i.val, by omega⟩ = 0 := fun i => by rw [hsum, map_zero]; rfl
        have h0 : x₀ = 0 := by
          have := hrep 0
          simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_apply] at this
          simpa using this
        have h1' : x₁ = 0 := by
          have := hrep 1
          simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_apply] at this
          simpa using this
        have h2 : x₂ = 0 := by
          have := hrep 2
          simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_apply] at this
          simpa using this
        rcases hnz with h | h | h <;> exact h (by assumption)
      -- At least one of the 7 nonzero points `{a, c, d, a*c, a*d, c*d, a*c*d}` satisfies `q = 1`.
      have hex_nz : ∃ v : V, v ≠ 1 ∧ q v = 1 := by
        by_contra hall
        push Not at hall
        have hu : ∀ r₁ r₂ : R, r₁ ≠ 1 → r₂ ≠ 1 → r₁ = r₂ := by
          have := Fintype.ofFinite R
          have hfin : Fintype.card R = 2 := by rw [← Nat.card_eq_fintype_card]; exact hR2
          intro r₁ r₂ hr₁ hr₂
          by_contra hne
          have h3 : ({1, r₁, r₂} : Finset R).card ≤ Fintype.card R := Finset.card_le_univ _
          have hc3 : ({1, r₁, r₂} : Finset R).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_singleton]
            · simp [hne]
            · simp [hr₁.symm, hr₂.symm]
          omega
        have ha1 : a ≠ 1 := by simpa [ZMod.val_one] using hne1 1 0 0 (Or.inl one_ne_zero)
        have hc1 : c ≠ 1 := by simpa [ZMod.val_one] using hne1 0 1 0 (Or.inr (Or.inl one_ne_zero))
        have hd1 : d ≠ 1 := by simpa [ZMod.val_one] using hne1 0 0 1 (Or.inr (Or.inr one_ne_zero))
        have hac1 : a * c ≠ 1 := by simpa [ZMod.val_one] using hne1 1 1 0 (Or.inl one_ne_zero)
        have had1 : a * d ≠ 1 := by simpa [ZMod.val_one] using hne1 1 0 1 (Or.inl one_ne_zero)
        have hcd1 : c * d ≠ 1 := by
          simpa [ZMod.val_one] using hne1 0 1 1 (Or.inr (Or.inl one_ne_zero))
        have hacd1 : a * c * d ≠ 1 := by
          simpa [ZMod.val_one] using hne1 1 1 1 (Or.inl one_ne_zero)
        set t : R := q a
        have ht : t ≠ 1 := hall a ha1
        have hqc : q c = t := hu (q c) t (hall c hc1) ht
        have hqd : q d = t := hu (q d) t (hall d hd1) ht
        have hqac : q (a * c) = t := hu (q (a * c)) t (hall (a * c) hac1) ht
        have hqad : q (a * d) = t := hu (q (a * d)) t (hall (a * d) had1) ht
        have hqcd : q (c * d) = t := hu (q (c * d)) t (hall (c * d) hcd1) ht
        -- Seventh-zero identity in `R`: `q (a * c * d) = 1`.
        have hBad : B a d = t := by
          have h := hpolar a d
          rw [hqad, hqd, hRsq t, one_mul] at h
          exact h.symm
        have hBcd : B c d = t := by
          have h := hpolar c d
          rw [hqcd, hqc, hqd, hRsq t, one_mul] at h
          exact h.symm
        have hqacd : q (a * c * d) = 1 := by
          rw [hpolar (a * c) d, hqac, hqd, hRsq t, one_mul, map_mul B, MonoidHom.mul_apply,
            hBad, hBcd, hRsq t]
        exact hall (a * c * d) hacd1 hqacd
      obtain ⟨v₀, hv₀_ne, hv₀_q⟩ := hex_nz
      have hM2 : 2 ≤ Nat.card {v : V // q v = 1} := by
        have := Fintype.ofFinite {v : V // q v = 1}
        rw [Nat.card_eq_fintype_card]
        have h2 : ({⟨1, hq1⟩, ⟨v₀, hv₀_q⟩} : Finset {v : V // q v = 1}).card ≤
            Fintype.card {v : V // q v = 1} := Finset.card_le_univ _
        have hne_sub : (⟨1, hq1⟩ : {v : V // q v = 1}) ≠ ⟨v₀, hv₀_q⟩ :=
          fun h => hv₀_ne (congrArg Subtype.val h).symm
        rw [Finset.card_pair hne_sub] at h2
        exact h2
      rw [hR2]
      omega

/-- **Section 25.2 (binary unit-pair theorem):** for any finite `2`-group of class `≤ 3` with
`2 ∣ W.n`, `¬ 2 ∣ diag 0`, `8 ≤ |V[2]|`, and `|G| ≤ 4 * #{g | [g, A] = D}`, `FibreBoundWF G h3 W`
holds for every arity `m`. -/
theorem fibreBoundWF_of_unit_pair_two {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup 2 G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {W : WordForm m}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    (h2n : (2 : ℤ) ∣ W.n) (hunit : ¬ (2 : ℤ) ∣ diag ⟨0, hq_pos⟩)
    (hV2_8 : letI := commutatorQuotientCommGroup G
      8 ≤ Nat.card (powMonoidHom 2 : G ⧸ commutator G →* G ⧸ commutator G).ker)
    (hgood_dens : Nat.card G ≤ 4 * Nat.card {g : G // (rightBracketHom h3 g).range = ⊤}) :
    FibreBoundWF G h3 W := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := Fintype.ofFinite G
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (commutator G ⧸ derivedThirdLayer G) := derivedThirdQuotCommGroup h3
  let := thirdLayer_normal h3
  let A := commutator G
  let D := thirdLayer (⊤ : Subgroup G)
  let V := G ⧸ A
  let Wg := commutator G ⧸ derivedThirdLayer G
  let V2 : Subgroup V := (powMonoidHom 2 : V →* V).ker
  let U_idx := {i : Fin m // ¬ (i.val < 2 * q ∧ i.val % 2 = 1)}
  let merge : (U_idx → G) → (Fin q → G) → (Fin m → G) := fun u v i =>
    if h : i.val < 2 * q ∧ i.val % 2 = 1 then v ⟨i.val / 2, by omega⟩ else u ⟨i, h⟩
  let splitY : (Fin m → G) ≃ (U_idx → G) × (Fin q → G) :=
    { toFun := fun y => (fun i => y i.1, fun k => y ⟨2 * k.val + 1, by omega⟩)
      invFun := fun p => merge p.1 p.2
      left_inv := fun y => funext fun i => by
        dsimp only [merge]
        by_cases h : i.val < 2 * q ∧ i.val % 2 = 1
        · rw [dite_eq_left h]; exact congrArg y (Fin.ext (by dsimp only; omega))
        · rw [dite_eq_right h]
      right_inv := fun ⟨u, v⟩ => Prod.ext (funext fun i => dite_eq_right i.2) (funext fun i => by
        have hcond : (2 * i.val + 1) < 2 * q ∧ (2 * i.val + 1) % 2 = 1 := by omega
        exact (dite_eq_left hcond).trans (congrArg v (Fin.ext (by dsimp only; omega)))) }
  let evenU : Fin q → U_idx := fun k => ⟨⟨2 * k.val, by omega⟩, fun h => by
    have := h.2; dsimp at this; omega⟩
  have hmerge_even : ∀ (u : U_idx → G) (v : Fin q → G) (k : Fin q),
      merge u v ⟨2 * k.val, by omega⟩ = u (evenU k) := fun u v k => dite_eq_right (evenU k).2
  have hmerge_odd : ∀ (u : U_idx → G) (v : Fin q → G) (k : Fin q),
      merge u v ⟨2 * k.val + 1, by omega⟩ = v k := fun u v k => by
    have hcond : (2 * k.val + 1) < 2 * q ∧ (2 * k.val + 1) % 2 = 1 := by omega
    exact (dite_eq_left hcond).trans (congrArg v (Fin.ext (by dsimp only; omega)))
  have hb_prod_indep : ∀ (x : G) (u : U_idx → G) (v : Fin q → G),
      (∏ i : Fin m, pairOf x (merge u v i) ^ W.b i) =
      ∏ i : U_idx, pairOf x (u i) ^ W.b i.1 := fun x u v => by
    have hpart : (∏ i : Fin m, pairOf x (merge u v i) ^ W.b i) =
        (∏ i ∈ Finset.univ.filter (fun i : Fin m => ¬ (i.val < 2 * q ∧ i.val % 2 = 1)),
          pairOf x (merge u v i) ^ W.b i) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val < 2 * q ∧ i.val % 2 = 1),
          pairOf x (merge u v i) ^ W.b i) :=
      ((mul_comm _ _).trans (Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun i : Fin m => i.val < 2 * q ∧ i.val % 2 = 1) _)).symm
    rw [hpart]
    have hone : (∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val < 2 * q ∧ i.val % 2 = 1),
        pairOf x (merge u v i) ^ W.b i) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hcond := (Finset.mem_filter.mp hi).2
      have hk := hsmith.2.2.2 ⟨i.val / 2, by omega⟩
      have hi_eq : (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
      rw [hi_eq] at hk; rw [hk, zpow_zero]
    rw [hone, mul_one]
    refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun i _ => ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
      (fun i hi => by simp [merge, (Finset.mem_filter.mp hi).2])
  have hG_gt : 1 < Fintype.card G := by
    have h8 : 8 ≤ Nat.card V2 := hV2_8
    have hle : Nat.card V2 ≤ Fintype.card G := by
      rw [← Nat.card_eq_fintype_card]
      exact (Nat.card_le_card_of_injective _ V2.subtype_injective).trans
        (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective A))
    omega
  -- Helper: any element `x : G` with `mk_A x ∈ V2` satisfies `x ^ W.n ∈ A`.
  have hx_zpow_A : ∀ x : G, QuotientGroup.mk' A x ∈ V2 → x ^ W.n ∈ A := fun x hx => by
    obtain ⟨k, hk⟩ := h2n
    have hx2 : (QuotientGroup.mk' A x) ^ 2 = 1 := hx
    refine (QuotientGroup.eq_one_iff _).mp ?_
    change QuotientGroup.mk' A (x ^ W.n) = 1
    rw [hk, zpow_mul, show x ^ (2 : ℤ) = x ^ (2 : ℕ) from zpow_natCast x 2, map_zpow, map_pow,
      hx2, one_zpow]
  -- Helper: canonical injection `Wg → G ⧸ D` via `A ⧸ derivedThirdLayer G`.
  have hD_eq : ∀ a b : A, QuotientGroup.mk' (derivedThirdLayer G) a =
      QuotientGroup.mk' (derivedThirdLayer G) b ↔
      QuotientGroup.mk' D (a : G) = QuotientGroup.mk' D (b : G) := fun a b => by
    change QuotientGroup.mk a = QuotientGroup.mk b ↔
      QuotientGroup.mk (a : G) = QuotientGroup.mk (b : G)
    rw [QuotientGroup.eq_iff_div_mem, QuotientGroup.eq_iff_div_mem]
    rfl
  have hD_one : ∀ a : A, QuotientGroup.mk' (derivedThirdLayer G) a = 1 ↔ (a : G) ∈ D := fun a =>
    QuotientGroup.eq_one_iff a
  have hcard_Wg : Nat.card D * Nat.card Wg = Nat.card A := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (derivedThirdLayer G)
    have h2 : Nat.card (derivedThirdLayer G) = Nat.card D :=
      Nat.card_congr
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun d => ⟨⟨d.1, thirdLayer_le_commutator d.2⟩, d.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [h2, mul_comm] at h1
    exact h1.symm
  -- Fix a good `u : U_idx → G` (`[u 0, A] = D`) and show `4 * |G| ^ q` solutions in `G × G ^ q`.
  let k0 : Fin q := ⟨0, hq_pos⟩
  let idx0 : U_idx := evenU k0
  have hper_u : ∀ u : U_idx → G, (rightBracketHom h3 (u idx0)).range = ⊤ →
      4 * Fintype.card G ^ q ≤
        (Finset.univ.filter fun xv : G × (Fin q → G) =>
          W.eval h3 xv.1 (merge u xv.2) = 1).card := by
    intro u hu_good
    -- Homomorphism `ψ : A × (Fin q → G) →* Wg` given by `a ^ W.n` and the pairs `[u_k, v_k] ^ e_k`.
    let ψ : A × (Fin q → G) →* Wg :=
      { toFun := fun av =>
          QuotientGroup.mk' (derivedThirdLayer G) (av.1 ^ W.n) *
          ∏ k : Fin q,
            pairW h3 (QuotientGroup.mk' A (u (evenU k))) (QuotientGroup.mk' A (av.2 k)) ^ diag k
        map_one' := by
          simp only [Prod.fst_one, one_zpow, map_one, one_mul, Prod.snd_one]
          exact Finset.prod_eq_one fun k _ => by
            change pairW h3 _ (QuotientGroup.mk' A 1) ^ diag k = 1
            rw [map_one, map_one, one_zpow]
        map_mul' := fun av₁ av₂ => by
          dsimp only
          have hpr : (∏ k : Fin q, pairW h3 (QuotientGroup.mk' A (u (evenU k)))
                (QuotientGroup.mk' A (av₁.2 k * av₂.2 k)) ^ diag k) =
              (∏ k : Fin q, pairW h3 (QuotientGroup.mk' A (u (evenU k)))
                (QuotientGroup.mk' A (av₁.2 k)) ^ diag k) *
              (∏ k : Fin q, pairW h3 (QuotientGroup.mk' A (u (evenU k)))
                (QuotientGroup.mk' A (av₂.2 k)) ^ diag k) := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun k _ => by rw [map_mul, map_mul, mul_zpow]
          simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, mul_zpow]
          rw [map_mul (QuotientGroup.mk' (derivedThirdLayer G)), hpr]
          ac_rfl }
    let U_sub : Subgroup Wg := ψ.range
    let R := Wg ⧸ U_sub
    let πR : Wg →* R := QuotientGroup.mk' U_sub
    have hRP : IsPGroup 2 R := ((hP.to_subgroup A).to_quotient _).to_quotient U_sub
    -- Lift map `liftV2 : V2 → G` with `liftV2 1 = 1` and `mk_A (liftV2 v) = v.1`.
    let liftV2 : V2 → G := fun v =>
      if h : v = 1 then 1 else Classical.choose (QuotientGroup.mk'_surjective A v.1)
    have hlift_mk : ∀ v : V2, QuotientGroup.mk' A (liftV2 v) = v.1 := fun v => by
      dsimp only [liftV2]
      split_ifs with h
      · rw [h, map_one]; rfl
      · exact Classical.choose_spec (QuotientGroup.mk'_surjective A v.1)
    have hlift_one : liftV2 1 = 1 := dite_eq_left rfl
    -- Exact mod-`D` value of `W.eval h3 (x * a) (merge u v)` for `mk_A x ∈ V2`.
    have heval_modD : ∀ (x : G) (hx : QuotientGroup.mk' A x ∈ V2) (a : A) (v : Fin q → G),
        W.eval h3 (x * a.1) (merge u v) ∈ D ↔
          (QuotientGroup.mk' (derivedThirdLayer G) ⟨x ^ W.n, hx_zpow_A x hx⟩ *
            ∏ i : U_idx, pairW h3 (QuotientGroup.mk' A x) (QuotientGroup.mk' A (u i)) ^ W.b i.1) *
            ψ (a, v) = 1 := by
      intro x hx a v
      have hxa : QuotientGroup.mk' A (x * a.1) = QuotientGroup.mk' A x := by
        have ha1 : QuotientGroup.mk' A a.1 = 1 := (QuotientGroup.eq_one_iff a.1).mpr a.2
        rw [map_mul, ha1, mul_one]
      have hxan_A : (x * a.1) ^ W.n ∈ A := hx_zpow_A (x * a.1) (hxa.symm ▸ hx)
      have hxan_eq : QuotientGroup.mk' (derivedThirdLayer G) ⟨(x * a.1) ^ W.n, hxan_A⟩ =
          QuotientGroup.mk' (derivedThirdLayer G) ⟨x ^ W.n, hx_zpow_A x hx⟩ *
          QuotientGroup.mk' (derivedThirdLayer G) (a ^ W.n) := by
        rw [← map_mul, hD_eq]
        change QuotientGroup.mk' D ((x * a.1) ^ W.n) =
          QuotientGroup.mk' D (x ^ W.n * (a ^ W.n : A).1)
        rw [zpow_mul_mod_thirdLayer h3 x a.1 W.n, Subgroup.coe_zpow]
        have hbrD : ⁅a.1, x⁆ ∈ D := by
          rw [← commutatorElement_inv]; exact inv_mem (bracket_commutator_mem_thirdLayer x a.2)
        have hbr1 : QuotientGroup.mk' D (⁅a.1, x⁆ ^ choose2 W.n) = 1 := by
          have hbr0 : QuotientGroup.mk' D ⁅a.1, x⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hbrD
          rw [map_zpow, hbr0, one_zpow]
        rw [map_mul, hbr1, mul_one]
      have hWeval_A : W.eval h3 (x * a.1) (merge u v) ∈ A := by
        unfold WordForm.eval; exact mul_mem hxan_A (Subtype.property _)
      have hWeval_mk : QuotientGroup.mk' (derivedThirdLayer G)
            ⟨W.eval h3 (x * a.1) (merge u v), hWeval_A⟩ =
          (QuotientGroup.mk' (derivedThirdLayer G) ⟨x ^ W.n, hx_zpow_A x hx⟩ *
            ∏ i : U_idx, pairW h3 (QuotientGroup.mk' A x) (QuotientGroup.mk' A (u i)) ^ W.b i.1) *
            ψ (a, v) := by
        have h1 : (⟨W.eval h3 (x * a.1) (merge u v), hWeval_A⟩ : A) =
            ⟨(x * a.1) ^ W.n, hxan_A⟩ *
              ((∏ i : U_idx, pairOf (x * a.1) (u i) ^ W.b i.1) *
               (∏ k : Fin q, pairOf (u (evenU k)) (v k) ^ diag k) *
               (∏ r : Fin (m + 1) × Fin (m + 1) × Fin (m + 1),
                 tripleOf ((Fin.cons (x * a.1) (merge u v) : Fin (m + 1) → G) r.1)
                   ((Fin.cons (x * a.1) (merge u v) : Fin (m + 1) → G) r.2.1)
                   ((Fin.cons (x * a.1) (merge u v) : Fin (m + 1) → G) r.2.2) ^ W.c r)) := by
          apply Subtype.ext
          change W.eval h3 (x * a.1) (merge u v) = _
          unfold WordForm.eval
          rw [hb_prod_indep, smith_pair_prod hsmith _ h3]
          simp_rw [hmerge_even, hmerge_odd]
          rfl
        rw [h1, map_mul, map_mul, map_mul, hxan_eq]
        have htri1 : QuotientGroup.mk' (derivedThirdLayer G)
            (∏ r : Fin (m + 1) × Fin (m + 1) × Fin (m + 1),
              tripleOf ((Fin.cons (x * a.1) (merge u v) : Fin (m + 1) → G) r.1)
                ((Fin.cons (x * a.1) (merge u v) : Fin (m + 1) → G) r.2.1)
                ((Fin.cons (x * a.1) (merge u v) : Fin (m + 1) → G) r.2.2) ^ W.c r) = 1 := by
          rw [map_prod]
          refine Finset.prod_eq_one fun r _ =>
            (QuotientGroup.eq_one_iff _).mpr (zpow_mem
              (Subgroup.commutator_mem_commutator (bracket_mem _ _) (Subgroup.mem_top _)) _)
        have hb_mk : QuotientGroup.mk' (derivedThirdLayer G)
              (∏ i : U_idx, pairOf (x * a.1) (u i) ^ W.b i.1) =
            ∏ i : U_idx,
              pairW h3 (QuotientGroup.mk' A x) (QuotientGroup.mk' A (u i)) ^ W.b i.1 := by
          rw [map_prod]
          refine Finset.prod_congr rfl fun i _ => by
            rw [map_zpow, ← pairW_mk h3, hxa]
        have hp_mk : QuotientGroup.mk' (derivedThirdLayer G)
              (∏ k : Fin q, pairOf (u (evenU k)) (v k) ^ diag k) =
            ∏ k : Fin q,
              pairW h3 (QuotientGroup.mk' A (u (evenU k)))
                (QuotientGroup.mk' A (v k)) ^ diag k := by
          rw [map_prod]
          refine Finset.prod_congr rfl fun k _ => by rw [map_zpow, ← pairW_mk h3]
        rw [htri1, mul_one, hb_mk, hp_mk]
        dsimp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk]
        ac_rfl
      rw [← hD_one ⟨W.eval h3 (x * a.1) (merge u v), hWeval_A⟩, hWeval_mk]
    -- Define the binary quadratic `qFn : V2 → R` and polar `B_q : V2 →* V2 →* R`.
    let baseW : V2 → Wg := fun v =>
      QuotientGroup.mk' (derivedThirdLayer G) ⟨(liftV2 v) ^ W.n, hx_zpow_A _ (hlift_mk v ▸ v.2)⟩ *
        ∏ i : U_idx, pairW h3 v.1 (QuotientGroup.mk' A (u i)) ^ W.b i.1
    let qFn : V2 → R := fun v => πR (baseW v)
    let B_q : V2 →* V2 →* R :=
      { toFun := fun v₁ =>
          { toFun := fun v₂ => πR (pairW h3 v₂.1 v₁.1 ^ choose2 W.n)
            map_one' := by change πR (pairW h3 1 v₁.1 ^ choose2 W.n) = 1; simp
            map_mul' := fun y₁ y₂ => by
              change πR (pairW h3 (y₁.1 * y₂.1) v₁.1 ^ choose2 W.n) = _
              rw [map_mul (pairW h3), MonoidHom.mul_apply, mul_zpow, map_mul] }
        map_one' := MonoidHom.ext fun v₂ => by
          change πR (pairW h3 v₂.1 1 ^ choose2 W.n) = 1; simp
        map_mul' := fun x₁ x₂ => MonoidHom.ext fun v₂ => by
          change πR (pairW h3 v₂.1 (x₁.1 * x₂.1) ^ choose2 W.n) = _
          rw [map_mul (pairW h3 v₂.1), mul_zpow, map_mul]
          rfl }
    have hq1 : qFn 1 = 1 := by
      change πR (baseW 1) = 1
      have h1 : baseW 1 = 1 := by
        dsimp only [baseW]
        have h1n : (⟨(liftV2 1) ^ W.n, hx_zpow_A _ (hlift_mk 1 ▸ (1 : V2).2)⟩ : A) = 1 :=
          Subtype.ext (by change liftV2 1 ^ W.n = 1; rw [hlift_one, one_zpow])
        rw [h1n, map_one, one_mul]
        exact Finset.prod_eq_one fun i _ => by
          change pairW h3 (1 : V) _ ^ W.b i.1 = 1
          rw [map_one (pairW h3), MonoidHom.one_apply, one_zpow]
      rw [h1, map_one]
    have hpolar : ∀ v₁ v₂ : V2, qFn (v₁ * v₂) = qFn v₁ * qFn v₂ * B_q v₁ v₂ := fun v₁ v₂ => by
      let x := liftV2 v₁
      let y := liftV2 v₂
      let z := liftV2 (v₁ * v₂)
      have ha_mem : (x * y)⁻¹ * z ∈ A := (QuotientGroup.eq_one_iff _).mp (by
        change QuotientGroup.mk' A ((x * y)⁻¹ * z) = 1
        rw [map_mul, map_inv, map_mul, hlift_mk, hlift_mk, hlift_mk]; exact inv_mul_cancel _)
      let a : A := ⟨(x * y)⁻¹ * z, ha_mem⟩
      have hz_eq : z = (x * y) * a.1 := (mul_inv_cancel_left (x * y) z).symm
      have hxy_V2 : QuotientGroup.mk' A (x * y) ∈ V2 := by
        rw [map_mul, hlift_mk, hlift_mk]; exact mul_mem v₁.2 v₂.2
      have hzn : QuotientGroup.mk' (derivedThirdLayer G)
            ⟨z ^ W.n, hx_zpow_A z (hlift_mk (v₁ * v₂) ▸ (v₁ * v₂).2)⟩ =
          QuotientGroup.mk' (derivedThirdLayer G) ⟨x ^ W.n, hx_zpow_A x (hlift_mk v₁ ▸ v₁.2)⟩ *
          QuotientGroup.mk' (derivedThirdLayer G) ⟨y ^ W.n, hx_zpow_A y (hlift_mk v₂ ▸ v₂.2)⟩ *
          pairW h3 v₂.1 v₁.1 ^ choose2 W.n *
          QuotientGroup.mk' (derivedThirdLayer G) (a ^ W.n) := by
        have hp_yx : pairW h3 v₂.1 v₁.1 = QuotientGroup.mk' (derivedThirdLayer G) (pairOf y x) := by
          rw [← hlift_mk v₁, ← hlift_mk v₂, pairW_mk h3 y x]
        rw [hp_yx, ← map_zpow, ← map_mul, ← map_mul, ← map_mul, hD_eq]
        change QuotientGroup.mk' D (z ^ W.n) =
          QuotientGroup.mk' D
            (x ^ W.n * y ^ W.n * (pairOf y x ^ choose2 W.n : A).1 * (a ^ W.n : A).1)
        rw [hz_eq, zpow_mul_mod_thirdLayer h3 (x * y) a.1 W.n]
        have hbrD : ⁅a.1, x * y⁆ ∈ D := by
          rw [← commutatorElement_inv]; exact inv_mem (bracket_commutator_mem_thirdLayer _ a.2)
        have hbr1 : QuotientGroup.mk' D (⁅a.1, x * y⁆ ^ choose2 W.n) = 1 := by
          have hbr0 : QuotientGroup.mk' D ⁅a.1, x * y⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hbrD
          rw [map_zpow, hbr0, one_zpow]
        rw [map_mul, hbr1, mul_one, map_mul, zpow_mul_mod_thirdLayer h3 x y W.n,
          ← map_mul, Subgroup.coe_zpow, Subgroup.coe_zpow, coe_pairOf]
      have ha_U : πR (QuotientGroup.mk' (derivedThirdLayer G) (a ^ W.n)) = 1 := by
        refine (QuotientGroup.eq_one_iff _).mpr ⟨(a, fun _ => 1), ?_⟩
        dsimp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk]
        have h1 : (∏ k : Fin q, pairW h3 (QuotientGroup.mk' A (u (evenU k)))
            (QuotientGroup.mk' A 1) ^ diag k) = 1 :=
          Finset.prod_eq_one fun k _ => by rw [map_one, map_one, one_zpow]
        rw [h1, mul_one]
      have hb_mul : (∏ i : U_idx, pairW h3 (v₁ * v₂).1 (QuotientGroup.mk' A (u i)) ^ W.b i.1) =
          (∏ i : U_idx, pairW h3 v₁.1 (QuotientGroup.mk' A (u i)) ^ W.b i.1) *
          (∏ i : U_idx, pairW h3 v₂.1 (QuotientGroup.mk' A (u i)) ^ W.b i.1) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by
          change pairW h3 (v₁.1 * v₂.1) _ ^ W.b i.1 = _
          rw [map_mul (pairW h3), MonoidHom.mul_apply, mul_zpow]
      change πR (baseW (v₁ * v₂)) =
        πR (baseW v₁) * πR (baseW v₂) * πR (pairW h3 v₂.1 v₁.1 ^ choose2 W.n)
      dsimp only [baseW]
      rw [hzn, hb_mul]
      simp only [map_mul, ha_U, mul_one]
      ac_rfl
    have hV2_exp : ∀ v : V2, v ^ 2 = 1 := fun v => Subtype.ext v.2
    have hIM4 : 4 ≤ Nat.card R * Nat.card {v : V2 // qFn v = 1} :=
      four_le_card_mul_zeros_binary_quad hV2_exp hV2_8 hRP qFn B_q hq1 hpolar
    -- For each `v : V2` with `qFn v = 1`, coset `(liftV2 v) * A` gives `≥ |R| * |G| ^ q` zeros.
    have hper_v : ∀ v : V2, qFn v = 1 →
        Nat.card R * Fintype.card G ^ q ≤
          (Finset.univ.filter fun av : A × (Fin q → G) =>
            W.eval h3 (liftV2 v * av.1.1) (merge u av.2) = 1).card := by
      intro v hv
      have hmemU : baseW v ∈ U_sub := (QuotientGroup.eq_one_iff _).mp hv
      obtain ⟨av₀, hav₀⟩ := hmemU
      set S := Finset.univ.filter fun av : A × (Fin q → G) =>
        W.eval h3 (liftV2 v * av.1.1) (merge u av.2) ∈ D
      have hS_eq : S.card = Nat.card ψ.ker := by
        rw [← Fintype.card_subtype, Nat.card_eq_fintype_card]
        refine Fintype.card_congr
          { toFun := fun ⟨av, hav⟩ => ⟨av₀ * av, by
              change ψ (av₀ * av) = 1
              rw [map_mul, hav₀]
              have h1 := (heval_modD (liftV2 v) (hlift_mk v ▸ v.2) av.1 av.2).mp hav
              simpa only [baseW, hlift_mk] using h1⟩
            invFun := fun ⟨av, hav⟩ => ⟨av₀⁻¹ * av, by
              have h1 : ψ av = 1 := hav
              refine (heval_modD (liftV2 v) (hlift_mk v ▸ v.2) (av₀⁻¹ * av).1 (av₀⁻¹ * av).2).mpr ?_
              have h2 : baseW v * ψ (av₀⁻¹ * av) = 1 := by
                rw [← hav₀, map_mul, map_inv, h1, mul_one, mul_inv_cancel]
              simpa only [baseW, hlift_mk] using h2⟩
            left_inv := fun ⟨av, _⟩ => Subtype.ext (inv_mul_cancel_left av₀ av)
            right_inv := fun ⟨av, _⟩ => Subtype.ext (mul_inv_cancel_left av₀ av) }
      have hS_mul : Nat.card R * (Nat.card A * Fintype.card G ^ q) = Nat.card Wg * S.card := by
        rw [hS_eq]
        have hdom : Nat.card (A × (Fin q → G)) = Nat.card A * Fintype.card G ^ q := by
          rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin q → G), Fintype.card_fun,
            Fintype.card_fin]
        have hψ_lag : Nat.card (A × (Fin q → G)) = Nat.card U_sub * Nat.card ψ.ker := by
          have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker
          have h2 : Nat.card ((A × (Fin q → G)) ⧸ ψ.ker) = Nat.card U_sub :=
            Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv
          rw [h2] at h1; exact h1
        have hU_lag : Nat.card R * Nat.card U_sub = Nat.card Wg :=
          (Subgroup.card_eq_card_quotient_mul_card_subgroup U_sub).symm
        calc Nat.card R * (Nat.card A * Fintype.card G ^ q)
            = Nat.card R * (Nat.card U_sub * Nat.card ψ.ker) := by rw [← hdom, hψ_lag]
          _ = (Nat.card R * Nat.card U_sub) * Nat.card ψ.ker := by ring
          _ = Nat.card Wg * Nat.card ψ.ker := by rw [hU_lag]
      let u0 : G := u idx0
      let shift : (A × (Fin q → G)) → A → (A × (Fin q → G)) := fun av a' =>
        (av.1, Function.update av.2 k0 (av.2 k0 * a'.1))
      let Lhom : A →* G := (D.subtype.comp (rightBracketHom h3 u0)).comp (zpowGroupHom (diag k0))
      have hbij : ∀ a' : A, Function.Bijective (fun av => shift av a') := fun a' =>
        Function.bijective_iff_has_inverse.mpr ⟨fun av => shift av a'⁻¹,
          fun ⟨a, v'⟩ => Prod.ext rfl (funext fun k => by
            dsimp only [shift]; by_cases hk : k = k0 <;> simp [hk]),
          fun ⟨a, v'⟩ => Prod.ext rfl (funext fun k => by
            dsimp only [shift]; by_cases hk : k = k0 <;> simp [hk])⟩
      have hshift_eval : ∀ (av : A × (Fin q → G)) (a' : A),
          W.eval h3 (liftV2 v * (shift av a').1.1) (merge u (shift av a').2) =
            W.eval h3 (liftV2 v * av.1.1) (merge u av.2) * Lhom a' := fun ⟨a, v'⟩ a' =>
        eval_shift_first_partner h3 hsmith hq_pos (liftV2 v * a.1) u v' a'
      have hLrange : Lhom.range = D :=
        range_rightBracketHom_zpow_eq_thirdLayer h3 hP hu_good hunit
      have hshift_bound := card_filter_le_mul_card_zeros_of_shift
        (F := fun av : A × (Fin q → G) => W.eval h3 (liftV2 v * av.1.1) (merge u av.2))
        (shift := shift) (L := fun _ => Lhom) (S := S) (M := D)
        hbij hshift_eval (fun av hav => ⟨by
          rw [hLrange]; exact (Finset.mem_filter.mp hav).2, hLrange.le⟩)
      have hmul : Nat.card A * (Nat.card R * Fintype.card G ^ q) ≤
          Nat.card A * (Finset.univ.filter fun av : A × (Fin q → G) =>
            W.eval h3 (liftV2 v * av.1.1) (merge u av.2) = 1).card := by
        calc Nat.card A * (Nat.card R * Fintype.card G ^ q)
            = Nat.card R * (Nat.card A * Fintype.card G ^ q) := by ring
          _ = Nat.card Wg * S.card := hS_mul
          _ ≤ Nat.card Wg * (Nat.card D * (Finset.univ.filter fun av : A × (Fin q → G) =>
                W.eval h3 (liftV2 v * av.1.1) (merge u av.2) = 1).card) :=
              Nat.mul_le_mul_left _ hshift_bound
          _ = Nat.card A * (Finset.univ.filter fun av : A × (Fin q → G) =>
                W.eval h3 (liftV2 v * av.1.1) (merge u av.2) = 1).card := by
                rw [← mul_assoc, mul_comm (Nat.card Wg), hcard_Wg]
      exact Nat.le_of_mul_le_mul_left hmul Nat.card_pos
    -- Sum over disjoint cosets `liftV2 v * A` (`v : V2, qFn v = 1`).
    let GoodV2 : Finset V2 := Finset.univ.filter fun v : V2 => qFn v = 1
    have hGoodV2_card : GoodV2.card = Nat.card {v : V2 // qFn v = 1} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsum_le : (∑ v ∈ GoodV2, (Finset.univ.filter fun av : A × (Fin q → G) =>
        W.eval h3 (liftV2 v * av.1.1) (merge u av.2) = 1).card) ≤
        (Finset.univ.filter fun xv : G × (Fin q → G) =>
          W.eval h3 xv.1 (merge u xv.2) = 1).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_le_card_of_injOn
        (fun s => (liftV2 s.1 * s.2.1.1, s.2.2)) ?_ ?_
      · rintro ⟨v, ⟨a, v'⟩⟩ hs
        have hmem := (Finset.mem_sigma.mp (Finset.mem_coe.mp hs)).2
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem).2⟩)
      · rintro ⟨v₁, ⟨a₁, w₁⟩⟩ _ ⟨v₂, ⟨a₂, w₂⟩⟩ _ heq
        have hw : w₁ = w₂ := congrArg Prod.snd heq
        have hx : liftV2 v₁ * a₁.1 = liftV2 v₂ * a₂.1 := congrArg Prod.fst heq
        have hv : v₁ = v₂ := Subtype.ext (by
          have hmk := congrArg (QuotientGroup.mk' A) hx
          have ha1 : QuotientGroup.mk' A a₁.1 = 1 := (QuotientGroup.eq_one_iff a₁.1).mpr a₁.2
          have ha2 : QuotientGroup.mk' A a₂.1 = 1 := (QuotientGroup.eq_one_iff a₂.1).mpr a₂.2
          rw [map_mul, map_mul, ha1, ha2, mul_one, mul_one, hlift_mk, hlift_mk] at hmk
          exact hmk)
        subst hv hw
        have ha : a₁ = a₂ := Subtype.ext (mul_left_cancel hx)
        subst ha; rfl
    calc 4 * Fintype.card G ^ q
        ≤ (Nat.card R * GoodV2.card) * Fintype.card G ^ q := by
            rw [hGoodV2_card]; exact Nat.mul_le_mul_right _ hIM4
      _ = ∑ _v ∈ GoodV2, (Nat.card R * Fintype.card G ^ q) := by
            rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ ∑ v ∈ GoodV2, (Finset.univ.filter fun av : A × (Fin q → G) =>
            W.eval h3 (liftV2 v * av.1.1) (merge u av.2) = 1).card :=
            Finset.sum_le_sum fun v hv => hper_v v (Finset.mem_filter.mp hv).2
      _ ≤ _ := hsum_le
  -- Sum `hper_u` over all good `u : U_idx → G`.
  let GoodU : Finset (U_idx → G) :=
    Finset.univ.filter fun u : U_idx → G => (rightBracketHom h3 (u idx0)).range = ⊤
  have hcard_Uidx : Fintype.card U_idx = m - q := by
    have h1 : Fintype.card (Fin m → G) = Fintype.card (U_idx → G) * Fintype.card (Fin q → G) := by
      rw [← Fintype.card_prod]; exact Fintype.card_congr splitY
    simp only [Fintype.card_fun, Fintype.card_fin] at h1
    rw [← pow_add] at h1
    have hsum : Fintype.card U_idx + q = m := (Nat.pow_right_injective hG_gt) h1.symm
    omega
  have hGoodU_ge : Fintype.card G ^ (m - q) ≤ 4 * GoodU.card := by
    let eU : (U_idx → G) ≃ G × ({i : U_idx // i ≠ idx0} → G) :=
      { toFun := fun u => (u idx0, fun i => u i.1)
        invFun := fun p i => if h : i = idx0 then p.1 else p.2 ⟨i, h⟩
        left_inv := fun u => funext fun i => by by_cases h : i = idx0 <;> simp [h]
        right_inv := fun ⟨g, r⟩ => Prod.ext (by simp) (funext fun i => by simp [i.2]) }
    have hcard_rest : Fintype.card {i : U_idx // i ≠ idx0} = m - q - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard_Uidx]
    have hGoodU_prod : GoodU.card =
        (Finset.univ.filter fun g : G => (rightBracketHom h3 g).range = ⊤).card *
          Fintype.card G ^ (m - q - 1) := by
      have hbij : GoodU.card =
          ((Finset.univ.filter fun g : G => (rightBracketHom h3 g).range = ⊤) ×ˢ
            (Finset.univ : Finset ({i : U_idx // i ≠ idx0} → G))).card := by
        refine Finset.card_bij (fun u _ => eU u)
          (fun u hu => Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => eU.injective h)
          (fun p hp => ⟨eU.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
            simpa [eU] using h1⟩, eU.apply_symm_apply p⟩)
      rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, hcard_rest]
    rw [hGoodU_prod, ← mul_assoc]
    have hgood0 : Fintype.card G ≤
        4 * (Finset.univ.filter fun g : G => (rightBracketHom h3 g).range = ⊤).card := by
      rw [← Nat.card_eq_fintype_card, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact hgood_dens
    calc Fintype.card G ^ (m - q)
        = Fintype.card G * Fintype.card G ^ (m - q - 1) := by
            rw [← pow_succ', show m - q - 1 + 1 = m - q by omega]
      _ ≤ (4 * (Finset.univ.filter fun g : G => (rightBracketHom h3 g).range = ⊤).card) *
            Fintype.card G ^ (m - q - 1) := Nat.mul_le_mul_right _ hgood0
  unfold FibreBoundWF
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsum_le : (∑ u ∈ GoodU,
      (Finset.univ.filter fun xv : G × (Fin q → G) =>
        W.eval h3 xv.1 (merge u xv.2) = 1).card) ≤
      (Finset.univ.filter fun p : G × (Fin m → G) => W.eval h3 p.1 p.2 = 1).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun s => (s.2.1, merge s.1 s.2.2)) ?_ ?_
    · rintro ⟨u, ⟨x, v⟩⟩ hs
      have hmem := (Finset.mem_sigma.mp (Finset.mem_coe.mp hs)).2
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem).2⟩)
    · rintro ⟨u₁, ⟨x₁, v₁⟩⟩ _ ⟨u₂, ⟨x₂, v₂⟩⟩ _ heq
      have hx : x₁ = x₂ := congrArg Prod.fst heq
      have hm : merge u₁ v₁ = merge u₂ v₂ := congrArg Prod.snd heq
      have huv : (u₁, v₁) = (u₂, v₂) := by
        have h := congrArg splitY hm
        exact (splitY.right_inv (u₁, v₁)).symm.trans (h.trans (splitY.right_inv (u₂, v₂)))
      have hu : u₁ = u₂ := congrArg Prod.fst huv
      have hv : v₁ = v₂ := congrArg Prod.snd huv
      subst hu hx hv; rfl
  have hlow : GoodU.card * (4 * Fintype.card G ^ q) ≤
      ∑ u ∈ GoodU, (Finset.univ.filter fun xv : G × (Fin q → G) =>
        W.eval h3 xv.1 (merge u xv.2) = 1).card := by
    calc GoodU.card * (4 * Fintype.card G ^ q)
        = ∑ _u ∈ GoodU, (4 * Fintype.card G ^ q) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun u hu => hper_u u (Finset.mem_filter.mp hu).2
  calc Fintype.card G ^ m
      = Fintype.card G ^ (m - q) * Fintype.card G ^ q := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
    _ ≤ (4 * GoodU.card) * Fintype.card G ^ q := Nat.mul_le_mul_right _ hGoodU_ge
    _ = GoodU.card * (4 * Fintype.card G ^ q) := by ring
    _ ≤ _ := hlow.trans hsum_le

end BinaryUnitPair

/-! ### 4. Complete Branch 2 theorem for `D ≅ C_p × C_p` and `w_eff ≥ 2` -/

/-- **Complete Branch 2 (`D ≅ C_p × C_p`, unit pair, `w_eff ≥ 2`):**
For every finite `p`-group `G` (`p ≥ 2` arbitrary) of class `≤ 3` with `D ≅ C_p × C_p`,
`w_eff ≥ 2`, `p ∣ W.n`, and `¬ p ∣ diag 0`, `FibreBoundWF G h3 W` holds. -/
theorem fibreBoundWF_of_noncyclic_unit_pair {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {W : WordForm m}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    (hpn : (p : ℤ) ∣ W.n) (hunit : ¬ (p : ℤ) ∣ diag ⟨0, hq_pos⟩)
    (hweff : 2 ≤ weff (p := p) h3 eD) :
    FibreBoundWF G h3 W := by
  have hp : p.Prime := Fact.out
  have hex := exists_surj_rightBracketHom_of_weff_ge_two h3 eD hweff
  obtain ⟨hdens2, hdens_odd⟩ := card_surj_rightBracketHom_ge hP h3 eD hex
  by_cases hp2 : p = 2
  · subst hp2
    let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
    have hW1_2 : 2 ≤ Module.finrank (ZMod 2) (W1Space 2 h3) :=
      hweff.trans (LinearMap.finrank_le_finrank_of_surjective
        (Submodule.mkQ_surjective (weffSubspace (p := 2) h3 eD)))
    have hV1_3 : 3 ≤ Module.finrank (ZMod 2) (V1Space 2 G) :=
      three_le_finrank_V1_of_two_le_W1 h3 hW1_2
    have hV2_8 : 8 ≤ Nat.card (powMonoidHom 2 : G ⧸ commutator G →* G ⧸ commutator G).ker := by
      rw [← ModPVec.card_eq_card_ker 2 (G ⧸ commutator G), ModPVec.card_eq_pow_finrank]
      exact (by norm_num : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by norm_num) hV1_3)
    exact fibreBoundWF_of_unit_pair_two hP h3 hsmith hq_pos hpn hunit hV2_8
      (by simpa only [show (2 : ℕ) ^ 2 = 4 by norm_num] using hdens2)
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    exact fibreBoundWF_of_unit_pair_of_good_le_p hP h3 hsmith hq_pos hpn hunit (hdens_odd hp3)

end AmitClass3Rank2
