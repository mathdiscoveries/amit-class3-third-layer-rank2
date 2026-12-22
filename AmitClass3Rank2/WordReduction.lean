/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.Reduction
public import Mathlib.GroupTheory.Abelianization.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.Ring

/-!
# Moving the exponent sum of a word onto one letter

A free-group automorphism carries any word to `x ^ n * v`, where `x` is the first letter and
`v` lies in the derived subgroup. The automorphism is a composite of the substitutions
`x_j ↦ x_j * x_i ^ c`, which perform the Euclidean algorithm on the exponent sums, and one
exchange of letters.
-/

public section

namespace AmitClass3Rank2

open Multiplicative

variable {k : ℕ}

/-- The exponent sum of the letter `i` in a word. -/
def expSum (i : Fin k) : FreeGroup (Fin k) →* Multiplicative ℤ :=
  FreeGroup.lift (Pi.mulSingle i (ofAdd 1))

theorem expSum_of_self (i : Fin k) : expSum i (FreeGroup.of i) = ofAdd 1 := by
  simp [expSum]

theorem expSum_of_ne {i j : Fin k} (h : j ≠ i) : expSum i (FreeGroup.of j) = 1 := by
  simp [expSum, Pi.mulSingle_eq_of_ne h]

/-! ### The substitution `x_j ↦ x_j * x_i ^ c` -/

/-- The endomorphism `x_j ↦ x_j * x_i ^ c` that fixes the other letters. -/
def transvectionHom (i j : Fin k) (c : ℤ) : FreeGroup (Fin k) →* FreeGroup (Fin k) :=
  FreeGroup.lift (Function.update FreeGroup.of j (FreeGroup.of j * FreeGroup.of i ^ c))

theorem transvectionHom_of_self (i j : Fin k) (c : ℤ) :
    transvectionHom i j c (FreeGroup.of j) = FreeGroup.of j * FreeGroup.of i ^ c := by
  rw [transvectionHom, FreeGroup.lift_apply_of, Function.update_self]

theorem transvectionHom_of_ne {i j l : Fin k} (h : l ≠ j) (c : ℤ) :
    transvectionHom i j c (FreeGroup.of l) = FreeGroup.of l := by
  rw [transvectionHom, FreeGroup.lift_apply_of, Function.update_of_ne h]

theorem transvectionHom_comp {i j : Fin k} (h : i ≠ j) {c d : ℤ} (hcd : c + d = 0) :
    (transvectionHom i j c).comp (transvectionHom i j d) = MonoidHom.id _ := by
  refine FreeGroup.ext_hom _ _ fun l => ?_
  rw [MonoidHom.comp_apply, MonoidHom.id_apply]
  by_cases hl : l = j
  · subst hl
    rw [transvectionHom_of_self, map_mul, map_zpow, transvectionHom_of_self,
      transvectionHom_of_ne h, mul_assoc, ← zpow_add, hcd, zpow_zero, mul_one]
  · rw [transvectionHom_of_ne hl, transvectionHom_of_ne hl]

/-- The automorphism `x_j ↦ x_j * x_i ^ c`, for distinct letters `i` and `j`. -/
def transvection {i j : Fin k} (h : i ≠ j) (c : ℤ) :
    FreeGroup (Fin k) ≃* FreeGroup (Fin k) :=
  MonoidHom.toMulEquiv (transvectionHom i j c) (transvectionHom i j (-c))
    (transvectionHom_comp h (neg_add_cancel c)) (transvectionHom_comp h (add_neg_cancel c))

theorem transvection_apply {i j : Fin k} (h : i ≠ j) (c : ℤ) (w : FreeGroup (Fin k)) :
    transvection h c w = transvectionHom i j c w := by
  unfold transvection
  rfl

/-- The substitution adds `c` times the exponent sum of `x_j` to that of `x_i`. -/
theorem expSum_transvection_self {i j : Fin k} (h : i ≠ j) (c : ℤ) (w : FreeGroup (Fin k)) :
    expSum i (transvection h c w) = expSum i w * expSum j w ^ c := by
  have key : (expSum i).comp (transvectionHom i j c) =
      expSum i * (zpowGroupHom c).comp (expSum j) := by
    refine FreeGroup.ext_hom _ _ fun l => ?_
    rw [MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.comp_apply, zpowGroupHom_apply]
    by_cases hl : l = j
    · subst hl
      rw [transvectionHom_of_self, map_mul, map_zpow, expSum_of_self, expSum_of_self]
    · rw [transvectionHom_of_ne hl, expSum_of_ne hl, one_zpow, mul_one]
  exact DFunLike.congr_fun key w

/-- The substitution leaves the other exponent sums unchanged. -/
theorem expSum_transvection_of_ne {i j l : Fin k} (h : i ≠ j) (hl : l ≠ i) (c : ℤ)
    (w : FreeGroup (Fin k)) : expSum l (transvection h c w) = expSum l w := by
  have key : (expSum l).comp (transvectionHom i j c) = expSum l := by
    refine FreeGroup.ext_hom _ _ fun q => ?_
    rw [MonoidHom.comp_apply]
    by_cases hq : q = j
    · subst hq
      rw [transvectionHom_of_self, map_mul, map_zpow, expSum_of_ne hl.symm, one_zpow, mul_one]
    · rw [transvectionHom_of_ne hq]
  exact DFunLike.congr_fun key w

/-- Renaming the letters renames the exponent sums. -/
theorem expSum_freeGroupCongr (σ : Equiv.Perm (Fin k)) (i : Fin k) (w : FreeGroup (Fin k)) :
    expSum (σ i) (FreeGroup.freeGroupCongr σ w) = expSum i w := by
  have key : (expSum (σ i)).comp (FreeGroup.freeGroupCongr σ).toMonoidHom = expSum i := by
    refine FreeGroup.ext_hom _ _ fun l => ?_
    have hσ : FreeGroup.freeGroupCongr σ (FreeGroup.of l) = FreeGroup.of (σ l) :=
      FreeGroup.map.of
    change expSum (σ i) (FreeGroup.freeGroupCongr σ (FreeGroup.of l)) = _
    rw [hσ]
    by_cases hl : l = i
    · subst hl
      rw [expSum_of_self, expSum_of_self]
    · rw [expSum_of_ne hl, expSum_of_ne fun h => hl (σ.injective h)]
  exact DFunLike.congr_fun key w

/-! ### The Euclidean algorithm on exponent sums -/

/-- The sum of the absolute values of the exponent sums. -/
def expSize (w : FreeGroup (Fin k)) : ℕ := ∑ i, (toAdd (expSum i w)).natAbs

/-- If two letters have nonzero exponent sums, a substitution lowers the total size. -/
theorem exists_expSize_lt {w : FreeGroup (Fin k)} {i j : Fin k} (h : i ≠ j)
    (hj : toAdd (expSum j w) ≠ 0)
    (hle : (toAdd (expSum j w)).natAbs ≤ (toAdd (expSum i w)).natAbs) :
    ∃ φ : FreeGroup (Fin k) ≃* FreeGroup (Fin k), expSize (φ w) < expSize w := by
  set a := toAdd (expSum i w) with ha
  set b := toAdd (expSum j w) with hb
  refine ⟨transvection h (-(a / b)), ?_⟩
  have hi : toAdd (expSum i (transvection h (-(a / b)) w)) = a % b := by
    rw [expSum_transvection_self, toAdd_mul, toAdd_zpow, ← ha, ← hb, smul_eq_mul,
      Int.emod_def]
    ring
  have hlt : (a % b).natAbs < a.natAbs := by
    have h0 := Int.emod_nonneg a hj
    have h1 := Int.emod_lt a hj
    omega
  refine Finset.sum_lt_sum (fun l _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
  · by_cases hl : l = i
    · subst hl
      rw [hi]
      exact hlt.le
    · rw [expSum_transvection_of_ne h hl]
  · rw [hi]
    exact hlt

/-- Some automorphism makes every exponent sum vanish except that of the first letter. -/
theorem exists_aut_expSum_eq_one {m : ℕ} (w : FreeGroup (Fin (m + 1))) :
    ∃ φ : FreeGroup (Fin (m + 1)) ≃* FreeGroup (Fin (m + 1)),
      ∀ i, i ≠ 0 → expSum i (φ w) = 1 := by
  induction hN : expSize w using Nat.strong_induction_on generalizing w with
  | _ N ih =>
    subst hN
    by_cases hex : ∃ i j : Fin (m + 1), i ≠ j ∧ toAdd (expSum i w) ≠ 0 ∧ toAdd (expSum j w) ≠ 0
    · obtain ⟨i, j, hij, hi, hj⟩ := hex
      obtain ⟨ψ, hψ⟩ : ∃ ψ : FreeGroup (Fin (m + 1)) ≃* FreeGroup (Fin (m + 1)),
          expSize (ψ w) < expSize w := by
        rcases le_total (toAdd (expSum j w)).natAbs (toAdd (expSum i w)).natAbs with hle | hle
        · exact exists_expSize_lt hij hj hle
        · exact exists_expSize_lt hij.symm hi hle
      obtain ⟨φ, hφ⟩ := ih _ hψ (ψ w) rfl
      exact ⟨ψ.trans φ, hφ⟩
    · push Not at hex
      by_cases hall : ∀ i, i ≠ 0 → expSum i w = 1
      · exact ⟨MulEquiv.refl _, hall⟩
      · push Not at hall
        obtain ⟨i, _, hi⟩ := hall
        have hi' : toAdd (expSum i w) ≠ 0 := fun h => hi (toAdd_eq_zero.mp h)
        refine ⟨FreeGroup.freeGroupCongr (Equiv.swap 0 i), fun l hl => ?_⟩
        have hl' : Equiv.swap 0 i (Equiv.swap 0 i l) = l := Equiv.swap_apply_self 0 i l
        rw [← hl', expSum_freeGroupCongr]
        refine toAdd_eq_zero.mp (hex i _ ?_ hi')
        intro h
        apply hl
        rw [← hl', ← h, Equiv.swap_apply_right]

/-! ### The word as a power times a product of commutators -/

/-- Modulo the derived subgroup a word is the product of its letters to their exponent sums. -/
theorem abelianization_of_eq_prod (w : FreeGroup (Fin k)) :
    Abelianization.of w =
      ∏ i, (Abelianization.of (FreeGroup.of i)) ^ (toAdd (expSum i w)) := by
  have key : (Abelianization.of : FreeGroup (Fin k) →* _) =
      ∏ i, (zpowersHom (Abelianization (FreeGroup (Fin k)))
        (Abelianization.of (FreeGroup.of i))).comp (expSum i) := by
    refine FreeGroup.ext_hom _ _ fun l => ?_
    rw [MonoidHom.finsetProd_apply, Finset.prod_eq_single l]
    · rw [MonoidHom.comp_apply, expSum_of_self, zpowersHom_apply, toAdd_ofAdd, zpow_one]
    · intro i _ hi
      rw [MonoidHom.comp_apply, expSum_of_ne hi.symm, map_one]
    · exact fun h => absurd (Finset.mem_univ l) h
  have h := DFunLike.congr_fun key w
  rw [MonoidHom.finsetProd_apply] at h
  exact h

/-- Every word is carried by an automorphism to a power of the first letter times an element
of the derived subgroup. -/
theorem exists_aut_eq_zpow_mul {m : ℕ} (w : FreeGroup (Fin (m + 1))) :
    ∃ (φ : FreeGroup (Fin (m + 1)) ≃* FreeGroup (Fin (m + 1))) (n : ℤ)
      (v : FreeGroup (Fin (m + 1))), v ∈ commutator (FreeGroup (Fin (m + 1))) ∧
        φ w = FreeGroup.of 0 ^ n * v := by
  obtain ⟨φ, hφ⟩ := exists_aut_expSum_eq_one w
  refine ⟨φ, toAdd (expSum 0 (φ w)),
    (FreeGroup.of 0 ^ toAdd (expSum 0 (φ w)))⁻¹ * φ w, ?_, (mul_inv_cancel_left _ _).symm⟩
  rw [← Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv, map_zpow,
    abelianization_of_eq_prod (φ w), Finset.prod_eq_single 0, inv_mul_cancel]
  · intro i _ hi
    rw [hφ i hi, toAdd_one, zpow_zero]
  · exact fun h => absurd (Finset.mem_univ 0) h

/-- To bound every identity fibre of a group it is enough to treat the words `x ^ n * v` with
`v` in the derived subgroup. -/
theorem fibreBound_of_zpow_mul {G : Type*} [Group G] {m : ℕ}
    (h : ∀ (n : ℤ) (v : FreeGroup (Fin (m + 1))), v ∈ commutator (FreeGroup (Fin (m + 1))) →
      FibreBound G (FreeGroup.of 0 ^ n * v)) (w : FreeGroup (Fin (m + 1))) : FibreBound G w := by
  obtain ⟨φ, n, v, hv, hw⟩ := exists_aut_eq_zpow_mul w
  rw [← fibreBound_aut φ, hw]
  exact h n v hv

end AmitClass3Rank2
