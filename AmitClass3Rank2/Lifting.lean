/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Lifting a solution one digit at a time

An integral polynomial moved by `m • v` changes by `m * ⟪v, ∇F⟫` up to `m ^ 2`
(`eval_add_smul_modEq`). A zero modulo `p ^ t`, `t ≥ 1`, at which one partial derivative is
prime to `p` therefore moves to a zero modulo `p ^ (t + 1)` by a change of one coordinate in
`p ^ t * Z` (`exists_lift_dvd`): the smooth zeros of the proof lift freely, one digit at a time.
-/

public section

namespace AmitClass3Rank2

open MvPolynomial

variable {N : ℕ}

/-- The value of an integral polynomial depends on its arguments modulo `n` only. -/
theorem eval_modEq (x y : Fin N → ℤ) (n : ℤ) (h : ∀ i, x i ≡ y i [ZMOD n])
    (F : MvPolynomial (Fin N) ℤ) : eval x F ≡ eval y F [ZMOD n] := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simpa [map_add] using hP.add hQ
  | mul_X P j hP => simpa [map_mul] using hP.mul (h j)

/-- First-order expansion over any commutative ring: moving the point by `m • v` changes the
value by `m * ⟪v, ∇F⟫` up to a multiple of `m ^ 2`. The proof is an induction over monomials,
since Mathlib carries no multivariate Taylor expansion. -/
theorem eval_add_smul_sub_dvd {R : Type*} [CommRing R] (x v : Fin N → R) (m : R)
    (F : MvPolynomial (Fin N) R) :
    m ^ 2 ∣ eval (x + m • v) F - (eval x F + m * ∑ i, v i * eval x (pderiv i F)) := by
  classical
  have hx : ∀ j, (x + m • v) j = x j + m * v j := fun j => by simp
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ =>
    obtain ⟨k, hk⟩ := hP
    obtain ⟨l, hl⟩ := hQ
    refine ⟨k + l, ?_⟩
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    linear_combination hk + hl
  | mul_X P j hP =>
    obtain ⟨k, hk⟩ := hP
    have hterm : ∀ i, v i * eval x (pderiv i (P * X j)) =
        v i * eval x (pderiv i P) * x j +
          (Pi.single j (v j * eval x P) : Fin N → R) i := by
      intro i
      rw [pderiv_mul, map_add, map_mul, eval_X, map_mul]
      by_cases hij : i = j
      · subst hij
        rw [pderiv_X_self, map_one, mul_one, Pi.single_eq_same]
        ring
      · rw [pderiv_X_of_ne (Ne.symm hij), map_zero, mul_zero, Pi.single_eq_of_ne hij]
        ring
    have hsum : ∑ i, v i * eval x (pderiv i (P * X j)) =
        (∑ i, v i * eval x (pderiv i P)) * x j + v j * eval x P := by
      simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
      simp
    refine ⟨k * (x j + m * v j) + (∑ i, v i * eval x (pderiv i P)) * v j, ?_⟩
    rw [map_mul, eval_X, hx j, map_mul, eval_X, hsum]
    linear_combination (x j + m * v j) * hk

/-- The integral form of the expansion, as a congruence modulo `m ^ 2`. -/
theorem eval_add_smul_modEq (x v : Fin N → ℤ) (m : ℤ) (F : MvPolynomial (Fin N) ℤ) :
    eval (x + m • v) F ≡ eval x F + m * ∑ i, v i * eval x (pderiv i F) [ZMOD m ^ 2] := by
  refine Int.modEq_iff_dvd.mpr ?_
  rw [← neg_sub]
  exact dvd_neg.mpr (eval_add_smul_sub_dvd x v m F)

variable {p : ℕ} [Fact p.Prime]

/-- A residue prime to `p` is invertible: the affine equation `a + c * D ≡ 0` is solvable. -/
theorem exists_dvd_add_mul {D : ℤ} (hD : ¬ (p : ℤ) ∣ D) (a : ℤ) :
    ∃ c : ℤ, (p : ℤ) ∣ a + c * D := by
  have hD' : (D : ZMod p) ≠ 0 := fun h => hD ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp h)
  obtain ⟨c, hc⟩ := ZMod.intCast_surjective (n := p) (-(a : ZMod p) * (D : ZMod p)⁻¹)
  refine ⟨c, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [hc, mul_assoc, inv_mul_cancel₀ hD', mul_one, add_neg_cancel]

/-- A zero modulo `p ^ t` at which the `i`th partial derivative is prime to `p` lifts to a
zero modulo `p ^ (t + 1)`, by a change of the `i`th coordinate alone inside `p ^ t * Z`. -/
theorem exists_lift_dvd (x : Fin N → ℤ) {t : ℕ} (ht : 1 ≤ t) (F : MvPolynomial (Fin N) ℤ)
    (hF : (p : ℤ) ^ t ∣ eval x F) {i : Fin N} (hi : ¬ (p : ℤ) ∣ eval x (pderiv i F)) :
    ∃ c : ℤ, (p : ℤ) ^ (t + 1) ∣ eval (x + ((p : ℤ) ^ t * c) • Pi.single i 1) F := by
  classical
  obtain ⟨a, ha⟩ := hF
  obtain ⟨c, hc⟩ := exists_dvd_add_mul (p := p) hi a
  refine ⟨c, ?_⟩
  have hsum : ∑ j, (Pi.single i 1 : Fin N → ℤ) j * eval x (pderiv j F)
      = eval x (pderiv i F) := by
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, one_mul]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hmod := eval_add_smul_modEq x (Pi.single i 1) ((p : ℤ) ^ t * c) F
  rw [hsum] at hmod
  have hdvd : ((p : ℤ) ^ (t + 1)) ∣ ((p : ℤ) ^ t * c) ^ 2 := by
    rw [mul_pow, ← pow_mul]
    exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
  have h2 := Int.ModEq.of_dvd hdvd hmod
  refine Int.modEq_zero_iff_dvd.mp (h2.trans (Int.modEq_zero_iff_dvd.mpr ?_))
  obtain ⟨b, hb⟩ := hc
  refine ⟨b, ?_⟩
  rw [ha, pow_succ]
  linear_combination ((p : ℤ) ^ t) * hb

end AmitClass3Rank2
