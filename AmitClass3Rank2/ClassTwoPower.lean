/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.SmithForm
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Algebra.Group.Commute.Basic

import Mathlib.Tactic.Group

/-!
# Powers of a product when the commutator commutes with both factors

If `⁅y, x⁆ = c` commutes with `x` and with `y` then `(x * y) ^ k = x ^ k * y ^ k * c ^ C(k, 2)`
for every integer `k`, where `C(k, 2) = k * (k - 1) / 2` is `choose2`.  This is the class-two
power identity.  It is applied modulo a subgroup `D ^ e` on a subgroup `H` whose triple
commutators land in `D ^ e`: there `x ↦ x ^ n` is a homomorphism as soon as `⁅H, H⁆ ^ C(n, 2)`
lands in `D ^ e`, which is why the paper needs `p ∣ n * (n - 1) / 2` and not just `p ∣ n`.
-/

public section

open scoped commutatorElement

namespace AmitClass3Rank2

variable {A : Type*} [Group A] {x y c : A}

/-- The commutator convention `⁅y, x⁆ = y * x * y⁻¹ * x⁻¹` read as a swap rule. -/
theorem mul_eq_commutator_mul (h : ⁅y, x⁆ = c) : y * x = c * (x * y) := by
  rw [← h, commutatorElement_def]
  group

/-- The swap rule with `y` inverted. -/
theorem inv_mul_eq_commutator_mul (h : ⁅y, x⁆ = c) (hcy : Commute c y) :
    y⁻¹ * x = c⁻¹ * (x * y⁻¹) := by
  have key : y * (c⁻¹ * (x * y⁻¹)) = y * (y⁻¹ * x) := by
    rw [← mul_assoc, hcy.inv_left.symm.eq, ← h, commutatorElement_def]
    group
  exact (mul_left_cancel key).symm

/-- The swap rule with `x` inverted. -/
theorem mul_inv_eq_commutator_mul (h : ⁅y, x⁆ = c) (hcx : Commute c x) :
    y * x⁻¹ = c⁻¹ * (x⁻¹ * y) := by
  have key : x * (c⁻¹ * (x⁻¹ * y)) = x * (y * x⁻¹) := by
    rw [← mul_assoc, hcx.inv_left.symm.eq, ← h, commutatorElement_def]
    group
  exact (mul_left_cancel key).symm

/-- Inverting the second argument inverts the commutator, when it commutes with that argument. -/
theorem commutatorElement_inv_right_of_commute (h : ⁅y, x⁆ = c) (hcx : Commute c x) :
    ⁅y, x⁻¹⁆ = c⁻¹ := by
  rw [commutatorElement_def, mul_inv_eq_commutator_mul h hcx]
  group

/-- Moving an integer power of `y` past `x` costs the same power of the commutator. -/
theorem zpow_mul_eq_commutator_zpow_mul (h : ⁅y, x⁆ = c) (hcy : Commute c y) (k : ℤ) :
    y ^ k * x = c ^ k * (x * y ^ k) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    calc y ^ ((i : ℤ) + 1) * x
        = y ^ (i : ℤ) * (y * x) := by rw [zpow_add_one]; simp only [mul_assoc]
      _ = y ^ (i : ℤ) * (c * (x * y)) := by rw [mul_eq_commutator_mul h]
      _ = y ^ (i : ℤ) * c * (x * y) := by simp only [mul_assoc]
      _ = c * y ^ (i : ℤ) * (x * y) := by rw [((hcy.zpow_right (i : ℤ)).symm).eq]
      _ = c * (y ^ (i : ℤ) * x * y) := by simp only [mul_assoc]
      _ = c * (c ^ (i : ℤ) * (x * y ^ (i : ℤ)) * y) := by rw [ih]
      _ = c * c ^ (i : ℤ) * (x * (y ^ (i : ℤ) * y)) := by simp only [mul_assoc]
      _ = c ^ ((i : ℤ) + 1) * (x * y ^ ((i : ℤ) + 1)) := by
            rw [zpow_add_one c, zpow_add_one y, (Commute.self_zpow (a := c) (n := (i : ℤ))).eq]
  | pred i ih =>
    calc y ^ (-(i : ℤ) - 1) * x
        = y ^ (-(i : ℤ)) * (y⁻¹ * x) := by rw [zpow_sub_one]; simp only [mul_assoc]
      _ = y ^ (-(i : ℤ)) * (c⁻¹ * (x * y⁻¹)) := by rw [inv_mul_eq_commutator_mul h hcy]
      _ = y ^ (-(i : ℤ)) * c⁻¹ * (x * y⁻¹) := by simp only [mul_assoc]
      _ = c⁻¹ * y ^ (-(i : ℤ)) * (x * y⁻¹) := by
            rw [((hcy.inv_left.zpow_right (-(i : ℤ))).symm).eq]
      _ = c⁻¹ * (y ^ (-(i : ℤ)) * x * y⁻¹) := by simp only [mul_assoc]
      _ = c⁻¹ * (c ^ (-(i : ℤ)) * (x * y ^ (-(i : ℤ))) * y⁻¹) := by rw [ih]
      _ = c⁻¹ * c ^ (-(i : ℤ)) * (x * (y ^ (-(i : ℤ)) * y⁻¹)) := by simp only [mul_assoc]
      _ = c ^ (-(i : ℤ) - 1) * (x * y ^ (-(i : ℤ) - 1)) := by
            rw [zpow_sub_one c, zpow_sub_one y,
              ((Commute.refl c).inv_left.zpow_right (-(i : ℤ))).eq]

/-- The class-two power identity `(x * y) ^ k = x ^ k * y ^ k * ⁅y, x⁆ ^ C(k, 2)`. -/
theorem mul_zpow_eq_zpow_mul_zpow_mul_choose2 (h : ⁅y, x⁆ = c) (hcx : Commute c x)
    (hcy : Commute c y) (k : ℤ) : (x * y) ^ k = x ^ k * y ^ k * c ^ choose2 k := by
  have hmove := zpow_mul_eq_commutator_zpow_mul h hcy
  have hmoveInv := zpow_mul_eq_commutator_zpow_mul
    (commutatorElement_inv_right_of_commute h hcx) hcy.inv_left
  induction k using Int.induction_on with
  | zero => simp [choose2_zero]
  | succ i ih =>
    have hcxy : Commute (c ^ choose2 (i : ℤ)) (x * y) :=
      (hcx.zpow_left _).mul_right (hcy.zpow_left _)
    have hcxi : Commute (c ^ (i : ℤ)) (x ^ (i : ℤ)) := hcx.zpow_left _ |>.zpow_right _
    have hcbig : Commute (c ^ (i : ℤ)) (x ^ (i : ℤ) * x * (y ^ (i : ℤ) * y)) :=
      ((hcx.zpow_left _ |>.zpow_right _).mul_right (hcx.zpow_left _)).mul_right
        ((hcy.zpow_left _ |>.zpow_right _).mul_right (hcy.zpow_left _))
    calc (x * y) ^ ((i : ℤ) + 1)
        = x ^ (i : ℤ) * y ^ (i : ℤ) * c ^ choose2 (i : ℤ) * (x * y) := by
            rw [zpow_add_one, ih]
      _ = x ^ (i : ℤ) * y ^ (i : ℤ) * (c ^ choose2 (i : ℤ) * (x * y)) := by
            simp only [mul_assoc]
      _ = x ^ (i : ℤ) * y ^ (i : ℤ) * (x * y * c ^ choose2 (i : ℤ)) := by rw [hcxy.eq]
      _ = x ^ (i : ℤ) * (y ^ (i : ℤ) * x) * y * c ^ choose2 (i : ℤ) := by simp only [mul_assoc]
      _ = x ^ (i : ℤ) * (c ^ (i : ℤ) * (x * y ^ (i : ℤ))) * y * c ^ choose2 (i : ℤ) := by
            rw [hmove (i : ℤ)]
      _ = x ^ (i : ℤ) * c ^ (i : ℤ) * (x * y ^ (i : ℤ) * y * c ^ choose2 (i : ℤ)) := by
            simp only [mul_assoc]
      _ = c ^ (i : ℤ) * x ^ (i : ℤ) * (x * y ^ (i : ℤ) * y * c ^ choose2 (i : ℤ)) := by
            rw [← hcxi.eq]
      _ = c ^ (i : ℤ) * (x ^ (i : ℤ) * x * (y ^ (i : ℤ) * y)) * c ^ choose2 (i : ℤ) := by
            simp only [mul_assoc]
      _ = x ^ (i : ℤ) * x * (y ^ (i : ℤ) * y) * c ^ (i : ℤ) * c ^ choose2 (i : ℤ) := by
            rw [hcbig.eq]
      _ = x ^ (i : ℤ) * x * (y ^ (i : ℤ) * y) * (c ^ choose2 (i : ℤ) * c ^ (i : ℤ)) := by
            rw [mul_assoc, Commute.zpow_zpow_self (a := c)]
      _ = x ^ ((i : ℤ) + 1) * y ^ ((i : ℤ) + 1) * c ^ choose2 ((i : ℤ) + 1) := by
            rw [choose2_add_one, zpow_add_one x, zpow_add_one y, zpow_add c]
  | pred i ih =>
    have hinvxy : Commute (c ^ choose2 (-(i : ℤ))) (x * y)⁻¹ :=
      ((hcx.zpow_left _).mul_right (hcy.zpow_left _)).inv_right
    have hcix : Commute (c⁻¹ ^ (-(i : ℤ) - 1)) (x ^ (-(i : ℤ))) :=
      hcx.inv_left.zpow_left _ |>.zpow_right _
    have hcbig : Commute (c⁻¹ ^ (-(i : ℤ) - 1))
        (x ^ (-(i : ℤ)) * x⁻¹ * y ^ (-(i : ℤ) - 1)) :=
      ((hcx.inv_left.zpow_left _ |>.zpow_right _).mul_right
        (hcx.inv_left.zpow_left _ |>.inv_right)).mul_right
        (hcy.inv_left.zpow_left _ |>.zpow_right _)
    have hccinv : Commute (c⁻¹ ^ (-(i : ℤ) - 1)) (c ^ choose2 (-(i : ℤ))) :=
      (Commute.refl c).inv_left.zpow_zpow _ _
    calc (x * y) ^ (-(i : ℤ) - 1)
        = x ^ (-(i : ℤ)) * y ^ (-(i : ℤ)) * c ^ choose2 (-(i : ℤ)) * (x * y)⁻¹ := by
            rw [zpow_sub_one, ih]
      _ = x ^ (-(i : ℤ)) * y ^ (-(i : ℤ)) * (c ^ choose2 (-(i : ℤ)) * (x * y)⁻¹) := by
            simp only [mul_assoc]
      _ = x ^ (-(i : ℤ)) * y ^ (-(i : ℤ)) * ((x * y)⁻¹ * c ^ choose2 (-(i : ℤ))) := by
            rw [hinvxy.eq]
      _ = x ^ (-(i : ℤ)) * y ^ (-(i : ℤ)) * (y⁻¹ * x⁻¹ * c ^ choose2 (-(i : ℤ))) := by
            rw [mul_inv_rev]
      _ = x ^ (-(i : ℤ)) * (y ^ (-(i : ℤ)) * y⁻¹) * x⁻¹ * c ^ choose2 (-(i : ℤ)) := by
            simp only [mul_assoc]
      _ = x ^ (-(i : ℤ)) * (y ^ (-(i : ℤ) - 1) * x⁻¹) * c ^ choose2 (-(i : ℤ)) := by
            rw [← zpow_sub_one y]; simp only [mul_assoc]
      _ = x ^ (-(i : ℤ)) * (c⁻¹ ^ (-(i : ℤ) - 1) * (x⁻¹ * y ^ (-(i : ℤ) - 1))) *
            c ^ choose2 (-(i : ℤ)) := by rw [hmoveInv (-(i : ℤ) - 1)]
      _ = x ^ (-(i : ℤ)) * c⁻¹ ^ (-(i : ℤ) - 1) *
            (x⁻¹ * y ^ (-(i : ℤ) - 1) * c ^ choose2 (-(i : ℤ))) := by simp only [mul_assoc]
      _ = c⁻¹ ^ (-(i : ℤ) - 1) * x ^ (-(i : ℤ)) *
            (x⁻¹ * y ^ (-(i : ℤ) - 1) * c ^ choose2 (-(i : ℤ))) := by rw [← hcix.eq]
      _ = c⁻¹ ^ (-(i : ℤ) - 1) * (x ^ (-(i : ℤ)) * x⁻¹ * y ^ (-(i : ℤ) - 1)) *
            c ^ choose2 (-(i : ℤ)) := by simp only [mul_assoc]
      _ = x ^ (-(i : ℤ)) * x⁻¹ * y ^ (-(i : ℤ) - 1) * c⁻¹ ^ (-(i : ℤ) - 1) *
            c ^ choose2 (-(i : ℤ)) := by rw [hcbig.eq]
      _ = x ^ (-(i : ℤ) - 1) * y ^ (-(i : ℤ) - 1) *
            (c ^ choose2 (-(i : ℤ)) * c⁻¹ ^ (-(i : ℤ) - 1)) := by
            rw [← zpow_sub_one x, mul_assoc, hccinv.eq]
      _ = x ^ (-(i : ℤ) - 1) * y ^ (-(i : ℤ) - 1) * c ^ choose2 (-(i : ℤ) - 1) := by
            rw [choose2_sub_one, zpow_sub c, ← inv_zpow]

end AmitClass3Rank2
