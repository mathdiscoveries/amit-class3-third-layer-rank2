/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.ClassThree

import Mathlib.Tactic.Group

/-!
# The commutator and the triple commutator as multilinear maps

When the third layer `[[G, G], G]` is central, the triple commutator `[[x, y], z]` is a
homomorphism in each of its three variables, hence trilinear:
`[[x ^ a, y ^ b], z ^ c] = [[x, y], z] ^ (a * b * c)`. The commutator `[x, y]` is a
homomorphism in each variable up to a triple commutator correction.
-/

public section

namespace AmitClass3Rank2

open scoped commutatorElement

variable {G : Type*} [Group G]

/-! ### Conjugation and central elements -/

theorem conj_eq_mul_bracket (z g : G) : g * z * g⁻¹ = z * ⁅z⁻¹, g⁆ := by
  simp only [commutatorElement_def]
  group

theorem conj_mem_commutator {w : G} (hw : w ∈ commutator G) (g : G) :
    g * w * g⁻¹ ∈ commutator G := by
  rw [conj_eq_mul_bracket]
  exact mul_mem hw (bracket_mem _ _)

theorem bracket_center_left {c : G} (hc : c ∈ Subgroup.center G) (x : G) : ⁅c, x⁆ = 1 := by
  have h := Subgroup.mem_center_iff.mp hc x
  rw [commutatorElement_def, ← h]
  group

theorem bracket_center_right {c : G} (hc : c ∈ Subgroup.center G) (x : G) : ⁅x, c⁆ = 1 := by
  rw [show ⁅x, c⁆ = ⁅c, x⁆⁻¹ from (commutatorElement_inv c x).symm, bracket_center_left hc x,
    inv_one]

/-! ### Antisymmetry -/

theorem pairOf_swap (x y : G) : pairOf y x = (pairOf x y)⁻¹ := by
  refine Subtype.ext ?_
  rw [Subgroup.coe_inv, coe_pairOf, coe_pairOf,
    show ⁅y, x⁆ = ⁅x, y⁆⁻¹ from (commutatorElement_inv x y).symm]

section Central

variable (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
include h3

/-- Conjugating an element of the derived subgroup does not change its commutators. -/
theorem bracket_conj_left {z : G} (hz : z ∈ commutator G) (g x : G) :
    ⁅g * z * g⁻¹, x⁆ = ⁅z, x⁆ := by
  rw [conj_eq_mul_bracket, bracket_mul_left h3 z (bracket_mem z⁻¹ g) x,
    bracket_center_left (bracket_mem_center h3 (inv_mem hz) g) x, mul_one]

theorem tripleOf_swap (x y z : G) : tripleOf y x z = (tripleOf x y z)⁻¹ := by
  refine Subtype.ext ?_
  rw [Subgroup.coe_inv, coe_tripleOf, coe_tripleOf,
    show ⁅y, x⁆ = ⁅x, y⁆⁻¹ from (commutatorElement_inv x y).symm,
    bracket_inv_left h3 (bracket_mem x y) z]

/-- The derived subgroup is abelian, so a triple commutator with a last entry in the derived
subgroup is trivial. -/
theorem tripleOf_right_eq_one (x y : G) {a : G} (ha : a ∈ commutator G) :
    tripleOf x y a = 1 := by
  refine Subtype.ext ?_
  rw [coe_tripleOf, Subgroup.coe_one]
  exact bracket_eq_one h3 (bracket_mem x y) ha

/-! ### The triple commutator is trilinear -/

theorem tripleOf_mul_right (x y z z' : G) :
    tripleOf x y (z * z') = tripleOf x y z * tripleOf x y z' := by
  refine Subtype.ext ?_
  rw [Subgroup.coe_mul, coe_tripleOf, coe_tripleOf, coe_tripleOf]
  exact bracket_mul_right h3 (bracket_mem x y) z z'

theorem tripleOf_mul_mid (x y y' z : G) :
    tripleOf x (y * y') z = tripleOf x y z * tripleOf x y' z := by
  refine Subtype.ext ?_
  have hassoc : ⁅x, y⁆ * y * ⁅x, y'⁆ * y⁻¹ = ⁅x, y⁆ * (y * ⁅x, y'⁆ * y⁻¹) := by group
  rw [Subgroup.coe_mul, coe_tripleOf, coe_tripleOf, coe_tripleOf,
    commutatorElement_mul_right_eq_mul_conj, hassoc,
    bracket_mul_left h3 ⁅x, y⁆ (conj_mem_commutator (bracket_mem x y') y) z,
    bracket_conj_left h3 (bracket_mem x y') y z]

theorem tripleOf_mul_left (x x' y z : G) :
    tripleOf (x * x') y z = tripleOf x y z * tripleOf x' y z := by
  refine Subtype.ext ?_
  rw [Subgroup.coe_mul, coe_tripleOf, coe_tripleOf, coe_tripleOf,
    commutatorElement_mul_left_eq_conj_mul,
    bracket_mul_left h3 _ (bracket_mem x y) z,
    bracket_conj_left h3 (bracket_mem x' y) x z,
    Subgroup.mem_center_iff.mp (bracket_mem_center h3 (bracket_mem x y) z) _]

/-- The triple commutator as a homomorphism in its first variable. -/
def tripleLeft (y z : G) : G →* commutator G :=
  MonoidHom.mk' (fun x => tripleOf x y z) fun x x' => tripleOf_mul_left h3 x x' y z

/-- The triple commutator as a homomorphism in its second variable. -/
def tripleMid (x z : G) : G →* commutator G :=
  MonoidHom.mk' (fun y => tripleOf x y z) fun y y' => tripleOf_mul_mid h3 x y y' z

/-- The triple commutator as a homomorphism in its third variable. -/
def tripleRight (x y : G) : G →* commutator G :=
  MonoidHom.mk' (fun z => tripleOf x y z) fun z z' => tripleOf_mul_right h3 x y z z'

theorem tripleLeft_apply (y z x : G) : tripleLeft h3 y z x = tripleOf x y z := by
  unfold tripleLeft
  rfl

theorem tripleMid_apply (x z y : G) : tripleMid h3 x z y = tripleOf x y z := by
  unfold tripleMid
  rfl

theorem tripleRight_apply (x y z : G) : tripleRight h3 x y z = tripleOf x y z := by
  unfold tripleRight
  rfl

theorem tripleOf_zpow_left (x y z : G) (n : ℤ) :
    tripleOf (x ^ n) y z = tripleOf x y z ^ n := by
  rw [← tripleLeft_apply h3 y z (x ^ n), ← tripleLeft_apply h3 y z x, map_zpow]

theorem tripleOf_zpow_mid (x y z : G) (n : ℤ) :
    tripleOf x (y ^ n) z = tripleOf x y z ^ n := by
  rw [← tripleMid_apply h3 x z (y ^ n), ← tripleMid_apply h3 x z y, map_zpow]

theorem tripleOf_zpow_right (x y z : G) (n : ℤ) :
    tripleOf x y (z ^ n) = tripleOf x y z ^ n := by
  rw [← tripleRight_apply h3 x y (z ^ n), ← tripleRight_apply h3 x y z, map_zpow]

theorem tripleOf_inv_left (x y z : G) : tripleOf x⁻¹ y z = (tripleOf x y z)⁻¹ := by
  rw [← zpow_neg_one x, tripleOf_zpow_left h3, zpow_neg_one]

theorem tripleOf_inv_mid (x y z : G) : tripleOf x y⁻¹ z = (tripleOf x y z)⁻¹ := by
  rw [← zpow_neg_one y, tripleOf_zpow_mid h3, zpow_neg_one]

theorem tripleOf_inv_right (x y z : G) : tripleOf x y z⁻¹ = (tripleOf x y z)⁻¹ := by
  rw [← zpow_neg_one z, tripleOf_zpow_right h3, zpow_neg_one]

/-- The triple commutator is trilinear on powers: the exponents multiply. -/
theorem tripleOf_zpow₃ (x y z : G) (a b c : ℤ) :
    tripleOf (x ^ a) (y ^ b) (z ^ c) = tripleOf x y z ^ (a * b * c) := by
  rw [tripleOf_zpow_left h3, tripleOf_zpow_mid h3, tripleOf_zpow_right h3, ← zpow_mul, ← zpow_mul]
  congr 1
  ring

/-! ### The commutator is bilinear up to triple commutators -/

theorem pairOf_mul_left (x x' y : G) :
    pairOf (x * x') y = pairOf x y * pairOf x' y * (tripleOf x' y x)⁻¹ := by
  refine Subtype.ext ?_
  have hcen := Subgroup.mem_center_iff.mp
    (inv_mem (bracket_mem_center h3 (bracket_mem x' y) x))
  have hab : ⁅x, y⁆ * ⁅x', y⁆ = ⁅x', y⁆ * ⁅x, y⁆ :=
    commutatorElement_eq_one_iff_mul_comm.mp
      (bracket_eq_one h3 (bracket_mem x y) (bracket_mem x' y))
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, coe_pairOf, coe_pairOf, coe_pairOf,
    coe_tripleOf, commutatorElement_mul_left_eq_conj_mul, conj_eq_mul_bracket,
    bracket_inv_left h3 (bracket_mem x' y) x, mul_assoc, ← hcen, ← mul_assoc, ← hab]

theorem pairOf_mul_right (x y y' : G) :
    pairOf x (y * y') = pairOf x y * pairOf x y' * (tripleOf x y' y)⁻¹ := by
  refine Subtype.ext ?_
  have hassoc : ⁅x, y⁆ * y * ⁅x, y'⁆ * y⁻¹ = ⁅x, y⁆ * (y * ⁅x, y'⁆ * y⁻¹) := by group
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, coe_pairOf, coe_pairOf, coe_pairOf,
    coe_tripleOf, commutatorElement_mul_right_eq_mul_conj, hassoc, conj_eq_mul_bracket,
    bracket_inv_left h3 (bracket_mem x y') y, ← mul_assoc]

end Central

end AmitClass3Rank2
