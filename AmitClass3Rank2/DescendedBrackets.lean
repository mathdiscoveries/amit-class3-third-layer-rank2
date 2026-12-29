/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.ExpandedSlice
public import AmitClass3Rank2.SmithForm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Brackets descended to `V = G / [G, G]`, and the word form on `[G, G] × V ^ m`

For a group of class at most three, with `A = [G, G]` and `D = [[G, G], G]` central:

1. `bracketAV : A →* V →* D` and `tripleV : V →* V →* V →* D` are the descended brackets.
2. `linTail` and `cubicTail` collect the linear and the trilinear part of a word form.
3. `eval_of_mem_commutator` evaluates a word form at `x ∈ A`.
4. `eval_mul_pairProd_inv` cancels the residual pairs by a shift of `x`.
-/

public section

namespace AmitClass3Rank2

open scoped commutatorElement

/-! ### Descended brackets -/

section DescendedBrackets

variable {G : Type*} [Group G] (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
include h3

/-- The commutative group structure on `thirdLayer ⊤` (since it is central). -/
@[expose, reducible]
def thirdLayerCommGroup : CommGroup (thirdLayer (⊤ : Subgroup G)) where
  toGroup := inferInstance
  mul_comm a b := Subtype.ext (Subgroup.mem_center_iff.mp (h3 a.2) b.1).symm

/-- Bilinear pairing `A × V → D` descending `(a, y) ↦ ⁅a, y⁆`. -/
@[expose] def bracketAV :
    letI := thirdLayerCommGroup h3
    commutator G →* (G ⧸ commutator G) →* thirdLayer (⊤ : Subgroup G) :=
  letI := thirdLayerCommGroup h3
  { toFun := fun a =>
      QuotientGroup.lift (commutator G)
        { toFun := fun y =>
            ⟨⁅(a : G), y⁆, Subgroup.commutator_mem_commutator a.2 (Subgroup.mem_top y)⟩
          map_one' := Subtype.ext (commutatorElement_one_right _)
          map_mul' := fun y₁ y₂ => Subtype.ext (bracket_mul_right h3 a.2 y₁ y₂) }
        (fun b hb => Subtype.ext (bracket_eq_one h3 a.2 hb))
    map_one' := by
      refine MonoidHom.ext fun v => ?_
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
      exact Subtype.ext (commutatorElement_one_left y)
    map_mul' := fun a₁ a₂ => by
      refine MonoidHom.ext fun v => ?_
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
      exact Subtype.ext (bracket_mul_left h3 a₁.1 a₂.2 y) }

theorem coe_bracketAV (a : commutator G) (y : G) :
    (bracketAV h3 a (QuotientGroup.mk' (commutator G) y) : G) = ⁅(a : G), y⁆ := rfl

theorem bracketAV_eq_one_of_mem_thirdLayer {a : commutator G}
    (ha : (a : G) ∈ thirdLayer (⊤ : Subgroup G)) (v : G ⧸ commutator G) :
    bracketAV h3 a v = 1 := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
  apply Subtype.ext
  rw [coe_bracketAV, Subgroup.coe_one, commutatorElement_eq_one_iff_mul_comm]
  exact (Subgroup.mem_center_iff.mp (h3 ha) y).symm

/-- Trilinear bracket `V × V × V → D` descending `(x, y, z) ↦ ⁅⁅x, y⁆, z⁆`. -/
@[expose] def tripleV :
    letI := thirdLayerCommGroup h3
    (G ⧸ commutator G) →* (G ⧸ commutator G) →* (G ⧸ commutator G) →*
      thirdLayer (⊤ : Subgroup G) :=
  letI := thirdLayerCommGroup h3
  QuotientGroup.lift (commutator G)
    { toFun := fun x =>
        QuotientGroup.lift (commutator G)
          { toFun := fun y => bracketAV h3 (pairOf x y)
            map_one' := by
              refine MonoidHom.ext fun w => ?_
              obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) w
              refine Subtype.ext ?_
              change ⁅⁅x, (1 : G)⁆, z⁆ = 1
              rw [commutatorElement_one_right, commutatorElement_one_left]
            map_mul' := fun y₁ y₂ => by
              refine MonoidHom.ext fun w => ?_
              obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) w
              exact Subtype.ext (by
                have h := congrArg Subtype.val (tripleOf_mul_mid h3 x y₁ y₂ z); exact h) }
          (fun b hb => by
            refine MonoidHom.ext fun w => ?_
            obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) w
            exact Subtype.ext (by
              have h := congrArg Subtype.val (tripleOf_eq_one_of_mem_commutator_mid h3 x hb z)
              exact h))
      map_one' := by
        refine MonoidHom.ext fun u => MonoidHom.ext fun w => ?_
        obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) u
        obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) w
        refine Subtype.ext ?_
        change ⁅⁅(1 : G), y⁆, z⁆ = 1
        rw [commutatorElement_one_left, commutatorElement_one_left]
      map_mul' := fun x₁ x₂ => by
        refine MonoidHom.ext fun u => MonoidHom.ext fun w => ?_
        obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) u
        obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) w
        exact Subtype.ext (by
          have h := congrArg Subtype.val (tripleOf_mul_left h3 x₁ x₂ y z); exact h) }
    (fun a ha => by
      refine MonoidHom.ext fun u => MonoidHom.ext fun w => ?_
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) u
      obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) w
      exact Subtype.ext (by
        have h := congrArg Subtype.val (tripleOf_eq_one_of_mem_commutator_left h3 ha y z)
        exact h))

theorem coe_tripleV (x y z : G) :
    (tripleV h3 (QuotientGroup.mk' (commutator G) x) (QuotientGroup.mk' (commutator G) y)
      (QuotientGroup.mk' (commutator G) z) : G) = ⁅⁅x, y⁆, z⁆ := rfl

theorem tripleV_self (u w : G ⧸ commutator G) : tripleV h3 u u w = 1 := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) u
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) w
  refine Subtype.ext ?_
  change ⁅⁅x, x⁆, z⁆ = 1
  rw [commutatorElement_self, commutatorElement_one_left]

theorem tripleV_jacobi (u v w : G ⧸ commutator G) :
    tripleV h3 u v w * tripleV h3 v w u * tripleV h3 w u v = 1 := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) u
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) w
  exact Subtype.ext (by
    have h := congrArg Subtype.val (tripleOf_jacobi h3 x y z); exact h)

theorem tripleV_eq_bracketAV (x y : G) (w : G ⧸ commutator G) :
    tripleV h3 (QuotientGroup.mk' (commutator G) x) (QuotientGroup.mk' (commutator G) y) w =
      bracketAV h3 (pairOf x y) w := by
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) w
  exact Subtype.ext rfl

end DescendedBrackets

/-! ### Products of residual pairs, linear tails and cubic tails -/

section Tails

variable {G : Type*} [Group G] (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) {m : ℕ}
include h3

/-- The product `∏ i < j, ⁅y i, y j⁆ ^ e i j` in the commutator subgroup. -/
@[expose] def pairProd (e : Fin m → Fin m → ℤ) (y : Fin m → G) : commutator G :=
  letI := derivedCommGroup h3
  ∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j : Fin m => i < j), pairOf (y i) (y j) ^ e i j

/-- The pairing `(x, v) ↦ ∏ i, ⁅x, v i⁆ ^ b i`. -/
@[expose] def linTail (b : Fin m → ℤ) :
    letI := thirdLayerCommGroup h3
    commutator G →* (Fin m → G ⧸ commutator G) →* thirdLayer (⊤ : Subgroup G) :=
  letI := thirdLayerCommGroup h3
  { toFun := fun x =>
      { toFun := fun v => ∏ i : Fin m, bracketAV h3 x (v i) ^ b i
        map_one' := by simp
        map_mul' := fun v₁ v₂ => by
          simp only [Pi.mul_apply, map_mul, mul_zpow, Finset.prod_mul_distrib] }
    map_one' := MonoidHom.ext fun v => by simp
    map_mul' := fun x₁ x₂ => MonoidHom.ext fun v => by
      simp only [MonoidHom.mul_apply, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, mul_zpow,
        Finset.prod_mul_distrib] }

/-- The trilinear form `(v₁, v₂, v₃) ↦ ∏ r l s, ⁅⁅v₁ r, v₂ l⁆, v₃ s⁆ ^ c r l s`. -/
@[expose] def cubicTail (c : Fin m → Fin m → Fin m → ℤ) :
    letI := thirdLayerCommGroup h3
    (Fin m → G ⧸ commutator G) →* (Fin m → G ⧸ commutator G) →*
      (Fin m → G ⧸ commutator G) →* thirdLayer (⊤ : Subgroup G) :=
  letI := thirdLayerCommGroup h3
  { toFun := fun v₁ =>
      { toFun := fun v₂ =>
          { toFun := fun v₃ =>
              ∏ r : Fin m, ∏ l : Fin m, ∏ s : Fin m, tripleV h3 (v₁ r) (v₂ l) (v₃ s) ^ c r l s
            map_one' := by simp
            map_mul' := fun a b => by
              simp only [Pi.mul_apply, map_mul, mul_zpow, Finset.prod_mul_distrib] }
        map_one' := MonoidHom.ext fun v₃ => by simp
        map_mul' := fun a b => MonoidHom.ext fun v₃ => by
          simp only [MonoidHom.mul_apply, MonoidHom.coe_mk, OneHom.coe_mk, Pi.mul_apply, map_mul,
            mul_zpow, Finset.prod_mul_distrib] }
    map_one' := MonoidHom.ext fun v₂ => MonoidHom.ext fun v₃ => by simp
    map_mul' := fun a b => MonoidHom.ext fun v₂ => MonoidHom.ext fun v₃ => by
      simp only [MonoidHom.mul_apply, MonoidHom.coe_mk, OneHom.coe_mk, Pi.mul_apply, map_mul,
        mul_zpow, Finset.prod_mul_distrib] }

theorem pairProd_zpow (e : Fin m → Fin m → ℤ) (n : ℤ) (y : Fin m → G) :
    pairProd h3 e y ^ n = pairProd h3 (fun i j => e i j * n) y := by
  let : CommGroup (commutator G) := derivedCommGroup h3
  change (∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
      pairOf (y i) (y j) ^ e i j) ^ n =
    ∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
      pairOf (y i) (y j) ^ (e i j * n)
  simp only [← Finset.prod_zpow, ← zpow_mul]

theorem pairProd_congr {e e' : Fin m → Fin m → ℤ}
    (h : ∀ i j : Fin m, i < j → ∀ a : commutator G, a ^ e i j = a ^ e' i j) (y : Fin m → G) :
    pairProd h3 e y = pairProd h3 e' y := by
  let : CommGroup (commutator G) := derivedCommGroup h3
  exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj =>
    h i j (Finset.mem_filter.mp hj).2 _

theorem linTail_eq_one_of_mem_thirdLayer (b : Fin m → ℤ) {a : commutator G}
    (ha : (a : G) ∈ thirdLayer (⊤ : Subgroup G)) (v : Fin m → G ⧸ commutator G) :
    linTail h3 b a v = 1 := by
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  change ∏ i : Fin m, bracketAV h3 a (v i) ^ b i = 1
  exact Finset.prod_eq_one fun i _ => by
    rw [bracketAV_eq_one_of_mem_thirdLayer h3 ha, one_zpow]

theorem cubicTail_add (c c' : Fin m → Fin m → Fin m → ℤ) (v₁ v₂ v₃ : Fin m → G ⧸ commutator G) :
    cubicTail h3 (fun r l s => c r l s + c' r l s) v₁ v₂ v₃ =
      cubicTail h3 c v₁ v₂ v₃ * cubicTail h3 c' v₁ v₂ v₃ := by
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  change ∏ r : Fin m, ∏ l : Fin m, ∏ s : Fin m,
      tripleV h3 (v₁ r) (v₂ l) (v₃ s) ^ (c r l s + c' r l s) =
    (∏ r : Fin m, ∏ l : Fin m, ∏ s : Fin m, tripleV h3 (v₁ r) (v₂ l) (v₃ s) ^ c r l s) *
      ∏ r : Fin m, ∏ l : Fin m, ∏ s : Fin m, tripleV h3 (v₁ r) (v₂ l) (v₃ s) ^ c' r l s
  simp only [zpow_add, Finset.prod_mul_distrib]

/-- Evaluating the linear tail on the inverse pair product gives the cubic tail with coefficients
`-(q r l * b s)` for `r < l`, zero otherwise. -/
theorem linTail_pairProd_inv (q : Fin m → Fin m → ℤ) (b : Fin m → ℤ) (y : Fin m → G) :
    linTail h3 b (pairProd h3 q y)⁻¹ (fun i => QuotientGroup.mk' (commutator G) (y i)) =
      cubicTail h3 (fun r l s => if r < l then -(q r l * b s) else 0)
        (fun i => QuotientGroup.mk' (commutator G) (y i))
        (fun i => QuotientGroup.mk' (commutator G) (y i))
        (fun i => QuotientGroup.mk' (commutator G) (y i)) := by
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  let v : Fin m → G ⧸ commutator G := fun i => QuotientGroup.mk' (commutator G) (y i)
  change ∏ s : Fin m, bracketAV h3 (pairProd h3 q y)⁻¹ (v s) ^ b s =
    ∏ r : Fin m, ∏ l : Fin m, ∏ s : Fin m,
      tripleV h3 (v r) (v l) (v s) ^ (if r < l then -(q r l * b s) else 0)
  refine Eq.trans ?_ ((Finset.prod_congr rfl fun r _ => Finset.prod_comm).trans
    Finset.prod_comm).symm
  refine Finset.prod_congr rfl fun s _ => ?_
  have hbr : bracketAV h3 (pairProd h3 q y) (v s) =
      ∏ r : Fin m, ∏ l : Fin m, if r < l then tripleV h3 (v r) (v l) (v s) ^ q r l else 1 := by
    let β : commutator G →* thirdLayer (⊤ : Subgroup G) := (bracketAV h3).flip (v s)
    change β (∏ r : Fin m, ∏ l ∈ Finset.univ.filter (fun l : Fin m => r < l),
      pairOf (y r) (y l) ^ q r l) = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [map_prod, Finset.prod_filter]
    refine Finset.prod_congr rfl fun l _ => ?_
    split_ifs with h
    · rw [map_zpow]
      exact congrArg (fun z => z ^ q r l) (tripleV_eq_bracketAV h3 (y r) (y l) (v s)).symm
    · rfl
  rw [map_inv, MonoidHom.inv_apply, hbr, inv_zpow', ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun l _ => ?_
  split_ifs with h
  · rw [← zpow_mul, mul_neg]
  · rw [one_zpow, zpow_zero]

/-- **Evaluation at `x ∈ [G, G]`.** Every triple with a slot equal to `x` vanishes. -/
theorem eval_of_mem_commutator (W : WordForm m) (x : commutator G) (y : Fin m → G) :
    W.eval h3 (x : G) y = ((x ^ W.n * pairProd h3 W.e y *
      Subgroup.inclusion thirdLayer_le_commutator
        (linTail h3 W.b x (fun i => QuotientGroup.mk' (commutator G) (y i)) *
          cubicTail h3 (fun r l s => W.c (r.succ, l.succ, s.succ))
            (fun i => QuotientGroup.mk' (commutator G) (y i))
            (fun i => QuotientGroup.mk' (commutator G) (y i))
            (fun i => QuotientGroup.mk' (commutator G) (y i))) : commutator G) : G) := by
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  let v : Fin m → G ⧸ commutator G := fun i => QuotientGroup.mk' (commutator G) (y i)
  let ι : thirdLayer (⊤ : Subgroup G) →* commutator G :=
    Subgroup.inclusion thirdLayer_le_commutator
  let tup : Fin (m + 1) → G := Fin.cons (x : G) y
  have hlin : (∏ i : Fin m, pairOf (x : G) (y i) ^ W.b i : commutator G) =
      ι (linTail h3 W.b x v) := by
    change _ = ι (∏ i : Fin m, bracketAV h3 x (v i) ^ W.b i)
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zpow]
    exact congrArg (fun z : commutator G => z ^ W.b i) (Subtype.ext rfl)
  have hcub : (∏ q : Fin (m + 1) × Fin (m + 1) × Fin (m + 1),
        tripleOf (tup q.1) (tup q.2.1) (tup q.2.2) ^ W.c q : commutator G) =
      ι (cubicTail h3 (fun r l s => W.c (r.succ, l.succ, s.succ)) v v v) := by
    change _ = ι (∏ r : Fin m, ∏ l : Fin m, ∏ s : Fin m,
      tripleV h3 (v r) (v l) (v s) ^ W.c (r.succ, l.succ, s.succ))
    have h₁ : ∀ l s : Fin (m + 1), tripleOf (tup 0) (tup l) (tup s) ^ W.c (0, l, s) = 1 :=
      fun l s => by
        have h := tripleOf_eq_one_of_mem_commutator_left h3 (a := (x : G)) x.2 (tup l) (tup s)
        exact (congrArg (fun z : commutator G => z ^ W.c (0, l, s)) h).trans (one_zpow _)
    have h₂ : ∀ r s : Fin (m + 1), tripleOf (tup r) (tup 0) (tup s) ^ W.c (r, 0, s) = 1 :=
      fun r s => by
        have h := tripleOf_eq_one_of_mem_commutator_mid h3 (tup r) (a := (x : G)) x.2 (tup s)
        exact (congrArg (fun z : commutator G => z ^ W.c (r, 0, s)) h).trans (one_zpow _)
    have h₃ : ∀ r l : Fin (m + 1), tripleOf (tup r) (tup l) (tup 0) ^ W.c (r, l, 0) = 1 :=
      fun r l => by
        have h := tripleOf_eq_one_of_mem_commutator_right h3 (tup r) (tup l) (a := (x : G)) x.2
        exact (congrArg (fun z : commutator G => z ^ W.c (r, l, 0)) h).trans (one_zpow _)
    rw [Fintype.prod_prod_type, Fin.prod_univ_succ]
    simp only [Fintype.prod_prod_type]
    rw [Finset.prod_eq_one fun l _ => Finset.prod_eq_one fun s _ => h₁ l s, one_mul, map_prod]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Fin.prod_univ_succ, Finset.prod_eq_one fun s _ => h₂ r.succ s, one_mul, map_prod]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [Fin.prod_univ_succ, h₃, one_mul, map_prod]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [map_zpow]
    exact congrArg (fun z : commutator G => z ^ W.c (r.succ, l.succ, s.succ)) (Subtype.ext rfl)
  change (x : G) ^ W.n * (((∏ i : Fin m, pairOf (x : G) (y i) ^ W.b i) * pairProd h3 W.e y *
      ∏ q : Fin (m + 1) × Fin (m + 1) × Fin (m + 1),
        tripleOf (tup q.1) (tup q.2.1) (tup q.2.2) ^ W.c q : commutator G) : G) = _
  rw [hlin, hcub]
  have hcomm : ∀ a b c d : commutator G, a * (b * c * d) = a * c * (b * d) := fun a b c d => by
    rw [mul_comm b c, mul_assoc c b d, mul_assoc a c]
  have hkey := hcomm (x ^ W.n) (ι (linTail h3 W.b x v)) (pairProd h3 W.e y)
    (ι (cubicTail h3 (fun r l s => W.c (r.succ, l.succ, s.succ)) v v v))
  rw [← map_mul] at hkey
  exact congrArg Subtype.val hkey

/-- **Cancelling the residual pairs.** If every residual pair exponent is absorbed by `W.n`, the
shift `x ↦ x * (∏ i < j, ⁅y i, y j⁆ ^ q i j)⁻¹` removes the pair product and changes only the cubic
tail. -/
theorem eval_mul_pairProd_inv (W : WordForm m) (q : Fin m → Fin m → ℤ)
    (hq : ∀ i j : Fin m, i < j → ∀ a : commutator G, a ^ W.e i j = a ^ (q i j * W.n))
    (x : commutator G) (y : Fin m → G) :
    W.eval h3 ((x * (pairProd h3 q y)⁻¹ : commutator G) : G) y = ((x ^ W.n *
      Subgroup.inclusion thirdLayer_le_commutator
        (linTail h3 W.b x (fun i => QuotientGroup.mk' (commutator G) (y i)) *
          cubicTail h3 (fun r l s => (if r < l then -(q r l * W.b s) else 0) +
              W.c (r.succ, l.succ, s.succ))
            (fun i => QuotientGroup.mk' (commutator G) (y i))
            (fun i => QuotientGroup.mk' (commutator G) (y i))
            (fun i => QuotientGroup.mk' (commutator G) (y i))) : commutator G) : G) := by
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  rw [eval_of_mem_commutator h3 W]
  refine congrArg Subtype.val ?_
  have hpow : pairProd h3 W.e y = pairProd h3 q y ^ W.n := by
    rw [pairProd_zpow h3]; exact pairProd_congr h3 hq y
  have hlin : ∀ v : Fin m → G ⧸ commutator G, linTail h3 W.b (x * (pairProd h3 q y)⁻¹) v =
      linTail h3 W.b x v * linTail h3 W.b (pairProd h3 q y)⁻¹ v := fun v => by
    rw [map_mul, MonoidHom.mul_apply]
  have hcancel : ∀ a b : commutator G, (a * b⁻¹) ^ W.n * b ^ W.n = a ^ W.n := fun a b => by
    rw [mul_zpow, inv_zpow, inv_mul_cancel_right]
  rw [hpow, hcancel, hlin, linTail_pairProd_inv h3, cubicTail_add h3, mul_assoc]

end Tails

end AmitClass3Rank2
