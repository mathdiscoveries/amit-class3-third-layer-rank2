/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.ClassTwoPower
public import AmitClass3Rank2.EndpointSlice

import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The slice `x ∈ H` for an intermediate subgroup

The count sometimes samples the first letter `x` not in `A = [G, G]` but in a larger subgroup `H`
with `A ≤ H ≤ G`, chosen so that the first-letter data still descends modulo `D ^ e`. Two
hypotheses carry that descent:

* `hHA` : `⁅H, A⁆ ≤ D ^ e`, so `⁅x, y⁆` depends on `y` only through its class in `V = G ⧸ A`;
* `htrip` : every triple commutator whose first entry lies in `H` lies in `D ^ e`.

Under them this file builds the two homomorphisms the count needs.

1. `powSliceHom` : `x ↦ x ^ n` is a homomorphism `H → A ⧸ D ^ e`, as soon as the correction term
   `⁅y, x⁆ ^ C(n, 2)` of the class-two power identity lands in `D ^ e`.
2. `bracketHV` : `(x, v) ↦ ⁅x, v⁆` is a pairing `H × V → A ⧸ D ^ e`, a homomorphism in each entry.

Both are stated with `D ^ e` seen inside `G`, as `endpointPowerAmbient`, because the hypotheses
are conditions on commutators of elements of `G`.
-/

public section

namespace AmitClass3Rank2

open scoped commutatorElement

section QuotientAux

variable {G : Type*} [Group G] {N : Subgroup G} [N.Normal] {a b : G}

private theorem mem_of_mk'_eq (h : QuotientGroup.mk' N a = QuotientGroup.mk' N b) :
    a * b⁻¹ ∈ N :=
  (QuotientGroup.eq_one_iff _).mp
    (show QuotientGroup.mk' N (a * b⁻¹) = 1 by rw [map_mul, map_inv, h, mul_inv_cancel])

private theorem mk'_eq_of_mem (h : a * b⁻¹ ∈ N) :
    QuotientGroup.mk' N a = QuotientGroup.mk' N b := by
  have h1 : QuotientGroup.mk' N (a * b⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr h
  rw [map_mul, map_inv, mul_inv_eq_one] at h1
  exact h1

/-- Rearranging a four factor product, used to match the slice value. -/
private theorem comm_rearrange {A : Type*} [CommGroup A] (a b c d : A) :
    a * (b * c * d) = a * b * d * c := by
  simp only [mul_assoc]
  rw [mul_comm c d]

end QuotientAux

/-! ### The third layer powers seen inside `G` -/

section Ambient

variable {G : Type*} [Group G] (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (e : ℤ)
include h3

/-- The subgroup `D ^ e` of `[G, G]`, seen inside `G`. -/
@[expose] def endpointPowerAmbient : Subgroup G :=
  (endpointPower h3 e).map (commutator G).subtype

theorem mem_endpointPowerAmbient {g : G} :
    g ∈ endpointPowerAmbient h3 e ↔ ∃ d : thirdLayer (⊤ : Subgroup G), (d : G) ^ e = g := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (mem_endpointPower h3).mp ha
  · rintro ⟨d, hd⟩
    exact ⟨⟨(d : G) ^ e, zpow_mem (thirdLayer_le_commutator d.2) e⟩,
      (mem_endpointPower h3).mpr ⟨d, rfl⟩, hd⟩

theorem endpointPowerAmbient_le_center : endpointPowerAmbient h3 e ≤ Subgroup.center G := by
  intro g hg
  obtain ⟨d, rfl⟩ := (mem_endpointPowerAmbient h3 e).mp hg
  exact zpow_mem (h3 d.2) e

instance endpointPowerAmbient_normal : (endpointPowerAmbient h3 e).Normal :=
  Subgroup.normal_of_le_center (endpointPowerAmbient_le_center h3 e)

theorem mem_endpointPower_of_coe {a : commutator G}
    (ha : (a : G) ∈ endpointPowerAmbient h3 e) : a ∈ endpointPower h3 e := by
  obtain ⟨d, hd⟩ := (mem_endpointPowerAmbient h3 e).mp ha
  exact (mem_endpointPower h3).mpr ⟨d, hd⟩

theorem mk_eq_one_of_mem_ambient {a : commutator G}
    (ha : (a : G) ∈ endpointPowerAmbient h3 e) :
    QuotientGroup.mk' (endpointPower h3 e) a = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (mem_endpointPower_of_coe h3 e ha)

theorem mk_pairOf_eq_one {x y : G} (hxy : ⁅x, y⁆ ∈ endpointPowerAmbient h3 e) :
    QuotientGroup.mk' (endpointPower h3 e) (pairOf x y) = 1 :=
  mk_eq_one_of_mem_ambient h3 e (by rw [coe_pairOf]; exact hxy)

theorem mk_tripleOf_eq_one {x y z : G} (hxyz : ⁅⁅x, y⁆, z⁆ ∈ endpointPowerAmbient h3 e) :
    QuotientGroup.mk' (endpointPower h3 e) (tripleOf x y z) = 1 :=
  mk_eq_one_of_mem_ambient h3 e (by rw [coe_tripleOf]; exact hxyz)

end Ambient

/-! ### The power map on `H` -/

section SubgroupSlice

variable {G : Type*} [Group G] (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (e : ℤ)
  (H : Subgroup G)
include h3

/-- **The power map on an intermediate subgroup.** If every triple commutator with first entry in
`H` lies in `D ^ e`, the elements of `H` have class at most two modulo `D ^ e`, so the class-two
power identity applies: `x ↦ x ^ n` is a homomorphism as soon as its correction term
`⁅y, x⁆ ^ C(n, 2)` also lies in `D ^ e`. -/
@[expose] def powSliceHom (n : ℤ)
    (htrip : ∀ x ∈ H, ∀ g₁ g₂ : G, ⁅⁅x, g₁⁆, g₂⁆ ∈ endpointPowerAmbient h3 e)
    (hpow : ∀ x ∈ H, x ^ n ∈ commutator G)
    (hcorr : ∀ x ∈ H, ∀ y ∈ H, ⁅y, x⁆ ^ choose2 n ∈ endpointPowerAmbient h3 e) :
    H →* commutator G ⧸ endpointPower h3 e :=
  MonoidHom.mk' (fun x => QuotientGroup.mk' (endpointPower h3 e) ⟨(x : G) ^ n, hpow x x.2⟩)
    (fun x y => by
      have key : ((x : G) * (y : G)) ^ n * ((x : G) ^ n * (y : G) ^ n)⁻¹ ∈
          endpointPowerAmbient h3 e := by
        have hbr : ⁅QuotientGroup.mk' (endpointPowerAmbient h3 e) (y : G),
            QuotientGroup.mk' (endpointPowerAmbient h3 e) (x : G)⁆ =
            QuotientGroup.mk' (endpointPowerAmbient h3 e) ⁅(y : G), (x : G)⁆ :=
          (map_commutatorElement _ _ _).symm
        have hcx : Commute (QuotientGroup.mk' (endpointPowerAmbient h3 e) ⁅(y : G), (x : G)⁆)
            (QuotientGroup.mk' (endpointPowerAmbient h3 e) (x : G)) :=
          commutatorElement_eq_one_iff_commute.mp (by
            rw [← map_commutatorElement]
            exact (QuotientGroup.eq_one_iff _).mpr (htrip y y.2 (x : G) (x : G)))
        have hcy : Commute (QuotientGroup.mk' (endpointPowerAmbient h3 e) ⁅(y : G), (x : G)⁆)
            (QuotientGroup.mk' (endpointPowerAmbient h3 e) (y : G)) :=
          commutatorElement_eq_one_iff_commute.mp (by
            rw [← map_commutatorElement]
            exact (QuotientGroup.eq_one_iff _).mpr (htrip y y.2 (x : G) (y : G)))
        have hc1 : QuotientGroup.mk' (endpointPowerAmbient h3 e) ⁅(y : G), (x : G)⁆ ^
            choose2 n = 1 := by
          rw [← map_zpow]
          exact (QuotientGroup.eq_one_iff _).mpr (hcorr x x.2 y y.2)
        have hid := mul_zpow_eq_zpow_mul_zpow_mul_choose2 hbr hcx hcy n
        rw [hc1, mul_one] at hid
        refine mem_of_mk'_eq ?_
        rw [map_zpow, map_mul, hid, map_mul, map_zpow, map_zpow]
      rw [← map_mul]
      refine mk'_eq_of_mem (mem_endpointPower_of_coe h3 e ?_)
      exact key)

theorem powSliceHom_apply (n : ℤ)
    (htrip : ∀ x ∈ H, ∀ g₁ g₂ : G, ⁅⁅x, g₁⁆, g₂⁆ ∈ endpointPowerAmbient h3 e)
    (hpow : ∀ x ∈ H, x ^ n ∈ commutator G)
    (hcorr : ∀ x ∈ H, ∀ y ∈ H, ⁅y, x⁆ ^ choose2 n ∈ endpointPowerAmbient h3 e) (x : H) :
    powSliceHom h3 e H n htrip hpow hcorr x =
      QuotientGroup.mk' (endpointPower h3 e) ⟨(x : G) ^ n, hpow x x.2⟩ := rfl

/-! ### The first letter pairing on `H × V` -/

/-- **The first letter pairing.** With `⁅H, A⁆` and the triple commutators with first entry in `H`
inside `D ^ e`, the commutator `⁅x, y⁆` for `x ∈ H` is, modulo `D ^ e`, a homomorphism in `x` and
a homomorphism in the class of `y` in `V = G ⧸ A`. -/
@[expose] def bracketHV
    (hHA : ∀ x ∈ H, ∀ a ∈ commutator G, ⁅x, a⁆ ∈ endpointPowerAmbient h3 e)
    (htrip : ∀ x ∈ H, ∀ g₁ g₂ : G, ⁅⁅x, g₁⁆, g₂⁆ ∈ endpointPowerAmbient h3 e) :
    letI := endpointQuotCommGroup h3 e
    H →* (G ⧸ commutator G) →* commutator G ⧸ endpointPower h3 e :=
  letI := endpointQuotCommGroup h3 e
  MonoidHom.mk'
    (fun x => QuotientGroup.lift (commutator G)
      (MonoidHom.mk' (fun y => QuotientGroup.mk' (endpointPower h3 e) (pairOf (x : G) y))
        (fun y y' => by
          rw [pairOf_mul_right h3, map_mul, map_mul, map_inv,
            mk_tripleOf_eq_one h3 e (htrip x x.2 y' y), inv_one, mul_one]))
      (fun a ha => mk_pairOf_eq_one h3 e (hHA x x.2 a ha)))
    (fun x x' => by
      refine MonoidHom.ext fun v => ?_
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
      show QuotientGroup.mk' (endpointPower h3 e) (pairOf ((x : G) * (x' : G)) y) =
        QuotientGroup.mk' (endpointPower h3 e) (pairOf (x : G) y) *
          QuotientGroup.mk' (endpointPower h3 e) (pairOf (x' : G) y)
      rw [pairOf_mul_left h3, map_mul, map_mul, map_inv,
        mk_tripleOf_eq_one h3 e (htrip x' x'.2 y (x : G)), inv_one, mul_one])

theorem bracketHV_mk
    (hHA : ∀ x ∈ H, ∀ a ∈ commutator G, ⁅x, a⁆ ∈ endpointPowerAmbient h3 e)
    (htrip : ∀ x ∈ H, ∀ g₁ g₂ : G, ⁅⁅x, g₁⁆, g₂⁆ ∈ endpointPowerAmbient h3 e)
    (x : H) (y : G) :
    bracketHV h3 e H hHA htrip x (QuotientGroup.mk' (commutator G) y) =
      QuotientGroup.mk' (endpointPower h3 e) (pairOf (x : G) y) := rfl

/-! ### The slice over `H × G ^ m` -/

/-- **The slice `x ∈ H`.** It suffices to count, on `H × G ^ m`, the inputs whose value lies in
`D ^ e` and whose first endpoint pairs `[G, G]` onto `D`: enlarging the first letter back to `G`
only adds inputs. -/
theorem fibreBoundWF_of_subgroup_slice [Finite G] {m : ℕ} {W : WordForm m} {q : ℕ}
    {hq : 2 * q ≤ m} {diag : Fin q → ℤ} (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    (hcount : Nat.card (endpointPower h3 (diag ⟨0, hq_pos⟩)) * Nat.card G ^ m ≤
      Nat.card {p : H × (Fin m → G) //
        Function.Surjective (rightBracketHom h3 (p.2 ⟨0, by omega⟩)) ∧
          ∃ a ∈ endpointPower h3 (diag ⟨0, hq_pos⟩), W.eval h3 (p.1 : G) p.2 = (a : G)}) :
    FibreBoundWF G h3 W := by
  refine fibreBoundWF_of_good_slice h3 hsmith hq_pos (hcount.trans ?_)
  refine Nat.card_le_card_of_injective (fun p => ⟨((p.1.1 : G), p.1.2), p.2.1, p.2.2⟩) ?_
  rintro ⟨⟨x, y⟩, hp⟩ ⟨⟨x', y'⟩, hp'⟩ h
  have h' := congrArg Subtype.val h
  have h1 : (x : G) = x' := by have h'' := congrArg Prod.fst h'; exact h''
  have h2 : y = y' := by have h'' := congrArg Prod.snd h'; exact h''
  exact Subtype.ext (Prod.ext (Subtype.ext h1) h2)

/-! ### The value modulo `D ^ e` over `H × V ^ m` -/

/-- **The slice value for a first letter in `H`.** The class two power map replaces the leading
`x ^ n`, the `H`-pairing replaces the linear tail, and the pair product collapses onto the Smith
form diagonal, so the value modulo `D ^ e` depends only on `x` and on the classes `v i` of the
remaining letters. -/
@[expose] def sliceValueH
    (hHA : ∀ x ∈ H, ∀ a ∈ commutator G, ⁅x, a⁆ ∈ endpointPowerAmbient h3 e)
    (htrip : ∀ x ∈ H, ∀ g₁ g₂ : G, ⁅⁅x, g₁⁆, g₂⁆ ∈ endpointPowerAmbient h3 e)
    {m : ℕ} (W : WordForm m) (hpow : ∀ x ∈ H, x ^ W.n ∈ commutator G) {q : ℕ} (hq : 2 * q ≤ m)
    (f : Fin q → ℤ) (x : H) (v : Fin m → G ⧸ commutator G) :
    commutator G ⧸ endpointPower h3 e :=
  letI := endpointQuotCommGroup h3 e
  QuotientGroup.mk' (endpointPower h3 e) ⟨(x : G) ^ W.n, hpow x x.2⟩ *
        (∏ i : Fin m, bracketHV h3 e H hHA htrip x (v i) ^ W.b i) *
      QuotientGroup.mk' (endpointPower h3 e) (Subgroup.inclusion thirdLayer_le_commutator
        (cubicTail h3 (fun r l s => W.c (r.succ, l.succ, s.succ)) v v v)) *
    ∏ k : Fin q, pairPow h3 e (v ⟨2 * k.val, by omega⟩) (v ⟨2 * k.val + 1, by omega⟩) ^ f k

/-- **The value descent for a first letter in `H`.** If the slice value vanishes at `x` and at the
classes of the remaining letters, the word value lies in `D ^ e`: every triple commutator touching
`x` is absorbed, so only the cubic tail of the remaining letters survives. -/
theorem eval_mem_endpointPower_of_sliceValueH
    (hHA : ∀ x ∈ H, ∀ a ∈ commutator G, ⁅x, a⁆ ∈ endpointPowerAmbient h3 e)
    (htrip : ∀ x ∈ H, ∀ g₁ g₂ : G, ⁅⁅x, g₁⁆, g₂⁆ ∈ endpointPowerAmbient h3 e)
    {m : ℕ} (W : WordForm m) (hpow : ∀ x ∈ H, x ^ W.n ∈ commutator G) {q : ℕ} {hq : 2 * q ≤ m}
    {diag : Fin q → ℤ} (hsmith : IsSmithForm W q hq diag) {f : Fin q → ℤ}
    (hf : ∀ k, diag k = e * f k) (x : H) (y : Fin m → G)
    (h : sliceValueH h3 e H hHA htrip W hpow hq f x
      (fun i => QuotientGroup.mk' (commutator G) (y i)) = 1) :
    ∃ a ∈ endpointPower h3 e, W.eval h3 (x : G) y = (a : G) := by
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
  let tup : Fin (m + 1) → G := Fin.cons (x : G) y
  have h₁ : ∀ l s : Fin (m + 1), QuotientGroup.mk' (endpointPower h3 e)
      (tripleOf (tup 0) (tup l) (tup s) ^ W.c (0, l, s)) = 1 := fun l s => by
    have hz := mk_tripleOf_eq_one h3 e (htrip (x : G) x.2 (tup l) (tup s))
    rw [map_zpow]
    exact (congrArg (fun z : commutator G ⧸ endpointPower h3 e => z ^ W.c (0, l, s)) hz).trans
      (one_zpow _)
  have h₂ : ∀ r s : Fin (m + 1), QuotientGroup.mk' (endpointPower h3 e)
      (tripleOf (tup r) (tup 0) (tup s) ^ W.c (r, 0, s)) = 1 := fun r s => by
    have hz : QuotientGroup.mk' (endpointPower h3 e) (tripleOf (tup r) (x : G) (tup s)) = 1 := by
      rw [tripleOf_swap h3, map_inv,
        mk_tripleOf_eq_one h3 e (htrip (x : G) x.2 (tup r) (tup s)), inv_one]
    rw [map_zpow]
    exact (congrArg (fun z : commutator G ⧸ endpointPower h3 e => z ^ W.c (r, 0, s)) hz).trans
      (one_zpow _)
  have h₃ : ∀ r l : Fin (m + 1), QuotientGroup.mk' (endpointPower h3 e)
      (tripleOf (tup r) (tup l) (tup 0) ^ W.c (r, l, 0)) = 1 := fun r l => by
    have hz : QuotientGroup.mk' (endpointPower h3 e) (tripleOf (tup r) (tup l) (x : G)) = 1 := by
      refine mk_tripleOf_eq_one h3 e ?_
      rw [← commutatorElement_inv]
      exact inv_mem (hHA (x : G) x.2 ⁅tup r, tup l⁆ (bracket_mem _ _))
    rw [map_zpow]
    exact (congrArg (fun z : commutator G ⧸ endpointPower h3 e => z ^ W.c (r, l, 0)) hz).trans
      (one_zpow _)
  have hB : QuotientGroup.mk' (endpointPower h3 e)
        (∏ i : Fin m, pairOf (x : G) (y i) ^ W.b i) =
      ∏ i : Fin m, bracketHV h3 e H hHA htrip x
        (QuotientGroup.mk' (commutator G) (y i)) ^ W.b i := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zpow, bracketHV_mk]
  have hP : QuotientGroup.mk' (endpointPower h3 e) (pairProd h3 W.e y) =
      ∏ k : Fin q, pairPow h3 e (QuotientGroup.mk' (commutator G) (y ⟨2 * k.val, by omega⟩))
        (QuotientGroup.mk' (commutator G) (y ⟨2 * k.val + 1, by omega⟩)) ^ f k := by
    rw [pairProd_of_smith h3 hsmith, map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [pairPow_mk, hf k, zpow_mul, map_zpow]
  have hT : QuotientGroup.mk' (endpointPower h3 e)
        (∏ p : Fin (m + 1) × Fin (m + 1) × Fin (m + 1),
          tripleOf (tup p.1) (tup p.2.1) (tup p.2.2) ^ W.c p) =
      QuotientGroup.mk' (endpointPower h3 e) (Subgroup.inclusion thirdLayer_le_commutator
        (cubicTail h3 (fun r l s => W.c (r.succ, l.succ, s.succ))
          (fun i => QuotientGroup.mk' (commutator G) (y i))
          (fun i => QuotientGroup.mk' (commutator G) (y i))
          (fun i => QuotientGroup.mk' (commutator G) (y i)))) := by
    change QuotientGroup.mk' (endpointPower h3 e) _ =
      QuotientGroup.mk' (endpointPower h3 e) (Subgroup.inclusion thirdLayer_le_commutator
        (∏ r : Fin m, ∏ l : Fin m, ∏ s : Fin m,
          tripleV h3 (QuotientGroup.mk' (commutator G) (y r))
              (QuotientGroup.mk' (commutator G) (y l))
              (QuotientGroup.mk' (commutator G) (y s)) ^ W.c (r.succ, l.succ, s.succ)))
    rw [map_prod, map_prod, map_prod, Fintype.prod_prod_type, Fin.prod_univ_succ]
    simp only [Fintype.prod_prod_type]
    rw [Finset.prod_eq_one fun l _ => Finset.prod_eq_one fun s _ => h₁ l s, one_mul]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Fin.prod_univ_succ, Finset.prod_eq_one fun s _ => h₂ r.succ s, one_mul,
      map_prod, map_prod]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [Fin.prod_univ_succ, h₃, one_mul, map_prod, map_prod]
    refine Finset.prod_congr rfl fun s _ => ?_
    refine congrArg (QuotientGroup.mk' (endpointPower h3 e)) ?_
    rw [map_zpow]
    exact congrArg (fun z : commutator G => z ^ W.c (r.succ, l.succ, s.succ)) (Subtype.ext rfl)
  refine ⟨⟨(x : G) ^ W.n, hpow x x.2⟩ *
    ((∏ i : Fin m, pairOf (x : G) (y i) ^ W.b i) * pairProd h3 W.e y *
      ∏ p : Fin (m + 1) × Fin (m + 1) × Fin (m + 1),
        tripleOf (tup p.1) (tup p.2.1) (tup p.2.2) ^ W.c p), ?_, rfl⟩
  refine (QuotientGroup.eq_one_iff _).mp ?_
  rw [← h]
  change QuotientGroup.mk' (endpointPower h3 e) _ = _
  rw [map_mul, map_mul, map_mul, hB, hP, hT]
  exact comm_rearrange _ _ _ _

/-! ### The count over `H × V ^ m` -/

/-- **The slice `x ∈ H`, counted on letter classes.** The slice condition depends on the
remaining letters only through their classes in `V = G ⧸ A`, and every fibre of
`H × G ^ m → H × V ^ m` has the same size `|A| ^ m`. So it suffices that the good inputs make up
at least `|D ^ e| * |V| ^ m` of `H × V ^ m`, where `e` is the first Smith form diagonal entry. -/
theorem fibreBoundWF_of_subgroup_slice_V [Finite G] {m : ℕ} {W : WordForm m} {q : ℕ}
    {hq : 2 * q ≤ m} {diag : Fin q → ℤ} (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    (hHA : ∀ x ∈ H, ∀ a ∈ commutator G,
      ⁅x, a⁆ ∈ endpointPowerAmbient h3 (diag ⟨0, hq_pos⟩))
    (htrip : ∀ x ∈ H, ∀ g₁ g₂ : G,
      ⁅⁅x, g₁⁆, g₂⁆ ∈ endpointPowerAmbient h3 (diag ⟨0, hq_pos⟩))
    (hpow : ∀ x ∈ H, x ^ W.n ∈ commutator G) {f : Fin q → ℤ}
    (hf : ∀ k, diag k = diag ⟨0, hq_pos⟩ * f k)
    (hcount : Nat.card (endpointPower h3 (diag ⟨0, hq_pos⟩)) *
        Nat.card (G ⧸ commutator G) ^ m ≤
      Nat.card {p : H × (Fin m → G ⧸ commutator G) //
        Function.Surjective (fun a => bracketAV h3 a (p.2 ⟨0, by omega⟩)) ∧
          sliceValueH h3 (diag ⟨0, hq_pos⟩) H hHA htrip W hpow hq f p.1 p.2 = 1}) :
    FibreBoundWF G h3 W := by
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let u₀ : Fin m := ⟨0, by omega⟩
  let πV : (Fin m → G) →* (Fin m → G ⧸ commutator G) :=
    (QuotientGroup.mk' (commutator G)).compLeft (Fin m)
  let φ : H × (Fin m → G) →* H × (Fin m → G ⧸ commutator G) :=
    MonoidHom.prodMap (MonoidHom.id _) πV
  have hφ : Function.Surjective φ := by
    rintro ⟨x, v⟩
    choose y hy using fun i => QuotientGroup.mk'_surjective (commutator G) (v i)
    exact ⟨(x, y), Prod.ext rfl (funext hy)⟩
  let P : H × (Fin m → G ⧸ commutator G) → Prop := fun p =>
    Function.Surjective (fun a => bracketAV h3 a (p.2 u₀)) ∧
      sliceValueH h3 (diag ⟨0, hq_pos⟩) H hHA htrip W hpow hq f p.1 p.2 = 1
  have hk := card_pullback_mul φ hφ P
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun,
    Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin] at hk
  have hpos : 0 < Nat.card H * Nat.card (G ⧸ commutator G) ^ m :=
    Nat.mul_pos Nat.card_pos (pow_pos Nat.card_pos m)
  have hmain : Nat.card (endpointPower h3 (diag ⟨0, hq_pos⟩)) * Nat.card G ^ m ≤
      Nat.card {p : H × (Fin m → G) // P (φ p)} := by
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    rw [hk]
    calc Nat.card H * Nat.card (G ⧸ commutator G) ^ m *
          (Nat.card (endpointPower h3 (diag ⟨0, hq_pos⟩)) * Nat.card G ^ m)
        = Nat.card H * Nat.card G ^ m *
          (Nat.card (endpointPower h3 (diag ⟨0, hq_pos⟩)) *
            Nat.card (G ⧸ commutator G) ^ m) := by ac_rfl
      _ ≤ Nat.card H * Nat.card G ^ m * Nat.card {k // P k} := Nat.mul_le_mul_left _ hcount
  refine fibreBoundWF_of_subgroup_slice h3 H hsmith hq_pos (hmain.trans ?_)
  refine Nat.card_le_card_of_injective
    (fun p => ⟨p.1, ?_, eval_mem_endpointPower_of_sliceValueH h3 (diag ⟨0, hq_pos⟩) H hHA htrip
      W hpow hsmith hf p.1.1 p.1.2 p.2.2⟩) ?_
  · intro d
    obtain ⟨a, ha⟩ := p.2.1 d⁻¹
    refine ⟨a, ?_⟩
    have ha' : ⁅(a : G), p.1.2 u₀⁆ = (d : G)⁻¹ := by
      have h' := congrArg Subtype.val ha; exact h'
    refine Subtype.ext ?_
    change ⁅p.1.2 u₀, (a : G)⁆ = (d : G)
    rw [← commutatorElement_inv, ha', inv_inv]
  · intro p p' h
    exact Subtype.ext (by have h' := congrArg Subtype.val h; exact h')

end SubgroupSlice

end AmitClass3Rank2
