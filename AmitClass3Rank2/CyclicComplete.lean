/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.Defs
public import AmitClass3Rank2.OneDigitTarget
public import AmitClass3Rank2.SmithForm

import AmitClass3Rank2.AbsorbedPairs
import AmitClass3Rank2.CentralPairs
import AmitClass3Rank2.CyclicUnitRow
import AmitClass3Rank2.OneDigit
import AmitClass3Rank2.OneDigitForms
import AmitClass3Rank2.ProportionalCount
import AmitClass3Rank2.RankTwoW
import AmitClass3Rank2.Subcase13b
import AmitClass3Rank2.TailShiftOne
import AmitClass3Rank2.WordReduction
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 22: Complete proof for cyclic third layer

Assembles the full proof of the identity-fibre bound for finite nilpotent groups of class at most
three with cyclic third layer `D = [[G, G], G]`:

1. `powTorsCard`, `card_ker_pow_eq_prod`, `powTorsCard_antitone`, `isCyclic_of_card_ker_le_prime`:
   finite abelian `p`-group torsion tower identities without invoking the structure theorem.
2. `powTorsCard_ge_sq_of_noncyclic_action_pow_p`: unified injection proving
   `p ^ 2 ≤ |(W ^ (p ^ (1 + δ)))[p]|` whenever `(actionMod h3 e).range ^ p` is noncyclic.
3. For a finite `p`-group as above, suppose `e` has valuation `r`, `|D/D^e| = p^t`, `2 ≤ t ≤ r`,
   `|W/W^p| > p²` and `W^(p^r) ≠ ⊥`. Then `cyclic_rank3_budget` gives `p^6 ≤ |W[p^r]| * |Ω|`.
   If `(actionMod h3 e).range ^ p` is noncyclic, the lower bound is also `p^(t+5+δ)`, where
   `δ` is `0` for trivial `endpointPower h3 e` and `1` otherwise.
4. `fibreBoundWF_of_cyclic_pgroup`: full case tree for a Smith-form word on a finite `p`-group
   of class at most three with cyclic third layer.
5. `amit_class_three_cyclic_third_layer`: headline compared theorem lifted across Sylow subgroups,
   free-group automorphisms, and alternating Smith normal form.
-/

public section

namespace AmitClass3Rank2

open scoped commutatorElement
open Multiplicative

/-! ### 1. Finite abelian `p`-group torsion tower -/

section AbelianTower

/-- Cardinality of `(M ^ (p ^ k))[p] = M ^ (p ^ k) ⊓ M[p]`. -/
@[expose] noncomputable def powTorsCard (p : ℕ) (M : Type*) [CommGroup M] (k : ℕ) : ℕ :=
  Nat.card ((powMonoidHom (p ^ k) : M →* M).range ⊓
    (powMonoidHom p : M →* M).ker : Subgroup M)

/-- Telescoping step `|M[p ^ (k + 1)]| = |(M ^ (p ^ k))[p]| * |M[p ^ k]|`. -/
theorem card_ker_pow_succ {M : Type*} [CommGroup M] [Finite M] (p k : ℕ) :
    Nat.card (powMonoidHom (p ^ (k + 1)) : M →* M).ker =
      powTorsCard p M k * Nat.card (powMonoidHom (p ^ k) : M →* M).ker := by
  let K1 : Subgroup M := (powMonoidHom (p ^ (k + 1)) : M →* M).ker
  let Tk : Subgroup M :=
    (powMonoidHom (p ^ k) : M →* M).range ⊓ (powMonoidHom p : M →* M).ker
  let ψ : K1 →* Tk :=
    { toFun := fun x => ⟨x.1 ^ (p ^ k), ⟨x.1, rfl⟩, by
        change (x.1 ^ (p ^ k)) ^ p = 1
        rw [← pow_mul, ← pow_succ]; exact x.2⟩
      map_one' := Subtype.ext (one_pow _)
      map_mul' := fun x y => Subtype.ext (mul_pow x.1 y.1 (p ^ k)) }
  have hsurj : Function.Surjective ψ := by
    rintro ⟨y, ⟨m, hm⟩, hy⟩
    have hm' : m ^ (p ^ k) = y := hm
    have hy' : y ^ p = 1 := hy
    refine ⟨⟨m, by change m ^ (p ^ (k + 1)) = 1; rw [pow_succ, pow_mul, hm', hy']⟩,
      Subtype.ext hm'⟩
  have hker : Nat.card ψ.ker = Nat.card (powMonoidHom (p ^ k) : M →* M).ker :=
    Nat.card_congr
      { toFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
        invFun := fun x => ⟨⟨x.1, by
          have hx : x.1 ^ (p ^ k) = 1 := x.2
          change x.1 ^ (p ^ (k + 1)) = 1
          rw [pow_succ, pow_mul, hx, one_pow]⟩, Subtype.ext x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hsurj).toEquiv
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker, hq, hker]
  rfl

/-- Product formula `|M[p ^ k]| = ∏_{i < k} |(M ^ (p ^ i))[p]|`. -/
theorem card_ker_pow_eq_prod {M : Type*} [CommGroup M] [Finite M] (p k : ℕ) :
    Nat.card (powMonoidHom (p ^ k) : M →* M).ker =
      ∏ i ∈ Finset.range k, powTorsCard p M i := by
  induction k with
  | zero =>
    rw [Finset.prod_range_zero, pow_zero]
    have hbot : (powMonoidHom 1 : M →* M).ker = ⊥ := by
      ext x; simp [powMonoidHom_apply]
    rw [hbot, Subgroup.card_bot]
  | succ k ih =>
    rw [card_ker_pow_succ, ih, Finset.prod_range_succ, mul_comm]

/-- `k ↦ |(M ^ (p ^ k))[p]|` is antitone in `k`. -/
theorem powTorsCard_antitone {M : Type*} [CommGroup M] [Finite M] (p : ℕ) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) : powTorsCard p M k₂ ≤ powTorsCard p M k₁ := by
  have hle : (powMonoidHom (p ^ k₂) : M →* M).range ⊓ (powMonoidHom p : M →* M).ker ≤
      (powMonoidHom (p ^ k₁) : M →* M).range ⊓ (powMonoidHom p : M →* M).ker :=
    inf_le_inf_right _ fun _ ⟨m, hm⟩ => ⟨m ^ (p ^ (k₂ - k₁)), by
      rw [powMonoidHom_apply, ← pow_mul, ← pow_add, Nat.sub_add_cancel hk]; exact hm⟩
  exact Nat.card_le_card_of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

/-- At `k = 0`, `powTorsCard p M 0 = |M ⧸ M ^ p|`. -/
theorem powTorsCard_zero {M : Type*} [CommGroup M] [Finite M] (p : ℕ) :
    powTorsCard p M 0 = Nat.card (M ⧸ (powMonoidHom p : M →* M).range) := by
  rw [powTorsCard, pow_zero, card_quot_pow_eq_card_ker (M := M) p]
  have htop : (powMonoidHom 1 : M →* M).range = ⊤ := by
    rw [eq_top_iff]; intro x _; exact ⟨x, pow_one x⟩
  rw [htop, top_inf_eq]

/-- If `M ^ (p ^ k) ≠ ⊥` in a finite abelian `p`-group `M`, then `p ≤ powTorsCard p M k`. -/
theorem powTorsCard_ge_prime_of_range_ne_bot {p : ℕ} [Fact p.Prime] {M : Type*} [CommGroup M]
    [Finite M] (hMP : IsPGroup p M) {k : ℕ}
    (hne : (powMonoidHom (p ^ k) : M →* M).range ≠ ⊥) :
    p ≤ powTorsCard p M k := by
  have hp : p.Prime := Fact.out
  let R : Subgroup M := (powMonoidHom (p ^ k) : M →* M).range
  have hex : ∃ x : R, x ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hne
    rw [eq_bot_iff]
    intro y hy
    exact congrArg Subtype.val (hall ⟨y, hy⟩)
  obtain ⟨x, hx⟩ := hex
  obtain ⟨kR, hkR⟩ := IsPGroup.iff_card.mp (hMP.to_subgroup R)
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).mp (hkR ▸ orderOf_dvd_natCard x)
  have hm_pos : 1 ≤ m := by
    by_contra hlt
    have hm0 : m = 0 := by omega
    rw [hm0, pow_zero] at hm
    exact hx (orderOf_eq_one_iff.mp hm)
  let y : R := x ^ (p ^ (m - 1))
  have hy_ord : orderOf y = p := by
    dsimp only [y]
    rw [orderOf_pow' x (pow_ne_zero _ hp.ne_zero), hm,
      Nat.gcd_eq_right (pow_dvd_pow p (by omega : m - 1 ≤ m)),
      Nat.pow_div (by omega : m - 1 ≤ m) hp.pos,
      show m - (m - 1) = 1 by omega, pow_one]
  have hsub : Subgroup.zpowers (y : M) ≤
      (powMonoidHom (p ^ k) : M →* M).range ⊓ (powMonoidHom p : M →* M).ker := by
    rw [Subgroup.zpowers_le]
    refine ⟨y.2, ?_⟩
    change (y : M) ^ p = 1
    have hp1 : y ^ p = 1 := by rw [← hy_ord, pow_orderOf_eq_one]
    exact congrArg Subtype.val hp1
  have hy_card : Nat.card (Subgroup.zpowers (y : M)) = p := by
    rw [Nat.card_zpowers, Subgroup.orderOf_coe, hy_ord]
  calc p = Nat.card (Subgroup.zpowers (y : M)) := hy_card.symm
    _ ≤ powTorsCard p M k :=
        Nat.card_le_card_of_injective (Subgroup.inclusion hsub) (Subgroup.inclusion_injective hsub)

/-- A finite abelian `p`-group `A` with `|A[p]| ≤ p` is cyclic. -/
theorem isCyclic_of_card_ker_le_prime {p : ℕ} [Fact p.Prime] {A : Type*} [CommGroup A] [Finite A]
    (hAP : IsPGroup p A) (hker : Nat.card (powMonoidHom p : A →* A).ker ≤ p) :
    IsCyclic A := by
  have hp : p.Prime := Fact.out
  let Ap : Subgroup A := (powMonoidHom p : A →* A).range
  have hq_le : Nat.card (A ⧸ Ap) ≤ p := by
    rw [card_quot_pow_eq_card_ker (M := A) p]; exact hker
  obtain ⟨c, hc⟩ := IsPGroup.iff_card.mp (hAP.to_quotient Ap)
  rcases Nat.eq_zero_or_pos c with rfl | hcpos
  · rw [pow_zero] at hc
    have hsub : Subsingleton (A ⧸ Ap) := (Nat.card_eq_one_iff_unique.mp hc).1
    have htriv : ∀ a : A, a = 1 := eq_one_of_forall_exists_pow hAP fun a => by
      have h1 : QuotientGroup.mk' Ap a = 1 := Subsingleton.elim _ _
      obtain ⟨d', hd'⟩ := (QuotientGroup.eq_one_iff a).mp h1
      exact ⟨d', hd'.symm⟩
    exact ⟨1, fun a => ⟨0, by change (1 : A) ^ (0 : ℤ) = a; rw [zpow_zero, htriv a]⟩⟩
  · have hc1 : c = 1 := by
      have hle : p ^ c ≤ p ^ 1 := by rw [pow_one, ← hc]; exact hq_le
      have := (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
      omega
    have hcard_p : Nat.card (A ⧸ Ap) = p := by rw [hc, hc1, pow_one]
    obtain ⟨gq, hgq⟩ := (isCyclic_of_prime_card hcard_p).exists_generator
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Ap gq
    refine ⟨g, fun a => ?_⟩
    have htriv : ∀ z : A ⧸ Subgroup.zpowers g, z = 1 :=
      eq_one_of_forall_exists_pow (hAP.to_quotient _) fun z => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.zpowers g) z
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hgq (QuotientGroup.mk' Ap x))
        have hmem : x * (g ^ k)⁻¹ ∈ Ap := (QuotientGroup.eq_one_iff _).mp (by
          change QuotientGroup.mk' Ap (x * (g ^ k)⁻¹) = 1
          rw [map_mul, map_inv, map_zpow, hk, mul_inv_cancel])
        obtain ⟨b, hb⟩ := hmem
        have hb' : b ^ p = x * (g ^ k)⁻¹ := hb
        refine ⟨QuotientGroup.mk' (Subgroup.zpowers g) b, ?_⟩
        have hgk : QuotientGroup.mk' (Subgroup.zpowers g) (g ^ k) = 1 :=
          (QuotientGroup.eq_one_iff (g ^ k)).mpr (Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩)
        rw [← map_pow, hb', map_mul, map_inv, hgk, inv_one, mul_one]
    exact Subgroup.mem_zpowers_iff.mp ((QuotientGroup.eq_one_iff a).mp (htriv _))

end AbelianTower

/-! ### 2. Unified injection for noncyclic `(actionMod h3 e).range ^ p` and Eq. (22.1) budget -/

section CyclicBudget

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G] (hP : IsPGroup p G)
  (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
include hP h3

omit hP h3 in
private theorem card_ker_pow_of_cyclic_equiv {D : Type*} [CommGroup D] [Finite D] {d k : ℕ}
    (eD : D ≃* Multiplicative (ZMod (p ^ d))) (hk : k ≤ d) :
    Nat.card (powMonoidHom (p ^ k) : D →* D).ker = p ^ k := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ d) := ⟨pow_ne_zero d hp.ne_zero⟩
  let g : D := eD.symm (ofAdd 1)
  have hord : orderOf g = p ^ d := by
    have h1 : orderOf (ofAdd (1 : ZMod (p ^ d))) = p ^ d := by
      rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
    have h2 := MulEquiv.orderOf_eq eD g
    rw [eD.apply_symm_apply] at h2
    exact h2.symm.trans h1
  have hgen : ∀ x : D, x ∈ Subgroup.zpowers g := fun x => by
    refine Subgroup.mem_zpowers_iff.mpr ⟨((toAdd (eD x)).val : ℤ), ?_⟩
    apply eD.injective
    rw [map_zpow, eD.apply_symm_apply, zpow_natCast]
    apply toAdd.injective
    rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  have hrng : (powMonoidHom (p ^ k) : D →* D).range = Subgroup.zpowers (g ^ (p ^ k)) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hgen y)
      refine Subgroup.mem_zpowers_iff.mpr ⟨m, ?_⟩
      rw [powMonoidHom_apply, ← zpow_natCast, ← zpow_mul, mul_comm ((p ^ k : ℕ) : ℤ) m,
        zpow_mul, zpow_natCast]
    · intro hx
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      refine ⟨g ^ m, ?_⟩
      rw [powMonoidHom_apply, ← zpow_natCast, ← zpow_mul, mul_comm m ((p ^ k : ℕ) : ℤ),
        zpow_mul, zpow_natCast]
  have hrng_card : Nat.card (powMonoidHom (p ^ k) : D →* D).range = p ^ (d - k) := by
    rw [hrng, Nat.card_zpowers, orderOf_pow' g (pow_ne_zero k hp.ne_zero), hord,
      Nat.gcd_eq_right (pow_dvd_pow p hk), Nat.pow_div hk hp.pos]
  have hDcard : Nat.card D = p ^ d := by
    rw [Nat.card_congr eD.toEquiv, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
      ZMod.card]
  have hmul := Subgroup.card_ker_mul_card_range (powMonoidHom (p ^ k) : D →* D)
  rw [hDcard, hrng_card] at hmul
  have hsplit : p ^ d = p ^ k * p ^ (d - k) := by rw [← pow_add, Nat.add_sub_of_le hk]
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos (d - k)) (hmul.trans hsplit)

omit hP h3 in
private theorem subgroup_eq_of_le_of_card_eq {D : Type*} [Group D] [Finite D]
    {H₁ H₂ : Subgroup D} (hle : H₁ ≤ H₂) (hcard : Nat.card H₁ = Nat.card H₂) :
    H₁ = H₂ := by
  classical
  have := Fintype.ofFinite D
  have hfin_card :
      (Finset.univ.filter (· ∈ H₁)).card = (Finset.univ.filter (· ∈ H₂)).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card]
    exact hcard
  have hfin_eq := Finset.eq_of_subset_of_card_le
    (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle (Finset.mem_filter.mp hx).2⟩)
    hfin_card.ge
  ext x
  have hx := Finset.ext_iff.mp hfin_eq x
  simpa using hx

/-- **Unified injection for `h ≥ 2`:** if `D = [[G, G], G]` is cyclic, `e = p ^ r * u_e`
(`p ∤ u_e`), `|D / D ^ e| = p ^ t` with `2 ≤ t`, and `(actionMod h3 e).range ^ p` is noncyclic,
then `p ^ 2 ≤ |(W ^ (p ^ (1 + δ)))[p]|` (where `δ = 0` if `|D ^ e| = 1`, else `1`), and when
`|D ^ e| ≠ 1` we also have `t = r`. -/
theorem powTorsCard_ge_sq_of_noncyclic_action_pow_p
    (hcyc : IsCyclic (thirdLayer (⊤ : Subgroup G)))
    {e u_e : ℤ} {r t : ℕ} (he : e = ((p ^ r : ℕ) : ℤ) * u_e) (hu_e : ¬ (p : ℤ) ∣ u_e)
    (ht2 : 2 ≤ t) (ht_card : Nat.card (thirdLayerMod h3 e).range = p ^ t)
    (hnoncyc_p : letI := endpointQuotCommGroup h3 e
      ¬ IsCyclic (powMonoidHom p : (actionMod h3 e).range →* (actionMod h3 e).range).range) :
    letI := derivedThirdQuotCommGroup h3
    (Nat.card (endpointPower h3 e) ≠ 1 → t = r) ∧
      p ^ 2 ≤ powTorsCard p (commutator G ⧸ derivedThirdLayer G)
        (1 + if Nat.card (endpointPower h3 e) = 1 then 0 else 1) := by
  have hp : p.Prime := Fact.out
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
  let : CommGroup (commutator G ⧸ derivedThirdLayer G) := derivedThirdQuotCommGroup h3
  let D := thirdLayer (⊤ : Subgroup G)
  let W := commutator G ⧸ derivedThirdLayer G
  have hDP : IsPGroup p D := hP.to_subgroup _
  obtain ⟨d, hd_card, ⟨eD⟩⟩ := exists_mulEquiv_zmod_pow_of_isCyclic hDP hcyc
  have hker_card : Nat.card (thirdLayerMod h3 e).ker = Nat.card (endpointPower h3 e) :=
    Nat.card_congr
      { toFun := fun x => ⟨Subgroup.inclusion thirdLayer_le_commutator x.1,
          (QuotientGroup.eq_one_iff _).mp x.2⟩
        invFun := fun a => ⟨⟨a.1.1, by
            obtain ⟨d', hd'⟩ := (mem_endpointPower h3).mp a.2
            exact hd' ▸ Subgroup.zpow_mem _ d'.2 e⟩,
          (QuotientGroup.eq_one_iff _).mpr a.2⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
  have hD_split : p ^ d = p ^ t * Nat.card (endpointPower h3 e) := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (thirdLayerMod h3 e).ker
    have h2 := Nat.card_congr (QuotientGroup.quotientKerEquivRange (thirdLayerMod h3 e)).toEquiv
    rw [h2, ht_card, hker_card, hd_card] at h1
    exact h1
  obtain ⟨c, hc_end⟩ := IsPGroup.iff_card.mp ((hP.to_subgroup (commutator G)).to_subgroup
    (endpointPower h3 e))
  have hd_eq : d = t + c := by
    have hpow : p ^ d = p ^ (t + c) := by rw [hD_split, hc_end, pow_add]
    exact Nat.pow_right_injective hp.two_le hpow
  -- Part 1: When `|D ^ e| ≠ 1`, `t = r`.
  have ht_eq_r : Nat.card (endpointPower h3 e) ≠ 1 → t = r := fun hne1 => by
    have hker_rng : (thirdLayerMod h3 e).ker = (powMonoidHom (p ^ r) : D →* D).range := by
      ext x
      change QuotientGroup.mk (Subgroup.inclusion thirdLayer_le_commutator x) = 1 ↔ _
      rw [QuotientGroup.eq_one_iff, mem_endpointPower h3]
      constructor
      · rintro ⟨x', hx'⟩
        refine ⟨x' ^ u_e, Subtype.ext ?_⟩
        rw [powMonoidHom_apply, Subgroup.coe_pow, Subgroup.coe_zpow, ← zpow_natCast,
          ← zpow_mul, mul_comm u_e _, ← he, hx']
        rfl
      · rintro ⟨x₀, rfl⟩
        obtain ⟨x', hx'⟩ := isPGroup_surjective_zpow hDP hu_e x₀
        refine ⟨x', ?_⟩
        have h1 : x' ^ e = x₀ ^ (p ^ r) := by
          rw [he, mul_comm ((p ^ r : ℕ) : ℤ) u_e, zpow_mul, hx', zpow_natCast]
        rw [← Subgroup.coe_zpow, h1]; rfl
    have : NeZero (p ^ d) := ⟨pow_ne_zero d hp.ne_zero⟩
    let g : D := eD.symm (ofAdd 1)
    have hord : orderOf g = p ^ d := by
      have h1 : orderOf (ofAdd (1 : ZMod (p ^ d))) = p ^ d := by
        rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
      have h2 := MulEquiv.orderOf_eq eD g
      rw [eD.apply_symm_apply] at h2
      exact h2.symm.trans h1
    have hgen : ∀ x : D, x ∈ Subgroup.zpowers g := fun x => by
      refine Subgroup.mem_zpowers_iff.mpr ⟨((toAdd (eD x)).val : ℤ), ?_⟩
      apply eD.injective
      rw [map_zpow, eD.apply_symm_apply, zpow_natCast]
      apply toAdd.injective
      rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    have hpow_z : (powMonoidHom (p ^ r) : D →* D).range = Subgroup.zpowers (g ^ (p ^ r)) := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hgen y)
        refine Subgroup.mem_zpowers_iff.mpr ⟨m, ?_⟩
        rw [powMonoidHom_apply, ← zpow_natCast, ← zpow_mul, mul_comm ((p ^ r : ℕ) : ℤ) m,
          zpow_mul, zpow_natCast]
      · intro hx
        obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
        refine ⟨g ^ m, ?_⟩
        rw [powMonoidHom_apply, ← zpow_natCast, ← zpow_mul, mul_comm m ((p ^ r : ℕ) : ℤ),
          zpow_mul, zpow_natCast]
    have hend_ord : Nat.card (endpointPower h3 e) = p ^ d / Nat.gcd (p ^ d) (p ^ r) := by
      rw [← hker_card, hker_rng, hpow_z, Nat.card_zpowers,
        orderOf_pow' g (pow_ne_zero r hp.ne_zero), hord]
    have hrd : r < d := by
      by_contra hle
      push Not at hle
      rw [Nat.gcd_eq_left (pow_dvd_pow p hle), Nat.div_self (pow_pos hp.pos d)] at hend_ord
      exact hne1 hend_ord
    have hpc : p ^ c = p ^ (d - r) := by
      rw [← hc_end, hend_ord, Nat.gcd_eq_right (pow_dvd_pow p hrd.le), Nat.pow_div hrd.le hp.pos]
    have hc_eq : c = d - r := Nat.pow_right_injective hp.two_le hpc
    omega
  -- Part 2: `ker (thirdLayerMod h3 e) = D[p ^ c]` and unified injection.
  have hker_eq_tors : (thirdLayerMod h3 e).ker = (powMonoidHom (p ^ c) : D →* D).ker := by
    refine subgroup_eq_of_le_of_card_eq (fun x hx => ?_) ?_
    · change x ^ (p ^ c) = 1
      have h1 : (⟨x, hx⟩ : (thirdLayerMod h3 e).ker) ^ (p ^ c) = 1 := by
        rw [← hc_end, ← hker_card]; exact pow_card_eq_one'
      exact congrArg Subtype.val h1
    · rw [hker_card, hc_end, card_ker_pow_of_cyclic_equiv eD (by omega : c ≤ d)]
  have hmod_iff : ∀ x : D, thirdLayerMod h3 e x = 1 ↔ x ^ (p ^ c) = 1 := fun x => by
    change x ∈ (thirdLayerMod h3 e).ker ↔ x ∈ (powMonoidHom (p ^ c) : D →* D).ker
    rw [hker_eq_tors]
  let m₀ : ℕ := c + 1
  let δ : ℕ := if Nat.card (endpointPower h3 e) = 1 then 0 else 1
  have hδ_le : 1 + δ ≤ m₀ := by
    dsimp only [δ, m₀]
    split_ifs with h1
    · omega
    · have hc_pos : 1 ≤ c := by
        by_contra hlt
        have hc0 : c = 0 := by omega
        rw [hc0, pow_zero] at hc_end
        exact h1 hc_end
      omega
  let R_act : Subgroup (actionMod h3 e).range :=
    (powMonoidHom p : (actionMod h3 e).range →* (actionMod h3 e).range).range
  let A_tor : Subgroup R_act := (powMonoidHom p : R_act →* R_act).ker
  let Wm : Subgroup W := (powMonoidHom (p ^ m₀) : W →* W).range
  let Q : Type _ := Wm ⧸ (powMonoidHom p : Wm →* Wm).range
  let Dp : Subgroup D := (powMonoidHom p : D →* D).ker
  have hDp_card : Nat.card Dp = p := by
    have h1 := card_ker_pow_of_cyclic_equiv eD (by omega : 1 ≤ d)
    simpa only [pow_one] using h1
  have hQp : ∀ x : Q, x ^ p = 1 := fun x => by
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective _ x
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨w, rfl⟩
  -- Build injection `A_tor → (Q →* Dp)`.
  have hchoose_v : ∀ ψ : A_tor, ∃ v : G ⧸ commutator G,
      (actionMod h3 e v) ^ p =
        (ψ.1.1.1 : commutator G →* commutator G ⧸ endpointPower h3 e) :=
    fun ψ => by
      obtain ⟨⟨f, v, hv⟩, hf⟩ := ψ.1.2
      refine ⟨v, ?_⟩
      have h1 : (⟨f, ⟨v, hv⟩⟩ : (actionMod h3 e).range) ^ p = ψ.1.1 := hf
      have h2 := congrArg Subtype.val h1
      rw [hv]; exact h2
  let toHom : A_tor → (Q →* Dp) := fun ψ =>
    let v := Classical.choose (hchoose_v ψ)
    have hv : (actionMod h3 e v) ^ p =
        (ψ.1.1.1 : commutator G →* commutator G ⧸ endpointPower h3 e) :=
      Classical.choose_spec (hchoose_v ψ)
    have hψ_p : ∀ a : commutator G, (actionMod h3 e v a) ^ (p * p) = 1 := fun a => by
      have h1 : (ψ.1 : R_act) ^ p = 1 := ψ.2
      have h2 := congrArg (fun x => (x.1.1 : commutator G →* _) a) h1
      change ((ψ.1.1.1 : commutator G →* _) ^ p) a = 1 at h2
      rw [← hv, ← pow_mul] at h2
      exact h2
    let gW : W →* D := QuotientGroup.lift (derivedThirdLayer G)
      ((bracketAV h3).flip v) fun a ha =>
        bracketAV_eq_one_of_mem_thirdLayer h3 (Subgroup.mem_subgroupOf.mp ha) v
    let gWm : Wm →* Dp := (gW.comp Wm.subtype).codRestrict Dp fun w => by
      obtain ⟨w₀, hw₀⟩ := w.2
      obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (derivedThirdLayer G) w₀
      change (gW w.1) ^ p = 1
      have hgw : gW w.1 = (bracketAV h3 a v) ^ (p ^ m₀) := by
        rw [← hw₀, powMonoidHom_apply, map_pow]; rfl
      rw [hgw, ← pow_mul, show p ^ m₀ * p = (p * p) * p ^ c by dsimp [m₀]; ring, pow_mul]
      refine (hmod_iff _).mp ?_
      rw [map_pow, ← actionMod_apply]
      exact hψ_p a
    QuotientGroup.lift (powMonoidHom p : Wm →* Wm).range gWm fun w hw => by
      obtain ⟨w', rfl⟩ := hw
      rw [MonoidHom.mem_ker, powMonoidHom_apply, map_pow]
      have h1 : (gWm w' : D) ^ p = 1 := (gWm w').2
      exact Subtype.ext h1
  have hinj : Function.Injective toHom := by
    intro ψ₁ ψ₂ hEq
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    ext a
    let v₁ := Classical.choose (hchoose_v ψ₁)
    have hv₁ := Classical.choose_spec (hchoose_v ψ₁)
    let v₂ := Classical.choose (hchoose_v ψ₂)
    have hv₂ := Classical.choose_spec (hchoose_v ψ₂)
    let w : W := QuotientGroup.mk' (derivedThirdLayer G) a
    let wm : Wm := ⟨w ^ (p ^ m₀), ⟨w, rfl⟩⟩
    have hq_eq := congrArg Subtype.val
      (DFunLike.congr_fun hEq (QuotientGroup.mk' _ wm))
    have hev₁ :
        (toHom ψ₁ (QuotientGroup.mk' _ wm) : D) = bracketAV h3 a v₁ ^ (p ^ m₀) := by
      change QuotientGroup.lift (derivedThirdLayer G) ((bracketAV h3).flip v₁)
        (fun a ha => bracketAV_eq_one_of_mem_thirdLayer h3 (Subgroup.mem_subgroupOf.mp ha) v₁)
        (w ^ (p ^ m₀)) = _
      rw [map_pow]; rfl
    have hev₂ :
        (toHom ψ₂ (QuotientGroup.mk' _ wm) : D) = bracketAV h3 a v₂ ^ (p ^ m₀) := by
      change QuotientGroup.lift (derivedThirdLayer G) ((bracketAV h3).flip v₂)
        (fun a ha => bracketAV_eq_one_of_mem_thirdLayer h3 (Subgroup.mem_subgroupOf.mp ha) v₂)
        (w ^ (p ^ m₀)) = _
      rw [map_pow]; rfl
    rw [hev₁, hev₂] at hq_eq
    have hdiv1 : ((bracketAV h3 a v₁ * (bracketAV h3 a v₂)⁻¹) ^ p) ^ (p ^ c) = 1 := by
      rw [← pow_mul, show p * p ^ c = p ^ m₀ by dsimp [m₀]; rw [pow_succ'],
        mul_pow, inv_pow, hq_eq, mul_inv_cancel]
    have hmod1 : thirdLayerMod h3 e ((bracketAV h3 a v₁ * (bracketAV h3 a v₂)⁻¹) ^ p) = 1 :=
      (hmod_iff _).mpr hdiv1
    rw [map_pow, map_mul, map_inv, mul_pow, inv_pow, mul_inv_eq_one] at hmod1
    change (ψ₁.1.1.1 : commutator G →* _) a = (ψ₂.1.1.1 : commutator G →* _) a
    rw [← hv₁, ← hv₂]
    exact hmod1
  have hQ_card : Nat.card Q = powTorsCard p W m₀ := by
    rw [card_quot_pow_eq_card_ker (M := Wm) p]
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.1.2, congrArg Subtype.val x.2⟩
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, Subtype.ext y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have : Finite (actionMod h3 e).range :=
    Finite.of_surjective _ (actionMod h3 e).rangeRestrict_surjective
  have hR_P : IsPGroup p R_act := by
    have hact_P : IsPGroup p (actionMod h3 e).range :=
      (hP.to_quotient (commutator G)).to_quotient (actionMod h3 e).ker |>.of_equiv
        (QuotientGroup.quotientKerEquivRange (actionMod h3 e))
    exact hact_P.to_subgroup R_act
  have hAtor_gt : p < Nat.card A_tor := by
    by_contra hle
    push Not at hle
    exact hnoncyc_p (isCyclic_of_card_ker_le_prime hR_P hle)
  have hAtor_ge : p ^ 2 ≤ Nat.card A_tor := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (hR_P.to_subgroup A_tor)
    rw [hk] at hAtor_gt ⊢
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k ≤ 1 := by omega
      have hle : p ^ k ≤ p := (Nat.pow_le_pow_right hp.pos hk1).trans (by rw [pow_one])
      omega
    exact Nat.pow_le_pow_right hp.pos hk2
  have : Finite (Q →* Dp) := Finite.of_injective _ DFunLike.coe_injective
  refine ⟨ht_eq_r, ?_⟩
  calc p ^ 2 ≤ Nat.card A_tor := hAtor_ge
    _ ≤ Nat.card (Q →* Dp) := Nat.card_le_card_of_injective toHom hinj
    _ ≤ Nat.card Q := card_hom_le_of_exp_prime hQp hDp_card
    _ = powTorsCard p W m₀ := hQ_card
    _ ≤ powTorsCard p W (1 + δ) := powTorsCard_antitone p hδ_le

/-- **Section 22.2 & Eq. (22.1) arithmetic budgets** for `|W ⧸ W ^ p| > p ^ 2`,
`W ^ (p ^ r) ≠ ⊥`, and `2 ≤ t ≤ r`:
1. Always `p ^ 4 ≤ |W[p ^ r]|` and `p ^ 2 ≤ |Ω|` (`p ^ 6 ≤ |W[p ^ r]| * |Ω|` for `h = 1`).
2. When `(actionMod h3 e).range ^ p` is noncyclic (`h ≥ 2`),
   `p ^ (t + 5 + δ) ≤ |W[p ^ r]| * |Ω|`. -/
theorem cyclic_rank3_budget (hcyc : IsCyclic (thirdLayer (⊤ : Subgroup G)))
    {e u_e : ℤ} {r t : ℕ} (he : e = ((p ^ r : ℕ) : ℤ) * u_e) (hu_e : ¬ (p : ℤ) ∣ u_e)
    (ht2 : 2 ≤ t) (htr : t ≤ r)
    (ht_card : Nat.card (thirdLayerMod h3 e).range = p ^ t)
    (hWbot : letI := derivedThirdQuotCommGroup h3
      (powMonoidHom (p ^ r) : (commutator G ⧸ derivedThirdLayer G) →*
        commutator G ⧸ derivedThirdLayer G).range ≠ ⊥)
    (hWgt : letI := derivedThirdQuotCommGroup h3
      p ^ 2 < Nat.card ((commutator G ⧸ derivedThirdLayer G) ⧸
        (powMonoidHom p : (commutator G ⧸ derivedThirdLayer G) →*
          commutator G ⧸ derivedThirdLayer G).range)) :
    letI := derivedThirdQuotCommGroup h3
    letI := endpointQuotCommGroup h3 e
    (p ^ 4 ≤ Nat.card (powMonoidHom (p ^ r) : (commutator G ⧸ derivedThirdLayer G) →*
        commutator G ⧸ derivedThirdLayer G).ker) ∧
    (p ^ 6 ≤ Nat.card (powMonoidHom (p ^ r) : (commutator G ⧸ derivedThirdLayer G) →*
        commutator G ⧸ derivedThirdLayer G).ker * Nat.card (oneDigitOmega G p (p ^ r))) ∧
    (¬ IsCyclic (powMonoidHom p : (actionMod h3 e).range →* (actionMod h3 e).range).range →
      p ^ (t + 5 + if Nat.card (endpointPower h3 e) = 1 then 0 else 1) ≤
        Nat.card (powMonoidHom (p ^ r) : (commutator G ⧸ derivedThirdLayer G) →*
          commutator G ⧸ derivedThirdLayer G).ker * Nat.card (oneDigitOmega G p (p ^ r))) := by
  have hp : p.Prime := Fact.out
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
  let : CommGroup (commutator G ⧸ derivedThirdLayer G) := derivedThirdQuotCommGroup h3
  let V := G ⧸ commutator G
  let W := commutator G ⧸ derivedThirdLayer G
  let N := p ^ r
  have hWP : IsPGroup p W := (hP.to_subgroup _).to_quotient _
  have hVP : IsPGroup p V := hP.to_quotient _
  -- Base bounds on `T(k) = powTorsCard p W k`.
  have hT0 : p ^ 3 ≤ powTorsCard p W 0 := by
    rw [powTorsCard_zero]
    obtain ⟨c, hc⟩ := IsPGroup.iff_card.mp (hWP.to_quotient (powMonoidHom p : W →* W).range)
    rw [hc] at hWgt ⊢
    have hc3 : 3 ≤ c := by
      have hlt : 2 < c := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hWgt
      omega
    exact Nat.pow_le_pow_right hp.pos hc3
  have hTr : p ≤ powTorsCard p W r := powTorsCard_ge_prime_of_range_ne_bot hWP hWbot
  have hTk : ∀ k ≤ r, p ≤ powTorsCard p W k := fun k hk =>
    hTr.trans (powTorsCard_antitone p hk)
  -- `|Ω|` bounds via `pairPowMod_props` and `small_radical_quotient`.
  have hNe : (N : ℤ) ∣ e := ⟨u_e, he⟩
  obtain ⟨hPp, hPalt, hPspan, hPrad⟩ := pairPowMod_props hP h3 he hu_e
  let E := oneDigitSubgroup h3 e N
  let D₁ := oneDigitThirdLayer h3 e N
  let P_sub : Subgroup E := D₁ ⊔ (powMonoidHom p : E →* E).range
  let R : Subgroup V :=
    (powMonoidHom p : V →* V).range ⊔ (powMonoidHom N : V →* V).ker
  have hR_idx : R.index = Nat.card (oneDigitOmega G p N) :=
    index_pow_sup_ker_eq_card_range_inf_ker (M := V) p N
  have hP_card : Nat.card (E ⧸ P_sub) = powTorsCard p W r :=
    index_P_eq_card_W_pow_tors h3 e N
  obtain ⟨hSR1, hSR2, -⟩ := small_radical_quotient hPp (pairPowMod (p := p) h3 hNe) hPalt hPspan
    R (fun v => Subgroup.mem_sup_left ⟨v, rfl⟩) hPrad
  obtain ⟨s, hs⟩ := IsPGroup.iff_card.mp (hVP.to_subgroup (oneDigitOmega G p N))
  have hOm2 : p ^ 2 ≤ Nat.card (oneDigitOmega G p N) := by
    rw [hs]
    have hs2 : 2 ≤ s := by
      by_contra hlt
      have hs1 : s ≤ 1 := by omega
      have hRle : R.index ≤ p := by
        rw [hR_idx, hs]
        exact (Nat.pow_le_pow_right hp.pos hs1).trans (by rw [pow_one])
      have h1 := hSR1 hRle
      rw [hP_card] at h1
      have := hp.one_lt
      omega
    exact Nat.pow_le_pow_right hp.pos hs2
  have hOm3_of :
      p ^ 2 ≤ powTorsCard p W r → p ^ 3 ≤ Nat.card (oneDigitOmega G p N) := fun hTr2 => by
    rw [hs]
    have hs3 : 3 ≤ s := by
      by_contra hlt
      have hs2 : s ≤ 2 := by omega
      have hRle : R.index ≤ p ^ 2 := by
        rw [hR_idx, hs]; exact Nat.pow_le_pow_right hp.pos hs2
      have h1 := hSR2 hRle
      rw [hP_card] at h1
      have hlt2 : p < p ^ 2 := by
        calc p = p ^ 1 := (pow_one p).symm
          _ < p ^ 2 := Nat.pow_lt_pow_right hp.one_lt (by omega)
      omega
    exact Nat.pow_le_pow_right hp.pos hs3
  -- General product lower bound on `|W[p ^ r]|`.
  have hW_r2 : p ^ 4 ≤ Nat.card (powMonoidHom N : W →* W).ker := by
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ r)
    rw [show N = p ^ (2 + u) by dsimp [N]; rw [hu], card_ker_pow_eq_prod]
    rw [show 2 + u = (u + 1) + 1 by omega, Finset.prod_range_succ', Finset.prod_range_succ']
    have hprod_ge : 1 ≤ ∏ i ∈ Finset.range u, powTorsCard p W (i + 1 + 1) :=
      Finset.one_le_prod fun i hi =>
        Nat.one_le_of_lt (lt_of_lt_of_le hp.pos (hTk _ (by
          have := Finset.mem_range.mp hi; omega)))
    calc p ^ 4 = p * p ^ 3 := by ring
      _ ≤ powTorsCard p W 1 * powTorsCard p W 0 := Nat.mul_le_mul (hTk 1 (by omega)) hT0
      _ = 1 * powTorsCard p W 1 * powTorsCard p W 0 := by ring
      _ ≤ (∏ i ∈ Finset.range u, powTorsCard p W (i + 1 + 1)) * powTorsCard p W 1 *
            powTorsCard p W 0 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hprod_ge)
  have h6 : p ^ 6 ≤
      Nat.card (powMonoidHom N : W →* W).ker * Nat.card (oneDigitOmega G p N) := by
    calc p ^ 6 = p ^ 4 * p ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul hW_r2 hOm2
  refine ⟨hW_r2, h6, fun hnoncyc_p => ?_⟩
  obtain ⟨ht_eq_r, hT_inj⟩ :=
    powTorsCard_ge_sq_of_noncyclic_action_pow_p hP h3 hcyc he hu_e ht2 ht_card hnoncyc_p
  by_cases hd1 : Nat.card (endpointPower h3 e) = 1
  · simp only [hd1, ↓reduceIte, add_zero] at hT_inj ⊢
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ r)
    have hW_ge : p ^ (r + 3) ≤ Nat.card (powMonoidHom N : W →* W).ker := by
      rw [show N = p ^ (2 + u) by dsimp [N]; rw [hu], card_ker_pow_eq_prod,
        show 2 + u = (u + 1) + 1 by omega, Finset.prod_range_succ', Finset.prod_range_succ']
      have hprod_ge : p ^ u ≤ ∏ i ∈ Finset.range u, powTorsCard p W (i + 1 + 1) := by
        calc p ^ u = ∏ _i ∈ Finset.range u, p := by rw [Finset.prod_const, Finset.card_range]
          _ ≤ ∏ i ∈ Finset.range u, powTorsCard p W (i + 1 + 1) :=
              Finset.prod_le_prod fun i hi => hTk _ (by
                have := Finset.mem_range.mp hi; omega)
      calc p ^ (r + 3) = p ^ u * p ^ 2 * p ^ 3 := by
            rw [hu, ← pow_add, ← pow_add]; congr 1; omega
        _ ≤ (∏ i ∈ Finset.range u, powTorsCard p W (i + 1 + 1)) * powTorsCard p W 1 *
              powTorsCard p W 0 :=
            Nat.mul_le_mul (Nat.mul_le_mul hprod_ge hT_inj) hT0
    calc p ^ (t + 5) = p ^ (t + 3) * p ^ 2 := by rw [← pow_add]
      _ ≤ p ^ (r + 3) * p ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos (by omega))
      _ ≤ Nat.card (powMonoidHom N : W →* W).ker * Nat.card (oneDigitOmega G p N) :=
          Nat.mul_le_mul hW_ge hOm2
  · simp only [hd1, ↓reduceIte] at hT_inj ⊢
    have htr_eq : t = r := ht_eq_r hd1
    have hT2 : p ^ 2 ≤ powTorsCard p W 2 := hT_inj
    have hT1 : p ^ 2 ≤ powTorsCard p W 1 := hT2.trans (powTorsCard_antitone p (by omega))
    by_cases hr3 : 3 ≤ r
    · obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hr3
      have hW_ge : p ^ (r + 4) ≤ Nat.card (powMonoidHom N : W →* W).ker := by
        rw [show N = p ^ (3 + u) by dsimp [N]; rw [hu], card_ker_pow_eq_prod,
          show 3 + u = (u + 2) + 1 by omega, Finset.prod_range_succ', Finset.prod_range_succ',
          Finset.prod_range_succ']
        have hprod_ge : p ^ u ≤ ∏ i ∈ Finset.range u, powTorsCard p W (i + 1 + 1 + 1) := by
          calc p ^ u = ∏ _i ∈ Finset.range u, p := by rw [Finset.prod_const, Finset.card_range]
            _ ≤ ∏ i ∈ Finset.range u, powTorsCard p W (i + 1 + 1 + 1) :=
                Finset.prod_le_prod fun i hi => hTk _ (by
                  have := Finset.mem_range.mp hi; omega)
        calc p ^ (r + 4) = p ^ u * p ^ 2 * p ^ 2 * p ^ 3 := by
              rw [hu, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
          _ ≤ (∏ i ∈ Finset.range u, powTorsCard p W (i + 1 + 1 + 1)) * powTorsCard p W 2 *
                powTorsCard p W 1 * powTorsCard p W 0 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hprod_ge hT2) hT1) hT0
      calc p ^ (t + 5 + 1) = p ^ (r + 4) * p ^ 2 := by rw [htr_eq, ← pow_add]
        _ ≤ Nat.card (powMonoidHom N : W →* W).ker * Nat.card (oneDigitOmega G p N) :=
            Nat.mul_le_mul hW_ge hOm2
    · have hr2 : r = 2 := by omega
      have hOm3 : p ^ 3 ≤ Nat.card (oneDigitOmega G p N) := hOm3_of (by rw [hr2]; exact hT2)
      have hW5 : p ^ 5 ≤ Nat.card (powMonoidHom N : W →* W).ker := by
        rw [show N = p ^ 2 by dsimp [N]; rw [hr2], card_ker_pow_eq_prod,
          Finset.prod_range_succ, Finset.prod_range_one]
        calc p ^ 5 = p ^ 3 * p ^ 2 := by ring
          _ ≤ powTorsCard p W 0 * powTorsCard p W 1 := Nat.mul_le_mul hT0 hT1
      calc p ^ (t + 5 + 1) = p ^ 5 * p ^ 3 := by rw [htr_eq, hr2]; ring
        _ ≤ Nat.card (powMonoidHom N : W →* W).ker * Nat.card (oneDigitOmega G p N) :=
            Nat.mul_le_mul hW5 hOm3

end CyclicBudget

/-! ### 3. Complete `p`-group assembly and the cyclic third-layer theorem -/

section CyclicAssembly

private theorem exists_pow_mul_not_dvd {p : ℕ} [Fact p.Prime] {e : ℤ} (he : e ≠ 0) :
    ∃ (r : ℕ) (u : ℤ), e = ((p ^ r : ℕ) : ℤ) * u ∧ ¬ (p : ℤ) ∣ u := by
  have hp : p.Prime := Fact.out
  have hn : ∀ n : ℕ, n ≠ 0 → ∃ r k : ℕ, n = p ^ r * k ∧ ¬ p ∣ k := fun n => by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn0
      by_cases hd : p ∣ n
      · obtain ⟨m, rfl⟩ := hd
        have hm0 : m ≠ 0 := fun h => hn0 (by simp [h])
        have hlt : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt
        obtain ⟨r, k, hmk, hk⟩ := ih m hlt hm0
        exact ⟨r + 1, k, by rw [pow_succ', mul_assoc, ← hmk], hk⟩
      · exact ⟨0, n, by simp, hd⟩
  obtain ⟨r, k, hnk, hk⟩ := hn e.natAbs (Int.natAbs_ne_zero.mpr he)
  rcases Int.natAbs_eq e with hpos | hneg
  · refine ⟨r, (k : ℤ), ?_, fun hd => hk (Int.ofNat_dvd.mp hd)⟩
    rw [hpos, hnk]; push_cast; ring
  · refine ⟨r, -(k : ℤ), ?_, fun hd => hk (Int.ofNat_dvd.mp (dvd_neg.mp hd))⟩
    have he' : e = -((e.natAbs : ℕ) : ℤ) := by linarith
    rw [he', hnk]; push_cast; ring

/-- **Complete cyclic third-layer `p`-group theorem:** every Smith-form word on a finite
`p`-group of class at most three with cyclic third layer satisfies `FibreBoundWF`. -/
theorem fibreBoundWF_of_cyclic_pgroup {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (hcyc : IsCyclic (thirdLayer (⊤ : Subgroup G)))
    {m q : ℕ} {hq : 2 * q ≤ m} {W : WordForm m} {diag : Fin q → ℤ}
    (hsmith : IsSmithForm W q hq diag) :
    FibreBoundWF G h3 W := by
  classical
  have hp : p.Prime := Fact.out
  have := Fintype.ofFinite G
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · exact fibreBoundWF_of_smith_absorbed hP h3 hcyc hsmith (Or.inl rfl)
  set e : ℤ := diag ⟨0, hq_pos⟩ with he_def
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
  let : CommGroup (commutator G ⧸ derivedThirdLayer G) := derivedThirdQuotCommGroup h3
  by_cases habs : (Int.gcd W.n (Monoid.exponent (commutator G)) : ℤ) ∣ e
  · exact fibreBoundWF_of_smith_absorbed hP h3 hcyc hsmith (Or.inr fun k =>
      dvd_trans habs (hsmith.2.1 ⟨0, hq_pos⟩ k (Fin.mk_le_of_le_val (Nat.zero_le _))))
  obtain ⟨r, u_e, he_fac, hu_e⟩ :=
    exists_pow_mul_not_dvd (p := p) (hsmith.1 ⟨0, hq_pos⟩).ne'
  have he_fac' : e = ((p ^ r : ℕ) : ℤ) * u_e := he_def.trans he_fac
  obtain ⟨E_A_ord, hEA_ord⟩ := IsPGroup.iff_card.mp (hP.to_subgroup (commutator G))
  have hexp_dvd : Monoid.exponent (commutator G) ∣ p ^ E_A_ord := by
    rw [← hEA_ord]
    exact Monoid.exponent_dvd_of_forall_pow_eq_one fun a => pow_card_eq_one'
  obtain ⟨E_A, -, hEA⟩ := (Nat.dvd_prime_pow hp).mp hexp_dvd
  have hgcd_dvd : Int.gcd W.n (Monoid.exponent (commutator G)) ∣ p ^ E_A := by
    rw [← hEA]; exact Nat.gcd_dvd_right _ _
  obtain ⟨s, -, hs⟩ := (Nat.dvd_prime_pow hp).mp hgcd_dvd
  have hrs : r < s := by
    by_contra hge
    apply habs
    rw [hs, he_fac']
    exact dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (pow_dvd_pow p (by omega))) u_e
  have hps_n : ((p ^ s : ℕ) : ℤ) ∣ W.n := by
    rw [← hs]; exact Int.gcd_dvd_left W.n (Monoid.exponent (commutator G))
  have hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n :=
    dvd_trans (Int.ofNat_dvd.mpr (pow_dvd_pow p (by omega))) hps_n
  have hpn : (p : ℤ) ∣ W.n :=
    dvd_trans (Int.ofNat_dvd.mpr (dvd_pow_self p (Nat.succ_ne_zero r))) hpr1_n
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have hunit : ¬ (p : ℤ) ∣ diag ⟨0, hq_pos⟩ := by
      rw [← he_def, he_fac', pow_zero, Nat.cast_one, one_mul]; exact hu_e
    exact fibreBoundWF_of_unit_pair hP h3 hcyc hsmith hq_pos hpn hunit
  have hpe : (p : ℤ) ∣ e :=
    dvd_trans (Int.ofNat_dvd.mpr (dvd_pow_self p (by omega))) ⟨u_e, he_fac'⟩
  by_cases hact : IsCyclic (actionMod h3 e).range
  · exact fibreBoundWF_of_cyclic_action h3 hP hcyc hsmith hq_pos hpn hpe hact
  by_cases h1dig : Nat.card (thirdLayerMod h3 e).range ≤ p
  · exact fibreBoundWF_of_one_digit hP h3 hcyc hsmith hq_pos hr_pos he_fac' hu_e hpr1_n h1dig
  by_cases hWbot : (powMonoidHom (p ^ r) : (commutator G ⧸ derivedThirdLayer G) →*
      commutator G ⧸ derivedThirdLayer G).range = ⊥
  · choose f hf using fun k => hsmith.2.1 ⟨0, hq_pos⟩ k (Fin.mk_le_of_le_val (Nat.zero_le _))
    refine fibreBoundWF_of_central_pairs hP h3 hcyc hsmith fun k a => ?_
    have hdk : diag k = ((p ^ r : ℕ) : ℤ) * (u_e * f k) := by
      rw [hf k, ← he_def, he_fac']; ring
    have ha_pr : QuotientGroup.mk' (derivedThirdLayer G) (a ^ (p ^ r)) = 1 := by
      have hmem : QuotientGroup.mk' (derivedThirdLayer G) a ^ (p ^ r) ∈
          (powMonoidHom (p ^ r) : (commutator G ⧸ derivedThirdLayer G) →*
            commutator G ⧸ derivedThirdLayer G).range :=
        ⟨QuotientGroup.mk' (derivedThirdLayer G) a, rfl⟩
      rw [hWbot, Subgroup.mem_bot, ← map_pow] at hmem
      exact hmem
    have ha_mem : a ^ (p ^ r) ∈ derivedThirdLayer G := (QuotientGroup.eq_one_iff _).mp ha_pr
    have hdk_mem : a ^ diag k ∈ derivedThirdLayer G := by
      rw [hdk, zpow_mul, zpow_natCast]
      exact Subgroup.zpow_mem (derivedThirdLayer G) ha_mem (u_e * f k)
    exact Subgroup.mem_subgroupOf.mp hdk_mem
  by_cases hWle : Nat.card ((commutator G ⧸ derivedThirdLayer G) ⧸
      (powMonoidHom p : (commutator G ⧸ derivedThirdLayer G) →*
        commutator G ⧸ derivedThirdLayer G).range) ≤ p ^ 2
  · exact fibreBoundWF_of_rank_two_W hP h3 hcyc hsmith hWle
  have hWgt : p ^ 2 < Nat.card ((commutator G ⧸ derivedThirdLayer G) ⧸
      (powMonoidHom p : (commutator G ⧸ derivedThirdLayer G) →*
        commutator G ⧸ derivedThirdLayer G).range) := Nat.lt_of_not_ge hWle
  have hDtP : IsPGroup p (thirdLayerMod h3 e).range :=
    ((hP.to_subgroup _).to_quotient _).to_subgroup _
  have hDt_cyc : IsCyclic (thirdLayerMod h3 e).range :=
    isCyclic_of_surjective (thirdLayerMod h3 e).rangeRestrict
      (thirdLayerMod h3 e).rangeRestrict_surjective
  obtain ⟨t, ht_card, ⟨eDt⟩⟩ := exists_mulEquiv_zmod_pow_of_isCyclic hDtP hDt_cyc
  have ht2 : 2 ≤ t := by
    by_contra hlt
    apply h1dig
    rw [ht_card]
    calc p ^ t ≤ p ^ 1 := Nat.pow_le_pow_right hp.pos (by omega)
      _ = p := pow_one p
  have htr : t ≤ r := by
    have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
    let gDt : (thirdLayerMod h3 e).range := eDt.symm (ofAdd 1)
    have hord_g : orderOf gDt = p ^ t := by
      have h1 : orderOf (ofAdd (1 : ZMod (p ^ t))) = p ^ t := by
        rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
      have h2 := MulEquiv.orderOf_eq eDt gDt
      rw [eDt.apply_symm_apply] at h2
      exact h2.symm.trans h1
    obtain ⟨g0, hg0⟩ := isPGroup_surjective_zpow hDtP hu_e gDt
    have hgpr : gDt ^ (p ^ r) = 1 := by
      have h1 : g0 ^ e = 1 := by
        obtain ⟨d, hd⟩ := g0.2
        refine Subtype.ext ?_
        change (g0 : commutator G ⧸ endpointPower h3 e) ^ e = 1
        rw [← hd]
        change QuotientGroup.mk' (endpointPower h3 e)
          (Subgroup.inclusion thirdLayer_le_commutator d) ^ e = 1
        rw [← map_zpow]
        exact mk_zpow_eq_one h3 d.2
      rw [← hg0, ← zpow_natCast, ← zpow_mul, mul_comm u_e _, ← he_fac', h1]
    have hdvd : p ^ t ∣ p ^ r := by rw [← hord_g]; exact orderOf_dvd_of_pow_eq_one hgpr
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
  choose f hf using fun k => hsmith.2.1 ⟨0, hq_pos⟩ k (Fin.mk_le_of_le_val (Nat.zero_le _))
  obtain ⟨hW4, hbud6, hbud_prop⟩ :=
    cyclic_rank3_budget hP h3 hcyc he_fac' hu_e ht2 htr ht_card hWbot hWgt
  by_cases hunit : ∃ i : Fin m, ¬ (p : ℤ) ∣ W.b i
  · by_cases hi_ne : ∃ i : Fin m, i.val ≠ 0 ∧ ¬ (p : ℤ) ∣ W.b i
    · obtain ⟨i₀, hi₀_ne, hi₀_ndvd⟩ := hi_ne
      have hW3 := (Nat.pow_le_pow_right hp.pos (by omega : 3 ≤ 4)).trans hW4
      exact cyclicUnitRow_subcase11 hP h3 hcyc hsmith hq_pos he_def hf he_fac' hu_e hpr1_n
        (by omega) ht_card hi₀_ne hi₀_ndvd hW3
    · push Not at hi_ne
      have hb0 : ¬ (p : ℤ) ∣ W.b ⟨0, by omega⟩ := by
        obtain ⟨i, hi⟩ := hunit
        by_cases h0 : i.val = 0
        · rwa [show (⟨0, by omega⟩ : Fin m) = i from Fin.ext h0.symm]
        · exact absurd (hi_ne i h0) hi
      by_cases hR1 : ∃ y₀ z₀ : G ⧸ commutator G,
          ¬ ∃ d : thirdLayer (⊤ : Subgroup G), d ^ p = tripleV h3 y₀ z₀ y₀
      · have hW2 := (Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ 4)).trans hW4
        exact cyclicUnitRow_subcase12 hP h3 hcyc hsmith hq_pos he_def hf he_fac' hu_e hpr1_n
          (by omega) ht_card hb0 hi_ne hR1 hW2
      · push Not at hR1
        by_cases hA0 : ∃ a₀ : commutator G, a₀ ^ W.n ∈ derivedThirdLayer G ∧
            ∃ y₀ : G ⧸ commutator G,
              ¬ ∃ d : thirdLayer (⊤ : Subgroup G), d ^ p = bracketAV h3 a₀ y₀
        · have hp3 := prime_eq_three_of_tripleV_alt hP h3 hcyc (by omega : 1 ≤ t) ht_card hR1
          have hW1 : p ≤ Nat.card (powMonoidHom (p ^ r) :
              (commutator G ⧸ derivedThirdLayer G) →*
                commutator G ⧸ derivedThirdLayer G).ker :=
            (by simpa only [pow_one] using
              Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ 4) : p ≤ p ^ 4).trans hW4
          exact cyclicUnitRow_subcase13a hP h3 hp3 hcyc hsmith hq_pos he_def hf he_fac' hpr1_n
            (by omega) ht_card hb0 hi_ne hA0 hW1
        · push Not at hA0
          exact cyclicUnitRow_subcase13b hP h3 hcyc hsmith hq_pos he_def hf he_fac' hpr1_n
            ht2 htr ht_card hb0 hi_ne hR1 hA0
  · push Not at hunit
    by_cases hh1 : IsCyclic (powMonoidHom p : (actionMod h3 e).range →*
        (actionMod h3 e).range).range
    · exact fibreBoundWF_of_tail_shift_h1 h3 hP hcyc hsmith hq_pos he_def hf he_fac' hu_e hpr1_n
        hr_pos ht2 ht_card hunit hh1 hbud6
    · exact fibreBoundWF_of_proportional_oneDigitH hP h3 hcyc hsmith hq_pos he_def hf he_fac'
        hu_e hpr1_n hr_pos ht2 ht_card hunit (hbud_prop hh1)

/-- The identity-fibre bound when the third lower central term `[[G, G], G]` is cyclic. -/
theorem amit_class_three_cyclic_third_layer
    (G : Type*) [Group G] [Finite G] [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 3)
    (hlayer : IsCyclic (thirdLayer (⊤ : Subgroup G)))
    (k : ℕ) (hk : 1 ≤ k) (w : FreeGroup (Fin k)) :
    Nat.card G ^ (k - 1) ≤ Nat.card (identityFibre G w) := by
  change FibreBound G w
  refine fibreBound_of_cyclic_pgroup_case (fun p _ P _ _ _ hP hclassP hcycP k' hk' w' => ?_)
    G hclass hlayer k hk w
  cases k' with
  | zero => omega
  | succ m =>
    refine fibreBound_of_zpow_mul (fun n v hv => ?_) w'
    have h3 : thirdLayer (⊤ : Subgroup P) ≤ Subgroup.center P :=
      thirdLayer_top_le_center hclassP
    obtain ⟨W, -, hiff⟩ := exists_wordForm_of_commutator h3 n hv
    rw [hiff]
    obtain ⟨W', q, hq, diag, hsf, hsmith⟩ := exists_smith_wordForm h3 W
    unfold FibreBoundWF
    rw [hsf.2]
    exact fibreBoundWF_of_cyclic_pgroup hP h3 hcycP hsmith

end CyclicAssembly

end AmitClass3Rank2
