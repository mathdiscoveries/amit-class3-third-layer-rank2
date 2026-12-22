/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.CyclicCount
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.BilinearMap

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Alternating forms of small rank

Inputs for the choice of the first letter in Section 17. An alternating pairing
`b : V → V → P` into a group of exponent `p`, whose values generate `P`, is read on a quotient
`V / R` of exponent `p` by a subgroup `R` of its radical.

1. If `|V / R| ≤ p` then the pairing is trivial; if `|V / R| ≤ p ^ 2` then `|P| ≤ p`.
2. If `|V / R| = p ^ 3` and `|P| = p ^ 2`, then `b y` maps onto `P` for every `y` outside a proper
   subgroup of `V`.
3. `card_mixture`: a count which is better by a factor `p` on part of the first letters.
-/

public section

namespace AmitClass3Rank2

/-! ### 1. Alternating bilinear maps on spaces of dimension at most three -/

section Linear

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [Module.Finite K M]
  [AddCommGroup N] [Module K N] (b : M →ₗ[K] M →ₗ[K] N) (halt : ∀ x, b x x = 0)

omit [Module.Finite K M] in
include halt in
/-- An alternating bilinear map is antisymmetric. -/
theorem alt_swap (x y : M) : b x y = -b y x := by
  have h := halt (x + y)
  rw [map_add b, LinearMap.add_apply, map_add, map_add, halt, halt, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

include halt in
/-- An alternating bilinear map on a line vanishes. -/
theorem alt_eq_zero_of_finrank_le_one (hM : Module.finrank K M ≤ 1) (x y : M) : b x y = 0 := by
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp hM
  obtain ⟨c, rfl⟩ := hv x
  obtain ⟨d, rfl⟩ := hv y
  rw [map_smul, map_smul, LinearMap.smul_apply, halt, smul_zero, smul_zero]

include halt in
/-- The values of an alternating bilinear map on a plane are multiples of one vector. -/
theorem alt_values_of_finrank_le_two (hM : Module.finrank K M ≤ 2) :
    ∃ n₀ : N, ∀ x y, ∃ c : K, b x y = c • n₀ := by
  rcases Nat.lt_or_ge (Module.finrank K M) 2 with h1 | h2
  · exact ⟨0, fun x y => ⟨0, by
      rw [smul_zero, alt_eq_zero_of_finrank_le_one b halt (Nat.le_of_lt_succ h1)]⟩⟩
  · let e := Module.finBasisOfFinrankEq K M (le_antisymm hM h2)
    refine ⟨b (e 0) (e 1), fun x y =>
      ⟨e.repr x 0 * e.repr y 1 - e.repr x 1 * e.repr y 0, ?_⟩⟩
    have hx := e.sum_repr x
    have hy := e.sum_repr y
    rw [Fin.sum_univ_two] at hx hy
    conv_lhs => rw [← hx, ← hy]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, halt,
      alt_swap b halt (e 1) (e 0)]
    module

include halt in
/-- For an alternating bilinear map from a space of dimension three to a plane, all the values lie
in the range of `b y`, for `y` outside a plane. -/
theorem alt_range_of_finrank_three (hM : Module.finrank K M = 3) [Module.Finite K N]
    (hN : Module.finrank K N ≤ 2) :
    ∃ a : M →ₗ[K] K, a ≠ 0 ∧ ∀ y, a y ≠ 0 → ∀ x z, ∃ w, b y w = b x z := by
  let e := Module.finBasisOfFinrankEq K M hM
  let n : Fin 3 → N := ![b (e 1) (e 2), b (e 2) (e 0), b (e 0) (e 1)]
  have hdep : ¬ LinearIndependent K n := fun h => by
    have h1 := h.fintype_card_le_finrank
    rw [Fintype.card_fin] at h1
    omega
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hdep
  have hc' : c 0 • b (e 1) (e 2) + c 1 • b (e 2) (e 0) + c 2 • b (e 0) (e 1) = 0 := by
    rw [Fin.sum_univ_three] at hc
    exact hc
  let a : M →ₗ[K] K := ∑ j, c j • e.coord j
  have ha : ∀ y, a y = c 0 * e.repr y 0 + c 1 * e.repr y 1 + c 2 * e.repr y 2 := fun y => by
    change (∑ j, c j • e.coord j) y = _
    rw [LinearMap.sum_apply, Fin.sum_univ_three]
    rfl
  refine ⟨a, fun h0 => hi ?_, fun y hy x z => ?_⟩
  · have h1 : a (e i) = 0 := by rw [h0, LinearMap.zero_apply]
    have h2 : a (e i) = c i := by
      change (∑ j, c j • e.coord j) (e i) = _
      rw [LinearMap.sum_apply, Finset.sum_eq_single i]
      · rw [LinearMap.smul_apply, Module.Basis.coord_apply, e.repr_self, Finsupp.single_eq_same,
          smul_eq_mul, mul_one]
      · intro j _ hj
        rw [LinearMap.smul_apply, Module.Basis.coord_apply, e.repr_self,
          Finsupp.single_eq_of_ne hj, smul_zero]
      · exact fun h => absurd (Finset.mem_univ i) h
    rw [← h2, h1]
  · have hyr := e.sum_repr y
    rw [Fin.sum_univ_three] at hyr
    have h10 := alt_swap b halt (e 1) (e 0)
    have h21 := alt_swap b halt (e 2) (e 1)
    have h02 := alt_swap b halt (e 0) (e 2)
    have hz : ∀ k : K, (-k) • (c 0 • b (e 1) (e 2) + c 1 • b (e 2) (e 0) +
        c 2 • b (e 0) (e 1)) = 0 := fun k => by rw [hc', smul_zero]
    have key : ∀ j, ∃ w, b y w = a y • n j := fun j => by
      have hy0 : b y (e 0) = e.repr y 2 • b (e 2) (e 0) - e.repr y 1 • b (e 0) (e 1) := by
        conv_lhs => rw [← hyr]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, halt, h10]
        module
      have hy1 : b y (e 1) = e.repr y 0 • b (e 0) (e 1) - e.repr y 2 • b (e 1) (e 2) := by
        conv_lhs => rw [← hyr]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, halt, h21]
        module
      have hy2 : b y (e 2) = e.repr y 1 • b (e 1) (e 2) - e.repr y 0 • b (e 2) (e 0) := by
        conv_lhs => rw [← hyr]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, halt, h02]
        module
      rw [ha]
      fin_cases j
      · refine ⟨c 1 • e 2 - c 2 • e 1, ?_⟩
        change _ = _ • b (e 1) (e 2)
        rw [map_sub, map_smul, map_smul, hy1, hy2]
        exact sub_eq_zero.mp (Eq.trans (by module) (hz (e.repr y 0)))
      · refine ⟨c 2 • e 0 - c 0 • e 2, ?_⟩
        change _ = _ • b (e 2) (e 0)
        rw [map_sub, map_smul, map_smul, hy0, hy2]
        exact sub_eq_zero.mp (Eq.trans (by module) (hz (e.repr y 1)))
      · refine ⟨c 0 • e 1 - c 1 • e 0, ?_⟩
        change _ = _ • b (e 0) (e 1)
        rw [map_sub, map_smul, map_smul, hy0, hy1]
        exact sub_eq_zero.mp (Eq.trans (by module) (hz (e.repr y 2)))
    choose w hw using key
    have hn : b x z = (e.repr x 1 * e.repr z 2 - e.repr x 2 * e.repr z 1) • n 0 +
        (e.repr x 2 * e.repr z 0 - e.repr x 0 * e.repr z 2) • n 1 +
        (e.repr x 0 * e.repr z 1 - e.repr x 1 * e.repr z 0) • n 2 := by
      change _ = _ • b (e 1) (e 2) + _ • b (e 2) (e 0) + _ • b (e 0) (e 1)
      have hx := e.sum_repr x
      have hz := e.sum_repr z
      rw [Fin.sum_univ_three] at hx hz
      conv_lhs => rw [← hx, ← hz]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, halt, h10, h21, h02]
      module
    refine ⟨(a y)⁻¹ • ((e.repr x 1 * e.repr z 2 - e.repr x 2 * e.repr z 1) • w 0 +
        (e.repr x 2 * e.repr z 0 - e.repr x 0 * e.repr z 2) • w 1 +
        (e.repr x 0 * e.repr z 1 - e.repr x 1 * e.repr z 0) • w 2), ?_⟩
    rw [map_smul, map_add, map_add, map_smul, map_smul, map_smul, hw, hw, hw, hn,
      smul_comm _ (a y), smul_comm _ (a y), smul_comm _ (a y), ← smul_add, ← smul_add,
      inv_smul_smul₀ hy]

end Linear

/-- The three rank statements for a biadditive map of finite spaces over `ZMod p`. -/
theorem additive_small_forms {p : ℕ} [Fact p.Prime] {L N : Type*} [AddCommGroup L]
    [AddCommGroup N] [Module (ZMod p) L] [Module (ZMod p) N] [Finite L] [Finite N]
    (b : L →+ L →+ N) (halt : ∀ x, b x x = 0) :
    (Nat.card L ≤ p → ∀ x y, b x y = 0) ∧
      (Nat.card L ≤ p ^ 2 → ∃ n₀ : N, ∀ x y, ∃ c : ℕ, b x y = c • n₀) ∧
      (Nat.card L = p ^ 3 → Nat.card N ≤ p ^ 2 →
        ∃ a : L →+ ZMod p, a ≠ 0 ∧ ∀ y, a y ≠ 0 → ∀ x z, ∃ w, b y w = b x z) := by
  have hp : p.Prime := Fact.out
  let B : L →ₗ[ZMod p] L →ₗ[ZMod p] N := AddMonoidHom.toZModLinearMap p
    (AddMonoidHom.mk' (fun x => AddMonoidHom.toZModLinearMap p (b x)) fun x y =>
      LinearMap.ext fun z => by
        change b (x + y) z = b x z + b y z
        rw [map_add, AddMonoidHom.add_apply])
  have hB : ∀ x y, B x y = b x y := fun _ _ => rfl
  have hBalt : ∀ x, B x x = 0 := halt
  have hL : Nat.card L = p ^ Module.finrank (ZMod p) L := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := L)
    rwa [Nat.card_zmod] at h
  have hN : Nat.card N = p ^ Module.finrank (ZMod p) N := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := N)
    rwa [Nat.card_zmod] at h
  refine ⟨fun h => ?_, fun h => ?_, fun h hN2 => ?_⟩
  · refine alt_eq_zero_of_finrank_le_one B hBalt ?_
    rw [hL] at h
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp (by rwa [pow_one])
  · rw [hL] at h
    obtain ⟨n₀, hn₀⟩ := alt_values_of_finrank_le_two B hBalt
      ((Nat.pow_le_pow_iff_right hp.one_lt).mp h)
    refine ⟨n₀, fun x y => ?_⟩
    obtain ⟨c, hc⟩ := hn₀ x y
    refine ⟨c.val, ?_⟩
    rw [← hB, hc, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  · rw [hL] at h
    rw [hN] at hN2
    obtain ⟨a, ha, hsurj⟩ := alt_range_of_finrank_three B hBalt
      (Nat.pow_right_injective hp.two_le h) ((Nat.pow_le_pow_iff_right hp.one_lt).mp hN2)
    exact ⟨a.toAddMonoidHom, fun h0 => ha (LinearMap.ext fun x => DFunLike.congr_fun h0 x), hsurj⟩

/-! ### 2. Alternating pairings of groups -/

section Groups

variable {p : ℕ} [Fact p.Prime] {V P : Type*} [CommGroup V] [CommGroup P]

/-- A pairing descends to the quotient by a subgroup of its radical. -/
def descendPairing (b : V →* V →* P) (R : Subgroup V) (hl : ∀ r ∈ R, ∀ v, b r v = 1)
    (hr : ∀ r ∈ R, ∀ v, b v r = 1) : V ⧸ R →* V ⧸ R →* P :=
  QuotientGroup.lift R
    (MonoidHom.mk' (fun v => QuotientGroup.lift R (b v) fun r hr' => hr r hr' v) fun v v' =>
      MonoidHom.ext fun w => by
        obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective R w
        change b (v * v') w = b v w * b v' w
        rw [map_mul, MonoidHom.mul_apply])
    fun r hr' => MonoidHom.ext fun w => by
      obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective R w
      exact hl r hr' w

variable [Finite V] [Finite P] (hP : ∀ x : P, x ^ p = 1) (b : V →* V →* P)
  (halt : ∀ v, b v v = 1) (hspan : Subgroup.closure {x | ∃ u v, b u v = x} = ⊤)
  (R : Subgroup V) (hR : ∀ v : V, v ^ p ∈ R) (hl : ∀ r ∈ R, ∀ v, b r v = 1)

omit [Finite V] [Finite P] in
include halt in
/-- An alternating pairing of groups is antisymmetric. -/
theorem pairing_antisymm (u v : V) : b u v = (b v u)⁻¹ := by
  have h := halt (u * v)
  rw [map_mul b, MonoidHom.mul_apply, map_mul, map_mul, halt, halt, one_mul, mul_one] at h
  exact eq_inv_of_mul_eq_one_left h

include hP halt hspan hR hl in
/-- **Small radical quotients.** For an alternating pairing with values generating `P`, of
exponent `p`, and a subgroup `R` of the radical with `V / R` of exponent `p`: the group `P` is
trivial if `[V : R] ≤ p`, and has order at most `p` if `[V : R] ≤ p ^ 2`. If `[V : R] = p ^ 3` and
`|P| ≤ p ^ 2`, then `b y` maps onto `P` for every `y` outside a proper subgroup. -/
theorem small_radical_quotient :
    (R.index ≤ p → Nat.card P = 1) ∧ (R.index ≤ p ^ 2 → Nat.card P ≤ p) ∧
      (R.index = p ^ 3 → Nat.card P ≤ p ^ 2 →
        ∃ N : Subgroup V, N ≠ ⊤ ∧ ∀ y, y ∉ N → Function.Surjective (b y)) := by
  have hp : p.Prime := Fact.out
  have hr : ∀ r ∈ R, ∀ v, b v r = 1 := fun r hr' v => by
    rw [pairing_antisymm b halt, hl r hr', inv_one]
  have hL : ∀ x : V ⧸ R, x ^ p = 1 := fun x => by
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective R x
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (hR v)
  let : Module (ZMod p) (Additive (V ⧸ R)) := AddCommGroup.zmodModule (n := p) fun x => by
    exact congrArg Additive.ofMul (hL x.toMul)
  let : Module (ZMod p) (Additive P) := AddCommGroup.zmodModule (n := p) fun x => by
    exact congrArg Additive.ofMul (hP x.toMul)
  have : Finite (Additive (V ⧸ R)) := inferInstanceAs (Finite (V ⧸ R))
  have : Finite (Additive P) := ‹Finite P›
  let B : Additive (V ⧸ R) →+ Additive (V ⧸ R) →+ Additive P :=
    AddMonoidHom.mk' (fun x => MonoidHom.toAdditive (descendPairing b R hl hr x.toMul)) fun x y =>
      AddMonoidHom.ext fun z => by
        change Additive.ofMul (descendPairing b R hl hr (x.toMul * y.toMul) z.toMul) =
          Additive.ofMul (descendPairing b R hl hr x.toMul z.toMul *
            descendPairing b R hl hr y.toMul z.toMul)
        rw [map_mul, MonoidHom.mul_apply]
  let μ : V → Additive (V ⧸ R) := fun v => Additive.ofMul (QuotientGroup.mk' R v)
  have hμ : Function.Surjective μ := QuotientGroup.mk'_surjective R
  have hB : ∀ u v : V, B (μ u) (μ v) = Additive.ofMul (b u v) := fun _ _ => rfl
  have hBalt : ∀ x, B x x = 0 := fun x => by
    obtain ⟨v, rfl⟩ := hμ x
    rw [hB, halt, ofMul_one]
  obtain ⟨F1, F2, F3⟩ := additive_small_forms (p := p) B hBalt
  refine ⟨fun h => ?_, fun h => ?_, fun h hP2 => ?_⟩
  · have hbot : Subgroup.closure {x | ∃ u v, b u v = x} = ⊥ := by
      refine Subgroup.closure_eq_bot_iff.mpr ?_
      rintro _ ⟨u, v, rfl⟩
      exact Additive.ofMul.injective ((hB u v).symm.trans (F1 h _ _))
    rw [hspan] at hbot
    rw [← Subgroup.card_top, hbot, Subgroup.card_bot]
  · obtain ⟨n₀, hn₀⟩ := F2 h
    have hle : Subgroup.closure {x | ∃ u v, b u v = x} ≤ Subgroup.zpowers n₀.toMul := by
      refine (Subgroup.closure_le _).mpr ?_
      rintro _ ⟨u, v, rfl⟩
      obtain ⟨c, hc⟩ := hn₀ (μ u) (μ v)
      rw [hB] at hc
      refine Subgroup.mem_zpowers_iff.mpr ⟨c, ?_⟩
      rw [zpow_natCast]
      exact (Additive.ofMul.injective hc).symm
    rw [hspan, top_le_iff] at hle
    rw [← Subgroup.card_top, ← hle, Nat.card_zpowers]
    exact Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one (hP _))
  · obtain ⟨a, ha, hsurj⟩ := F3 h hP2
    let α : V →* Multiplicative (ZMod p) := MonoidHom.mk'
      (fun v => Multiplicative.ofAdd (a (μ v))) fun u v => by
        rw [← ofAdd_add, ← map_add]
        rfl
    refine ⟨α.ker, fun htop => ha (AddMonoidHom.ext fun x => ?_), fun y hy => ?_⟩
    · obtain ⟨v, rfl⟩ := hμ x
      have hv' : v ∈ α.ker := htop ▸ Subgroup.mem_top v
      exact Multiplicative.ofAdd.injective (MonoidHom.mem_ker.mp hv')
    · have hy' : a (μ y) ≠ 0 := fun h0 =>
        hy (MonoidHom.mem_ker.mpr (congrArg Multiplicative.ofAdd h0))
      refine MonoidHom.range_eq_top.mp (top_le_iff.mp ?_)
      rw [← hspan, Subgroup.closure_le]
      rintro _ ⟨u, v, rfl⟩
      obtain ⟨w, hw⟩ := hsurj _ hy' (μ u) (μ v)
      obtain ⟨w', rfl⟩ := hμ w
      rw [hB, hB] at hw
      exact ⟨w', Additive.ofMul.injective hw⟩

end Groups

/-! ### 3. Selection counts for the first letter -/

section Selection

variable {p : ℕ} [Fact p.Prime] {V : Type*} [CommGroup V] [Finite V]

/-- A proper subgroup of a finite `p`-group has index at least `p`. -/
theorem mul_card_le_of_ne_top (hV : IsPGroup p V) {N : Subgroup V} (hN : N ≠ ⊤) :
    p * Nat.card N ≤ Nat.card V := by
  have hp : p.Prime := Fact.out
  obtain ⟨n, hn⟩ := hV.index N
  have hn0 : n ≠ 0 := fun h => hN (Subgroup.index_eq_one.mp (by rw [hn, h, pow_zero]))
  rw [← N.index_mul_card, hn]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow hn0 p)

theorem card_not_mem_add (N : Subgroup V) :
    Nat.card {y : V // y ∉ N} + Nat.card N = Nat.card V := by
  classical
  have := Fintype.ofFinite V
  have h := Fintype.card_subtype_compl fun y : V => y ∈ N
  have hle := Fintype.card_subtype_le fun y : V => y ∈ N
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  change Fintype.card {y : V // ¬ y ∈ N} + Fintype.card {y : V // y ∈ N} = _
  omega

/-- At least one letter in `p` lies outside a proper subgroup. -/
theorem card_le_mul_card_not_mem (hV : IsPGroup p V) {N : Subgroup V} (hN : N ≠ ⊤) :
    Nat.card V ≤ p * Nat.card {y : V // y ∉ N} := by
  have hp : p.Prime := Fact.out
  have h1 := mul_card_le_of_ne_top hV hN
  have h2 := card_not_mem_add N
  have h3 := Nat.mul_le_mul_right (Nat.card N) hp.two_le
  have h4 := Nat.mul_le_mul_right (Nat.card {y : V // y ∉ N}) hp.two_le
  omega

/-- The weighted number of letters outside `K`, with weight `p` outside `N` too, is at least
`|V|`, when `K` has index at least `p ^ 2` and `N` is proper. -/
theorem card_le_weighted (hV : IsPGroup p V) {K N : Subgroup V}
    (hK : p ^ 2 * Nat.card K ≤ Nat.card V) (hN : N ≠ ⊤) :
    Nat.card V ≤ Nat.card {y : V // y ∉ K} + (p - 1) * Nat.card {y : V // y ∉ K ∧ y ∉ N} := by
  classical
  have hp : p.Prime := Fact.out
  have := Fintype.ofFinite V
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_lt.le).symm⟩
  have hk : 1 ≤ k := Nat.le_of_succ_le_succ hp.two_le
  have h1 := mul_card_le_of_ne_top hV hN
  have h2 := card_not_mem_add K
  have h3 : Nat.card V ≤ Nat.card {y : V // y ∉ K ∧ y ∉ N} + Nat.card K + Nat.card N := by
    have hsub : (Finset.univ : Finset V) ⊆
        (Finset.univ.filter (fun y => y ∉ K ∧ y ∉ N) ∪ Finset.univ.filter fun y => y ∈ K) ∪
          Finset.univ.filter fun y => y ∈ N := fun y _ => by
      by_cases hyK : y ∈ K <;> by_cases hyN : y ∈ N <;> simp [hyK, hyN]
    have h := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    rw [Finset.card_univ, ← Fintype.card_subtype, ← Fintype.card_subtype,
      ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at h
    exact h
  rw [Nat.add_sub_cancel]
  generalize Nat.card {y : V // y ∉ K ∧ y ∉ N} = g at *
  generalize Nat.card {y : V // y ∉ K} = n at *
  generalize Nat.card K = x at *
  generalize Nat.card N = z at *
  generalize Nat.card V = v at *
  have h4 : k * v ≤ k * (g + x + z) := Nat.mul_le_mul_left k h3
  have h5 : (k + 1) * ((k + 1) * x + k * z) ≤ (k + 1) * v := by
    calc (k + 1) * ((k + 1) * x + k * z) = (k + 1) ^ 2 * x + k * ((k + 1) * z) := by ring
      _ ≤ v + k * v := Nat.add_le_add hK (Nat.mul_le_mul_left k h1)
      _ = (k + 1) * v := by ring
  have h6 := Nat.le_of_mul_le_mul_left h5 (Nat.succ_pos k)
  have h7 : 1 * v ≤ k * v := Nat.mul_le_mul_right v hk
  nlinarith

/-- **A mixed count.** Let the equation `Q y z` have density at least `1 / (p C)` in `z` for every
good `y`, and at least `1 / C` when `y` is better. If the weighted number of good letters, with
weight `p` for the better ones, is at least `|S|`, the total density is at least `1 / (p C)`. -/
theorem card_mixture {S T : Type*} [Finite S] [Finite T] {p : ℕ} (hp : 1 ≤ p)
    (good better : S → Prop) (Q : S → T → Prop) (C : ℕ)
    (h1 : ∀ y, good y → Nat.card T ≤ p * C * Nat.card {z : T // Q y z})
    (h2 : ∀ y, good y → better y → Nat.card T ≤ C * Nat.card {z : T // Q y z})
    (hcount : Nat.card S ≤ Nat.card {y : S // good y} +
      (p - 1) * Nat.card {y : S // good y ∧ better y}) :
    Nat.card (S × T) ≤ p * C * Nat.card {t : S × T // good t.1 ∧ Q t.1 t.2} := by
  classical
  have := Fintype.ofFinite S
  have hsum : Nat.card {t : S × T // good t.1 ∧ Q t.1 t.2} =
      ∑ y : S, Nat.card {z : T // good y ∧ Q y z} := by
    rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun y z => good y ∧ Q y z),
      Nat.card_sigma]
  have hterm : ∀ y : S, ((if good y then 1 else 0) + (p - 1) * (if good y ∧ better y then 1 else 0))
      * Nat.card T ≤ p * C * Nat.card {z : T // good y ∧ Q y z} := fun y => by
    by_cases hy : good y
    · have he : Nat.card {z : T // good y ∧ Q y z} = Nat.card {z : T // Q y z} :=
        Nat.card_congr (Equiv.subtypeEquivRight fun z => and_iff_right hy)
      rw [he]
      by_cases hb : better y
      · rw [ite_eq_left hy, ite_eq_left ⟨hy, hb⟩, mul_one, Nat.add_sub_cancel' hp, mul_assoc]
        exact Nat.mul_le_mul_left p (h2 y hy hb)
      · rw [ite_eq_left hy, ite_eq_right fun h => hb h.2, mul_zero, add_zero, one_mul]
        exact h1 y hy
    · rw [ite_eq_right hy, ite_eq_right fun h => hy h.1, mul_zero, add_zero, zero_mul]
      exact Nat.zero_le _
  have hweight : ∑ y : S, ((if good y then 1 else 0) +
      (p - 1) * (if good y ∧ better y then 1 else 0)) = Nat.card {y : S // good y} +
        (p - 1) * Nat.card {y : S // good y ∧ better y} := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Fintype.card_subtype]
    rfl
  calc Nat.card (S × T) = Nat.card S * Nat.card T := Nat.card_prod _ _
    _ ≤ (∑ y : S, ((if good y then 1 else 0) +
          (p - 1) * (if good y ∧ better y then 1 else 0))) * Nat.card T := by
        rw [hweight]
        exact Nat.mul_le_mul_right _ hcount
    _ = ∑ y : S, ((if good y then 1 else 0) +
          (p - 1) * (if good y ∧ better y then 1 else 0)) * Nat.card T := Finset.sum_mul _ _ _
    _ ≤ ∑ y : S, p * C * Nat.card {z : T // good y ∧ Q y z} :=
        Finset.sum_le_sum fun y _ => hterm y
    _ = p * C * Nat.card {t : S × T // good t.1 ∧ Q t.1 t.2} := by
        rw [hsum, Finset.mul_sum]

end Selection

end AmitClass3Rank2
