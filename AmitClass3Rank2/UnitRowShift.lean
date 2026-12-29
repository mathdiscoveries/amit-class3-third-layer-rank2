/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.EndpointSlice
public import AmitClass3Rank2.OneDigitTarget

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared unit-row shift bijection for Sections 20.2 and 22.1

When a word form in Smith form has a unit coefficient in the `x`-row, we restrict `x` to
`A = [G, G]`, fix the non-second-endpoint letters `u`, take the homomorphism kernel modulo `D`,
and shift `(x, v_second) ↦ (x * a₀ ^ j, v_second * (w₀ ^ p) ^ j)` for `j ∈ ZMod (p ^ t)`.
For fixed `u` the shift count requires the power-plus-pair increment to lie in `D_t` and the
combined linear slope to lie outside `D_t ^ p`. In cyclic `D_t ≃ ZMod (p ^ t)` this slope is a
unit modulo `p`. The second-endpoint shifts are `p`-th powers, so the cubic tail contributes only
`p`-multiples to the linear, quadratic and cubic coefficients. Thus the `D_t`-coordinate is
bijective in `j`.

1. `bijective_cubic_unit_slope_zmod_pow`: `j ↦ c₁ * j + p * (d₂ * j ^ 2 + d₃ * j ^ 3)` is
   bijective on `ZMod (p ^ t)` whenever `c₁` is a unit.
2. `combineFS`, `combineFS_equiv`: splits `Fin m → V` into non-second-endpoint coordinates `u`
   and second-endpoint coordinates `v : Fin q → V`.
3. `card_sliceValue_for_fixed_u_of_shift`: fixed-`u` counting bound from any `(a₀, w₀)` shift
   with power-plus-pair increment in `D_t` and unit linear slope in `D_t`.
4. `card_sliceValue_for_fixed_u_of_triple`: specializes to `a₀ = [y, z₀]`, `w₀ 0 = z₀ ^ q₀`
   for Sections 20.2, 22.1.1, and 22.1.2.
5. `fibreBoundWF_of_good_first_shift`: aggregates any fixed-`u` count over good `u` into
   `FibreBoundWF G h3 W`.
-/

public section

namespace AmitClass3Rank2

open scoped commutatorElement
open Multiplicative

/-! ### 1. Univariate unit-slope cubic bijection on `ZMod (p ^ t)` -/

/-- The sum of a unit and a `p`-multiple in `ZMod (p ^ t)` is a unit. -/
theorem isUnit_add_p_mul_zmod_pow {p t : ℕ} [Fact p.Prime] (c₁ r : ZMod (p ^ t))
    (hu : IsUnit c₁) : IsUnit (c₁ + (p : ZMod (p ^ t)) * r) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  obtain ⟨u, huc⟩ := hu.exists_left_inv
  set x : ZMod (p ^ t) := -(u * ((p : ZMod (p ^ t)) * r))
  have hxpow : x ^ t = 0 := by
    have h1 : x = (-(u * r)) * (p : ZMod (p ^ t)) := by simp only [x]; ring
    rw [h1, mul_pow, ← Nat.cast_pow, ZMod.natCast_self, mul_zero]
  have hgeom : ∀ n : ℕ, (1 - x) * ∑ k ∈ Finset.range n, x ^ k = 1 - x ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ']
      ring
  have h1x : 1 - x = u * (c₁ + (p : ZMod (p ^ t)) * r) := by
    simp only [x]
    calc 1 - -(u * ((p : ZMod (p ^ t)) * r))
        = u * c₁ + u * ((p : ZMod (p ^ t)) * r) := by rw [huc]; ring
      _ = u * (c₁ + (p : ZMod (p ^ t)) * r) := by ring
  have hmul : (c₁ + (p : ZMod (p ^ t)) * r) * ((∑ k ∈ Finset.range t, x ^ k) * u) = 1 := by
    calc (c₁ + (p : ZMod (p ^ t)) * r) * ((∑ k ∈ Finset.range t, x ^ k) * u)
        = (u * (c₁ + (p : ZMod (p ^ t)) * r)) * ∑ k ∈ Finset.range t, x ^ k := by ring
      _ = (1 - x) * ∑ k ∈ Finset.range t, x ^ k := by rw [h1x]
      _ = 1 - x ^ t := hgeom t
      _ = 1 := by rw [hxpow, sub_zero]
  exact ⟨⟨c₁ + (p : ZMod (p ^ t)) * r, (∑ k ∈ Finset.range t, x ^ k) * u, hmul,
    by rw [mul_comm]; exact hmul⟩, rfl⟩

/-- Any cubic `j ↦ c₁ * j + p * (d₂ * j ^ 2 + d₃ * j ^ 3)` with unit linear coefficient `c₁`
is bijective on `ZMod (p ^ t)`. -/
theorem bijective_cubic_unit_slope_zmod_pow {p t : ℕ} [Fact p.Prime]
    (c₁ d₂ d₃ : ZMod (p ^ t)) (hu : IsUnit c₁) :
    Function.Bijective fun j : ZMod (p ^ t) =>
      c₁ * j + (p : ZMod (p ^ t)) * (d₂ * j ^ 2 + d₃ * j ^ 3) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  refine Finite.injective_iff_bijective.mp fun j₁ j₂ h => ?_
  set r : ZMod (p ^ t) := d₂ * (j₁ + j₂) + d₃ * (j₁ ^ 2 + j₁ * j₂ + j₂ ^ 2)
  have hdiff : (j₁ - j₂) * (c₁ + (p : ZMod (p ^ t)) * r) = 0 := by
    have h0 : (c₁ * j₁ + (p : ZMod (p ^ t)) * (d₂ * j₁ ^ 2 + d₃ * j₁ ^ 3)) -
        (c₁ * j₂ + (p : ZMod (p ^ t)) * (d₂ * j₂ ^ 2 + d₃ * j₂ ^ 3)) = 0 := sub_eq_zero.mpr h
    calc (j₁ - j₂) * (c₁ + (p : ZMod (p ^ t)) * r)
        = (c₁ * j₁ + (p : ZMod (p ^ t)) * (d₂ * j₁ ^ 2 + d₃ * j₁ ^ 3)) -
            (c₁ * j₂ + (p : ZMod (p ^ t)) * (d₂ * j₂ ^ 2 + d₃ * j₂ ^ 3)) := by
          simp only [r]; ring
      _ = 0 := h0
  obtain ⟨v, hv⟩ := (isUnit_add_p_mul_zmod_pow c₁ r hu).exists_right_inv
  have hsub0 : j₁ - j₂ = 0 := by
    calc j₁ - j₂ = (j₁ - j₂) * ((c₁ + (p : ZMod (p ^ t)) * r) * v) := by rw [hv, mul_one]
      _ = ((j₁ - j₂) * (c₁ + (p : ZMod (p ^ t)) * r)) * v := by ring
      _ = 0 := by rw [hdiff, zero_mul]
  exact sub_eq_zero.mp hsub0

/-! ### 2. Splitting letter tuples into non-second and second Smith endpoints -/

section CombineFS

variable {V : Type*} {m q : ℕ}

/-- Combine non-second-endpoint letters `u` and second-endpoint letters `v : Fin q → V`. -/
@[expose] def combineFS (_hq : 2 * q ≤ m) (u : {i : Fin m // ¬ IsSecond q i} → V)
    (v : Fin q → V) (i : Fin m) : V :=
  if h : IsSecond q i then v ⟨i.val / 2, by have := h.1; have := h.2; omega⟩ else u ⟨i, h⟩

theorem not_isSecond_even (hq : 2 * q ≤ m) (k : Fin q) :
    ¬ IsSecond q (⟨2 * k.val, by omega⟩ : Fin m) := fun h => by
  have h1 : 2 * k.val % 2 = 1 := h.1
  omega

theorem isSecond_odd (hq : 2 * q ≤ m) (k : Fin q) :
    IsSecond q (⟨2 * k.val + 1, by omega⟩ : Fin m) :=
  ⟨by change (2 * k.val + 1) % 2 = 1; omega, by change 2 * k.val + 1 < 2 * q; omega⟩

theorem combineFS_even (hq : 2 * q ≤ m) (u : {i : Fin m // ¬ IsSecond q i} → V) (v : Fin q → V)
    (k : Fin q) :
    combineFS hq u v ⟨2 * k.val, by omega⟩ = u ⟨⟨2 * k.val, by omega⟩, not_isSecond_even hq k⟩ :=
  dite_eq_right (not_isSecond_even hq k)

theorem combineFS_odd (hq : 2 * q ≤ m) (u : {i : Fin m // ¬ IsSecond q i} → V) (v : Fin q → V)
    (k : Fin q) :
    combineFS hq u v ⟨2 * k.val + 1, by omega⟩ = v k := by
  rw [combineFS, dite_eq_left (isSecond_odd hq k)]
  exact congrArg v (Fin.ext (by dsimp only; omega))

theorem combineFS_not_second (hq : 2 * q ≤ m) (u : {i : Fin m // ¬ IsSecond q i} → V)
    (v : Fin q → V) (i : {i : Fin m // ¬ IsSecond q i}) : combineFS hq u v i.1 = u i :=
  dite_eq_right i.2

/-- Bijection between `({i // ¬ IsSecond q i} → V) × (Fin q → V)` and `Fin m → V`. -/
@[expose] def combineFS_equiv (hq : 2 * q ≤ m) :
    ({i : Fin m // ¬ IsSecond q i} → V) × (Fin q → V) ≃ (Fin m → V) where
  toFun p := combineFS hq p.1 p.2
  invFun w := (fun i => w i.1, fun k => w ⟨2 * k.val + 1, by omega⟩)
  left_inv p := Prod.ext (funext fun i => combineFS_not_second hq p.1 p.2 i)
    (funext fun k => combineFS_odd hq p.1 p.2 k)
  right_inv w := funext fun i => by
    dsimp only [combineFS]
    by_cases h : IsSecond q i
    · rw [dite_eq_left h]
      refine congrArg w (Fin.ext ?_)
      have := h.1
      dsimp only
      omega
    · exact dite_eq_right h

theorem combineFS_mul_second [Monoid V] (hq : 2 * q ≤ m) (u : {i : Fin m // ¬ IsSecond q i} → V)
    (v w : Fin q → V) :
    combineFS hq u (fun k => v k * w k) = combineFS hq u v * combineFS hq 1 w := by
  funext i
  rw [Pi.mul_apply, combineFS, combineFS, combineFS]
  by_cases h : IsSecond q i
  · rw [dite_eq_left h, dite_eq_left h, dite_eq_left h]
  · rw [dite_eq_right h, dite_eq_right h, dite_eq_right h, Pi.one_apply, mul_one]

theorem combineFS_one_pow [Monoid V] (hq : 2 * q ≤ m) (w : Fin q → V) (n : ℕ) :
    combineFS hq 1 (fun k => w k ^ n) = combineFS hq 1 w ^ n := by
  funext i
  change combineFS hq 1 (fun k => w k ^ n) i = (combineFS hq 1 w i) ^ n
  unfold combineFS
  split_ifs <;> simp

end CombineFS

/-! ### 3. Surjectivity criterion and fixed-`u` shift count on `A × V ^ q` -/

section FixedUShift

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G] (hP : IsPGroup p G)
  (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
include hP h3

/-- For cyclic `D`, if some `bracketAV h3 a y` projects outside `D_t ^ p`, then
`x ↦ bracketAV h3 x y` maps onto `D`. -/
theorem surj_bracketAV_of_not_mem_pow_Dt (hcyc : IsCyclic (thirdLayer (⊤ : Subgroup G)))
    {e : ℤ} {a : commutator G} {y : G ⧸ commutator G}
    (ha : let := endpointQuotCommGroup h3 e
      ¬ ∃ d : (thirdLayerMod h3 e).range,
        (d.1 : commutator G ⧸ endpointPower h3 e) ^ p =
          thirdLayerMod h3 e (bracketAV h3 a y)) :
    Function.Surjective (fun x => bracketAV h3 x y) := by
  have hp : p.Prime := Fact.out
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
  have hDP : IsPGroup p (thirdLayer (⊤ : Subgroup G)) := hP.to_subgroup _
  obtain ⟨d, hdcard, ⟨eD⟩⟩ := exists_mulEquiv_zmod_pow_of_isCyclic hDP hcyc
  have : NeZero (p ^ d) := ⟨pow_ne_zero d hp.ne_zero⟩
  set z : ZMod (p ^ d) := toAdd (eD (bracketAV h3 a y))
  have hndvd : ¬ p ∣ z.val := by
    intro hdvd
    obtain ⟨k, hk⟩ := hdvd
    let d₀ : thirdLayer (⊤ : Subgroup G) := eD.symm (ofAdd (k : ZMod (p ^ d)))
    apply ha
    refine ⟨⟨thirdLayerMod h3 e d₀, ⟨d₀, rfl⟩⟩, ?_⟩
    rw [← map_pow]
    refine congrArg (thirdLayerMod h3 e) (eD.injective (toAdd.injective ?_))
    rw [map_pow, eD.apply_symm_apply, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, ← Nat.cast_mul, ← hk,
      ZMod.natCast_zmod_val]
  have hcop : Nat.Coprime z.val (p ^ d) :=
    (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right d
  have hunit : IsUnit z := by
    rw [← ZMod.natCast_zmod_val z]
    exact (ZMod.isUnit_iff_coprime z.val (p ^ d)).mpr hcop
  obtain ⟨v, hv⟩ := hunit.exists_left_inv
  intro w
  let k : ℕ := (toAdd (eD w) * v).val
  refine ⟨a ^ k, ?_⟩
  change bracketAV h3 (a ^ k) y = w
  rw [map_pow, MonoidHom.pow_apply]
  apply eD.injective
  apply toAdd.injective
  rw [map_pow, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc]
  change toAdd (eD w) * (v * z) = toAdd (eD w)
  rw [hv, mul_one]

/-- When `|D / D ^ e| = p ^ t` with `t ≥ 1` and `D` is cyclic, `d ∉ D ^ p` implies
`thirdLayerMod h3 e d ∉ D_t ^ p`. -/
theorem not_mem_pow_Dt_of_not_mem_pow_D (hcyc : IsCyclic (thirdLayer (⊤ : Subgroup G)))
    {e : ℤ} {t : ℕ} (ht : 1 ≤ t) (ht_card : Nat.card (thirdLayerMod h3 e).range = p ^ t)
    {x : thirdLayer (⊤ : Subgroup G)}
    (hx : let := thirdLayerCommGroup h3
      ¬ ∃ y : thirdLayer (⊤ : Subgroup G), y ^ p = x) :
    let := endpointQuotCommGroup h3 e
    ¬ ∃ d : (thirdLayerMod h3 e).range,
      (d.1 : commutator G ⧸ endpointPower h3 e) ^ p = thirdLayerMod h3 e x := by
  have hp : p.Prime := Fact.out
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
  let Dt := (thirdLayerMod h3 e).range
  have hDt_cyc : IsCyclic Dt :=
    isCyclic_of_surjective (thirdLayerMod h3 e).rangeRestrict
      (thirdLayerMod h3 e).rangeRestrict_surjective
  have hDtP : IsPGroup p Dt := ((hP.to_subgroup _).to_quotient _).to_subgroup _
  obtain ⟨t', ht'_card, ⟨eDt⟩⟩ := exists_mulEquiv_zmod_pow_of_isCyclic hDtP hDt_cyc
  have ht'_eq : t' = t := Nat.pow_right_injective hp.two_le (ht'_card.symm.trans ht_card)
  subst t'
  have hDP : IsPGroup p (thirdLayer (⊤ : Subgroup G)) := hP.to_subgroup _
  obtain ⟨d, hdcard, ⟨eD⟩⟩ := exists_mulEquiv_zmod_pow_of_isCyclic hDP hcyc
  have : NeZero (p ^ d) := ⟨pow_ne_zero d hp.ne_zero⟩
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  dsimp only
  rintro ⟨⟨_, y, rfl⟩, hy⟩
  -- `x * (y ^ p)⁻¹ ∈ ker (thirdLayerMod h3 e) ≤ D ^ (p ^ t) ≤ D ^ p`
  have hker_le_pow : ∀ z : thirdLayer (⊤ : Subgroup G), thirdLayerMod h3 e z = 1 →
      ∃ w : thirdLayer (⊤ : Subgroup G), w ^ p = z := by
    intro z hz
    have hcard_le : p ^ t ≤ p ^ d := by
      rw [← ht_card, ← hdcard]
      exact Nat.card_le_card_of_surjective (thirdLayerMod h3 e).rangeRestrict
        (thirdLayerMod h3 e).rangeRestrict_surjective
    have htd : t ≤ d := (Nat.pow_le_pow_iff_right hp.one_lt).mp hcard_le
    have hker_card : Nat.card (thirdLayerMod h3 e).ker = p ^ (d - t) := by
      have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (thirdLayerMod h3 e).ker
      have hq : Nat.card (thirdLayer (⊤ : Subgroup G) ⧸ (thirdLayerMod h3 e).ker) = p ^ t := by
        rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange (thirdLayerMod h3 e)).toEquiv]
        exact ht_card
      rw [hdcard, hq] at hlag
      refine Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos t) ?_
      rw [← pow_add, Nat.add_sub_of_le htd]
      exact hlag.symm
    have hpow_z : z ^ (p ^ (d - t)) = 1 := by
      have h1 : (⟨z, hz⟩ : (thirdLayerMod h3 e).ker) ^ (p ^ (d - t)) = 1 := by
        rw [← hker_card]; exact pow_card_eq_one'
      exact congrArg Subtype.val h1
    have hval : ((toAdd (eD z)).val * p ^ (d - t)) % p ^ d = 0 := by
      have h1 : ((p ^ (d - t) : ℕ) : ZMod (p ^ d)) * toAdd (eD z) = 0 := by
        have h2 := congrArg (fun g => toAdd (eD g)) hpow_z
        rw [map_pow, toAdd_pow, nsmul_eq_mul, map_one, toAdd_one] at h2
        exact h2
      rw [← ZMod.natCast_zmod_val (toAdd (eD z)), ← Nat.cast_mul, mul_comm,
        ZMod.natCast_eq_zero_iff] at h1
      exact Nat.mod_eq_zero_of_dvd h1
    have hdvd_d : p ^ d ∣ (toAdd (eD z)).val * p ^ (d - t) := Nat.dvd_of_mod_eq_zero hval
    have hsplit : p ^ d = p ^ t * p ^ (d - t) := by rw [← pow_add, Nat.add_sub_of_le htd]
    have hdvd_d' : p ^ t * p ^ (d - t) ∣ (toAdd (eD z)).val * p ^ (d - t) := hsplit ▸ hdvd_d
    have hdvd_t : p ^ t ∣ (toAdd (eD z)).val :=
      (Nat.mul_dvd_mul_iff_right (pow_pos hp.pos (d - t))).mp hdvd_d'
    have hdvd_p : p ∣ (toAdd (eD z)).val := dvd_trans (dvd_pow_self p (by omega)) hdvd_t
    obtain ⟨k, hk⟩ := hdvd_p
    refine ⟨eD.symm (ofAdd (k : ZMod (p ^ d))), eD.injective (toAdd.injective ?_)⟩
    rw [map_pow, eD.apply_symm_apply, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, ← Nat.cast_mul, ← hk,
      ZMod.natCast_zmod_val]
  have hker : thirdLayerMod h3 e (x * (y ^ p)⁻¹) = 1 := by
    rw [map_mul, map_inv, map_pow]
    exact mul_inv_eq_one.mpr hy.symm
  obtain ⟨w, hw⟩ := hker_le_pow _ hker
  exact hx ⟨w * y, by rw [mul_pow, hw, inv_mul_cancel_right]⟩

omit [Fact p.Prime] hP h3 in
private theorem comm8_aux {M : Type*} [CommGroup M] (x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : M) :
    x₀ * x₃ * (x₁ * x₄) * (x₂ * x₅ * (x₆ * x₇)) =
      x₀ * (x₂ * x₁ * x₃) * (x₆ * x₅ * x₄) * x₇ := by ac_rfl

omit [Fact p.Prime] [Finite G] hP in
private theorem cubicTail_mul_pow {m : ℕ} (c : Fin m → Fin m → Fin m → ℤ)
    (v w : Fin m → G ⧸ commutator G) (n : ℕ) :
    let := commutatorQuotientCommGroup G
    let := thirdLayerCommGroup h3
    cubicTail h3 c (v * w ^ n) (v * w ^ n) (v * w ^ n) =
      cubicTail h3 c v v v *
        (cubicTail h3 c w v v * cubicTail h3 c v w v * cubicTail h3 c v v w) ^ n *
        (cubicTail h3 c w w v * cubicTail h3 c w v w * cubicTail h3 c v w w) ^ (n ^ 2) *
        cubicTail h3 c w w w ^ (n ^ 3) := by
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  set T := cubicTail h3 c
  have h1 : ∀ a b, T (v * w ^ n) a b = T v a b * T w a b ^ n := fun a b => by
    rw [map_mul, MonoidHom.mul_apply, MonoidHom.mul_apply, map_pow, MonoidHom.pow_apply,
      MonoidHom.pow_apply]
  have h2 : ∀ a b, T a (v * w ^ n) b = T a v b * T a w b ^ n := fun a b => by
    rw [map_mul, MonoidHom.mul_apply, map_pow, MonoidHom.pow_apply]
  have h3' : ∀ a b, T a b (v * w ^ n) = T a b v * T a b w ^ n := fun a b => by
    rw [map_mul, map_pow]
  have hpow2 : ∀ a : thirdLayer (⊤ : Subgroup G), (a ^ n) ^ n = a ^ (n ^ 2) := fun a => by
    rw [← pow_mul, sq]
  have hpow21 : ∀ a : thirdLayer (⊤ : Subgroup G), (a ^ (n ^ 2)) ^ n = a ^ (n ^ 3) := fun a => by
    rw [← pow_mul, ← pow_succ]
  dsimp only
  rw [h1, h2, h2, h3', h3', h3', h3']
  simp only [mul_pow, hpow2, hpow21]
  exact @comm8_aux (thirdLayer (⊤ : Subgroup G)) (thirdLayerCommGroup h3) _ _ _ _ _ _ _ _

omit hP h3 in
private theorem isUnit_of_not_mem_pow_zmod_pow {t : ℕ} (x : ZMod (p ^ t))
    (hx : ¬ ∃ y : ZMod (p ^ t), (p : ZMod (p ^ t)) * y = x) : IsUnit x := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  have hndvd : ¬ p ∣ x.val := by
    intro hdvd
    obtain ⟨k, hk⟩ := hdvd
    apply hx
    refine ⟨(k : ZMod (p ^ t)), ?_⟩
    rw [← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]
  have hcop : Nat.Coprime x.val (p ^ t) :=
    (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right t
  rw [← ZMod.natCast_zmod_val x]
  exact (ZMod.isUnit_iff_coprime x.val (p ^ t)).mpr hcop

/-- **Fixed-`u` shift count.** For a fixed non-second-endpoint tuple `u`, suppose `(a₀, w₀)`
shifts `(x, v_second)` by `(a₀ ^ j, (w₀ ^ p) ^ j)` so that the power-plus-pair increment lies
in `D_t` and the combined linear slope in `D_t` is not a `p`-th power. Then the zeros of
`sliceValue` over `A × V ^ q` have density at least `(|W ^ N| * p ^ t)⁻¹`. -/
theorem card_sliceValue_for_fixed_u_of_shift (hcyc : IsCyclic (thirdLayer (⊤ : Subgroup G)))
    {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {W : WordForm m}
    (hsmith : IsSmithForm W q hq diag) {e : ℤ} {f : Fin q → ℤ} {N t : ℕ}
    (hNe : (N : ℤ) ∣ e) (hNn : (N : ℤ) ∣ W.n)
    (ht_card : Nat.card (thirdLayerMod h3 e).range = p ^ t)
    (u : {i : Fin m // ¬ IsSecond q i} → G ⧸ commutator G)
    (a₀ : commutator G) (w₀ : Fin q → G ⧸ commutator G)
    (hΔ₀ : let := endpointQuotCommGroup h3 e
      let := commutatorQuotientCommGroup G
      endpointToDerivedQuot h3 e
        (QuotientGroup.mk' (endpointPower h3 e) (a₀ ^ W.n) *
          ∏ k : Fin q, pairPow h3 e (u ⟨⟨2 * k.val, by omega⟩, not_isSecond_even hq k⟩)
            (w₀ k ^ p) ^ f k) = 1)
    (hslope : let := endpointQuotCommGroup h3 e
      let := commutatorQuotientCommGroup G
      let Δ₀ : commutator G ⧸ endpointPower h3 e :=
        QuotientGroup.mk' (endpointPower h3 e) (a₀ ^ W.n) *
          ∏ k : Fin q, pairPow h3 e (u ⟨⟨2 * k.val, by omega⟩, not_isSecond_even hq k⟩)
            (w₀ k ^ p) ^ f k
      let s : commutator G ⧸ endpointPower h3 e :=
        Δ₀ * thirdLayerMod h3 e (linTail h3 W.b a₀ (combineFS hq u 1))
      ¬ ∃ d : (thirdLayerMod h3 e).range, (d.1 : commutator G ⧸ endpointPower h3 e) ^ p = s) :
    let := derivedThirdQuotCommGroup h3
    Nat.card (commutator G) * Nat.card (G ⧸ commutator G) ^ q ≤
      Nat.card (powMonoidHom N : (commutator G ⧸ derivedThirdLayer G) →*
        commutator G ⧸ derivedThirdLayer G).range * p ^ t *
        Nat.card {z : commutator G × (Fin q → G ⧸ commutator G) //
          sliceValue h3 W hq e f z.1 (combineFS hq u z.2) = 1} := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  have := Fintype.ofFinite G
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
  let : CommGroup (commutator G ⧸ derivedThirdLayer G) := derivedThirdQuotCommGroup h3
  let V := G ⧸ commutator G
  let Wg := commutator G ⧸ derivedThirdLayer G
  let Dt := (thirdLayerMod h3 e).range
  have hDt_cyc : IsCyclic Dt :=
    isCyclic_of_surjective (thirdLayerMod h3 e).rangeRestrict
      (thirdLayerMod h3 e).rangeRestrict_surjective
  have hDtP : IsPGroup p Dt := ((hP.to_subgroup _).to_quotient _).to_subgroup _
  obtain ⟨t', ht'_card, ⟨eDt⟩⟩ := exists_mulEquiv_zmod_pow_of_isCyclic hDtP hDt_cyc
  have ht'_eq : t' = t := Nat.pow_right_injective hp.two_le (ht'_card.symm.trans ht_card)
  subst t'
  let WN : Subgroup Wg := (powMonoidHom N : Wg →* Wg).range
  let φW : commutator G × (Fin q → V) →* Wg :=
    { toFun := fun z => endpointToDerivedQuot h3 e (sliceValue h3 W hq e f z.1 (combineFS hq u z.2))
      map_one' := by
        have h1 : sliceValue h3 W hq e f 1 (combineFS hq u 1) ∈ Dt := by
          unfold sliceValue
          rw [one_zpow, map_one, one_mul]
          have hpair1 : (∏ k : Fin q,
              pairPow h3 e (combineFS hq u 1 ⟨2 * k.val, by omega⟩)
                (combineFS hq u 1 ⟨2 * k.val + 1, by omega⟩) ^ f k) = 1 :=
            Finset.prod_eq_one fun k _ => by
              rw [combineFS_odd, Pi.one_apply, map_one, one_zpow]
          rw [hpair1, mul_one]
          exact ⟨_, rfl⟩
        change endpointToDerivedQuot h3 e (sliceValue h3 W hq e f 1 (combineFS hq u 1)) = 1
        rw [← MonoidHom.mem_ker, ker_endpointToDerivedQuot h3 e]
        exact h1
      map_mul' := fun z₁ z₂ => by
        have hval : ∀ z : commutator G × (Fin q → V),
            endpointToDerivedQuot h3 e (sliceValue h3 W hq e f z.1 (combineFS hq u z.2)) =
              endpointToDerivedQuot h3 e (QuotientGroup.mk' (endpointPower h3 e) (z.1 ^ W.n)) *
                ∏ k : Fin q, endpointToDerivedQuot h3 e
                  (pairPow h3 e (u ⟨⟨2 * k.val, by omega⟩, not_isSecond_even hq k⟩)
                    (z.2 k) ^ f k) := fun z => by
          unfold sliceValue
          rw [map_mul, map_mul, map_prod]
          have hmid : endpointToDerivedQuot h3 e
              (QuotientGroup.mk' (endpointPower h3 e) (Subgroup.inclusion thirdLayer_le_commutator
                (linTail h3 W.b z.1 (combineFS hq u z.2) *
                  cubicTail h3 (fun r l s => W.c (r.succ, l.succ, s.succ))
                    (combineFS hq u z.2) (combineFS hq u z.2) (combineFS hq u z.2)))) = 1 := by
            rw [← MonoidHom.mem_ker, ker_endpointToDerivedQuot h3 e]
            exact ⟨_, rfl⟩
          rw [hmid, mul_one]
          refine congrArg _ (Finset.prod_congr rfl fun k _ => ?_)
          rw [combineFS_even, combineFS_odd]
        rw [hval (z₁ * z₂), hval z₁, hval z₂]
        have hpow : endpointToDerivedQuot h3 e
            (QuotientGroup.mk' (endpointPower h3 e) ((z₁.1 * z₂.1) ^ W.n)) =
            endpointToDerivedQuot h3 e (QuotientGroup.mk' (endpointPower h3 e) (z₁.1 ^ W.n)) *
              endpointToDerivedQuot h3 e (QuotientGroup.mk' (endpointPower h3 e) (z₂.1 ^ W.n)) := by
          rw [mul_zpow, map_mul, map_mul]
        have hpr : (∏ k : Fin q, endpointToDerivedQuot h3 e
            (pairPow h3 e (u ⟨⟨2 * k.val, by omega⟩, not_isSecond_even hq k⟩)
              ((z₁.2 * z₂.2) k) ^ f k)) =
            (∏ k : Fin q, endpointToDerivedQuot h3 e
              (pairPow h3 e (u ⟨⟨2 * k.val, by omega⟩, not_isSecond_even hq k⟩) (z₁.2 k) ^ f k)) *
            (∏ k : Fin q, endpointToDerivedQuot h3 e
              (pairPow h3 e (u ⟨⟨2 * k.val, by omega⟩, not_isSecond_even hq k⟩)
                (z₂.2 k) ^ f k)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun k _ => ?_
          rw [Pi.mul_apply, map_mul, mul_zpow, map_mul]
        rw [Prod.fst_mul, Prod.snd_mul, hpow, hpr]
        ac_rfl }
  have hφW_range : φW.range ≤ WN := by
    rintro _ ⟨z, rfl⟩
    change endpointToDerivedQuot h3 e (sliceValue h3 W hq e f z.1 (combineFS hq u z.2)) ∈ WN
    obtain ⟨kn, hkn⟩ := hNn
    obtain ⟨ke, hke⟩ := hNe
    unfold sliceValue
    rw [map_mul, map_mul, map_prod]
    have h1 : endpointToDerivedQuot h3 e
        (QuotientGroup.mk' (endpointPower h3 e) (z.1 ^ W.n)) ∈ WN := by
      refine ⟨endpointToDerivedQuot h3 e (QuotientGroup.mk' (endpointPower h3 e) (z.1 ^ kn)), ?_⟩
      change (endpointToDerivedQuot h3 e (QuotientGroup.mk' (endpointPower h3 e) (z.1 ^ kn))) ^ N =
        endpointToDerivedQuot h3 e (QuotientGroup.mk' (endpointPower h3 e) (z.1 ^ W.n))
      rw [← map_pow, ← map_pow, ← zpow_natCast, ← zpow_mul, mul_comm kn _, ← hkn]
    have h2 : endpointToDerivedQuot h3 e
        (QuotientGroup.mk' (endpointPower h3 e) (Subgroup.inclusion thirdLayer_le_commutator
          (linTail h3 W.b z.1 (combineFS hq u z.2) *
            cubicTail h3 (fun r l s => W.c (r.succ, l.succ, s.succ))
              (combineFS hq u z.2) (combineFS hq u z.2) (combineFS hq u z.2)))) = 1 := by
      rw [← MonoidHom.mem_ker, ker_endpointToDerivedQuot h3 e]
      exact ⟨_, rfl⟩
    have h3m : (∏ k : Fin q, endpointToDerivedQuot h3 e
        (pairPow h3 e (combineFS hq u z.2 ⟨2 * k.val, by omega⟩)
          (combineFS hq u z.2 ⟨2 * k.val + 1, by omega⟩) ^ f k)) ∈ WN := by
      refine Subgroup.prod_mem WN fun k _ => ?_
      obtain ⟨x₁, hx₁⟩ := QuotientGroup.mk'_surjective (commutator G)
        (combineFS hq u z.2 ⟨2 * k.val, by omega⟩)
      obtain ⟨x₂, hx₂⟩ := QuotientGroup.mk'_surjective (commutator G)
        (combineFS hq u z.2 ⟨2 * k.val + 1, by omega⟩)
      rw [← hx₁, ← hx₂, pairPow_mk]
      refine ⟨endpointToDerivedQuot h3 e (QuotientGroup.mk' (endpointPower h3 e)
        (pairOf x₁ x₂ ^ (ke * f k))), ?_⟩
      change (endpointToDerivedQuot h3 e (QuotientGroup.mk' (endpointPower h3 e)
        (pairOf x₁ x₂ ^ (ke * f k)))) ^ N =
        endpointToDerivedQuot h3 e (QuotientGroup.mk' (endpointPower h3 e) (pairOf x₁ x₂ ^ e) ^ f k)
      rw [← map_pow, ← map_pow, ← map_zpow, ← zpow_natCast, ← zpow_mul, ← zpow_mul, hke]
      exact congrArg (endpointToDerivedQuot h3 e)
        (congrArg (QuotientGroup.mk' (endpointPower h3 e))
          (congrArg (pairOf x₁ x₂ ^ ·) (by ring)))
    rw [h2, mul_one]
    exact mul_mem h1 h3m
  have hker_bound : Nat.card (commutator G) * Nat.card V ^ q ≤
      Nat.card WN * Nat.card φW.ker := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup φW.ker
    have hq_eq : Nat.card ((commutator G × (Fin q → V)) ⧸ φW.ker) = Nat.card φW.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange φW).toEquiv
    rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin q), Fintype.card_fin,
      hq_eq] at hlag
    rw [hlag]
    exact Nat.mul_le_mul_right _
      (Nat.card_mono (Set.toFinite _) (show (φW.range : Set Wg) ⊆ (WN : Set Wg) from hφW_range))
  let shift : (commutator G × (Fin q → V)) → ZMod (p ^ t) → (commutator G × (Fin q → V)) :=
    fun z j => (z.1 * a₀ ^ j.val, fun k => z.2 k * (w₀ k ^ p) ^ j.val)
  have hbij : ∀ j : ZMod (p ^ t), Function.Bijective fun z => shift z j := fun j =>
    Function.bijective_iff_has_inverse.mpr
      ⟨fun z => (z.1 * (a₀ ^ j.val)⁻¹, fun k => z.2 k * ((w₀ k ^ p) ^ j.val)⁻¹),
        fun z => Prod.ext (mul_inv_cancel_right _ _)
          (funext fun k => mul_inv_cancel_right _ _),
        fun z => Prod.ext (inv_mul_cancel_right _ _)
          (funext fun k => inv_mul_cancel_right _ _)⟩
  have hΔ₀_mem : (QuotientGroup.mk' (endpointPower h3 e) (a₀ ^ W.n) *
      ∏ k : Fin q, pairPow h3 e (u ⟨⟨2 * k.val, by omega⟩, not_isSecond_even hq k⟩)
        (w₀ k ^ p) ^ f k) ∈ Dt := by
    change _ ∈ (thirdLayerMod h3 e).range
    rw [← ker_endpointToDerivedQuot h3 e]
    exact hΔ₀
  let Δ₀D : Dt := ⟨_, hΔ₀_mem⟩
  let sD : Dt := Δ₀D * ⟨thirdLayerMod h3 e (linTail h3 W.b a₀ (combineFS hq u 1)), ⟨_, rfl⟩⟩
  have hsD_unit : IsUnit (toAdd (eDt sD)) := by
    refine isUnit_of_not_mem_pow_zmod_pow _ fun ⟨y, hy⟩ => hslope ⟨eDt.symm (ofAdd y), ?_⟩
    have h1 : (eDt.symm (ofAdd y)) ^ p = sD := by
      apply eDt.injective
      apply toAdd.injective
      rw [map_pow, eDt.apply_symm_apply, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]
      exact hy
    exact congrArg Subtype.val h1
  have hlin_indep : ∀ (x : commutator G) (v : Fin q → V),
      linTail h3 W.b x (combineFS hq u v) = linTail h3 W.b x (combineFS hq u 1) := fun x v => by
    change ∏ i : Fin m, bracketAV h3 x (combineFS hq u v i) ^ W.b i =
      ∏ i : Fin m, bracketAV h3 x (combineFS hq u 1 i) ^ W.b i
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : IsSecond q i
    · rw [smith_b_second_eq_zero hsmith i hi, zpow_zero, zpow_zero]
    · rw [combineFS, dite_eq_right hi, combineFS, dite_eq_right hi]
  have hex_j : ∀ z : commutator G × (Fin q → V), z ∈ φW.ker →
      ∃ j : ZMod (p ^ t), sliceValue h3 W hq e f (shift z j).1 (combineFS hq u (shift z j).2) =
        1 := by
    intro z hz
    have hz_mem : sliceValue h3 W hq e f z.1 (combineFS hq u z.2) ∈ Dt := by
      change _ ∈ (thirdLayerMod h3 e).range
      rw [← ker_endpointToDerivedQuot h3 e]
      exact hz
    let zD : Dt := ⟨sliceValue h3 W hq e f z.1 (combineFS hq u z.2), hz_mem⟩
    let v_full : Fin m → V := combineFS hq u z.2
    let w_full : Fin m → V := combineFS hq 1 w₀
    let c3 : Fin m → Fin m → Fin m → ℤ := fun r l s => W.c (r.succ, l.succ, s.succ)
    let T₁ : thirdLayer (⊤ : Subgroup G) :=
      cubicTail h3 c3 w_full v_full v_full * cubicTail h3 c3 v_full w_full v_full *
        cubicTail h3 c3 v_full v_full w_full
    let T₂ : thirdLayer (⊤ : Subgroup G) :=
      cubicTail h3 c3 w_full w_full v_full * cubicTail h3 c3 w_full v_full w_full *
        cubicTail h3 c3 v_full w_full w_full
    let T₃ : thirdLayer (⊤ : Subgroup G) := cubicTail h3 c3 w_full w_full w_full
    let T₁D : Dt := ⟨thirdLayerMod h3 e T₁, ⟨_, rfl⟩⟩
    let T₂D : Dt := ⟨thirdLayerMod h3 e T₂, ⟨_, rfl⟩⟩
    let T₃D : Dt := ⟨thirdLayerMod h3 e T₃, ⟨_, rfl⟩⟩
    let t₁ : ZMod (p ^ t) := toAdd (eDt T₁D)
    let t₂ : ZMod (p ^ t) := toAdd (eDt T₂D)
    let t₃ : ZMod (p ^ t) := toAdd (eDt T₃D)
    let c₁ : ZMod (p ^ t) := toAdd (eDt sD) + (p : ZMod (p ^ t)) * t₁
    have hc₁ : IsUnit c₁ := isUnit_add_p_mul_zmod_pow _ t₁ hsD_unit
    have hcubic_shift : ∀ n : ℕ,
        cubicTail h3 c3 (combineFS hq u (fun k => z.2 k * (w₀ k ^ p) ^ n))
          (combineFS hq u (fun k => z.2 k * (w₀ k ^ p) ^ n))
          (combineFS hq u (fun k => z.2 k * (w₀ k ^ p) ^ n)) =
        cubicTail h3 c3 v_full v_full v_full *
          (T₁ ^ p) ^ n * ((T₂ ^ p) ^ p) ^ (n ^ 2) * (((T₃ ^ p) ^ p) ^ p) ^ (n ^ 3) := fun n => by
      have hcomb : combineFS hq u (fun k => z.2 k * (w₀ k ^ p) ^ n) =
          v_full * (w_full ^ p) ^ n := by
        rw [combineFS_mul_second, combineFS_one_pow, combineFS_one_pow]
      rw [hcomb, cubicTail_mul_pow h3 c3 v_full (w_full ^ p) n]
      have hT1 : cubicTail h3 c3 (w_full ^ p) v_full v_full *
          cubicTail h3 c3 v_full (w_full ^ p) v_full *
          cubicTail h3 c3 v_full v_full (w_full ^ p) = T₁ ^ p := by
        simp only [T₁, mul_pow, map_pow, MonoidHom.pow_apply]
      have hT2 : cubicTail h3 c3 (w_full ^ p) (w_full ^ p) v_full *
          cubicTail h3 c3 (w_full ^ p) v_full (w_full ^ p) *
          cubicTail h3 c3 v_full (w_full ^ p) (w_full ^ p) = (T₂ ^ p) ^ p := by
        simp only [T₂, mul_pow, map_pow, MonoidHom.pow_apply]
      have hT3 : cubicTail h3 c3 (w_full ^ p) (w_full ^ p) (w_full ^ p) = ((T₃ ^ p) ^ p) ^ p := by
        simp only [T₃, map_pow, MonoidHom.pow_apply]
      rw [hT1, hT2, hT3]
    obtain ⟨j, hj⟩ := (bijective_cubic_unit_slope_zmod_pow c₁ ((p : ZMod (p ^ t)) * t₂)
      ((p : ZMod (p ^ t)) ^ 2 * t₃) hc₁).2 (-toAdd (eDt zD))
    refine ⟨j, ?_⟩
    let prodD : Dt := zD * sD ^ j.val * (T₁D ^ p) ^ j.val *
      ((T₂D ^ p) ^ p) ^ (j.val ^ 2) * (((T₃D ^ p) ^ p) ^ p) ^ (j.val ^ 3)
    have hval_eq : sliceValue h3 W hq e f (shift z j).1 (combineFS hq u (shift z j).2) =
        (prodD : commutator G ⧸ endpointPower h3 e) := by
      unfold sliceValue
      have hpow_part : QuotientGroup.mk' (endpointPower h3 e) ((z.1 * a₀ ^ j.val) ^ W.n) =
          QuotientGroup.mk' (endpointPower h3 e) (z.1 ^ W.n) *
            QuotientGroup.mk' (endpointPower h3 e) (a₀ ^ W.n) ^ j.val := by
        have h1 : (z.1 * a₀ ^ j.val) ^ W.n = z.1 ^ W.n * (a₀ ^ W.n) ^ j.val := by
          rw [mul_zpow, ← zpow_natCast a₀ j.val, ← zpow_mul, mul_comm (j.val : ℤ) W.n, zpow_mul,
            zpow_natCast]
        rw [h1, map_mul, map_pow]
      have hlin_part : linTail h3 W.b (z.1 * a₀ ^ j.val) (combineFS hq u (shift z j).2) =
          linTail h3 W.b z.1 v_full * linTail h3 W.b a₀ (combineFS hq u 1) ^ j.val := by
        rw [hlin_indep, hlin_indep z.1 z.2, map_mul, MonoidHom.mul_apply, map_pow,
          MonoidHom.pow_apply]
      have hpair_part : (∏ k : Fin q,
          pairPow h3 e (combineFS hq u (shift z j).2 ⟨2 * k.val, by omega⟩)
            (combineFS hq u (shift z j).2 ⟨2 * k.val + 1, by omega⟩) ^ f k) =
          (∏ k : Fin q,
            pairPow h3 e (v_full ⟨2 * k.val, by omega⟩) (v_full ⟨2 * k.val + 1, by omega⟩) ^ f k) *
          (∏ k : Fin q, pairPow h3 e (u ⟨⟨2 * k.val, by omega⟩, not_isSecond_even hq k⟩)
            (w₀ k ^ p) ^ f k) ^ j.val := by
        rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        dsimp only [v_full]
        rw [combineFS_even, combineFS_odd, combineFS_even, combineFS_odd]
        change pairPow h3 e (u ⟨⟨2 * k.val, by omega⟩, not_isSecond_even hq k⟩)
            (z.2 k * (w₀ k ^ p) ^ j.val) ^ f k = _
        rw [map_mul, map_pow, mul_zpow, ← zpow_natCast _ j.val, ← zpow_mul,
          mul_comm (j.val : ℤ) (f k), zpow_mul, zpow_natCast]
      have hmid_part : QuotientGroup.mk' (endpointPower h3 e)
            (Subgroup.inclusion thirdLayer_le_commutator
              (linTail h3 W.b (z.1 * a₀ ^ j.val) (combineFS hq u (shift z j).2) *
                cubicTail h3 c3 (combineFS hq u (shift z j).2)
                  (combineFS hq u (shift z j).2) (combineFS hq u (shift z j).2))) =
          QuotientGroup.mk' (endpointPower h3 e)
            (Subgroup.inclusion thirdLayer_le_commutator
              (linTail h3 W.b z.1 v_full * cubicTail h3 c3 v_full v_full v_full)) *
            thirdLayerMod h3 e (linTail h3 W.b a₀ (combineFS hq u 1)) ^ j.val *
            (thirdLayerMod h3 e T₁ ^ p) ^ j.val *
            ((thirdLayerMod h3 e T₂ ^ p) ^ p) ^ (j.val ^ 2) *
            (((thirdLayerMod h3 e T₃ ^ p) ^ p) ^ p) ^ (j.val ^ 3) := by
        rw [hlin_part, hcubic_shift j.val]
        change thirdLayerMod h3 e _ = _
        simp only [map_mul, map_pow]
        ac_rfl
      change QuotientGroup.mk' (endpointPower h3 e) ((z.1 * a₀ ^ j.val) ^ W.n) *
          QuotientGroup.mk' (endpointPower h3 e)
            (Subgroup.inclusion thirdLayer_le_commutator
              (linTail h3 W.b (z.1 * a₀ ^ j.val) (combineFS hq u (shift z j).2) *
                cubicTail h3 c3 (combineFS hq u (shift z j).2)
                  (combineFS hq u (shift z j).2) (combineFS hq u (shift z j).2))) *
          (∏ k : Fin q,
            pairPow h3 e (combineFS hq u (shift z j).2 ⟨2 * k.val, by omega⟩)
              (combineFS hq u (shift z j).2 ⟨2 * k.val + 1, by omega⟩) ^ f k) = _
      rw [hpow_part, hmid_part, hpair_part]
      simp only [prodD, Subgroup.coe_mul, Subgroup.coe_pow, zD, sD, Δ₀D, T₁D, T₂D, T₃D, sliceValue,
        v_full, c3, mul_pow]
      ac_rfl
    have hprod1 : prodD = 1 := by
      apply eDt.injective
      apply toAdd.injective
      simp only [prodD, map_mul, map_pow, toAdd_mul, toAdd_pow, nsmul_eq_mul, map_one, toAdd_one,
        Nat.cast_pow, ZMod.natCast_zmod_val]
      change toAdd (eDt zD) + j * toAdd (eDt sD) + j * ((p : ZMod (p ^ t)) * t₁) +
          j ^ 2 * ((p : ZMod (p ^ t)) * ((p : ZMod (p ^ t)) * t₂)) +
          j ^ 3 * ((p : ZMod (p ^ t)) * ((p : ZMod (p ^ t)) * ((p : ZMod (p ^ t)) * t₃))) = 0
      have heq : toAdd (eDt zD) + j * toAdd (eDt sD) + j * ((p : ZMod (p ^ t)) * t₁) +
          j ^ 2 * ((p : ZMod (p ^ t)) * ((p : ZMod (p ^ t)) * t₂)) +
          j ^ 3 * ((p : ZMod (p ^ t)) * ((p : ZMod (p ^ t)) * ((p : ZMod (p ^ t)) * t₃))) =
          toAdd (eDt zD) + (c₁ * j + (p : ZMod (p ^ t)) *
            (((p : ZMod (p ^ t)) * t₂) * j ^ 2 + ((p : ZMod (p ^ t)) ^ 2 * t₃) * j ^ 3)) := by
        simp only [c₁]; ring
      dsimp only at hj
      rw [heq, hj, add_neg_cancel]
    rw [hval_eq, hprod1]
    rfl
  -- Double count over `(z, j)`
  let Zset : Finset (commutator G × (Fin q → V)) :=
    Finset.univ.filter fun z => sliceValue h3 W hq e f z.1 (combineFS hq u z.2) = 1
  have hdouble : p ^ t * Zset.card =
      ∑ z : commutator G × (Fin q → V),
        (Finset.univ.filter fun j : ZMod (p ^ t) =>
          sliceValue h3 W hq e f (shift z j).1 (combineFS hq u (shift z j).2) = 1).card := by
    calc p ^ t * Zset.card
        = ∑ _j : ZMod (p ^ t), Zset.card := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
      _ = ∑ j : ZMod (p ^ t),
            (Finset.univ.filter fun z : commutator G × (Fin q → V) =>
              sliceValue h3 W hq e f (shift z j).1 (combineFS hq u (shift z j).2) = 1).card := by
            refine Finset.sum_congr rfl fun j _ => ?_
            symm
            let ej := Equiv.ofBijective (fun z => shift z j) (hbij j)
            refine Finset.card_bij (fun z _ => ej z)
              (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
              (fun _ _ _ _ h => ej.injective h)
              (fun z' hz' => ⟨ej.symm z', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                change sliceValue h3 W hq e f (ej (ej.symm z')).1
                  (combineFS hq u (ej (ej.symm z')).2) = 1
                rw [ej.apply_symm_apply]
                exact (Finset.mem_filter.mp hz').2⟩, ej.apply_symm_apply z'⟩)
      _ = ∑ j : ZMod (p ^ t), ∑ z : commutator G × (Fin q → V),
            if sliceValue h3 W hq e f (shift z j).1 (combineFS hq u (shift z j).2) = 1
              then 1 else 0 := Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
      _ = ∑ z : commutator G × (Fin q → V), ∑ j : ZMod (p ^ t),
            if sliceValue h3 W hq e f (shift z j).1 (combineFS hq u (shift z j).2) = 1
              then 1 else 0 := Finset.sum_comm
      _ = ∑ z : commutator G × (Fin q → V),
            (Finset.univ.filter fun j : ZMod (p ^ t) =>
              sliceValue h3 W hq e f (shift z j).1 (combineFS hq u (shift z j).2) = 1).card :=
            Finset.sum_congr rfl fun _ _ => (Finset.card_filter _ _).symm
  have hker_le_double : Nat.card φW.ker ≤ p ^ t * Zset.card := by
    rw [hdouble]
    calc Nat.card φW.ker
        = (Finset.univ.filter fun z : commutator G × (Fin q → V) => z ∈ φW.ker).card := by
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      _ = ∑ _z ∈ Finset.univ.filter (fun z : commutator G × (Fin q → V) => z ∈ φW.ker), 1 := by
            rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ z ∈ Finset.univ.filter (fun z : commutator G × (Fin q → V) => z ∈ φW.ker),
            (Finset.univ.filter fun j : ZMod (p ^ t) =>
              sliceValue h3 W hq e f (shift z j).1 (combineFS hq u (shift z j).2) = 1).card := by
            refine Finset.sum_le_sum fun z hz => ?_
            obtain ⟨j, hj⟩ := hex_j z (Finset.mem_filter.mp hz).2
            exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      _ ≤ ∑ z : commutator G × (Fin q → V),
            (Finset.univ.filter fun j : ZMod (p ^ t) =>
              sliceValue h3 W hq e f (shift z j).1 (combineFS hq u (shift z j).2) = 1).card :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hZcard : Nat.card {z : commutator G × (Fin q → V) //
      sliceValue h3 W hq e f z.1 (combineFS hq u z.2) = 1} = Zset.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  dsimp only
  rw [hZcard, mul_assoc]
  exact hker_bound.trans (Nat.mul_le_mul_left _ hker_le_double)

/-- **Section 20.2 / 22.1.1 / 22.1.2 specialization:** for fixed non-second-endpoint letters `u`,
any `z₀ ∈ V` with `tripleV h3 u₀ z₀ (∏ i, u i ^ b i) ∉ D_t ^ p` supplies the unit-slope shift
`a₀ = [u₀, z₀]`, `v₁ ↦ v₁ * z₀ ^ (j Q)` with exact cancellation `Δ₀ = 1`. -/
theorem card_sliceValue_for_fixed_u_of_triple (hcyc : IsCyclic (thirdLayer (⊤ : Subgroup G)))
    {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {W : WordForm m}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q) {e u_e : ℤ} {f : Fin q → ℤ} {r t : ℕ}
    (he_eq : e = diag ⟨0, hq_pos⟩) (hf : ∀ k, diag k = e * f k)
    (he : e = ((p ^ r : ℕ) : ℤ) * u_e) (hu_e : ¬ (p : ℤ) ∣ u_e)
    (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (ht_card : Nat.card (thirdLayerMod h3 e).range = p ^ t)
    (u : {i : Fin m // ¬ IsSecond q i} → G ⧸ commutator G)
    (z₀ : G ⧸ commutator G)
    (hz₀ : let := commutatorQuotientCommGroup G
      let := endpointQuotCommGroup h3 e
      let y : G ⧸ commutator G := u ⟨⟨0, by omega⟩, not_isSecond_even hq ⟨0, hq_pos⟩⟩
      let B : G ⧸ commutator G := ∏ i : {i : Fin m // ¬ IsSecond q i}, u i ^ W.b i.1
      ¬ ∃ d : (thirdLayerMod h3 e).range,
        (d.1 : commutator G ⧸ endpointPower h3 e) ^ p =
          thirdLayerMod h3 e (tripleV h3 y z₀ B)) :
    let := derivedThirdQuotCommGroup h3
    Nat.card (commutator G) * Nat.card (G ⧸ commutator G) ^ q ≤
      Nat.card (powMonoidHom (p ^ r) : (commutator G ⧸ derivedThirdLayer G) →*
        commutator G ⧸ derivedThirdLayer G).range * p ^ t *
        Nat.card {z : commutator G × (Fin q → G ⧸ commutator G) //
          sliceValue h3 W hq e f z.1 (combineFS hq u z.2) = 1} := by
  have hp : p.Prime := Fact.out
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
  let : CommGroup (commutator G ⧸ derivedThirdLayer G) := derivedThirdQuotCommGroup h3
  let V := G ⧸ commutator G
  let k₀ : Fin q := ⟨0, hq_pos⟩
  let y : V := u ⟨⟨0, by omega⟩, not_isSecond_even hq k₀⟩
  let B : V := ∏ i : {i : Fin m // ¬ IsSecond q i}, u i ^ W.b i.1
  have he0 : e ≠ 0 := by
    intro h0
    rw [h0] at he
    have hpr : ((p ^ r : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero r hp.ne_zero)
    have hu0 : u_e = 0 := (mul_eq_zero.mp he.symm).resolve_left hpr
    exact hu_e (hu0 ▸ dvd_zero _)
  have hf0 : f k₀ = 1 := by
    have h1 := hf k₀
    rw [← he_eq] at h1
    exact mul_left_cancel₀ he0 (by rw [mul_one]; exact h1.symm)
  obtain ⟨y_g, hy_g⟩ := QuotientGroup.mk'_surjective (commutator G) y
  obtain ⟨z₀_g, hz₀_g⟩ := QuotientGroup.mk'_surjective (commutator G) z₀
  let a₀ : commutator G := pairOf y_g z₀_g
  obtain ⟨E, hE⟩ := IsPGroup.iff_card.mp (hP.to_subgroup (commutator G))
  have hcop : IsCoprime u_e ((p : ℤ) ^ E) :=
    ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hu_e).symm.pow_right
  obtain ⟨u_inv, v_inv, huv⟩ := hcop
  obtain ⟨k_n, hk_n⟩ := hn
  let q₀ : ℤ := -(k_n * u_inv)
  let w₀ : Fin q → V := fun k => if k = k₀ then z₀ ^ q₀ else 1
  have hΔ₀_one : QuotientGroup.mk' (endpointPower h3 e) (a₀ ^ W.n) *
      ∏ k : Fin q, pairPow h3 e (u ⟨⟨2 * k.val, by omega⟩, not_isSecond_even hq k⟩)
        (w₀ k ^ p) ^ f k = 1 := by
    have hprod : (∏ k : Fin q, pairPow h3 e (u ⟨⟨2 * k.val, by omega⟩, not_isSecond_even hq k⟩)
        (w₀ k ^ p) ^ f k) =
        QuotientGroup.mk' (endpointPower h3 e) (a₀ ^ (e * (q₀ * (p : ℤ)))) := by
      rw [Finset.prod_eq_single k₀]
      · have hw0 : w₀ k₀ = z₀ ^ q₀ := ite_eq_left rfl
        rw [hw0, hf0, zpow_one, ← zpow_natCast _ p, ← zpow_mul, map_zpow]
        change pairPow h3 e y z₀ ^ (q₀ * (p : ℤ)) = _
        rw [← hy_g, ← hz₀_g, pairPow_mk, ← map_zpow, ← zpow_mul]
      · intro k _ hk
        have hwk : w₀ k = 1 := ite_eq_right hk
        rw [hwk, one_pow, map_one, one_zpow]
      · intro h; exact absurd (Finset.mem_univ k₀) h
    rw [hprod, ← map_mul, ← zpow_add]
    have hsum_dvd : ((p ^ E : ℕ) : ℤ) ∣ W.n + e * (q₀ * (p : ℤ)) := by
      refine ⟨((p ^ (r + 1) : ℕ) : ℤ) * k_n * v_inv, ?_⟩
      have h1 : 1 - u_inv * u_e = v_inv * (p : ℤ) ^ E := by linarith
      calc W.n + e * (q₀ * (p : ℤ))
          = ((p ^ (r + 1) : ℕ) : ℤ) * k_n * (1 - u_inv * u_e) := by
            rw [hk_n, he]; simp only [q₀, pow_succ]; push_cast; ring
        _ = ((p ^ (r + 1) : ℕ) : ℤ) * k_n * (v_inv * (p : ℤ) ^ E) := by rw [h1]
        _ = ((p ^ E : ℕ) : ℤ) * (((p ^ (r + 1) : ℕ) : ℤ) * k_n * v_inv) := by
            push_cast; ring
    obtain ⟨m_div, hm_div⟩ := hsum_dvd
    have ha_pow : a₀ ^ (W.n + e * (q₀ * (p : ℤ))) = 1 := by
      rw [hm_div, zpow_mul, zpow_natCast, ← hE, pow_card_eq_one', one_zpow]
    rw [ha_pow, map_one]
  have hlin_eq : linTail h3 W.b a₀ (combineFS hq u 1) = tripleV h3 y z₀ B := by
    have h1 : linTail h3 W.b a₀ (combineFS hq u 1) =
        ∏ i : {i : Fin m // ¬ IsSecond q i}, bracketAV h3 a₀ (u i) ^ W.b i.1 := by
      change (∏ i : Fin m, bracketAV h3 a₀ (combineFS hq u 1 i) ^ W.b i) = _
      have hsub : (∏ i : {i : Fin m // ¬ IsSecond q i}, bracketAV h3 a₀ (u i) ^ W.b i.1) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin m => ¬ IsSecond q i),
            bracketAV h3 a₀ (combineFS hq u 1 i) ^ W.b i := by
        have hcongr : (∏ i : {i : Fin m // ¬ IsSecond q i}, bracketAV h3 a₀ (u i) ^ W.b i.1) =
            ∏ i : {i : Fin m // ¬ IsSecond q i},
              bracketAV h3 a₀ (combineFS hq u 1 i.1) ^ W.b i.1 :=
          Finset.prod_congr rfl fun i _ => by rw [combineFS_not_second]
        rw [hcongr]
        exact (Finset.prod_subtype (Finset.univ.filter fun i : Fin m => ¬ IsSecond q i)
          (fun i => by simp) (fun i => bracketAV h3 a₀ (combineFS hq u 1 i) ^ W.b i)).symm
      rw [hsub]
      symm
      refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
      have hsec : IsSecond q i := by
        simpa [Finset.mem_filter] using hi
      rw [smith_b_second_eq_zero hsmith i hsec, zpow_zero]
    rw [h1]
    have h2 : (∏ i : {i : Fin m // ¬ IsSecond q i}, bracketAV h3 a₀ (u i) ^ W.b i.1) =
        bracketAV h3 a₀ B := by
      simp only [B, map_prod, map_zpow]
    rw [h2, ← hy_g, ← hz₀_g, tripleV_eq_bracketAV]
  have hNe : ((p ^ r : ℕ) : ℤ) ∣ e := ⟨u_e, he⟩
  have hNn : ((p ^ r : ℕ) : ℤ) ∣ W.n :=
    ⟨(p : ℤ) * k_n, by rw [hk_n, pow_succ]; push_cast; ring⟩
  refine card_sliceValue_for_fixed_u_of_shift hP h3 hcyc hsmith hNe hNn ht_card u a₀ w₀
    (by dsimp only; rw [hΔ₀_one, map_one]) ?_
  dsimp only
  intro hbad
  dsimp only at hz₀
  apply hz₀
  obtain ⟨d, hd⟩ := hbad
  refine ⟨d, ?_⟩
  rw [hΔ₀_one, one_mul, hlin_eq] at hd
  exact hd

/-! ### 4. Aggregating fixed-`u` shift counts into `FibreBoundWF` -/

omit hP [Fact p.Prime] in
/-- **Aggregating fixed-`u` slice counts over good non-second-endpoint tuples.**
If good tuples `u` have density at least `1 / C_u`, `C_u ≤ |W[N]|`, every good `u` has
`[A, u₀] = D`, and every good `u` achieves the fixed-`u` density `(|W ^ N| * p ^ t)⁻¹`, then
`FibreBoundWF G h3 W` holds. -/
theorem fibreBoundWF_of_good_first_shift
    {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {W : WordForm m}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q) {e : ℤ} {f : Fin q → ℤ} {N t C_u : ℕ}
    (he_eq : e = diag ⟨0, hq_pos⟩) (hf : ∀ k, diag k = e * f k)
    (ht_card : Nat.card (thirdLayerMod h3 e).range = p ^ t)
    (good : ({i : Fin m // ¬ IsSecond q i} → G ⧸ commutator G) → Prop)
    (hgood_surj : ∀ u, good u →
      Function.Surjective (fun a => bracketAV h3 a
        (u ⟨⟨0, by omega⟩, not_isSecond_even hq ⟨0, hq_pos⟩⟩)))
    (hgood_count : let := derivedThirdQuotCommGroup h3
      ∀ u, good u →
        Nat.card (commutator G) * Nat.card (G ⧸ commutator G) ^ q ≤
          Nat.card (powMonoidHom N : (commutator G ⧸ derivedThirdLayer G) →*
            commutator G ⧸ derivedThirdLayer G).range * p ^ t *
            Nat.card {z : commutator G × (Fin q → G ⧸ commutator G) //
              sliceValue h3 W hq e f z.1 (combineFS hq u z.2) = 1})
    (hgood_dens : Nat.card ({i : Fin m // ¬ IsSecond q i} → G ⧸ commutator G) ≤
      C_u * Nat.card {u // good u})
    (hCu : let := derivedThirdQuotCommGroup h3
      C_u ≤ Nat.card (powMonoidHom N : (commutator G ⧸ derivedThirdLayer G) →*
        commutator G ⧸ derivedThirdLayer G).ker) :
    FibreBoundWF G h3 W := by
  classical
  have := Fintype.ofFinite G
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (commutator G ⧸ derivedThirdLayer G) := derivedThirdQuotCommGroup h3
  let V := G ⧸ commutator G
  let Wg := commutator G ⧸ derivedThirdLayer G
  let U := {i : Fin m // ¬ IsSecond q i} → V
  let WN := (powMonoidHom N : Wg →* Wg).range
  let Wker := (powMonoidHom N : Wg →* Wg).ker
  -- Express `|A ⧸ D ^ e| = p ^ t * |W ^ N| * |W[N]|`
  have hADe_card : Nat.card (commutator G ⧸ endpointPower h3 e) =
      p ^ t * Nat.card WN * Nat.card Wker := by
    have h1 := card_commutator_eq_oneDigit h3 e N
    have h2 : Nat.card (commutator G) =
        Nat.card (commutator G ⧸ endpointPower h3 e) * Nat.card (endpointPower h3 e) :=
      Subgroup.card_eq_card_quotient_mul_card_subgroup _
    rw [index_oneDigitThirdLayer h3 e N, ht_card] at h1
    refine Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := endpointPower h3 e)) ?_
    rw [← h2, h1]
    ring
  -- Factor `|V| ^ m = |U| * |V| ^ q`
  have hVm : Nat.card V ^ m = Nat.card U * Nat.card V ^ q := by
    have h1 := Nat.card_congr (combineFS_equiv (V := V) hq)
    have hq_c : Nat.card (Fin q → V) = Nat.card V ^ q := by
      rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin q), Fintype.card_fin]
    have hm_c : Nat.card (Fin m → V) = Nat.card V ^ m := by
      rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin]
    rw [Nat.card_prod, hq_c, hm_c] at h1
    exact h1.symm
  -- Sum `hgood_count` over all good `u`
  let goodSet : Finset U := Finset.univ.filter good
  have hsum : goodSet.card * (Nat.card (commutator G) * Nat.card V ^ q) ≤
      Nat.card WN * p ^ t *
        ∑ u ∈ goodSet,
          Nat.card {z : commutator G × (Fin q → V) //
            sliceValue h3 W hq e f z.1 (combineFS hq u z.2) = 1} := by
    rw [Finset.mul_sum, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun u hu => hgood_count u (Finset.mem_filter.mp hu).2
  -- Embed `Σ u : goodSet, {z // sliceValue ... = 1}` into good zeros on `A × V ^ m`
  have hsum_le : (∑ u ∈ goodSet,
        Nat.card {z : commutator G × (Fin q → V) //
          sliceValue h3 W hq e f z.1 (combineFS hq u z.2) = 1}) ≤
      Nat.card {p : commutator G × (Fin m → V) //
        Function.Surjective (fun a => bracketAV h3 a (p.2 ⟨0, by omega⟩)) ∧
          sliceValue h3 W hq e f p.1 p.2 = 1} := by
    let F : U → Finset (commutator G × (Fin q → V)) := fun u =>
      Finset.univ.filter fun z => sliceValue h3 W hq e f z.1 (combineFS hq u z.2) = 1
    have hcard_eq : (∑ u ∈ goodSet,
          Nat.card {z : commutator G × (Fin q → V) //
            sliceValue h3 W hq e f z.1 (combineFS hq u z.2) = 1}) =
        (goodSet.sigma F).card := by
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcard_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_le_card_of_injOn
      (fun s => (s.2.1, combineFS hq s.1 s.2.2))
      (fun s hs => by
        obtain ⟨hu, hz⟩ := Finset.mem_sigma.mp hs
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, (Finset.mem_filter.mp hz).2⟩
        dsimp only
        have h0 : combineFS hq s.1 s.2.2 ⟨0, by omega⟩ =
            s.1 ⟨⟨0, by omega⟩, not_isSecond_even hq ⟨0, hq_pos⟩⟩ :=
          combineFS_even hq s.1 s.2.2 ⟨0, hq_pos⟩
        rw [h0]
        exact hgood_surj s.1 (Finset.mem_filter.mp hu).2)
      (fun s₁ _ s₂ _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨hu, hv⟩ := Prod.mk.inj ((combineFS_equiv hq).injective h2)
        cases s₁; cases s₂
        simp only at h1 hu hv
        subst hu
        exact Sigma.ext rfl (heq_of_eq (Prod.ext h1 hv)))
  have hgood_card_eq : Nat.card {u // good u} = goodSet.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfinal : Nat.card (commutator G) * Nat.card V ^ m ≤
      Nat.card (commutator G ⧸ endpointPower h3 e) *
        Nat.card {p : commutator G × (Fin m → V) //
          Function.Surjective (fun a => bracketAV h3 a (p.2 ⟨0, by omega⟩)) ∧
            sliceValue h3 W hq e f p.1 p.2 = 1} := by
    calc Nat.card (commutator G) * Nat.card V ^ m
        = Nat.card U * (Nat.card (commutator G) * Nat.card V ^ q) := by rw [hVm]; ring
      _ ≤ (C_u * goodSet.card) * (Nat.card (commutator G) * Nat.card V ^ q) := by
            rw [← hgood_card_eq]
            exact Nat.mul_le_mul_right _ hgood_dens
      _ = C_u * (goodSet.card * (Nat.card (commutator G) * Nat.card V ^ q)) := by ring
      _ ≤ C_u * (Nat.card WN * p ^ t *
            ∑ u ∈ goodSet,
              Nat.card {z : commutator G × (Fin q → V) //
                sliceValue h3 W hq e f z.1 (combineFS hq u z.2) = 1}) :=
            Nat.mul_le_mul_left _ hsum
      _ = (p ^ t * Nat.card WN * C_u) *
            ∑ u ∈ goodSet,
              Nat.card {z : commutator G × (Fin q → V) //
                sliceValue h3 W hq e f z.1 (combineFS hq u z.2) = 1} := by ring
      _ ≤ (p ^ t * Nat.card WN * Nat.card Wker) *
            Nat.card {p : commutator G × (Fin m → V) //
              Function.Surjective (fun a => bracketAV h3 a (p.2 ⟨0, by omega⟩)) ∧
                sliceValue h3 W hq e f p.1 p.2 = 1} :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hCu) hsum_le
      _ = Nat.card (commutator G ⧸ endpointPower h3 e) *
            Nat.card {p : commutator G × (Fin m → V) //
              Function.Surjective (fun a => bracketAV h3 a (p.2 ⟨0, by omega⟩)) ∧
                sliceValue h3 W hq e f p.1 p.2 = 1} := by rw [hADe_card]
  subst he_eq
  exact fibreBoundWF_of_commutator_slice h3 hsmith hq_pos hf hfinal

end FixedUShift

end AmitClass3Rank2
