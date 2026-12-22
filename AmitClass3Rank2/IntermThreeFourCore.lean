/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Span.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Branch 3, §27.3 core: cyclic splitting, opposite-wedge transforms, and 4D Plücker dichotomy

Pure algebraic building blocks for §27.3 (`IntermThreeFour`):
* Elementary cyclic direct-summand splitting for finite abelian `p`-groups (no PID theory);
* Finite `p`-group Nakayama lemma (`pgroup_eq_top_of_mod_p`);
* Multiplicative integer `3 × 3` opposite-wedge adjugate identity and `s = 3, t = 3` /
  `s = 4, t ∈ {4, 5}` generator-selection lemmas;
* 4-dimensional Plücker / dual-contraction dichotomy for `(t = 4, s = 4)` and rank-3 count
  for `(t = 5, s = 4)`.
-/

public section

namespace AmitClass3Rank2

open Multiplicative

/-! ### 1. Elementary cyclic direct-summand splitting for finite abelian `p`-groups -/

/-- Every finite `p`-group has an element whose order equals `Monoid.exponent Y`, and that
exponent is a power of `p`. -/
theorem exists_orderOf_eq_exponent_pgroup {p : ℕ} [Fact p.Prime] {Y : Type*} [Group Y] [Finite Y]
    (hY : IsPGroup p Y) :
    ∃ (y : Y) (e : ℕ), orderOf y = Monoid.exponent Y ∧ Monoid.exponent Y = p ^ e := by
  classical
  have := Fintype.ofFinite Y
  have hp : p.Prime := Fact.out
  obtain ⟨y, _, hy_max⟩ := Finset.exists_max_image (Finset.univ : Finset Y) orderOf
    Finset.univ_nonempty
  have hpow : ∀ x : Y, ∃ k : ℕ, orderOf x = p ^ k := fun x => by
    obtain ⟨n, hn⟩ := hY x
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hn)
    exact ⟨k, hk⟩
  obtain ⟨e, he⟩ := hpow y
  have hdvd_all : ∀ x : Y, orderOf x ∣ orderOf y := fun x => by
    obtain ⟨k, hk⟩ := hpow x
    have hle : p ^ k ≤ p ^ e := by rw [← hk, ← he]; exact hy_max x (Finset.mem_univ x)
    have hke : k ≤ e := (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
    rw [hk, he]
    exact Nat.pow_dvd_pow p hke
  have hexp_eq : Monoid.exponent Y = orderOf y := by
    apply Nat.dvd_antisymm
    · exact Monoid.exponent_dvd_of_forall_pow_eq_one fun x =>
        orderOf_dvd_iff_pow_eq_one.mp (hdvd_all x)
    · exact Monoid.order_dvd_exponent y
  exact ⟨y, e, hexp_eq.symm, hexp_eq.trans he⟩

/-- Extending a homomorphism `H →* Multiplicative (ZMod m)` (where `m = Monoid.exponent Y`)
from a subgroup `H ≤ Y` of a finite abelian `p`-group `Y` to all of `Y`. -/
theorem exists_hom_extend_of_exponent {p : ℕ} [Fact p.Prime] {Y : Type*} [CommGroup Y] [Finite Y]
    (hY : IsPGroup p Y) (H : Subgroup Y)
    (π : H →* Multiplicative (ZMod (Monoid.exponent Y))) :
    ∃ π' : Y →* Multiplicative (ZMod (Monoid.exponent Y)),
      ∀ h : H, π' h.1 = π h := by
  classical
  have := Fintype.ofFinite Y
  have hp : p.Prime := Fact.out
  let m := Monoid.exponent Y
  obtain ⟨_, e_exp, _, he_exp⟩ := exists_orderOf_eq_exponent_pgroup hY
  have hm_pos : 0 < m := by
    change 0 < Monoid.exponent Y; rw [he_exp]; exact pow_pos hp.pos _
  suffices key : ∀ n : ℕ, ∀ (K : Subgroup Y) (φ : K →* Multiplicative (ZMod m)),
      Nat.card Y - Nat.card K ≤ n →
      ∃ φ' : Y →* Multiplicative (ZMod m), ∀ h : K, φ' h.1 = φ h by
    exact key (Nat.card Y - Nat.card H) H π le_rfl
  intro n
  induction n with
  | zero =>
    intro K φ hle
    have hK_top : K = ⊤ := by
      have hcard_le : Nat.card K ≤ Nat.card Y := Nat.card_le_card_of_injective Subtype.val
        Subtype.val_injective
      have hcard_eq : Nat.card K = Nat.card Y := by omega
      rw [eq_top_iff]; intro y _
      have hfin : Fintype.card K = Fintype.card Y := by
        simpa [Nat.card_eq_fintype_card] using hcard_eq
      have hsurj : Function.Surjective (Subtype.val : K → Y) :=
        (Finite.injective_iff_surjective_of_equiv
          (Fintype.equivOfCardEq hfin)).mp Subtype.val_injective
      obtain ⟨⟨k, hk⟩, hky⟩ := hsurj y
      exact hky ▸ hk
    refine ⟨φ.comp ((MulEquiv.subgroupCongr hK_top.symm).toMonoidHom.comp
      Subgroup.topEquiv.symm.toMonoidHom), fun h => ?_⟩
    exact congrArg φ (Subtype.ext rfl)
  | succ n ih =>
    intro K φ hle
    by_cases htop : K = ⊤
    · exact ih K φ (by
        have : Nat.card K = Nat.card Y := by
          rw [htop]; exact Nat.card_congr Subgroup.topEquiv.toEquiv
        omega)
    · -- `Y ⧸ K` is a nontrivial finite `p`-group, so pick `z ∉ K` with `z ^ p ∈ K`.
      have hQ : IsPGroup p (Y ⧸ K) := hY.to_quotient K
      have hQ_ne : Nat.card (Y ⧸ K) ≠ 1 := by
        intro h1
        apply htop
        have hsub : Subsingleton (Y ⧸ K) := (Nat.card_eq_one_iff_exists.mp h1).elim fun a ha =>
          ⟨fun x y => (ha x).trans (ha y).symm⟩
        rw [eq_top_iff]; intro y _
        exact (QuotientGroup.eq_one_iff y).mp (Subsingleton.elim _ _)
      obtain ⟨k_q, hk_q⟩ := IsPGroup.iff_card.mp hQ
      have hk_pos : 1 ≤ k_q := by
        by_contra h0; push Not at h0
        have : k_q = 0 := by omega
        rw [this, pow_zero] at hk_q; exact hQ_ne hk_q
      have hp_dvd_Q : p ∣ Nat.card (Y ⧸ K) := by rw [hk_q]; exact dvd_pow_self p (by omega)
      have hp_dvd_Q' : p ∣ Fintype.card (Y ⧸ K) := by
        rwa [← Nat.card_eq_fintype_card]
      obtain ⟨q, hq_ord⟩ := exists_prime_orderOf_dvd_card p hp_dvd_Q'
      obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective K q
      have hz_not : z ∉ K := by
        intro hz
        have h1 : QuotientGroup.mk' K z = 1 := (QuotientGroup.eq_one_iff z).mpr hz
        rw [h1, orderOf_one] at hq_ord
        exact hp.ne_one hq_ord.symm
      have hzp : z ^ p ∈ K := by
        refine (QuotientGroup.eq_one_iff (z ^ p)).mp ?_
        change QuotientGroup.mk' K (z ^ p) = 1
        rw [map_pow, ← hq_ord, pow_orderOf_eq_one]
      -- Since `z ∉ K`, `m = Monoid.exponent Y` is divisible by `p`.
      have hm_ne1 : m ≠ 1 := by
        intro hm1
        have hz1 : z = 1 := by
          have := Monoid.pow_exponent_eq_one z
          change z ^ m = 1 at this
          rwa [hm1, pow_one] at this
        exact hz_not (hz1 ▸ K.one_mem)
      have he_pos : 1 ≤ e_exp := by
        by_contra h0; push Not at h0
        have : e_exp = 0 := by omega
        rw [this, pow_zero] at he_exp; exact hm_ne1 he_exp
      have hp_dvd_m : p ∣ m := by
        change p ∣ Monoid.exponent Y; rw [he_exp]; exact dvd_pow_self p (by omega)
      obtain ⟨m', hm'⟩ := hp_dvd_m
      have hm'_pos : 0 < m' := by
        by_contra h0; push Not at h0
        have : m' = 0 := by omega
        rw [this, mul_zero] at hm'; omega
      -- Let `b = toAdd (φ ⟨z^p, hzp⟩) ∈ ZMod m`. Then `m' • b = 0`, hence `p ∣ b.val`.
      let b : ZMod m := toAdd (φ ⟨z ^ p, hzp⟩)
      have hmb : (m' : ℕ) • b = 0 := by
        have hzpm' : (⟨z ^ p, hzp⟩ : K) ^ m' = 1 := Subtype.ext (by
          change (z ^ p) ^ m' = 1
          rw [← pow_mul, ← hm']
          exact Monoid.pow_exponent_eq_one z)
        have h1 : φ (⟨z ^ p, hzp⟩ ^ m') = 1 := by rw [hzpm', map_one]
        rw [map_pow] at h1
        have h2 := congrArg toAdd h1
        simpa [b] using h2
      have : NeZero m := ⟨hm_pos.ne'⟩
      have hp_dvd_b : p ∣ b.val := by
        have h0 : ((m' * b.val : ℕ) : ZMod m) = 0 := by
          simpa [nsmul_eq_mul, ZMod.natCast_zmod_val] using hmb
        have hdvd : m ∣ m' * b.val := (ZMod.natCast_eq_zero_iff _ _).mp h0
        have hdvd' : p * m' ∣ m' * b.val := hm' ▸ hdvd
        rw [mul_comm p m'] at hdvd'
        exact (Nat.mul_dvd_mul_iff_left hm'_pos).mp hdvd'
      obtain ⟨c, hc⟩ := hp_dvd_b
      let c' : ZMod m := (c : ZMod m)
      have hpc' : p • c' = b := by
        have h1 : (p * c : ℕ) = b.val := hc.symm
        rw [nsmul_eq_mul]
        dsimp only [c']
        rw [← Nat.cast_mul, h1, ZMod.natCast_zmod_val]
      -- Build `φ' : K ⊔ zpowers z →* Multiplicative (ZMod m)`.
      let K' : Subgroup Y := K ⊔ Subgroup.zpowers z
      have hK'_mem : ∀ x : Y, x ∈ K' ↔ ∃ k : K, ∃ a : ℤ, k.1 * z ^ a = x := fun x => by
        rw [Subgroup.mem_sup]
        constructor
        · rintro ⟨k, hk, w, hw, rfl⟩
          obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
          exact ⟨⟨k, hk⟩, a, rfl⟩
        · rintro ⟨⟨k, hk⟩, a, rfl⟩
          exact ⟨k, hk, z ^ a, Subgroup.mem_zpowers_iff.mpr ⟨a, rfl⟩, rfl⟩
      have hwd : ∀ (k₁ k₂ : K) (a₁ a₂ : ℤ), k₁.1 * z ^ a₁ = k₂.1 * z ^ a₂ →
          φ k₁ * ofAdd (a₁ • c') = φ k₂ * ofAdd (a₂ • c') := by
        intro k₁ k₂ a₁ a₂ heq
        have hzdiff : z ^ (a₁ - a₂) ∈ K := by
          have h1 : z ^ (a₁ - a₂) = k₁.1⁻¹ * k₂.1 := by
            rw [zpow_sub, eq_inv_mul_iff_mul_eq]
            calc k₁.1 * (z ^ a₁ * (z ^ a₂)⁻¹)
                = (k₁.1 * z ^ a₁) * (z ^ a₂)⁻¹ := by rw [mul_assoc]
              _ = (k₂.1 * z ^ a₂) * (z ^ a₂)⁻¹ := by rw [heq]
              _ = k₂.1 := mul_inv_cancel_right _ _
          rw [h1]; exact K.mul_mem (K.inv_mem k₁.2) k₂.2
        have hqdiff : (QuotientGroup.mk' K z) ^ (a₁ - a₂) = 1 := by
          rw [← map_zpow]; exact (QuotientGroup.eq_one_iff _).mpr hzdiff
        have hp_dvd_diff : (p : ℤ) ∣ a₁ - a₂ := by
          rw [← hq_ord]
          exact orderOf_dvd_iff_zpow_eq_one.mpr hqdiff
        obtain ⟨t, ht⟩ := hp_dvd_diff
        have hkeq : k₁⁻¹ * k₂ = ⟨z ^ p, hzp⟩ ^ t := Subtype.ext (by
          change k₁.1⁻¹ * k₂.1 = (z ^ p) ^ t
          rw [← zpow_natCast, ← zpow_mul, ← ht, zpow_sub]
          exact (eq_inv_mul_iff_mul_eq.mpr (by
            calc k₁.1 * (z ^ a₁ * (z ^ a₂)⁻¹)
                = (k₁.1 * z ^ a₁) * (z ^ a₂)⁻¹ := by rw [mul_assoc]
              _ = (k₂.1 * z ^ a₂) * (z ^ a₂)⁻¹ := by rw [heq]
              _ = k₂.1 := mul_inv_cancel_right _ _)).symm)
        have hφdiff : (φ k₁)⁻¹ * φ k₂ = ofAdd ((a₁ - a₂) • c') := by
          rw [← map_inv, ← map_mul, hkeq, map_zpow]
          apply toAdd.injective
          rw [toAdd_zpow, toAdd_ofAdd]
          change t • b = (a₁ - a₂) • c'
          rw [ht, ← hpc', mul_comm (p : ℤ) t, mul_zsmul, natCast_zsmul]
        calc φ k₁ * ofAdd (a₁ • c')
            = φ k₁ * (ofAdd ((a₁ - a₂) • c') * ofAdd (a₂ • c')) := by
                rw [← ofAdd_add, ← add_zsmul, sub_add_cancel]
          _ = φ k₁ * ((φ k₁)⁻¹ * φ k₂ * ofAdd (a₂ • c')) := by rw [hφdiff]
          _ = φ k₂ * ofAdd (a₂ • c') := by rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
      choose repK repA hrep using fun x : K' => (hK'_mem x.1).mp x.2
      let φK' : K' →* Multiplicative (ZMod m) :=
        MonoidHom.mk' (fun x => φ (repK x) * ofAdd (repA x • c')) fun x y => by
          have hxy : (repK x * repK y).1 * z ^ (repA x + repA y) = (x * y).1 := by
            rw [Subgroup.coe_mul, zpow_add]
            calc (repK x).1 * (repK y).1 * (z ^ repA x * z ^ repA y)
                = ((repK x).1 * z ^ repA x) * ((repK y).1 * z ^ repA y) := by ac_rfl
              _ = x.1 * y.1 := by rw [hrep x, hrep y]
          have h1 := hwd (repK (x * y)) (repK x * repK y) (repA (x * y)) (repA x + repA y)
            ((hrep (x * y)).trans hxy.symm)
          rw [h1, map_mul, add_zsmul, ofAdd_add]
          ac_rfl
      have hφK'_K : ∀ h : K, φK' ⟨h.1, Subgroup.mem_sup_left h.2⟩ = φ h := fun h => by
        let x : K' := ⟨h.1, Subgroup.mem_sup_left h.2⟩
        have h1 := hwd (repK x) h (repA x) 0 (by rw [zpow_zero, mul_one]; exact hrep x)
        simpa [φK', x] using h1
      have hlt : Nat.card K < Nat.card K' := by
        have hinj : Function.Injective (Subgroup.inclusion (le_sup_left : K ≤ K')) :=
          Subgroup.inclusion_injective _
        have hle' : Nat.card K ≤ Nat.card K' := Nat.card_le_card_of_injective _ hinj
        refine lt_of_le_of_ne hle' fun heq => ?_
        have hfin : Fintype.card K = Fintype.card K' := by
          simpa [Nat.card_eq_fintype_card] using heq
        have hsurj := (Finite.injective_iff_surjective_of_equiv
          (Fintype.equivOfCardEq hfin)).mp hinj
        obtain ⟨⟨k, hk⟩, hkz⟩ := hsurj ⟨z, Subgroup.mem_sup_right (Subgroup.mem_zpowers z)⟩
        have hkz' : k = z := congrArg Subtype.val hkz
        exact hz_not (hkz' ▸ hk)
      obtain ⟨φ', hφ'⟩ := ih K' φK' (by omega)
      exact ⟨φ', fun h => (hφ' ⟨h.1, Subgroup.mem_sup_left h.2⟩).trans (hφK'_K h)⟩

/-- Every finite abelian `p`-group has an element of order `Monoid.exponent Y`, and that cyclic
subgroup is a direct summand `Y ≃* Multiplicative (ZMod (orderOf y)) × K`. -/
theorem exists_cyclic_direct_summand {p : ℕ} [Fact p.Prime] {Y : Type*} [CommGroup Y] [Finite Y]
    (hY : IsPGroup p Y) :
    ∃ (y : Y) (K : Subgroup Y),
      orderOf y = Monoid.exponent Y ∧
      (∀ x : Y, ∃! p : ZMod (orderOf y) × K, y ^ p.1.val * p.2.1 = x) := by
  classical
  have := Fintype.ofFinite Y
  have hp : p.Prime := Fact.out
  obtain ⟨y, e_exp, hy, he_exp⟩ := exists_orderOf_eq_exponent_pgroup hY
  have hm_pos : 0 < Monoid.exponent Y := by rw [he_exp]; exact pow_pos hp.pos _
  have : NeZero (Monoid.exponent Y) := ⟨hm_pos.ne'⟩
  have : NeZero (orderOf y) := ⟨(orderOf_pos y).ne'⟩
  have hwd : ∀ a b : ℤ, y ^ a = y ^ b →
      (a : ZMod (Monoid.exponent Y)) = (b : ZMod (Monoid.exponent Y)) := by
    intro a b hab
    have h1 : y ^ (a - b) = 1 := by rw [zpow_sub, hab, mul_inv_cancel]
    have hdvd : (orderOf y : ℤ) ∣ a - b := orderOf_dvd_iff_zpow_eq_one.mpr h1
    rw [hy] at hdvd
    exact sub_eq_zero.mp (by
      rw [← Int.cast_sub]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd)
  let H := Subgroup.zpowers y
  choose rep hrep using fun h : H => Subgroup.mem_zpowers_iff.mp h.2
  let π₀ : H →* Multiplicative (ZMod (Monoid.exponent Y)) :=
    MonoidHom.mk' (fun h => ofAdd (rep h : ZMod (Monoid.exponent Y))) fun a b => by
      have h1 : y ^ rep (a * b) = y ^ (rep a + rep b) := by
        rw [zpow_add, hrep a, hrep b]; exact hrep (a * b)
      have h2 := hwd _ _ h1
      rw [h2, Int.cast_add, ofAdd_add]
  have hπ₀_y : π₀ ⟨y, Subgroup.mem_zpowers y⟩ = ofAdd 1 := by
    have h1 : y ^ rep ⟨y, Subgroup.mem_zpowers y⟩ = y ^ (1 : ℤ) := by
      rw [zpow_one]; exact hrep _
    have h2 := hwd _ _ h1
    change ofAdd ((rep ⟨y, Subgroup.mem_zpowers y⟩ : ℤ) : ZMod (Monoid.exponent Y)) = ofAdd 1
    rw [h2, Int.cast_one]
  obtain ⟨π, hπ⟩ := exists_hom_extend_of_exponent hY H π₀
  have hπy : π y = ofAdd 1 := (hπ ⟨y, Subgroup.mem_zpowers y⟩).trans hπ₀_y
  refine ⟨y, π.ker, hy, fun x => ?_⟩
  let a : ZMod (orderOf y) := ((toAdd (π x)).val : ZMod (orderOf y))
  have ha_val : a.val = (toAdd (π x)).val :=
    ZMod.val_natCast_of_lt (hy.symm ▸ (toAdd (π x)).val_lt)
  have hk_mem : (y ^ a.val)⁻¹ * x ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, hπy]
    apply toAdd.injective
    rw [toAdd_mul, toAdd_inv, toAdd_pow, toAdd_ofAdd, ha_val, nsmul_eq_mul, mul_one,
      ZMod.natCast_zmod_val, neg_add_cancel, toAdd_one]
  refine ⟨(a, ⟨(y ^ a.val)⁻¹ * x, hk_mem⟩), by simp [mul_inv_cancel_left], ?_⟩
  rintro ⟨b, k⟩ hbk
  have hπeq : π (y ^ b.val * k.1) = π x := congrArg π hbk
  rw [map_mul, map_pow, hπy, MonoidHom.mem_ker.mp k.2, mul_one] at hπeq
  have hb_eq : b = a := by
    have h1 : ((b.val : ℕ) : ZMod (Monoid.exponent Y)) = toAdd (π x) := by
      simpa using congrArg toAdd hπeq
    have h2 : b.val = (toAdd (π x)).val := by
      have hlt : b.val < Monoid.exponent Y := hy ▸ b.val_lt
      rw [← h1, ZMod.val_natCast_of_lt hlt]
    exact ZMod.val_injective (orderOf y) (h2.trans ha_val.symm)
  have hk_eq : k = ⟨(y ^ a.val)⁻¹ * x, hk_mem⟩ := Subtype.ext (by
    change k.1 = (y ^ a.val)⁻¹ * x
    rw [hb_eq] at hbk
    rw [← hbk, inv_mul_cancel_left])
  exact Prod.ext hb_eq hk_eq

/-! ### 2. The 3×3 opposite-wedge / adjugate identity over any commutative ring `R` -/

/-- For any `3 × 3` matrix `U` over a commutative ring `R` and any alternating bilinear map
`B` from `V` to an `R`-module `Y`, changing generators by `e' = Uᵀ · e` transforms the
opposite-wedge vector `(B(e₁, e₂), B(e₂, e₀), B(e₀, e₁))` by `U.adjugateᵀ` (i.e. `det(U) · U⁻¹`
when `U` is invertible). Applied to `U⁻¹`, `e' = (U⁻¹)ᵀ · e` transforms the opposite-wedge
vector by `det(U)⁻¹ · U`! -/
theorem alt_opposite_wedge_transform {R Y : Type*} [CommRing R] [AddCommGroup Y] [Module R Y]
    (U : Matrix (Fin 3) (Fin 3) R) (w01 w12 w20 : Y) :
    let pair (u v : Fin 3 → R) : Y :=
      (u 0 * v 1 - u 1 * v 0) • w01 +
      (u 1 * v 2 - u 2 * v 1) • w12 +
      (u 2 * v 0 - u 0 * v 2) • w20
    pair (U 1) (U 2) =
      U.adjugate 2 0 • w01 + U.adjugate 0 0 • w12 + U.adjugate 1 0 • w20 ∧
    pair (U 2) (U 0) =
      U.adjugate 2 1 • w01 + U.adjugate 0 1 • w12 + U.adjugate 1 1 • w20 ∧
    pair (U 0) (U 1) =
      U.adjugate 2 2 • w01 + U.adjugate 0 2 • w12 + U.adjugate 1 2 • w20 := by
  dsimp only
  have h20 : U 1 0 * U 2 1 - U 1 1 * U 2 0 = U.adjugate 2 0 := by
    simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]
  have h00 : U 1 1 * U 2 2 - U 1 2 * U 2 1 = U.adjugate 0 0 := by
    simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]
  have h10 : U 1 2 * U 2 0 - U 1 0 * U 2 2 = U.adjugate 1 0 := by
    simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]; ring
  have h21 : U 2 0 * U 0 1 - U 2 1 * U 0 0 = U.adjugate 2 1 := by
    simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]; ring
  have h01 : U 2 1 * U 0 2 - U 2 2 * U 0 1 = U.adjugate 0 1 := by
    simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]; ring
  have h11 : U 2 2 * U 0 0 - U 2 0 * U 0 2 = U.adjugate 1 1 := by
    simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]; ring
  have h22 : U 0 0 * U 1 1 - U 0 1 * U 1 0 = U.adjugate 2 2 := by
    simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]
  have h02 : U 0 1 * U 1 2 - U 0 2 * U 1 1 = U.adjugate 0 2 := by
    simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]
  have h12 : U 0 2 * U 1 0 - U 0 0 * U 1 2 = U.adjugate 1 2 := by
    simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [h20, h00, h10]
  · rw [h21, h01, h11]
  · rw [h22, h02, h12]

/-! ### Finite `p`-group Nakayama lemma -/

/-- If `S ≤ V` is a subgroup of a finite abelian `p`-group such that `V = p V + S`, then `S = ⊤`. -/
theorem pgroup_eq_top_of_mod_p {p : ℕ} [Fact p.Prime] {V : Type*} [CommGroup V] [Finite V]
    (hV : IsPGroup p V) (S : Subgroup V)
    (hS : ∀ v : V, ∃ w : V, ∃ s ∈ S, w ^ p * s = v) : S = ⊤ := by
  have hp : p.Prime := Fact.out
  obtain ⟨q, e, hq_ord, hexp⟩ := exists_orderOf_eq_exponent_pgroup (hV.to_quotient S)
  by_cases he : e = 0
  · rw [eq_top_iff]; intro v _
    have h1 := Monoid.pow_exponent_eq_one (QuotientGroup.mk' S v)
    rw [hexp, he, pow_zero, pow_one] at h1
    exact (QuotientGroup.eq_one_iff v).mp h1
  · exfalso
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective S q
    obtain ⟨w, s, hs, hwsv⟩ := hS v
    have hq_eq : QuotientGroup.mk' S v = (QuotientGroup.mk' S w) ^ p := by
      rw [← map_pow]
      have hs1 : QuotientGroup.mk' S s = 1 := (QuotientGroup.eq_one_iff s).mpr hs
      rw [← mul_one (QuotientGroup.mk' S (w ^ p)), ← hs1, ← map_mul, hwsv]
    have hkill : (QuotientGroup.mk' S v) ^ (p ^ (e - 1)) = 1 := by
      rw [hq_eq, ← pow_mul, ← pow_succ', show e - 1 + 1 = e by omega, ← hexp]
      exact Monoid.pow_exponent_eq_one _
    have hdvd := orderOf_dvd_of_pow_eq_one hkill
    rw [hq_ord, hexp] at hdvd
    have hle := Nat.le_of_dvd (pow_pos hp.pos _) hdvd
    have := (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
    omega

/-! ### 1. General rank-`k` cyclic direct-summand decomposition for finite abelian `p`-groups -/

private lemma card_pTors_congr {M N : Type*} [CommGroup M] [CommGroup N] (e : M ≃* N) (p : ℕ) :
    Nat.card (powMonoidHom p : M →* M).ker = Nat.card (powMonoidHom p : N →* N).ker := by
  refine Nat.card_congr
    { toFun := fun x => ⟨e x.1, MonoidHom.mem_ker.mpr (by
        have hx : x.1 ^ p = 1 := MonoidHom.mem_ker.mp x.2
        change e x.1 ^ p = 1; rw [← map_pow, hx, map_one])⟩
      invFun := fun y => ⟨e.symm y.1, MonoidHom.mem_ker.mpr (by
        have hy : y.1 ^ p = 1 := MonoidHom.mem_ker.mp y.2
        change e.symm y.1 ^ p = 1; rw [← map_pow, hy, map_one])⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }

private lemma card_pTors_prod {M N : Type*} [CommGroup M] [CommGroup N] (p : ℕ) :
    Nat.card (powMonoidHom p : M × N →* M × N).ker =
      Nat.card (powMonoidHom p : M →* M).ker * Nat.card (powMonoidHom p : N →* N).ker := by
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun x =>
        (⟨x.1.1, MonoidHom.mem_ker.mpr (congrArg Prod.fst (MonoidHom.mem_ker.mp x.2))⟩,
         ⟨x.1.2, MonoidHom.mem_ker.mpr (congrArg Prod.snd (MonoidHom.mem_ker.mp x.2))⟩)
      invFun := fun y => ⟨(y.1.1, y.2.1), MonoidHom.mem_ker.mpr
        (Prod.ext (MonoidHom.mem_ker.mp y.1.2) (MonoidHom.mem_ker.mp y.2.2))⟩
      left_inv := fun x => Subtype.ext (Prod.ext rfl rfl)
      right_inv := fun y => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }

private lemma card_pTors_zmod_pow {p e : ℕ} [Fact p.Prime] (he : 1 ≤ e) :
    Nat.card (powMonoidHom p : Multiplicative (ZMod (p ^ e)) →*
      Multiplicative (ZMod (p ^ e))).ker = p := by
  have hp : p.Prime := Fact.out
  have hpe : 0 < p ^ e := pow_pos hp.pos e
  have : NeZero (p ^ e) := ⟨hpe.ne'⟩
  have hpe1 : 0 < p ^ (e - 1) := pow_pos hp.pos (e - 1)
  have hmul : p * p ^ (e - 1) = p ^ e := by
    conv_rhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
  let f : Fin p → (powMonoidHom p : Multiplicative (ZMod (p ^ e)) →*
      Multiplicative (ZMod (p ^ e))).ker := fun i =>
    ⟨ofAdd (((i.val * p ^ (e - 1) : ℕ) : ZMod (p ^ e))), MonoidHom.mem_ker.mpr (by
      change (ofAdd (((i.val * p ^ (e - 1) : ℕ) : ZMod (p ^ e)))) ^ p = 1
      apply toAdd.injective
      rw [toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul, ← Nat.cast_mul,
        show p * (i.val * p ^ (e - 1)) = i.val * (p * p ^ (e - 1)) by ring, hmul,
        Nat.cast_mul, ZMod.natCast_self, mul_zero])⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro i j hij
      have h1 : (((i.val * p ^ (e - 1) : ℕ) : ZMod (p ^ e))) =
          (((j.val * p ^ (e - 1) : ℕ) : ZMod (p ^ e))) :=
        congrArg (fun x => toAdd x.1) hij
      have hi : i.val * p ^ (e - 1) < p ^ e := by
        rw [← hmul]; exact Nat.mul_lt_mul_of_pos_right i.isLt hpe1
      have hj : j.val * p ^ (e - 1) < p ^ e := by
        rw [← hmul]; exact Nat.mul_lt_mul_of_pos_right j.isLt hpe1
      have hval := congrArg ZMod.val h1
      rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hval
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hpe1 hval)
    · rintro ⟨x, hx⟩
      have hx0 : ((p * (toAdd x).val : ℕ) : ZMod (p ^ e)) = 0 := by
        have h1 := congrArg toAdd (MonoidHom.mem_ker.mp hx)
        simpa [nsmul_eq_mul, ZMod.natCast_zmod_val] using h1
      have hdvd : p ^ e ∣ p * (toAdd x).val := (ZMod.natCast_eq_zero_iff _ _).mp hx0
      have hdvd' : p ^ (e - 1) ∣ (toAdd x).val :=
        (Nat.mul_dvd_mul_iff_left hp.pos).mp (hmul.symm ▸ hdvd)
      obtain ⟨q, hq⟩ := hdvd'
      have hq_lt : q < p := by
        have hlt : (toAdd x).val < p ^ e := (toAdd x).val_lt
        rw [hq, ← hmul, mul_comm p] at hlt
        exact Nat.lt_of_mul_lt_mul_left hlt
      refine ⟨⟨q, hq_lt⟩, Subtype.ext (toAdd.injective ?_)⟩
      dsimp only [f]
      rw [toAdd_ofAdd, mul_comm q, ← hq, ZMod.natCast_zmod_val]
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]

/-- Any finite abelian `p`-group `Y` with `|Y[p]| = p^k` decomposes as a direct product of `k`
nontrivial cyclic `p`-groups. -/
theorem exists_cyclic_direct_summands {p : ℕ} [Fact p.Prime] :
    ∀ (k : ℕ) {Y : Type*} [CommGroup Y] [Finite Y],
      IsPGroup p Y →
      Nat.card (powMonoidHom p : Y →* Y).ker = p ^ k →
      ∃ y : Fin k → Y,
        (∀ i, p ∣ orderOf (y i)) ∧
        (∀ x : Y, ∃! c : (i : Fin k) → ZMod (orderOf (y i)), ∏ i, y i ^ (c i).val = x) := by
  intro k
  induction k with
  | zero =>
    intro Y _ _ hY hcard
    rw [pow_zero] at hcard
    have htriv : ∀ x : Y, x = 1 := by
      intro x
      by_contra hx
      obtain ⟨e, he⟩ := hY x
      have hord_ne1 : orderOf x ≠ 1 := fun h1 => hx (orderOf_eq_one_iff.mp h1)
      obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp
        (orderOf_dvd_of_pow_eq_one he)
      have ha_pos : 1 ≤ a := by
        by_contra h0; push Not at h0
        have : a = 0 := by omega
        rw [this, pow_zero] at ha; exact hord_ne1 ha
      let z := x ^ (p ^ (a - 1))
      have hz_ne : z ≠ 1 := by
        intro h1
        have hd := orderOf_dvd_of_pow_eq_one h1
        rw [ha] at hd
        have hle := Nat.le_of_dvd (pow_pos (Fact.out : p.Prime).pos _) hd
        have := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp hle
        omega
      have hzp : z ^ p = 1 := by
        dsimp only [z]
        rw [← pow_mul, ← pow_succ, show a - 1 + 1 = a by omega, ← ha, pow_orderOf_eq_one]
      have hsub : Subsingleton (powMonoidHom p : Y →* Y).ker :=
        (Nat.card_eq_one_iff_exists.mp hcard).elim fun w hw =>
          ⟨fun u v => (hw u).trans (hw v).symm⟩
      have heq : (⟨z, MonoidHom.mem_ker.mpr hzp⟩ : (powMonoidHom p : Y →* Y).ker) = 1 :=
        Subsingleton.elim _ _
      exact hz_ne (congrArg Subtype.val heq)
    refine ⟨Fin.elim0, fun i => i.elim0, fun x => ⟨fun i => i.elim0, by simp [htriv x], ?_⟩⟩
    intro c _; funext i; exact i.elim0
  | succ k ih =>
    intro Y _ _ hY hcard
    have hp : p.Prime := Fact.out
    obtain ⟨y₀, K, hy₀_ord, hsplit⟩ := exists_cyclic_direct_summand hY
    obtain ⟨_, e_exp, _, he_exp⟩ := exists_orderOf_eq_exponent_pgroup hY
    have he_pos : 1 ≤ e_exp := by
      by_contra h0; push Not at h0
      have he0 : e_exp = 0 := by omega
      have hcard1 : Nat.card (powMonoidHom p : Y →* Y).ker = 1 := by
        have hsub : Subsingleton Y := ⟨fun a b => by
          have ha := Monoid.pow_exponent_eq_one a
          have hb := Monoid.pow_exponent_eq_one b
          rw [he_exp, he0, pow_zero, pow_one] at ha hb
          exact ha.trans hb.symm⟩
        exact Nat.card_unique
      rw [hcard1] at hcard
      have hlt : 1 < p ^ (k + 1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k)
      omega
    have hp_dvd_y₀ : p ∣ orderOf y₀ := by
      rw [hy₀_ord, he_exp]; exact dvd_pow_self p (by omega)
    have hord_pos : 0 < orderOf y₀ := orderOf_pos y₀
    have : NeZero (orderOf y₀) := ⟨hord_pos.ne'⟩
    -- Build the `MulEquiv` `Multiplicative (ZMod (orderOf y₀)) × K ≃* Y`.
    let eProd : Multiplicative (ZMod (orderOf y₀)) × K ≃* Y :=
      MulEquiv.ofBijective
        (MonoidHom.mk' (fun q : Multiplicative (ZMod (orderOf y₀)) × K =>
          y₀ ^ (toAdd q.1).val * q.2.1) fun a b => by
          have hpow : y₀ ^ (toAdd a.1 + toAdd b.1).val =
              y₀ ^ (toAdd a.1).val * y₀ ^ (toAdd b.1).val := by
            rw [← pow_add, ZMod.val_add]
            exact pow_mod_orderOf y₀ _
          change y₀ ^ (toAdd a.1 + toAdd b.1).val * (a.2.1 * b.2.1) =
            (y₀ ^ (toAdd a.1).val * a.2.1) * (y₀ ^ (toAdd b.1).val * b.2.1)
          rw [hpow]; ac_rfl)
        ⟨fun a b hab => by
          obtain ⟨c, hc, huniq⟩ := hsplit (y₀ ^ (toAdd a.1).val * a.2.1)
          have ha := huniq (toAdd a.1, a.2) rfl
          have hb := huniq (toAdd b.1, b.2) hab.symm
          have h1 := ha.trans hb.symm
          exact Prod.ext (toAdd.injective (congrArg Prod.fst h1)) (congrArg Prod.snd h1),
        fun x => by
          obtain ⟨⟨a, k'⟩, hak, _⟩ := hsplit x
          exact ⟨(ofAdd a, k'), hak⟩⟩
    have hK_card : Nat.card (powMonoidHom p : K →* K).ker = p ^ k := by
      have h1 := card_pTors_congr eProd p
      rw [card_pTors_prod, hcard] at h1
      have hC : Nat.card (powMonoidHom p : Multiplicative (ZMod (orderOf y₀)) →*
          Multiplicative (ZMod (orderOf y₀))).ker = p := by
        have hord_eq : orderOf y₀ = p ^ e_exp := hy₀_ord.trans he_exp
        let eZ : Multiplicative (ZMod (orderOf y₀)) ≃* Multiplicative (ZMod (p ^ e_exp)) :=
          AddEquiv.toMultiplicative (ZMod.ringEquivCongr hord_eq).toAddEquiv
        exact (card_pTors_congr eZ p).trans (card_pTors_zmod_pow he_pos)
      rw [hC, pow_succ'] at h1
      exact Nat.eq_of_mul_eq_mul_left hp.pos h1
    obtain ⟨yK, hyK_dvd, hyK_split⟩ := ih (hY.to_subgroup K) hK_card
    let y : Fin (k + 1) → Y := Fin.cons y₀ fun i => (yK i).1
    have hord_cons : ∀ i : Fin k, orderOf (y i.succ) = orderOf (yK i) := fun i => by
      change orderOf (yK i).1 = orderOf (yK i)
      exact Subgroup.orderOf_coe (yK i)
    have hnz_yK : ∀ j : Fin k, NeZero (orderOf (yK j)) := fun j => ⟨(orderOf_pos _).ne'⟩
    have hnz_ys : ∀ j : Fin k, NeZero (orderOf (y j.succ)) := fun j => ⟨(orderOf_pos _).ne'⟩
    refine ⟨y, fun i => ?_, fun x => ?_⟩
    · refine Fin.cases hp_dvd_y₀ (fun j => ?_) i
      rw [hord_cons j]; exact hyK_dvd j
    · obtain ⟨⟨c₀, kElem⟩, hck, huniq0⟩ := hsplit x
      obtain ⟨cK, hcK, huniqK⟩ := hyK_split kElem
      let c : (i : Fin (k + 1)) → ZMod (orderOf (y i)) :=
        Fin.cases c₀ fun j => ZMod.ringEquivCongr (hord_cons j).symm (cK j)
      have hc_val : ∀ j : Fin k, (c j.succ).val = (cK j).val := fun j => by
        have := hnz_yK j; have := hnz_ys j
        change (ZMod.ringEquivCongr (hord_cons j).symm (cK j)).val = (cK j).val
        have hlt : (cK j).val < orderOf (y j.succ) := (hord_cons j).symm ▸ (cK j).val_lt
        have h1 : ZMod.ringEquivCongr (hord_cons j).symm (cK j) =
            ((cK j).val : ZMod (orderOf (y j.succ))) := by
          rw [← map_natCast (ZMod.ringEquivCongr (hord_cons j).symm), ZMod.natCast_zmod_val]
        rw [h1, ZMod.val_natCast_of_lt hlt]
      refine ⟨c, ?_, ?_⟩
      · dsimp only
        rw [Fin.prod_univ_succ]
        have hprodK : ∏ j : Fin k, y j.succ ^ (c j.succ).val = kElem.1 := by
          have h1 : ∏ j : Fin k, (yK j).1 ^ (cK j).val = kElem.1 := by
            rw [← hcK]
            change ∏ j : Fin k, K.subtype (yK j) ^ (cK j).val =
              K.subtype (∏ j : Fin k, yK j ^ (cK j).val)
            rw [map_prod]
            exact Finset.prod_congr rfl fun j _ => (map_pow K.subtype _ _).symm
          rw [← h1]
          exact Finset.prod_congr rfl fun j _ => by rw [hc_val j]; rfl
        rw [hprodK]; exact hck
      · intro c' hc'
        rw [Fin.prod_univ_succ] at hc'
        have hk'_mem : (∏ j : Fin k, y j.succ ^ (c' j.succ).val) ∈ K :=
          K.prod_mem fun j _ => K.pow_mem (yK j).2 _
        have hpair := huniq0 (c' 0, ⟨_, hk'_mem⟩) hc'
        have h0 : c' 0 = c₀ := congrArg Prod.fst hpair
        have hk'_eq : (⟨∏ j : Fin k, y j.succ ^ (c' j.succ).val, hk'_mem⟩ : K) = kElem :=
          congrArg Prod.snd hpair
        let cK' : (j : Fin k) → ZMod (orderOf (yK j)) :=
          fun j => ZMod.ringEquivCongr (hord_cons j) (c' j.succ)
        have hcK'_val : ∀ j : Fin k, (cK' j).val = (c' j.succ).val := fun j => by
          have := hnz_yK j; have := hnz_ys j
          dsimp only [cK']
          have hlt : (c' j.succ).val < orderOf (yK j) := hord_cons j ▸ (c' j.succ).val_lt
          have h1 : ZMod.ringEquivCongr (hord_cons j) (c' j.succ) =
              ((c' j.succ).val : ZMod (orderOf (yK j))) := by
            rw [← map_natCast (ZMod.ringEquivCongr (hord_cons j)), ZMod.natCast_zmod_val]
          rw [h1, ZMod.val_natCast_of_lt hlt]
        have hK_eq : cK' = cK := huniqK cK' (Subtype.ext (by
          change K.subtype (∏ i : Fin k, yK i ^ (cK' i).val) = kElem.1
          rw [map_prod]
          have h2 : (∏ j : Fin k, y j.succ ^ (c' j.succ).val) = kElem.1 :=
            congrArg Subtype.val hk'_eq
          rw [← h2]
          exact Finset.prod_congr rfl fun j _ => by rw [hcK'_val j]; rfl))
        funext i
        refine Fin.cases h0 (fun j => ?_) i
        have := hnz_ys j
        have hj := congrFun hK_eq j
        have hval := congrArg ZMod.val hj
        rw [hcK'_val j, ← hc_val j] at hval
        exact ZMod.val_injective _ hval

/-! ### 2. Multiplicative integer opposite-wedge identity for alternating `V × V → Y` -/

/-- For any commutative groups `V, Y`, alternating bilinear `B : V →* V →* Y`, `b : Fin 3 → V`,
and integer `3 × 3` matrix `A`, setting `g i = ∏ k, b k ^ A.adjugate k i` transforms the opposite
wedges `(B(b 1, b 2), B(b 2, b 0), B(b 0, b 1))` by `A.det • A`! -/
theorem alt_opposite_wedge_int {V Y : Type*} [CommGroup V] [CommGroup Y]
    (B : V →* V →* Y) (hB : ∀ v, B v v = 1) (b : Fin 3 → V) (A : Matrix (Fin 3) (Fin 3) ℤ) :
    let g : Fin 3 → V := fun i => ∏ k : Fin 3, b k ^ A.adjugate k i
    let w : Fin 3 → Y := ![B (b 1) (b 2), B (b 2) (b 0), B (b 0) (b 1)]
    B (g 1) (g 2) = (∏ j : Fin 3, w j ^ A 0 j) ^ A.det ∧
    B (g 2) (g 0) = (∏ j : Fin 3, w j ^ A 1 j) ^ A.det ∧
    B (g 0) (g 1) = (∏ j : Fin 3, w j ^ A 2 j) ^ A.det := by
  have hskew : ∀ u v : V, B v u = (B u v)⁻¹ := fun u v => by
    have h := hB (u * v)
    rw [map_mul B, MonoidHom.mul_apply, map_mul, map_mul, hB u, hB v, one_mul, mul_one] at h
    exact eq_inv_of_mul_eq_one_right h
  have hpair : ∀ u v : Fin 3 → ℤ,
      B (∏ k : Fin 3, b k ^ u k) (∏ l : Fin 3, b l ^ v l) =
        B (b 1) (b 2) ^ (u 1 * v 2 - u 2 * v 1) *
        B (b 2) (b 0) ^ (u 2 * v 0 - u 0 * v 2) *
        B (b 0) (b 1) ^ (u 0 * v 1 - u 1 * v 0) := fun u v => by
    simp only [Fin.prod_univ_three, map_mul, MonoidHom.mul_apply, map_zpow, MonoidHom.zpow_apply,
      hB, one_zpow, mul_one, one_mul]
    rw [hskew (b 0) (b 1), hskew (b 2) (b 0), hskew (b 1) (b 2)]
    simp only [inv_zpow, mul_zpow, ← zpow_mul, ← zpow_neg]
    have h01 : B (b 0) (b 1) ^ (u 0 * v 1 - u 1 * v 0) =
        B (b 0) (b 1) ^ (u 0 * v 1) * B (b 0) (b 1) ^ (v 0 * -u 1) := by
      rw [← zpow_add]; congr 1; ring
    have h12 : B (b 1) (b 2) ^ (u 1 * v 2 - u 2 * v 1) =
        B (b 1) (b 2) ^ (u 1 * v 2) * B (b 1) (b 2) ^ (v 1 * -u 2) := by
      rw [← zpow_add]; congr 1; ring
    have h20 : B (b 2) (b 0) ^ (u 2 * v 0 - u 0 * v 2) =
        B (b 2) (b 0) ^ (u 2 * v 0) * B (b 2) (b 0) ^ (v 2 * -u 0) := by
      rw [← zpow_add]; congr 1; ring
    rw [h01, h12, h20]
    simp only [mul_assoc, mul_left_comm, mul_comm]
  dsimp only
  have h12 := hpair (fun k => A.adjugate k 1) (fun l => A.adjugate l 2)
  have h20 := hpair (fun k => A.adjugate k 2) (fun l => A.adjugate l 0)
  have h01 := hpair (fun k => A.adjugate k 0) (fun l => A.adjugate l 1)
  have hring : ∀ (x y : ℤ), x = y → ∀ (g : Y), g ^ x = g ^ y := fun _ _ h _ => h ▸ rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [h12, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zpow, ← zpow_mul]
    congr 1
    · congr 1
      · apply hring
        simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]; ring
      · apply hring
        simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]; ring
    · apply hring; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]; ring
  · rw [h20, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zpow, ← zpow_mul]
    congr 1
    · congr 1
      · apply hring
        simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]; ring
      · apply hring
        simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]; ring
    · apply hring; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]; ring
  · rw [h01, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zpow, ← zpow_mul]
    congr 1
    · congr 1
      · apply hring
        simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]; ring
      · apply hring
        simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]; ring
    · apply hring; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]; ring

/-! ### 3. Direct-sum opposite-wedge splitting for `s = 3, t = 3` and zero-wedge for `t = 4, 5` -/

/-- **`s = 3, t = 3` opposite-wedge direct-sum splitting (§27.3):**
Given a finite abelian `p`-group `Y` of rank `3` (`|Y[p]| = p^3`), an alternating `B : V →* V →* Y`,
and `b : Fin 3 → V` whose opposite wedges generate `Y`, there is an integer matrix `M` with
`¬ (p : ℤ) ∣ M.det` such that `g i = ∏ k, b k ^ M k i` has opposite wedges forming a direct-sum
cyclic basis of `Y`! -/
theorem exists_opposite_wedge_splitting_dim3 {p : ℕ} [Fact p.Prime] {V Y : Type*}
    [CommGroup V] [CommGroup Y] [Finite Y]
    (hY : IsPGroup p Y) (hY3 : Nat.card (powMonoidHom p : Y →* Y).ker = p ^ 3)
    (B : V →* V →* Y) (hB : ∀ v, B v v = 1) (b : Fin 3 → V)
    (hgen : Subgroup.closure ({B (b 1) (b 2), B (b 2) (b 0), B (b 0) (b 1)} : Set Y) = ⊤) :
    ∃ (M : Matrix (Fin 3) (Fin 3) ℤ),
      ¬ (p : ℤ) ∣ M.det ∧
      let g : Fin 3 → V := fun i => ∏ k : Fin 3, b k ^ M k i
      let z : Fin 3 → Y := ![B (g 1) (g 2), B (g 2) (g 0), B (g 0) (g 1)]
      ∀ x : Y, ∃! c : (i : Fin 3) → ZMod (orderOf (z i)), ∏ i, z i ^ (c i).val = x := by
  have hp : p.Prime := Fact.out
  obtain ⟨y, hy_dvd, hy_split⟩ := exists_cyclic_direct_summands 3 hY hY3
  let w : Fin 3 → Y := ![B (b 1) (b 2), B (b 2) (b 0), B (b 0) (b 1)]
  -- Since `w 0, w 1, w 2` generate `Y`, express each `y i` as `∏ j, w j ^ A i j`.
  have hmem_span : ∀ x : Y, ∃ c : Fin 3 → ℤ, ∏ j : Fin 3, w j ^ c j = x := by
    intro x
    have hx : x ∈ Subgroup.closure (Set.range w) := by
      have hr : Set.range w = {B (b 1) (b 2), B (b 2) (b 0), B (b 0) (b 1)} := by
        ext z; constructor
        · rintro ⟨j, rfl⟩; fin_cases j <;> simp [w]
        · rintro (rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
      rw [hr, hgen]; trivial
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩
      exact ⟨fun k => if k = j then 1 else 0, by fin_cases j <;> simp⟩
    · exact ⟨0, by simp⟩
    · rintro _ _ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
      exact ⟨c₁ + c₂, by simp [zpow_add, Finset.prod_mul_distrib]⟩
    · rintro _ _ ⟨c, rfl⟩
      exact ⟨-c, by simp [zpow_neg, Finset.prod_inv_distrib]⟩
  choose A hA using fun i : Fin 3 => hmem_span (y i)
  -- Check `¬ (p : ℤ) ∣ A.det` by showing `A mod p` is invertible on `(ZMod p)^3`:
  -- write each `w j` in the `y`-basis (`w j = ∏ i, y i ^ C j i`); then `A * C ≡ I (mod p)`!
  have hA_det : ¬ (p : ℤ) ∣ (Matrix.of A).det := by
    let C : Fin 3 → Fin 3 → ℤ := fun j i => ((hy_split (w j)).choose i).val
    have hC : ∀ j : Fin 3, ∏ i : Fin 3, y i ^ C j i = w j := fun j => by
      have h := (hy_split (w j)).choose_spec.1
      simpa [C] using h
    -- `(A * C) i k` gives `y i = ∏ k, y k ^ (∑ j, A i j * C j k)`, so `p ∣ (A * C) i k - δ_{i k}`!
    have hAC_id : ∀ i k : Fin 3,
        (((Matrix.of A * Matrix.of C) i k : ℤ) : ZMod p) =
          (1 : Matrix (Fin 3) (Fin 3) (ZMod p)) i k := by
      intro i k
      have hy_eq : ∏ l : Fin 3, y l ^ (Matrix.of A * Matrix.of C) i l = y i := by
        calc ∏ l : Fin 3, y l ^ (∑ j : Fin 3, A i j * C j l)
            = ∏ l : Fin 3, ∏ j : Fin 3, (y l ^ C j l) ^ A i j := by
                refine Finset.prod_congr rfl fun l _ => ?_
                simp only [Fin.sum_univ_three, Fin.prod_univ_three, zpow_add, ← zpow_mul,
                  mul_comm (A i _)]
          _ = ∏ j : Fin 3, (∏ l : Fin 3, y l ^ C j l) ^ A i j := by
                rw [Finset.prod_comm]
                exact Finset.prod_congr rfl fun j _ => Finset.prod_zpow _ _ _
          _ = ∏ j : Fin 3, w j ^ A i j := Finset.prod_congr rfl fun j _ => by rw [hC j]
          _ = y i := hA i
      let c₁ : (l : Fin 3) → ZMod (orderOf (y l)) := fun l =>
        ((Matrix.of A * Matrix.of C) i l : ZMod (orderOf (y l)))
      let c₂ : (l : Fin 3) → ZMod (orderOf (y l)) := fun l => if l = i then 1 else 0
      have hc₁ : ∏ l : Fin 3, y l ^ (c₁ l).val = y i := by
        rw [← hy_eq]
        refine Finset.prod_congr rfl fun l _ => ?_
        have hpos : 0 < orderOf (y l) := orderOf_pos _
        have : NeZero (orderOf (y l)) := ⟨hpos.ne'⟩
        have hdvd : (orderOf (y l) : ℤ) ∣ ((c₁ l).val : ℤ) - (Matrix.of A * Matrix.of C) i l := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
            ZMod.natCast_zmod_val, sub_self]
        obtain ⟨t, ht⟩ := hdvd
        have heq : ((c₁ l).val : ℤ) = (Matrix.of A * Matrix.of C) i l + (orderOf (y l) : ℤ) * t :=
          by linarith
        rw [← zpow_natCast, heq, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one,
          one_zpow, mul_one]
      have hc₂ : ∏ l : Fin 3, y l ^ (c₂ l).val = y i := by
        have h1lt : ∀ l, 1 < orderOf (y l) := fun l =>
          lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (orderOf_pos _) (hy_dvd l))
        have hval1 : ∀ l, (1 : ZMod (orderOf (y l))).val = 1 := fun l => by
          have : Fact (1 < orderOf (y l)) := ⟨h1lt l⟩
          exact ZMod.val_one (orderOf (y l))
        fin_cases i <;> simp [c₂, Fin.prod_univ_three, hval1]
      have huniq := (hy_split (y i)).choose_spec.2
      have hceq : c₁ k = c₂ k := congrFun ((huniq c₁ hc₁).trans (huniq c₂ hc₂).symm) k
      have hcast := congrArg (ZMod.castHom (hy_dvd k) (ZMod p)) hceq
      simpa [c₁, c₂, Matrix.one_apply, eq_comm] using hcast
    have hmul1 : (Matrix.of A).map (Int.cast : ℤ → ZMod p) *
        (Matrix.of C).map (Int.cast : ℤ → ZMod p) = 1 := by
      ext i k
      have h := hAC_id i k
      simpa [Matrix.mul_apply, Matrix.map_apply] using h
    intro hdvd
    have hdet0 : ((Matrix.of A).map (Int.cast : ℤ → ZMod p)).det = 0 := by
      change ((Int.castRingHom (ZMod p)).mapMatrix (Matrix.of A)).det = 0
      rw [← RingHom.map_det]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    have h1 : (1 : ZMod p) = 0 := by
      calc (1 : ZMod p) = (1 : Matrix (Fin 3) (Fin 3) (ZMod p)).det := Matrix.det_one.symm
        _ = ((Matrix.of A).map (Int.cast : ℤ → ZMod p) *
              (Matrix.of C).map (Int.cast : ℤ → ZMod p)).det := by rw [hmul1]
        _ = ((Matrix.of A).map (Int.cast : ℤ → ZMod p)).det *
              ((Matrix.of C).map (Int.cast : ℤ → ZMod p)).det := Matrix.det_mul _ _
        _ = 0 := by rw [hdet0, zero_mul]
    exact one_ne_zero h1
  -- Set `M := (Matrix.of A).adjugate`; then `M.det = A.det ^ 2` (`¬ p ∣ M.det`), and
  -- `z i = y i ^ A.det`, which has the same order as `y i` and splits `Y` identically!
  refine ⟨(Matrix.of A).adjugate, ?_, ?_⟩
  · intro hdvd
    have hdetM : (Matrix.of A).adjugate.det = (Matrix.of A).det ^ 2 := by
      rw [Matrix.det_adjugate, Fintype.card_fin]
    rw [hdetM] at hdvd
    have hnat : p ∣ (Matrix.of A).det.natAbs ^ 2 :=
      Int.natCast_dvd_natCast.mp (by simpa [Int.natAbs_pow] using Int.dvd_natAbs.mpr hdvd)
    exact hA_det (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (hp.dvd_of_dvd_pow hnat)))
  · dsimp only
    let g : Fin 3 → V := fun i => ∏ k : Fin 3, b k ^ (Matrix.of A).adjugate k i
    let z : Fin 3 → Y := ![B (g 1) (g 2), B (g 2) (g 0), B (g 0) (g 1)]
    have htr := alt_opposite_wedge_int B hB b (Matrix.of A)
    have hz_eq : ∀ i : Fin 3, z i = y i ^ (Matrix.of A).det := fun i => by
      match i with
      | 0 => exact htr.1.trans (by change (∏ j, w j ^ A 0 j) ^ _ = _; rw [hA 0])
      | 1 => exact htr.2.1.trans (by change (∏ j, w j ^ A 1 j) ^ _ = _; rw [hA 1])
      | 2 => exact htr.2.2.trans (by change (∏ j, w j ^ A 2 j) ^ _ = _; rw [hA 2])
    have hcop : ∀ i : Fin 3, Nat.Coprime (Matrix.of A).det.natAbs (orderOf (y i)) := fun i => by
      obtain ⟨e, he⟩ := hY (y i)
      obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one he)
      rw [ha]
      refine Nat.Coprime.pow_right a (hp.coprime_iff_not_dvd.mpr fun h => hA_det ?_).symm
      exact Int.natCast_dvd.mpr h
    have hord_z : ∀ i : Fin 3, orderOf (z i) = orderOf (y i) := fun i => by
      rw [hz_eq i, orderOf_zpow]
      have hgcd : (orderOf (y i)).gcd (Matrix.of A).det.natAbs = 1 := (hcop i).symm
      rw [hgcd, Nat.div_one]
    intro x
    obtain ⟨c₀, hc₀, huniq₀⟩ := hy_split x
    have hunit : ∀ i : Fin 3, IsUnit ((Matrix.of A).det : ZMod (orderOf (y i))) := fun i => by
      have : NeZero (orderOf (y i)) := ⟨(orderOf_pos _).ne'⟩
      have hbez := Int.gcd_eq_gcd_ab (Matrix.of A).det (orderOf (y i))
      have hgcd1 : Int.gcd (Matrix.of A).det (orderOf (y i)) = 1 := hcop i
      rw [hgcd1] at hbez
      refine isUnit_iff_exists_inv.mpr ⟨(Int.gcdA (Matrix.of A).det (orderOf (y i)) :
        ZMod (orderOf (y i))), ?_⟩
      have hcast := congrArg (Int.cast : ℤ → ZMod (orderOf (y i))) hbez
      simpa [ZMod.natCast_self] using hcast.symm
    let dCast : ∀ i : Fin 3, ZMod (orderOf (z i)) ≃+* ZMod (orderOf (y i)) := fun i =>
      ZMod.ringEquivCongr (hord_z i)
    let c : (i : Fin 3) → ZMod (orderOf (z i)) := fun i =>
      (dCast i).symm ((hunit i).unit⁻¹.val * c₀ i)
    have hpow_z : ∀ (i : Fin 3) (a : ZMod (orderOf (z i))),
        z i ^ a.val = y i ^ (((Matrix.of A).det : ZMod (orderOf (y i))) * dCast i a).val := by
      intro i a
      have : NeZero (orderOf (y i)) := ⟨(orderOf_pos _).ne'⟩
      have : NeZero (orderOf (z i)) := ⟨(orderOf_pos _).ne'⟩
      have haval : (dCast i a).val = a.val := by
        dsimp only [dCast]
        have hlt : a.val < orderOf (y i) := (hord_z i) ▸ a.val_lt
        have h1 : ZMod.ringEquivCongr (hord_z i) a = ((a.val : ℕ) : ZMod (orderOf (y i))) := by
          rw [← map_natCast (ZMod.ringEquivCongr (hord_z i)), ZMod.natCast_zmod_val]
        rw [h1, ZMod.val_natCast_of_lt hlt]
      have hzn : ∀ n : ℕ, z i ^ n = y i ^ ((Matrix.of A).det * (n : ℤ)) := fun n => by
        rw [hz_eq i, ← zpow_natCast, ← zpow_mul]
      rw [hzn a.val, ← zpow_natCast]
      have hdvd : (orderOf (y i) : ℤ) ∣
          (Matrix.of A).det * (a.val : ℤ) -
            ((((Matrix.of A).det : ZMod (orderOf (y i))) * dCast i a).val : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
          Int.cast_natCast, ZMod.natCast_zmod_val, ← haval, ZMod.natCast_zmod_val, sub_self]
      obtain ⟨t, ht⟩ := hdvd
      have heq : (Matrix.of A).det * (a.val : ℤ) =
          ((((Matrix.of A).det : ZMod (orderOf (y i))) * dCast i a).val : ℤ) +
            (orderOf (y i) : ℤ) * t := by linarith
      rw [heq, zpow_add, zpow_mul, zpow_natCast, zpow_natCast, pow_orderOf_eq_one,
        one_zpow, mul_one]
    refine ⟨c, ?_, ?_⟩
    · rw [← hc₀]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hpow_z i (c i)]
      have hm : ((Matrix.of A).det : ZMod (orderOf (y i))) * dCast i (c i) = c₀ i := by
        dsimp only [c]
        rw [RingEquiv.apply_symm_apply, ← mul_assoc]
        have hinv : ((Matrix.of A).det : ZMod (orderOf (y i))) * (hunit i).unit⁻¹.val = 1 :=
          (hunit i).unit.mul_inv
        rw [hinv, one_mul]
      rw [hm]
    · intro c' hc'
      have hc'_eq : (fun i => ((Matrix.of A).det : ZMod (orderOf (y i))) * dCast i (c' i)) = c₀ :=
        huniq₀ _ (by rw [← hc']; exact Finset.prod_congr rfl fun i _ => (hpow_z i (c' i)).symm)
      funext i
      have hi := congrFun hc'_eq i
      apply (dCast i).injective
      dsimp only [c]
      rw [RingEquiv.apply_symm_apply, ← hi, ← mul_assoc]
      have hinv : (hunit i).unit⁻¹.val * ((Matrix.of A).det : ZMod (orderOf (y i))) = 1 :=
        (hunit i).unit.inv_mul
      rw [hinv, one_mul]

/-- **`t = 4` cyclic quotient zero-wedge lift (§27.3):**
When `Q` is cyclic (generated by `B e₀ e₁`), setting `c = e₂ * e₁ ^ (-λ) * e₀ ^ μ` kills BOTH
`B e₁ c = 1` and `B e₀ c = 1` in `Q`; and if `B e₀ e₂, B e₁ e₂ ∈ p Q` then `p ∣ λ` and `p ∣ μ`! -/
theorem exists_zero_wedge_of_cyclic_quot {p : ℕ} {V Q : Type*} [CommGroup V] [CommGroup Q]
    (B : V →* V →* Q) (hB : ∀ v, B v v = 1) (e₀ e₁ e₂ : V)
    (hgen : Subgroup.zpowers (B e₀ e₁) = ⊤) :
    ∃ (lam mu : ℤ),
      ((∃ q : Q, B e₀ e₂ = q ^ p) → (p : ℤ) ∣ lam) ∧
      ((∃ q : Q, B e₁ e₂ = q ^ p) → (p : ℤ) ∣ mu) ∧
      B e₁ (e₂ * e₁ ^ (-lam) * e₀ ^ mu) = 1 ∧
      B e₀ (e₂ * e₁ ^ (-lam) * e₀ ^ mu) = 1 := by
  have hskew : ∀ u v : V, B v u = (B u v)⁻¹ := fun u v => by
    have h := hB (u * v)
    rw [map_mul B, MonoidHom.mul_apply, map_mul, map_mul, hB u, hB v, one_mul, mul_one] at h
    exact eq_inv_of_mul_eq_one_right h
  have hmem : ∀ q : Q, ∃ k : ℤ, B e₀ e₁ ^ k = q := fun q =>
    Subgroup.mem_zpowers_iff.mp (hgen ▸ Subgroup.mem_top q)
  have hmem_p : ∀ q : Q, (∃ q₀ : Q, q = q₀ ^ p) → ∃ k : ℤ, (p : ℤ) ∣ k ∧ B e₀ e₁ ^ k = q := by
    rintro q ⟨q₀, rfl⟩
    obtain ⟨k₀, hk₀⟩ := hmem q₀
    exact ⟨(p : ℤ) * k₀, dvd_mul_right _ _, by rw [mul_comm, zpow_mul, hk₀, zpow_natCast]⟩
  obtain ⟨lam, hlam_p, hlam⟩ : ∃ lam : ℤ, ((∃ q : Q, B e₀ e₂ = q ^ p) → (p : ℤ) ∣ lam) ∧
      B e₀ e₁ ^ lam = B e₀ e₂ := by
    by_cases h : ∃ q : Q, B e₀ e₂ = q ^ p
    · obtain ⟨lam, hp_lam, hlam⟩ := hmem_p (B e₀ e₂) h
      exact ⟨lam, fun _ => hp_lam, hlam⟩
    · obtain ⟨lam, hlam⟩ := hmem (B e₀ e₂)
      exact ⟨lam, fun h' => absurd h' h, hlam⟩
  obtain ⟨mu, hmu_p, hmu⟩ : ∃ mu : ℤ, ((∃ q : Q, B e₁ e₂ = q ^ p) → (p : ℤ) ∣ mu) ∧
      B e₀ e₁ ^ mu = B e₁ e₂ := by
    by_cases h : ∃ q : Q, B e₁ e₂ = q ^ p
    · obtain ⟨mu, hp_mu, hmu⟩ := hmem_p (B e₁ e₂) h
      exact ⟨mu, fun _ => hp_mu, hmu⟩
    · obtain ⟨mu, hmu⟩ := hmem (B e₁ e₂)
      exact ⟨mu, fun h' => absurd h' h, hmu⟩
  refine ⟨lam, mu, hlam_p, hmu_p, ?_, ?_⟩
  · rw [map_mul, map_mul, map_zpow, map_zpow, hB e₁, one_zpow, mul_one,
      hskew e₀ e₁, inv_zpow, ← hmu, mul_inv_cancel]
  · rw [map_mul, map_mul, map_zpow, map_zpow, hB e₀, one_zpow, mul_one,
      zpow_neg, ← hlam, mul_inv_cancel]

/-- **`t = 5` rank-2 quotient zero-wedge construction (§27.3):**
Given a finite abelian `p`-group `Q` of rank `2` (`|Q[p]| = p^2`), an alternating `B : V →* V →* Q`,
and `b : Fin 3 → V` whose opposite wedges generate `Q`, there is an integer matrix `M` with
`¬ (p : ℤ) ∣ M.det` such that `g i = ∏ k, b k ^ M k i` satisfies `B (g 1) (g 2) = 1` in `Q`! -/
theorem exists_zero_wedge_of_rank2_quot {p : ℕ} [Fact p.Prime] {V Q : Type*}
    [CommGroup V] [CommGroup Q] [Finite Q]
    (hQ : IsPGroup p Q) (hQ2 : Nat.card (powMonoidHom p : Q →* Q).ker = p ^ 2)
    (B : V →* V →* Q) (hB : ∀ v, B v v = 1) (b : Fin 3 → V)
    (hgen : Subgroup.closure ({B (b 1) (b 2), B (b 2) (b 0), B (b 0) (b 1)} : Set Q) = ⊤) :
    ∃ (M : Matrix (Fin 3) (Fin 3) ℤ),
      ¬ (p : ℤ) ∣ M.det ∧
      let g : Fin 3 → V := fun i => ∏ k : Fin 3, b k ^ M k i
      B (g 1) (g 2) = 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨q, hq_dvd, hq_split⟩ := exists_cyclic_direct_summands 2 hQ hQ2
  let w : Fin 3 → Q := ![B (b 1) (b 2), B (b 2) (b 0), B (b 0) (b 1)]
  -- Express each `w j` in the `q`-basis: `w j = q 0 ^ c 0 j * q 1 ^ c 1 j`.
  let c : Fin 2 → Fin 3 → ℤ := fun i j => ((hq_split (w j)).choose i).val
  have hc : ∀ j : Fin 3, q 0 ^ c 0 j * q 1 ^ c 1 j = w j := fun j => by
    have h := (hq_split (w j)).choose_spec.1
    simpa [c, Fin.prod_univ_two] using h
  -- Express `q 0` and `q 1` in terms of `w` to see some `2 × 2` minor of `c` is invertible mod `p`!
  have hmem_span : ∀ x : Q, ∃ a : Fin 3 → ℤ, ∏ j : Fin 3, w j ^ a j = x := by
    intro x
    have hx : x ∈ Subgroup.closure (Set.range w) := by
      have hr : Set.range w = {B (b 1) (b 2), B (b 2) (b 0), B (b 0) (b 1)} := by
        ext z; constructor
        · rintro ⟨j, rfl⟩; fin_cases j <;> simp [w]
        · rintro (rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
      rw [hr, hgen]; trivial
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩
      exact ⟨fun k => if k = j then 1 else 0, by fin_cases j <;> simp⟩
    · exact ⟨0, by simp⟩
    · rintro _ _ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
      exact ⟨c₁ + c₂, by simp [zpow_add, Finset.prod_mul_distrib]⟩
    · rintro _ _ ⟨c', rfl⟩
      exact ⟨-c', by simp [zpow_neg, Finset.prod_inv_distrib]⟩
  -- Define the three `2 × 2` minors `d₀ = det(col 1, col 2)`, `d₁ = det(col 2, col 0)`,
  -- `d₂ = det(col 0, col 1)`. By Cauchy-Binet / elementary identity,
  -- `c 0 0 * d₀ + c 0 1 * d₁ + c 0 2 * d₂ = 0` AND `c 1 0 * d₀ + c 1 1 * d₁ + c 1 2 * d₂ = 0`!!
  let d : Fin 3 → ℤ :=
    ![c 0 1 * c 1 2 - c 0 2 * c 1 1,
      c 0 2 * c 1 0 - c 0 0 * c 1 2,
      c 0 0 * c 1 1 - c 0 1 * c 1 0]
  have hd_zero0 : c 0 0 * d 0 + c 0 1 * d 1 + c 0 2 * d 2 = 0 := by simp [d]; ring
  have hd_zero1 : c 1 0 * d 0 + c 1 1 * d 1 + c 1 2 * d 2 = 0 := by simp [d]; ring
  have hw_kill : w 0 ^ d 0 * w 1 ^ d 1 * w 2 ^ d 2 = 1 := by
    rw [← hc 0, ← hc 1, ← hc 2]
    simp only [mul_zpow, ← zpow_mul]
    calc (q 0 ^ (c 0 0 * d 0) * q 1 ^ (c 1 0 * d 0)) *
          (q 0 ^ (c 0 1 * d 1) * q 1 ^ (c 1 1 * d 1)) *
          (q 0 ^ (c 0 2 * d 2) * q 1 ^ (c 1 2 * d 2))
        = (q 0 ^ (c 0 0 * d 0) * q 0 ^ (c 0 1 * d 1) * q 0 ^ (c 0 2 * d 2)) *
          (q 1 ^ (c 1 0 * d 0) * q 1 ^ (c 1 1 * d 1) * q 1 ^ (c 1 2 * d 2)) := by ac_rfl
      _ = q 0 ^ (c 0 0 * d 0 + c 0 1 * d 1 + c 0 2 * d 2) *
          q 1 ^ (c 1 0 * d 0 + c 1 1 * d 1 + c 1 2 * d 2) := by simp only [zpow_add]
      _ = 1 := by rw [hd_zero0, hd_zero1, zpow_zero, zpow_zero, mul_one]
  -- At least one `d j` is NOT divisible by `p` (since `w 0, w 1, w 2` span `Q / pQ ≅ (ZMod p)^2`)!
  have hd_not_all : ¬ ((p : ℤ) ∣ d 0 ∧ (p : ℤ) ∣ d 1 ∧ (p : ℤ) ∣ d 2) := by
    rintro ⟨h0, h1, h2⟩
    choose a ha using fun i : Fin 2 => hmem_span (q i)
    -- `a * c ≡ I₂ (mod p)`, so `det(a * c) = 1 (mod p)`!
    have hac : ∀ i k : Fin 2,
        (((∑ j : Fin 3, a i j * c k j : ℤ)) : ZMod p) = if i = k then 1 else 0 := by
      intro i k
      have hq_eq : ∏ l : Fin 2, q l ^ (∑ j : Fin 3, a i j * c l j) = q i := by
        calc ∏ l : Fin 2, q l ^ (∑ j : Fin 3, a i j * c l j)
            = ∏ l : Fin 2, ∏ j : Fin 3, (q l ^ c l j) ^ a i j := by
                refine Finset.prod_congr rfl fun l _ => ?_
                simp only [Fin.sum_univ_three, Fin.prod_univ_three, zpow_add, ← zpow_mul,
                  mul_comm (a i _)]
          _ = ∏ j : Fin 3, (∏ l : Fin 2, q l ^ c l j) ^ a i j := by
                rw [Finset.prod_comm]
                exact Finset.prod_congr rfl fun j _ => Finset.prod_zpow _ _ _
          _ = ∏ j : Fin 3, w j ^ a i j := Finset.prod_congr rfl fun j _ => by
                rw [Fin.prod_univ_two, hc j]
          _ = q i := ha i
      let c₁ : (l : Fin 2) → ZMod (orderOf (q l)) := fun l =>
        ((∑ j : Fin 3, a i j * c l j : ℤ) : ZMod (orderOf (q l)))
      let c₂ : (l : Fin 2) → ZMod (orderOf (q l)) := fun l => if l = i then 1 else 0
      have hc₁ : ∏ l : Fin 2, q l ^ (c₁ l).val = q i := by
        rw [← hq_eq]
        refine Finset.prod_congr rfl fun l _ => ?_
        have : NeZero (orderOf (q l)) := ⟨(orderOf_pos _).ne'⟩
        have hdvd : (orderOf (q l) : ℤ) ∣ ((c₁ l).val : ℤ) - (∑ j : Fin 3, a i j * c l j) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
            ZMod.natCast_zmod_val, sub_self]
        obtain ⟨t, ht⟩ := hdvd
        have heq : ((c₁ l).val : ℤ) = (∑ j : Fin 3, a i j * c l j) + (orderOf (q l) : ℤ) * t :=
          by linarith
        rw [← zpow_natCast, heq, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one,
          one_zpow, mul_one]
      have hc₂ : ∏ l : Fin 2, q l ^ (c₂ l).val = q i := by
        have h1lt : ∀ l, 1 < orderOf (q l) := fun l =>
          lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (orderOf_pos _) (hq_dvd l))
        have hval1 : ∀ l, (1 : ZMod (orderOf (q l))).val = 1 := fun l => by
          have : Fact (1 < orderOf (q l)) := ⟨h1lt l⟩
          exact ZMod.val_one (orderOf (q l))
        fin_cases i <;> simp [c₂, Fin.prod_univ_two, hval1]
      have huniq := (hq_split (q i)).choose_spec.2
      have hceq : c₁ k = c₂ k := congrFun ((huniq c₁ hc₁).trans (huniq c₂ hc₂).symm) k
      have hcast := congrArg (ZMod.castHom (hq_dvd k) (ZMod p)) hceq
      have hcast' : ((∑ j : Fin 3, a i j * c k j : ℤ) : ZMod p) =
          ZMod.castHom (hq_dvd k) (ZMod p) (c₁ k) := by
        dsimp only [c₁]; rw [map_intCast]
      rw [hcast', hcast]
      by_cases hik : i = k
      · subst hik
        rw [show c₂ i = 1 from ite_eq_left rfl, map_one, ite_eq_left rfl]
      · rw [show c₂ k = 0 from ite_eq_right (Ne.symm hik), map_zero, ite_eq_right hik]
    -- By Cauchy-Binet for `2×3` × `3×2`, `det(a * c) = ∑_{j} (a-minor j) * d j`!
    have hcb : (∑ j : Fin 3, a 0 j * c 0 j) * (∑ j : Fin 3, a 1 j * c 1 j) -
        (∑ j : Fin 3, a 0 j * c 1 j) * (∑ j : Fin 3, a 1 j * c 0 j) =
        (a 0 1 * a 1 2 - a 0 2 * a 1 1) * d 0 +
        (a 0 2 * a 1 0 - a 0 0 * a 1 2) * d 1 +
        (a 0 0 * a 1 1 - a 0 1 * a 1 0) * d 2 := by
      simp [Fin.sum_univ_three, d]; ring
    have hcast := congrArg (Int.cast : ℤ → ZMod p) hcb
    have hz0 : (d 0 : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h0
    have hz1 : (d 1 : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h1
    have hz2 : (d 2 : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h2
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, hac 0 0, hac 1 1, hac 0 1, hac 1 0,
      hz0, hz1, hz2, mul_zero, add_zero, ite_true] at hcast
    have : (1 : ZMod p) = 0 := by simp at hcast
    exact one_ne_zero this
  -- Build `A : Matrix (Fin 3) (Fin 3) ℤ` with row 0 equal to `d` and `¬ p ∣ A.det`.
  have hmk : ∀ (A : Matrix (Fin 3) (Fin 3) ℤ), A 0 = d → ¬ (p : ℤ) ∣ A.det →
      ∃ M : Matrix (Fin 3) (Fin 3) ℤ, ¬ (p : ℤ) ∣ M.det ∧
        B (∏ k : Fin 3, b k ^ M k 1) (∏ k : Fin 3, b k ^ M k 2) = 1 := by
    intro A hrow0 hdet
    refine ⟨A.adjugate, ?_, ?_⟩
    · intro hdvd
      rw [Matrix.det_adjugate, Fintype.card_fin] at hdvd
      have hnat : p ∣ A.det.natAbs ^ 2 :=
        Int.natCast_dvd_natCast.mp (by simpa [Int.natAbs_pow] using Int.dvd_natAbs.mpr hdvd)
      exact hdet (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (hp.dvd_of_dvd_pow hnat)))
    · have htr := (alt_opposite_wedge_int B hB b A).1
      rw [htr, Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hrow0]
      change (w 0 ^ d 0 * w 1 ^ d 1 * w 2 ^ d 2) ^ A.det = 1
      rw [hw_kill, one_zpow]
  by_cases h0 : ¬ (p : ℤ) ∣ d 0
  · let M0 : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![d, ![0, 1, 0], ![0, 0, 1]]
    refine hmk M0 rfl ?_
    have hdet0 : M0.det = d 0 := by simp [M0, Matrix.det_fin_three]
    rwa [hdet0]
  · by_cases h1 : ¬ (p : ℤ) ∣ d 1
    · let M1 : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![d, ![1, 0, 0], ![0, 0, 1]]
      refine hmk M1 rfl ?_
      have hdet1 : M1.det = -d 1 := by simp [M1, Matrix.det_fin_three]
      rwa [hdet1, dvd_neg]
    · have h2 : ¬ (p : ℤ) ∣ d 2 := fun h2 => hd_not_all ⟨not_not.mp h0, not_not.mp h1, h2⟩
      let M2 : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![d, ![1, 0, 0], ![0, 1, 0]]
      refine hmk M2 rfl ?_
      have hdet2 : M2.det = d 2 := by simp [M2, Matrix.det_fin_three]
      rwa [hdet2]

/-! ### Explicit Plücker coordinates for `Λ² K⁴ ≅ (Fin 6 → K)` -/

/-- Explicit wedge map `(Fin 4 → K) × (Fin 4 → K) → (Fin 6 → K)` ordering pairs
`(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)`. -/
@[expose] def wedge4 {K : Type*} [CommRing K] (u v : Fin 4 → K) : Fin 6 → K :=
  ![u 0 * v 1 - u 1 * v 0, u 0 * v 2 - u 2 * v 0, u 0 * v 3 - u 3 * v 0,
    u 1 * v 2 - u 2 * v 1, u 1 * v 3 - u 3 * v 1, u 2 * v 3 - u 3 * v 2]

/-- Plücker quadratic `Pf(c) = c₀ c₅ - c₁ c₄ + c₂ c₃`. -/
@[expose] def pfaff4 {K : Type*} [CommRing K] (c : Fin 6 → K) : K :=
  c 0 * c 5 - c 1 * c 4 + c 2 * c 3

/-- Dual skew-symmetric matrix `M*(c) · y`, vanishing whenever `c = wedge4 y v`. -/
@[expose] def dualContr4 {K : Type*} [CommRing K] (c : Fin 6 → K) :
    (Fin 4 → K) →ₗ[K] (Fin 4 → K) where
  toFun y :=
    ![ c 5 * y 1 - c 4 * y 2 + c 3 * y 3,
      -c 5 * y 0 + c 2 * y 2 - c 1 * y 3,
       c 4 * y 0 - c 2 * y 1 + c 0 * y 3,
      -c 3 * y 0 + c 1 * y 1 - c 0 * y 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

theorem pfaff4_wedge4 {K : Type*} [CommRing K] (u v : Fin 4 → K) :
    pfaff4 (wedge4 u v) = 0 := by
  unfold pfaff4 wedge4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem dualContr4_wedge4 {K : Type*} [CommRing K] (u v : Fin 4 → K) :
    dualContr4 (wedge4 u v) u = 0 := by
  ext i
  match i with
  | 0 => simp [dualContr4, wedge4]; ring
  | 1 => simp [dualContr4, wedge4]; ring
  | 2 => simp [dualContr4, wedge4]; ring
  | 3 => simp [dualContr4, wedge4]; ring

theorem dualContr4_wedge4_right {K : Type*} [CommRing K] (u v : Fin 4 → K) :
    dualContr4 (wedge4 u v) v = 0 := by
  ext i
  match i with
  | 0 => simp [dualContr4, wedge4]; ring
  | 1 => simp [dualContr4, wedge4]; ring
  | 2 => simp [dualContr4, wedge4]; ring
  | 3 => simp [dualContr4, wedge4]; ring

lemma dualContr4_smul {K : Type*} [CommRing K] (a : K) (c : Fin 6 → K) (y : Fin 4 → K) :
    dualContr4 (a • c) y = a • dualContr4 c y := by
  ext i
  match i with
  | 0 | 1 | 2 | 3 => simp [dualContr4]; ring

lemma wedge4_add_smul_right {K : Type*} [CommRing K] (w x₁ x₂ : Fin 4 → K) (a b : K) :
    wedge4 w (a • x₁ + b • x₂) = a • wedge4 w x₁ + b • wedge4 w x₂ := by
  ext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 => simp [wedge4]; ring

lemma wedge4_lincomb_left_inv {K : Type*} [Field K] (u v : Fin 4 → K) (α β' : K) (hα : α ≠ 0) :
    wedge4 (α • u + β' • v) (α⁻¹ • v) = wedge4 u v := by
  ext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 => simp [wedge4]; field_simp [hα]; ring

lemma wedge4_lincomb_right_inv {K : Type*} [Field K] (u v : Fin 4 → K) (α β' : K) (hβ' : β' ≠ 0) :
    wedge4 (α • u + β' • v) ((-(β')⁻¹) • u) = wedge4 u v := by
  ext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 => simp [wedge4]; field_simp [hβ']; ring

private lemma natCard_eq_pow_finrank_zmod {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V] :
    Nat.card V = p ^ Module.finrank (ZMod p) V := by
  let b := Module.finBasis (ZMod p) V
  have e : V ≃ (Fin (Module.finrank (ZMod p) V) → ZMod p) :=
    b.repr.toEquiv.trans Finsupp.equivFunOnFinite
  rw [Nat.card_congr e, Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.card_zmod]

/-- For any nonzero `c : Fin 6 → K`, `ker (dualContr4 c)` has dimension `≤ 2`. -/
theorem finrank_ker_dualContr4_le_two {K : Type*} [Field K] (c : Fin 6 → K) (hc : c ≠ 0) :
    Module.finrank K (LinearMap.ker (dualContr4 c)) ≤ 2 := by
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker (dualContr4 c))
  rw [LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange (dualContr4 c))] at h1
  have h4 : Module.finrank K (Fin 4 → K) = 4 := by simp
  suffices hrk : 2 ≤ Module.finrank K (LinearMap.range (dualContr4 c)) by omega
  -- Pick a nonzero entry of `c`; two standard basis images are linearly independent.
  have hex : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ c 3 ≠ 0 ∨ c 4 ≠ 0 ∨ c 5 ≠ 0 := by
    by_contra hall; push Not at hall; apply hc; ext i; fin_cases i <;> tauto
  have hpair : ∀ (i j : Fin 4) (r₁ r₂ : Fin 4),
      dualContr4 c (Pi.single i 1) r₁ * dualContr4 c (Pi.single j 1) r₂ -
      dualContr4 c (Pi.single i 1) r₂ * dualContr4 c (Pi.single j 1) r₁ ≠ 0 →
      2 ≤ Module.finrank K (LinearMap.range (dualContr4 c)) := by
    intro i j r₁ r₂ hdet
    let v₁ : LinearMap.range (dualContr4 c) := ⟨dualContr4 c (Pi.single i 1), ⟨_, rfl⟩⟩
    let v₂ : LinearMap.range (dualContr4 c) := ⟨dualContr4 c (Pi.single j 1), ⟨_, rfl⟩⟩
    have hli : LinearIndependent K ![v₁, v₂] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h0 : g 0 • v₁.1 + g 1 • v₂.1 = 0 := by
        have := congrArg Subtype.val hg
        simpa [Fin.sum_univ_two] using this
      have hr1 := congrFun h0 r₁
      have hr2 := congrFun h0 r₂
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr1 hr2
      have hg0 : g 0 * (v₁.1 r₁ * v₂.1 r₂ - v₁.1 r₂ * v₂.1 r₁) = 0 := by
        linear_combination v₂.1 r₂ * hr1 - v₂.1 r₁ * hr2
      have hg1 : g 1 * (v₁.1 r₁ * v₂.1 r₂ - v₁.1 r₂ * v₂.1 r₁) = 0 := by
        linear_combination v₁.1 r₁ * hr2 - v₁.1 r₂ * hr1
      intro k; fin_cases k
      · exact (mul_eq_zero.mp hg0).resolve_right hdet
      · exact (mul_eq_zero.mp hg1).resolve_right hdet
    have hle := hli.fintype_card_le_finrank
    simpa using hle
  rcases hex with h | h | h | h | h | h
  · refine hpair 2 3 3 2 ?_; simp [dualContr4]; exact h
  · refine hpair 1 3 3 1 ?_; simp [dualContr4]; exact h
  · refine hpair 1 2 2 1 ?_; simp [dualContr4]; exact h
  · refine hpair 0 3 3 0 ?_; simp [dualContr4]; exact h
  · refine hpair 0 2 2 0 ?_; simp [dualContr4]; exact h
  · refine hpair 0 1 1 0 ?_; simp [dualContr4]; exact h

/-- If `c ≠ 0` and `pfaff4 c = 0`, then `c = wedge4 u v` for two linearly independent vectors
`u, v ∈ ker (dualContr4 c)` that form a basis of `ker (dualContr4 c)`. -/
theorem exists_wedge4_of_pfaff4_zero {K : Type*} [Field K] (c : Fin 6 → K)
    (hc : c ≠ 0) (hpf : pfaff4 c = 0) :
    ∃ (u v : Fin 4 → K), wedge4 u v = c ∧
      LinearMap.ker (dualContr4 c) = Submodule.span K ({u, v} : Set (Fin 4 → K)) := by
  have hex : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ c 3 ≠ 0 ∨ c 4 ≠ 0 ∨ c 5 ≠ 0 := by
    by_contra hall; push Not at hall; apply hc; ext i; fin_cases i <;> tauto
  have hpf' : c 0 * c 5 - c 1 * c 4 + c 2 * c 3 = 0 := hpf
  have hspan_of_wedge : ∀ (u v : Fin 4 → K), wedge4 u v = c →
      LinearMap.ker (dualContr4 c) = Submodule.span K ({u, v} : Set (Fin 4 → K)) := by
    intro u v huv
    have hu : u ∈ LinearMap.ker (dualContr4 c) := by
      rw [LinearMap.mem_ker, ← huv]; exact dualContr4_wedge4 u v
    have hv : v ∈ LinearMap.ker (dualContr4 c) := by
      rw [LinearMap.mem_ker, ← huv]; exact dualContr4_wedge4_right u v
    have hle : Submodule.span K ({u, v} : Set (Fin 4 → K)) ≤ LinearMap.ker (dualContr4 c) := by
      rw [Submodule.span_le]; rintro x (rfl | rfl) <;> assumption
    have hli : LinearIndependent K ![u, v] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h0 : g 0 • u + g 1 • v = 0 := by simpa [Fin.sum_univ_two] using hg
      have hne : g 0 = 0 ∧ g 1 = 0 := by
        by_contra hnot
        have hwg : wedge4 u v = 0 := by
          by_cases hg0 : g 0 ≠ 0
          · have hu_eq : u = (-(g 0)⁻¹ * g 1) • v := by
              ext i; have hi := congrFun h0 i
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
              exact mul_left_cancel₀ hg0 (by
                have h1 : g 0 * u i = -(g 1 * v i) := eq_neg_of_add_eq_zero_left hi
                rw [h1]; field_simp [hg0])
            rw [hu_eq]; ext k; fin_cases k <;> (simp [wedge4]; ring)
          · push Not at hg0
            have hg1 : g 1 ≠ 0 := fun h1 => hnot ⟨hg0, h1⟩
            have hv0 : v = 0 := by
              ext i; have hi := congrFun h0 i
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hg0, zero_mul,
                zero_add] at hi
              exact (mul_eq_zero.mp hi).resolve_left hg1
            rw [hv0]; ext k; fin_cases k <;> simp [wedge4]
        exact hc (huv.symm.trans hwg)
      intro k; fin_cases k <;> [exact hne.1; exact hne.2]
    have hdim_sp : Module.finrank K (Submodule.span K ({u, v} : Set (Fin 4 → K))) = 2 := by
      rw [show ({u, v} : Set (Fin 4 → K)) = Set.range ![u, v] by
            ext x; simp; tauto,
        finrank_span_eq_card hli, Fintype.card_fin]
    have hdim_ker := finrank_ker_dualContr4_le_two c hc
    exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm
  -- Construct explicit `(u, v)` with `wedge4 u v = c` in each of the 6 nonzero-coordinate charts.
  rcases hex with h0 | h1 | h2 | h3 | h4 | h5
  · have hw : wedge4 ![1, 0, -c 3 * (c 0)⁻¹, -c 4 * (c 0)⁻¹] ![0, c 0, c 1, c 2] = c := by
      ext i; match i with
      | 0 => simp [wedge4]
      | 1 => simp [wedge4]
      | 2 => simp [wedge4]
      | 3 => simp [wedge4]; field_simp [h0]
      | 4 => simp [wedge4]; field_simp [h0]
      | 5 => simp [wedge4]; field_simp [h0]; linear_combination -hpf'
    exact ⟨_, _, hw, hspan_of_wedge _ _ hw⟩
  · have hw : wedge4 ![1, c 3 * (c 1)⁻¹, 0, -c 5 * (c 1)⁻¹] ![0, c 0, c 1, c 2] = c := by
      ext i; match i with
      | 0 => simp [wedge4]
      | 1 => simp [wedge4]
      | 2 => simp [wedge4]
      | 3 => simp [wedge4]; field_simp [h1]
      | 4 => simp [wedge4]; field_simp [h1]; linear_combination hpf'
      | 5 => simp [wedge4]; field_simp [h1]
    exact ⟨_, _, hw, hspan_of_wedge _ _ hw⟩
  · have hw : wedge4 ![1, c 4 * (c 2)⁻¹, c 5 * (c 2)⁻¹, 0] ![0, c 0, c 1, c 2] = c := by
      ext i; match i with
      | 0 => simp [wedge4]
      | 1 => simp [wedge4]
      | 2 => simp [wedge4]
      | 3 => simp [wedge4]; field_simp [h2]; linear_combination -hpf'
      | 4 => simp [wedge4]; field_simp [h2]
      | 5 => simp [wedge4]; field_simp [h2]
    exact ⟨_, _, hw, hspan_of_wedge _ _ hw⟩
  · have hw : wedge4 ![c 1 * (c 3)⁻¹, 1, 0, -c 5 * (c 3)⁻¹] ![-c 0, 0, c 3, c 4] = c := by
      ext i; match i with
      | 0 => simp [wedge4]
      | 1 => simp [wedge4]; field_simp [h3]
      | 2 => simp [wedge4]; field_simp [h3]; linear_combination -hpf'
      | 3 => simp [wedge4]
      | 4 => simp [wedge4]
      | 5 => simp [wedge4]; field_simp [h3]
    exact ⟨_, _, hw, hspan_of_wedge _ _ hw⟩
  · have hw : wedge4 ![c 2 * (c 4)⁻¹, 1, c 5 * (c 4)⁻¹, 0] ![-c 0, 0, c 3, c 4] = c := by
      ext i; match i with
      | 0 => simp [wedge4]
      | 1 => simp [wedge4]; field_simp [h4]; linear_combination hpf'
      | 2 => simp [wedge4]; field_simp [h4]
      | 3 => simp [wedge4]
      | 4 => simp [wedge4]
      | 5 => simp [wedge4]; field_simp [h4]
    exact ⟨_, _, hw, hspan_of_wedge _ _ hw⟩
  · have hw : wedge4 ![c 2 * (c 5)⁻¹, c 4 * (c 5)⁻¹, 1, 0] ![-c 1, -c 3, 0, c 5] = c := by
      ext i; match i with
      | 0 => simp [wedge4]; field_simp [h5]; linear_combination -hpf'
      | 1 => simp [wedge4]
      | 2 => simp [wedge4]; field_simp [h5]
      | 3 => simp [wedge4]
      | 4 => simp [wedge4]; field_simp [h5]
      | 5 => simp [wedge4]
    exact ⟨_, _, hw, hspan_of_wedge _ _ hw⟩

/-- Bilinear polarization `B_Pf(c₁, c₂) = c₁ 0 * c₂ 5 + c₂ 0 * c₁ 5 - c₁ 1 * c₂ 4 - c₂ 1 * c₁ 4 +
c₁ 2 * c₂ 3 + c₂ 2 * c₁ 3`. -/
@[expose] def pfaffBilin4 {K : Type*} [CommRing K] (c₁ c₂ : Fin 6 → K) : K :=
  c₁ 0 * c₂ 5 + c₂ 0 * c₁ 5 - c₁ 1 * c₂ 4 - c₂ 1 * c₁ 4 + c₁ 2 * c₂ 3 + c₂ 2 * c₁ 3

theorem pfaff4_add_smul {K : Type*} [CommRing K] (a b : K) (c₁ c₂ : Fin 6 → K) :
    pfaff4 (a • c₁ + b • c₂) =
      a ^ 2 * pfaff4 c₁ + b ^ 2 * pfaff4 c₂ + a * b * pfaffBilin4 c₁ c₂ := by
  unfold pfaff4 pfaffBilin4
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- `pfaffBilin4 (wedge4 u₁ v₁) (wedge4 u₂ v₂)` equals `det ![u₁, v₁, u₂, v₂]` (vanishes iff
`span{u₁, v₁}` and `span{u₂, v₂}` intersect nontrivially!). -/
theorem pfaffBilin4_wedge4_eq_zero_iff_not_disjoint {K : Type*} [Field K]
    (u₁ v₁ u₂ v₂ : Fin 4 → K)
    (h1 : wedge4 u₁ v₁ ≠ 0) (h2 : wedge4 u₂ v₂ ≠ 0) :
    pfaffBilin4 (wedge4 u₁ v₁) (wedge4 u₂ v₂) = 0 ↔
      Submodule.span K ({u₁, v₁} : Set (Fin 4 → K)) ⊓
      Submodule.span K ({u₂, v₂} : Set (Fin 4 → K)) ≠ ⊥ := by
  let M : Matrix (Fin 4) (Fin 4) K := Matrix.of ![u₁, v₁, u₂, v₂]
  have hdet : pfaffBilin4 (wedge4 u₁ v₁) (wedge4 u₂ v₂) = M.det := by
    rw [Matrix.det_succ_row_zero (A := M)]
    simp [M, pfaffBilin4, wedge4, Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
    ring
  have hli_iff : LinearIndependent K ![u₁, v₁, u₂, v₂] ↔ M.det ≠ 0 := by
    constructor
    · intro hli hdet0
      have hsp : ⊤ ≤ Submodule.span K (Set.range ![u₁, v₁, u₂, v₂]) := by
        have hfin : Module.finrank K (Submodule.span K (Set.range ![u₁, v₁, u₂, v₂])) =
            Module.finrank K (Fin 4 → K) := by
          rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_fin_fun]
        rw [Submodule.eq_top_of_finrank_eq hfin]
      let b : Module.Basis (Fin 4) K (Fin 4 → K) := Module.Basis.mk hli hsp
      let N : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i j => b.repr (Pi.single i 1) j
      have hNM : N * M = 1 := by
        ext i k
        simp only [Matrix.mul_apply, Matrix.one_apply, N, M, Matrix.of_apply]
        have hrepr := b.sum_repr (Pi.single i (1 : K))
        have hk := congrFun hrepr k
        simpa [b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Fintype.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, eq_comm] using hk
      have h1 : (1 : K) = 0 := by
        calc (1 : K) = (1 : Matrix (Fin 4) (Fin 4) K).det := Matrix.det_one.symm
          _ = (N * M).det := by rw [hNM]
          _ = N.det * M.det := Matrix.det_mul N M
          _ = 0 := by rw [hdet0, mul_zero]
      exact one_ne_zero h1
    · intro hdet0
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hmul : Matrix.vecMul g M = 0 := by
        ext k
        have hk := congrFun hg k
        simpa [Matrix.vecMul, dotProduct, M, Fintype.sum_apply, Pi.smul_apply,
          smul_eq_mul] using hk
      have hmul2 : Matrix.vecMul g (M * M.adjugate) = 0 := by
        rw [← Matrix.vecMul_vecMul, hmul, Matrix.zero_vecMul]
      rw [Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one] at hmul2
      intro i
      have hi := congrFun hmul2 i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left hdet0
  have hli1 : LinearIndependent K ![u₁, v₁] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have h0 : g 0 • u₁ + g 1 • v₁ = 0 := by simpa [Fin.sum_univ_two] using hg
    by_contra hall; push Not at hall
    have hwg : wedge4 u₁ v₁ = 0 := by
      by_cases hg0 : g 0 ≠ 0
      · have hu : u₁ = (-(g 0)⁻¹ * g 1) • v₁ := by
          ext i; have hi := congrFun h0 i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
          exact mul_left_cancel₀ hg0 (by
            have := eq_neg_of_add_eq_zero_left hi; rw [this]; field_simp [hg0])
        rw [hu]; ext k; fin_cases k <;> (simp [wedge4]; ring)
      · push Not at hg0
        obtain ⟨k, hk⟩ := hall
        have hg1 : g 1 ≠ 0 := by fin_cases k <;> [exact absurd hg0 hk; exact hk]
        have hv : v₁ = 0 := by
          ext i; have hi := congrFun h0 i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hg0, zero_mul,
            zero_add] at hi
          exact (mul_eq_zero.mp hi).resolve_left hg1
        rw [hv]; ext k; fin_cases k <;> simp [wedge4]
    exact h1 hwg
  have hli2 : LinearIndependent K ![u₂, v₂] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have h0 : g 0 • u₂ + g 1 • v₂ = 0 := by simpa [Fin.sum_univ_two] using hg
    by_contra hall; push Not at hall
    have hwg : wedge4 u₂ v₂ = 0 := by
      by_cases hg0 : g 0 ≠ 0
      · have hu : u₂ = (-(g 0)⁻¹ * g 1) • v₂ := by
          ext i; have hi := congrFun h0 i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
          exact mul_left_cancel₀ hg0 (by
            have := eq_neg_of_add_eq_zero_left hi; rw [this]; field_simp [hg0])
        rw [hu]; ext k; fin_cases k <;> (simp [wedge4]; ring)
      · push Not at hg0
        obtain ⟨k, hk⟩ := hall
        have hg1 : g 1 ≠ 0 := by fin_cases k <;> [exact absurd hg0 hk; exact hk]
        have hv : v₂ = 0 := by
          ext i; have hi := congrFun h0 i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hg0, zero_mul,
            zero_add] at hi
          exact (mul_eq_zero.mp hi).resolve_left hg1
        rw [hv]; ext k; fin_cases k <;> simp [wedge4]
    exact h2 hwg
  rw [hdet, ← not_ne_iff, ← hli_iff]
  constructor
  · intro hnot hbot
    apply hnot
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hsum : (g 0 • u₁ + g 1 • v₁) + (g 2 • u₂ + g 3 • v₂) = 0 := by
      simpa [Fin.sum_univ_four, add_assoc] using hg
    let w := g 0 • u₁ + g 1 • v₁
    have hw1 : w ∈ Submodule.span K ({u₁, v₁} : Set (Fin 4 → K)) :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))
    have hw2 : w ∈ Submodule.span K ({u₂, v₂} : Set (Fin 4 → K)) := by
      have heq : w = -(g 2 • u₂ + g 3 • v₂) := eq_neg_of_add_eq_zero_left hsum
      rw [heq]
      exact Submodule.neg_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl))))
    have hw0 : w = 0 := by
      have hm : w ∈ Submodule.span K ({u₁, v₁} : Set (Fin 4 → K)) ⊓
          Submodule.span K ({u₂, v₂} : Set (Fin 4 → K)) := ⟨hw1, hw2⟩
      rw [hbot] at hm; exact hm
    have hw0' : g 2 • u₂ + g 3 • v₂ = 0 := by
      have := hsum; change w + (g 2 • u₂ + g 3 • v₂) = 0 at this; rwa [hw0, zero_add] at this
    have hg1 := Fintype.linearIndependent_iff.mp hli1 ![g 0, g 1]
      (by simpa [Fin.sum_univ_two] using hw0)
    have hg2 := Fintype.linearIndependent_iff.mp hli2 ![g 2, g 3]
      (by simpa [Fin.sum_univ_two] using hw0')
    intro k; fin_cases k
    · exact hg1 0
    · exact hg1 1
    · exact hg2 0
    · exact hg2 1
  · intro hne hli
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hmem2 : ∀ (x y z : Fin 4 → K), z ∈ Submodule.span K ({x, y} : Set (Fin 4 → K)) →
        ∃ a b : K, a • x + b • y = z := fun x y z hz => by
      rw [Submodule.mem_span_pair] at hz; exact hz
    obtain ⟨a₁, b₁, h1'⟩ := hmem2 u₁ v₁ w hw.1
    obtain ⟨a₂, b₂, h2'⟩ := hmem2 u₂ v₂ w hw.2
    have hsum : ∑ i : Fin 4, (![a₁, b₁, -a₂, -b₂] i) • (![u₁, v₁, u₂, v₂] i) = 0 := by
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        neg_smul]
      rw [show a₁ • u₁ + b₁ • v₁ + -(a₂ • u₂) + -(b₂ • v₂) =
          (a₁ • u₁ + b₁ • v₁) - (a₂ • u₂ + b₂ • v₂) by abel, h1', h2', sub_self]
    have hzero := Fintype.linearIndependent_iff.mp hli ![a₁, b₁, -a₂, -b₂] hsum
    have ha1 : a₁ = 0 := hzero 0
    have hb1 : b₁ = 0 := hzero 1
    exact hw0 (by rw [← h1', ha1, hb1, zero_smul, zero_smul, add_zero])

/-- **Combined `t = 4, s = 4` dichotomy (§27.3):** for any alternating spanning bilinear map
`β : L →ₗ L →ₗ P` with `dim L = 4` and `dim P = 4` over `ZMod p`, EITHER
1. every nonzero `y ∈ L` has `ρ(y) = 3` (no nonzero decomposable bivector in kernel), OR
2. there exist linearly independent `b, c ∈ L` with `β b c = 0` AND a set `G ⊆ L` of size
   `≥ p ^ 3` such that every `y ∈ G` satisfies `y ∉ span{b, c}` and `ρ(y) = 3`. -/
theorem dim4_t4_decomp_or_all_rho3 {p : ℕ} [Fact p.Prime] {L P : Type*}
    [AddCommGroup L] [Module (ZMod p) L] [Finite L]
    [AddCommGroup P] [Module (ZMod p) P] [Finite P]
    (β : L →ₗ[ZMod p] L →ₗ[ZMod p] P) (hβ : ∀ x, β x x = 0)
    (hspan : Submodule.span (ZMod p) {w : P | ∃ u v, β u v = w} = ⊤)
    (hL : Module.finrank (ZMod p) L = 4) (hP : Module.finrank (ZMod p) P = 4) :
    (∀ y : L, y ≠ 0 → Module.finrank (ZMod p) (LinearMap.range (β y)) = 3) ∨
    (∃ (b c : L), LinearIndependent (ZMod p) ![b, c] ∧ β b c = 0 ∧
      p ^ 3 ≤ Nat.card {y : L //
        y ∉ Submodule.span (ZMod p) ({b, c} : Set L) ∧
        Module.finrank (ZMod p) (LinearMap.range (β y)) = 3}) := by
  classical
  have := Fintype.ofFinite L
  have hp : p.Prime := Fact.out
  let e := (Module.finBasis (ZMod p) L).reindex (finCongr hL)
  have hskew : ∀ x y : L, β y x = -β x y := fun x y => by
    have h := hβ (y + x)
    rw [map_add β, LinearMap.add_apply, map_add, map_add, hβ, hβ, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  let φ : (Fin 6 → ZMod p) →ₗ[ZMod p] P :=
    { toFun := fun c =>
        c 0 • β (e 0) (e 1) + c 1 • β (e 0) (e 2) + c 2 • β (e 0) (e 3) +
        c 3 • β (e 1) (e 2) + c 4 • β (e 1) (e 3) + c 5 • β (e 2) (e 3)
      map_add' := fun x y => by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
  have hφ_wedge : ∀ u v : L, φ (wedge4 (e.repr u) (e.repr v)) = β u v := by
    intro u v
    have hu : u = e.repr u 0 • e 0 + e.repr u 1 • e 1 + e.repr u 2 • e 2 + e.repr u 3 • e 3 := by
      have h := (e.sum_repr u).symm; rw [Fin.sum_univ_four] at h; exact h
    have hv : v = e.repr v 0 • e 0 + e.repr v 1 • e 1 + e.repr v 2 • e 2 + e.repr v 3 • e 3 := by
      have h := (e.sum_repr v).symm; rw [Fin.sum_univ_four] at h; exact h
    conv_rhs => rw [hu, hv]
    simp only [φ, wedge4, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, hβ, smul_zero, zero_add, add_zero, hskew (e 0) (e 1),
      hskew (e 0) (e 2), hskew (e 0) (e 3), hskew (e 1) (e 2), hskew (e 1) (e 3),
      hskew (e 2) (e 3), smul_add, smul_neg, sub_smul, smul_smul,
      mul_comm (e.repr v 0), mul_comm (e.repr v 1), mul_comm (e.repr v 2), mul_comm (e.repr v 3)]
    abel
  have hφ_surj : LinearMap.range φ = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨u, v, rfl⟩
    exact ⟨wedge4 (e.repr u) (e.repr v), hφ_wedge u v⟩
  have hker_dim : Module.finrank (ZMod p) (LinearMap.ker φ) = 2 := by
    have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker φ)
    rw [LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange φ), hφ_surj, finrank_top, hP] at h1
    have h6 : Module.finrank (ZMod p) (Fin 6 → ZMod p) = 6 := by simp
    omega
  -- `y ≠ 0` has `ρ(y) < 3` iff `∃ v, wedge4 (e.repr y) (e.repr v) ∈ ker φ \ {0}`.
  have hrho3_of : ∀ y : L, y ≠ 0 →
      (∀ c ∈ LinearMap.ker φ, c ≠ 0 → dualContr4 c (e.repr y) ≠ 0) →
      Module.finrank (ZMod p) (LinearMap.range (β y)) = 3 := by
    intro y hy hno
    have hker_eq : LinearMap.ker (β y) = ZMod p ∙ y := by
      apply le_antisymm
      · intro v hv
        by_contra hv_not
        have hwg_ne : wedge4 (e.repr y) (e.repr v) ≠ 0 := by
          intro hwg0
          have hli : LinearIndependent (ZMod p) ![y, v] := by
            rw [Fintype.linearIndependent_iff]; intro g hg
            have h0 : g 0 • y + g 1 • v = 0 := by simpa [Fin.sum_univ_two] using hg
            by_cases hg1 : g 1 = 0
            · rw [hg1, zero_smul, add_zero] at h0
              have hg0 : g 0 = 0 := (smul_eq_zero.mp h0).resolve_right hy
              intro k; fin_cases k <;> [exact hg0; exact hg1]
            · exfalso; apply hv_not
              have hv_eq : v = (-(g 1)⁻¹ * g 0) • y := by
                have h1 : g 1 • v = -(g 0 • y) := eq_neg_of_add_eq_zero_right h0
                rw [← inv_smul_smul₀ hg1 v, h1, smul_neg, smul_smul, ← neg_smul, neg_mul]
              rw [hv_eq]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y)
          -- Linear independence of `y, v` means `e.repr y, e.repr v` are linearly independent,
          -- so some `2 × 2` minor is nonzero.
          have hli_r : LinearIndependent (ZMod p) ![e.repr y, e.repr v] := by
            rw [Fintype.linearIndependent_iff]; intro g hg
            refine Fintype.linearIndependent_iff.mp hli g ?_
            apply e.repr.injective
            rw [map_sum, map_zero]
            convert hg using 1
            refine Finset.sum_congr rfl fun k _ => ?_
            fin_cases k <;> simp
          have hpair0 : ∀ i j : Fin 4, e.repr y i * e.repr v j - e.repr y j * e.repr v i = 0 := by
            intro i j
            have hc0 := congrFun hwg0 0; have hc1 := congrFun hwg0 1; have hc2 := congrFun hwg0 2
            have hc3 := congrFun hwg0 3; have hc4 := congrFun hwg0 4; have hc5 := congrFun hwg0 5
            simp only [wedge4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              Pi.zero_apply] at hc0 hc1 hc2 hc3 hc4 hc5
            match i, j with
            | 0, 0 | 1, 1 | 2, 2 | 3, 3 => ring
            | 0, 1 => exact hc0
            | 0, 2 => exact hc1
            | 0, 3 => exact hc2
            | 1, 2 => exact hc3
            | 1, 3 => exact hc4
            | 2, 3 => exact hc5
            | 1, 0 => linear_combination -hc0
            | 2, 0 => linear_combination -hc1
            | 3, 0 => linear_combination -hc2
            | 2, 1 => linear_combination -hc3
            | 3, 1 => linear_combination -hc4
            | 3, 2 => linear_combination -hc5
          obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 4, e.repr y i₀ ≠ 0 := by
            by_contra h0; push Not at h0; apply hy; apply e.repr.injective
            ext i; simp [h0 i]
          let lam := e.repr v i₀ * (e.repr y i₀)⁻¹
          have hv_eq : e.repr v = lam • e.repr y := by
            ext j; change e.repr v j = lam * e.repr y j
            have hp0 := hpair0 i₀ j
            have h1 : e.repr y i₀ * e.repr v j = e.repr y j * e.repr v i₀ := sub_eq_zero.mp hp0
            exact mul_left_cancel₀ hi₀ (by rw [h1]; dsimp only [lam]; field_simp [hi₀])
          have h0 := Fintype.linearIndependent_iff.mp hli_r ![lam, -1] (by
            simp [Fin.sum_univ_two, hv_eq])
          exact (neg_ne_zero.mpr (one_ne_zero (α := ZMod p))) (h0 1)
        have hwg_ker : wedge4 (e.repr y) (e.repr v) ∈ LinearMap.ker φ := by
          rw [LinearMap.mem_ker, hφ_wedge]; exact LinearMap.mem_ker.mp hv
        exact hno _ hwg_ker hwg_ne (dualContr4_wedge4 (e.repr y) (e.repr v))
      · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]; exact hβ y
    have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker (β y))
    rw [LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange (β y)), hker_eq,
      finrank_span_singleton hy, hL] at h1
    omega
  by_cases hdecomp : ∃ c ∈ LinearMap.ker φ, c ≠ 0 ∧ pfaff4 c = 0
  · right
    obtain ⟨c₁, hc₁_ker, hc₁_ne, hc₁_pf⟩ := hdecomp
    obtain ⟨u₁, v₁, huv₁, hker₁⟩ := exists_wedge4_of_pfaff4_zero c₁ hc₁_ne hc₁_pf
    let b₁ : L := e.repr.symm (Finsupp.equivFunOnFinite.symm u₁)
    let c₁' : L := e.repr.symm (Finsupp.equivFunOnFinite.symm v₁)
    have hrep_b1 : (e.repr b₁ : Fin 4 → ZMod p) = u₁ := by
      ext i; simp [b₁]
    have hrep_c1 : (e.repr c₁' : Fin 4 → ZMod p) = v₁ := by
      ext i; simp [c₁']
    have hβ_bc : β b₁ c₁' = 0 := by
      rw [← hφ_wedge, hrep_b1, hrep_c1, huv₁]; exact LinearMap.mem_ker.mp hc₁_ker
    have hli_bc : LinearIndependent (ZMod p) ![b₁, c₁'] := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have h0 : g 0 • u₁ + g 1 • v₁ = 0 := by
        have h1 := congrArg (fun x => (e.repr x : Fin 4 → ZMod p)) hg
        simp only [map_zero, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one] at h1
        simpa [hrep_b1, hrep_c1] using h1
      by_contra hall; push Not at hall
      have hwg0 : wedge4 u₁ v₁ = 0 := by
        by_cases hg0 : g 0 ≠ 0
        · have hu : u₁ = (-(g 0)⁻¹ * g 1) • v₁ := by
            ext i; have hi := congrFun h0 i
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
            exact mul_left_cancel₀ hg0 (by
              have := eq_neg_of_add_eq_zero_left hi; rw [this]; field_simp [hg0])
          rw [hu]; ext k; fin_cases k <;> (simp [wedge4]; ring)
        · push Not at hg0
          obtain ⟨k, hk⟩ := hall
          have hg1 : g 1 ≠ 0 := by fin_cases k <;> [exact absurd hg0 hk; exact hk]
          have hv : v₁ = 0 := by
            ext i; have hi := congrFun h0 i
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hg0, zero_mul,
              zero_add] at hi
            exact (mul_eq_zero.mp hi).resolve_left hg1
          rw [hv]; ext k; fin_cases k <;> simp [wedge4]
      exact hc₁_ne (huv₁.symm.trans hwg0)
    -- Pick a second vector `c₂ ∈ ker φ` independent of `c₁` (since `dim ker φ = 2`).
    have hex_c2 : ∃ c₂ ∈ LinearMap.ker φ, c₂ ∉ ZMod p ∙ c₁ := by
      by_contra hall; push Not at hall
      have hle : LinearMap.ker φ ≤ ZMod p ∙ c₁ := fun x hx => hall x hx
      have hdim := Submodule.finrank_mono hle
      rw [hker_dim, finrank_span_singleton hc₁_ne] at hdim; omega
    obtain ⟨c₂, hc₂_ker, hc₂_not⟩ := hex_c2
    have hbasis_ker : ∀ c ∈ LinearMap.ker φ, ∃ a b : ZMod p, c = a • c₁ + b • c₂ := by
      have hspan_ker : Submodule.span (ZMod p) ({c₁, c₂} : Set (Fin 6 → ZMod p)) =
          LinearMap.ker φ := by
        have hle : Submodule.span (ZMod p) ({c₁, c₂} : Set (Fin 6 → ZMod p)) ≤ LinearMap.ker φ := by
          rw [Submodule.span_le]; rintro x (rfl | rfl) <;> assumption
        have hlt : ZMod p ∙ c₁ < Submodule.span (ZMod p) ({c₁, c₂} : Set (Fin 6 → ZMod p)) :=
          lt_of_le_of_ne (Submodule.span_mono (by simp)) fun h =>
            hc₂_not (h ▸ Submodule.subset_span (Or.inr rfl))
        have hgt := Submodule.finrank_lt_finrank_of_lt hlt
        rw [finrank_span_singleton hc₁_ne] at hgt
        exact Submodule.eq_of_le_of_finrank_le hle (by omega)
      intro c hc; rw [← hspan_ker, Submodule.mem_span_pair] at hc
      obtain ⟨a, b, rfl⟩ := hc; exact ⟨a, b, rfl⟩
    refine ⟨b₁, c₁', hli_bc, hβ_bc, ?_⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    -- Either `pfaff4` vanishes on all of `ker φ` (then all planes sit in a hyperplane `H`),
    -- or `pfaff4` has at most 2 projective roots in `ker φ` (excluding `≤ 2p² - 1` vectors).
    have hmem_span_bc : ∀ y : L, y ∈ Submodule.span (ZMod p) ({b₁, c₁'} : Set L) ↔
        dualContr4 c₁ (e.repr y) = 0 := by
      intro y
      rw [← LinearMap.mem_ker, hker₁]
      constructor
      · intro hy; rw [Submodule.mem_span_pair] at hy ⊢
        obtain ⟨a, b, rfl⟩ := hy
        refine ⟨a, b, ?_⟩
        ext i; simp [hrep_b1, hrep_c1]
      · intro hy; rw [Submodule.mem_span_pair] at hy ⊢
        obtain ⟨a, b, hab⟩ := hy
        refine ⟨a, b, e.repr.injective (Finsupp.ext fun i => ?_)⟩
        have hi := congrFun hab i
        simpa [hrep_b1, hrep_c1] using hi
    -- Evaluate `pfaff4 (a • c₁ + b • c₂) = b * (b * pfaff4 c₂ + a * pfaffBilin4 c₁ c₂)`.
    by_cases hall_pf : pfaff4 c₂ = 0 ∧ pfaffBilin4 c₁ c₂ = 0
    · -- All nonzero elements of `ker φ` have `pfaff4 = 0`, and `Π₁ ∩ Π₂ ≠ ⊥`, so `Π₁ + Π₂` is a
      -- 3-space `H` containing `ker (dualContr4 c)` for EVERY nonzero `c ∈ ker φ`!
      have hc₂_ne : c₂ ≠ 0 := fun h0 => hc₂_not (h0 ▸ Submodule.zero_mem _)
      obtain ⟨u₂, v₂, huv₂, hker₂⟩ := exists_wedge4_of_pfaff4_zero c₂ hc₂_ne hall_pf.1
      have hmeet : Submodule.span (ZMod p) ({u₁, v₁} : Set (Fin 4 → ZMod p)) ⊓
          Submodule.span (ZMod p) ({u₂, v₂} : Set (Fin 4 → ZMod p)) ≠ ⊥ :=
        (pfaffBilin4_wedge4_eq_zero_iff_not_disjoint u₁ v₁ u₂ v₂
          (huv₁.symm ▸ hc₁_ne) (huv₂.symm ▸ hc₂_ne)).mp (by rw [huv₁, huv₂]; exact hall_pf.2)
      let P₁ := Submodule.span (ZMod p) ({u₁, v₁} : Set (Fin 4 → ZMod p))
      let P₂ := Submodule.span (ZMod p) ({u₂, v₂} : Set (Fin 4 → ZMod p))
      let H := P₁ ⊔ P₂
      have hdim_P1 : Module.finrank (ZMod p) P₁ = 2 := by
        have hle : Module.finrank (ZMod p) P₁ ≤ 2 :=
          (Submodule.finrank_mono (le_of_eq hker₁.symm)).trans
            (finrank_ker_dualContr4_le_two c₁ hc₁_ne)
        have hge : 2 ≤ Module.finrank (ZMod p) P₁ := by
          have hli1 : LinearIndependent (ZMod p) ![u₁, v₁] := by
            rw [Fintype.linearIndependent_iff]; intro g hg
            refine Fintype.linearIndependent_iff.mp hli_bc g
              (e.repr.injective (Finsupp.ext fun i => ?_))
            have hi := congrFun hg i
            simpa [Fin.sum_univ_two, hrep_b1, hrep_c1] using hi
          rw [show P₁ = Submodule.span (ZMod p) (Set.range ![u₁, v₁]) by
            dsimp only [P₁]; congr 1; ext x; simp; tauto,
            finrank_span_eq_card hli1, Fintype.card_fin]
        exact le_antisymm hle hge
      have hdim_P2 : Module.finrank (ZMod p) P₂ ≤ 2 :=
        (Submodule.finrank_mono (le_of_eq hker₂.symm)).trans
          (finrank_ker_dualContr4_le_two c₂ hc₂_ne)
      have hdim_inf : 1 ≤ Module.finrank (ZMod p) ↥(P₁ ⊓ P₂) := by
        obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hmeet
        have hle : ZMod p ∙ w ≤ P₁ ⊓ P₂ := (Submodule.span_singleton_le_iff_mem w (P₁ ⊓ P₂)).mpr hw
        have := Submodule.finrank_mono hle
        rwa [finrank_span_singleton hw0] at this
      have hdim_H : Module.finrank (ZMod p) H ≤ 3 := by
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq P₁ P₂
        dsimp only [H]; omega
      -- Every `y` with `e.repr y ∉ H` avoids `ker (dualContr4 c)` for ALL nonzero `c ∈ ker φ`!
      -- Proof: `H` contains `w₀ ∈ P₁ ∩ P₂`, so write `P₁ = span(w₀, x₁)`, `P₂ = span(w₀, x₂)`:
      -- then `c₁ = λ₁ (w₀ ∧ x₁)`, `c₂ = λ₂ (w₀ ∧ x₂)`, so `a c₁ + b c₂ = w₀ ∧ (a λ₁ x₁ + b λ₂ x₂)`,
      -- whose kernel is `span(w₀, a λ₁ x₁ + b λ₂ x₂) ⊆ H`!
      obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hmeet
      have hex_basis_2 : ∀ (Q : Submodule (ZMod p) (Fin 4 → ZMod p)) (c : Fin 6 → ZMod p),
          c ≠ 0 → pfaff4 c = 0 → LinearMap.ker (dualContr4 c) = Q → w₀ ∈ Q →
          ∃ x : Fin 4 → ZMod p, x ∈ Q ∧ wedge4 w₀ x = c := by
        intro Q c hc_ne hc_pf hkerQ hw₀Q
        obtain ⟨u, v, huv, hker_uv⟩ := exists_wedge4_of_pfaff4_zero c hc_ne hc_pf
        have hw₀_uv : w₀ ∈ Submodule.span (ZMod p) ({u, v} : Set (Fin 4 → ZMod p)) := by
          rw [← hker_uv, hkerQ]; exact hw₀Q
        rw [Submodule.mem_span_pair] at hw₀_uv
        obtain ⟨α, β', hαβ⟩ := hw₀_uv
        have hor : α ≠ 0 ∨ β' ≠ 0 := by
          by_contra h0; push Not at h0; rw [h0.1, h0.2, zero_smul, zero_smul, add_zero] at hαβ
          exact hw₀_ne hαβ.symm
        rcases hor with hα | hβ'
        · refine ⟨α⁻¹ • v, ?_, ?_⟩
          · rw [← hkerQ, hker_uv]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl))
          · rw [← huv, ← hαβ]; exact wedge4_lincomb_left_inv u v α β' hα
        · refine ⟨(-(β')⁻¹) • u, ?_, ?_⟩
          · rw [← hkerQ, hker_uv]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl))
          · rw [← huv, ← hαβ]; exact wedge4_lincomb_right_inv u v α β' hβ'
      obtain ⟨x₁, hx₁, hwx₁⟩ := hex_basis_2 P₁ c₁ hc₁_ne hc₁_pf hker₁ hw₀_mem.1
      obtain ⟨x₂, hx₂, hwx₂⟩ := hex_basis_2 P₂ c₂ hc₂_ne hall_pf.1 hker₂ hw₀_mem.2
      have hbad_in_H : ∀ c ∈ LinearMap.ker φ, c ≠ 0 →
          LinearMap.ker (dualContr4 c) ≤ H := by
        intro c hc_ker hc_ne
        obtain ⟨a, b, rfl⟩ := hbasis_ker c hc_ker
        have hwg : wedge4 w₀ (a • x₁ + b • x₂) = a • c₁ + b • c₂ := by
          rw [← hwx₁, ← hwx₂]; exact wedge4_add_smul_right w₀ x₁ x₂ a b
        have hpf_ab : pfaff4 (a • c₁ + b • c₂) = 0 := by rw [← hwg]; exact pfaff4_wedge4 _ _
        obtain ⟨u', v', huv', hker'⟩ := exists_wedge4_of_pfaff4_zero _ hc_ne hpf_ab
        have hw₀_in : w₀ ∈ LinearMap.ker (dualContr4 (a • c₁ + b • c₂)) := by
          rw [LinearMap.mem_ker, ← hwg]; exact dualContr4_wedge4 _ _
        have hx_in : a • x₁ + b • x₂ ∈ LinearMap.ker (dualContr4 (a • c₁ + b • c₂)) := by
          rw [LinearMap.mem_ker, ← hwg]; exact dualContr4_wedge4_right _ _
        have hsp_le : Submodule.span (ZMod p) ({w₀, a • x₁ + b • x₂} : Set (Fin 4 → ZMod p)) ≤
            LinearMap.ker (dualContr4 (a • c₁ + b • c₂)) := by
          rw [Submodule.span_le]; rintro z (rfl | rfl) <;> assumption
        have hli_wx : LinearIndependent (ZMod p) ![w₀, a • x₁ + b • x₂] := by
          rw [Fintype.linearIndependent_iff]; intro g hg
          have h0 : g 0 • w₀ + g 1 • (a • x₁ + b • x₂) = 0 := by
            simpa [Fin.sum_univ_two] using hg
          by_contra hall; push Not at hall
          have hwg0 : wedge4 w₀ (a • x₁ + b • x₂) = 0 := by
            by_cases hg0 : g 0 ≠ 0
            · have hu : w₀ = (-(g 0)⁻¹ * g 1) • (a • x₁ + b • x₂) := by
                ext i; have hi := congrFun h0 i
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
                exact mul_left_cancel₀ hg0 (by
                  have := eq_neg_of_add_eq_zero_left hi; rw [this]; field_simp [hg0])
              rw [hu]; ext k; fin_cases k <;> (simp [wedge4]; ring)
            · push Not at hg0
              obtain ⟨k, hk⟩ := hall
              have hg1 : g 1 ≠ 0 := by fin_cases k <;> [exact absurd hg0 hk; exact hk]
              have hv : a • x₁ + b • x₂ = 0 := by
                ext i; have hi := congrFun h0 i
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hg0, zero_mul,
                  zero_add] at hi
                exact (mul_eq_zero.mp hi).resolve_left hg1
              rw [hv]; ext k; fin_cases k <;> simp [wedge4]
          exact hc_ne (hwg.symm.trans hwg0)
        have hdim_sp : Module.finrank (ZMod p)
            (Submodule.span (ZMod p) ({w₀, a • x₁ + b • x₂} : Set (Fin 4 → ZMod p))) = 2 := by
          rw [show ({w₀, a • x₁ + b • x₂} : Set (Fin 4 → ZMod p)) =
              Set.range ![w₀, a • x₁ + b • x₂] by
                ext z; simp; tauto,
            finrank_span_eq_card hli_wx, Fintype.card_fin]
        have hker_eq : LinearMap.ker (dualContr4 (a • c₁ + b • c₂)) =
            Submodule.span (ZMod p) ({w₀, a • x₁ + b • x₂} : Set (Fin 4 → ZMod p)) :=
          (Submodule.eq_of_le_of_finrank_le hsp_le
            (by have := finrank_ker_dualContr4_le_two _ hc_ne; omega)).symm
        rw [hker_eq, Submodule.span_le]
        rintro z (rfl | rfl)
        · exact Submodule.mem_sup_left hw₀_mem.1
        · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.mem_sup_left hx₁))
            (Submodule.smul_mem _ _ (Submodule.mem_sup_right hx₂))
      -- Every `y` with `e.repr y ∉ H` is good, and `|H| ≤ p^3`, so `p^4 - |H| ≥ p^4 - p^3 ≥ p^3`!
      have hHL_card :
          (Finset.univ.filter fun y : L => (e.repr y : Fin 4 → ZMod p) ∈ H).card ≤ p ^ 3 := by
        have hbij : (Finset.univ.filter fun y : L => (e.repr y : Fin 4 → ZMod p) ∈ H).card =
            Nat.card H := by
          rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
          refine Finset.card_bij
            (fun y hy => ⟨(e.repr y : Fin 4 → ZMod p), (Finset.mem_filter.mp hy).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun y₁ _ y₂ _ h => e.repr.injective
              (Finsupp.ext fun i => congrFun (congrArg Subtype.val h) i))
            (fun ⟨v, hv⟩ _ => ⟨e.repr.symm (Finsupp.equivFunOnFinite.symm v),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hv⟩,
              Subtype.ext (by ext i; simp)⟩)
        rw [hbij, natCard_eq_pow_finrank_zmod (p := p) (V := H)]
        exact Nat.pow_le_pow_right hp.pos hdim_H
      have hgood_sub : (Finset.univ.filter fun y : L => (e.repr y : Fin 4 → ZMod p) ∉ H).card ≤
          (Finset.univ.filter fun y : L =>
            y ∉ Submodule.span (ZMod p) ({b₁, c₁'} : Set L) ∧
            Module.finrank (ZMod p) (LinearMap.range (β y)) = 3).card := by
        refine Finset.card_le_card fun y hy => ?_
        have hyH : (e.repr y : Fin 4 → ZMod p) ∉ H := (Finset.mem_filter.mp hy).2
        have hy0 : y ≠ 0 := fun h0 => hyH (by subst h0; simp)
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ?_, hrho3_of y hy0 fun c hc_ker hc_ne hc0 => ?_⟩
        · rw [hmem_span_bc]; intro h0
          have hmemP1 : (e.repr y : Fin 4 → ZMod p) ∈ P₁ := by
            dsimp only [P₁]; rw [← hker₁]; exact LinearMap.mem_ker.mpr h0
          exact hyH (Submodule.mem_sup_left hmemP1)
        · exact hyH (hbad_in_H c hc_ker hc_ne (LinearMap.mem_ker.mpr hc0))
      have hcardL : (Finset.univ : Finset L).card = p ^ 4 := by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
          natCard_eq_pow_finrank_zmod (p := p) (V := L), hL]
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset L))
        (fun y : L => (e.repr y : Fin 4 → ZMod p) ∈ H)
      have hp2 : 2 ≤ p := hp.two_le
      have hp4 : 2 * p ^ 3 ≤ p ^ 4 := by
        calc 2 * p ^ 3 ≤ p * p ^ 3 := Nat.mul_le_mul_right _ hp2
          _ = p ^ 4 := by ring
      omega
    · -- At most 2 projective roots of `pfaff4` in `ker φ`!
      -- Either `pfaffBilin4 c₁ c₂ = 0` (then `pfaff4 c₂ ≠ 0`, so `c₁` is the ONLY root line!),
      -- or `pfaffBilin4 c₁ c₂ ≠ 0` (then `c₁` and `c₂' := (-pfaff4 c₂)•c₁ + (pfaffBilin4 c₁ c₂)•c₂`
      -- are the ONLY two root lines!).
      let c₂' : Fin 6 → ZMod p :=
        if pfaffBilin4 c₁ c₂ = 0 then c₁
        else (-pfaff4 c₂) • c₁ + (pfaffBilin4 c₁ c₂) • c₂
      have hc₂'_ne : c₂' ≠ 0 := by
        dsimp only [c₂']; split_ifs with hB
        · exact hc₁_ne
        · intro h0
          have hc2_in : c₂ ∈ ZMod p ∙ c₁ := by
            have h1 : (pfaffBilin4 c₁ c₂) • c₂ = (pfaff4 c₂) • c₁ := by
              have := eq_neg_of_add_eq_zero_right h0
              rwa [neg_smul, neg_neg] at this
            have hc2_eq : c₂ = ((pfaffBilin4 c₁ c₂)⁻¹ * pfaff4 c₂) • c₁ :=
              calc c₂ = (pfaffBilin4 c₁ c₂)⁻¹ • ((pfaffBilin4 c₁ c₂) • c₂) :=
                    (inv_smul_smul₀ hB c₂).symm
                _ = (pfaffBilin4 c₁ c₂)⁻¹ • ((pfaff4 c₂) • c₁) := by rw [h1]
                _ = ((pfaffBilin4 c₁ c₂)⁻¹ * pfaff4 c₂) • c₁ := by rw [smul_smul]
            exact hc2_eq ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self c₁)
          exact hc₂_not hc2_in
      have hbad_union : ∀ c ∈ LinearMap.ker φ, c ≠ 0 → ∀ y : Fin 4 → ZMod p,
          dualContr4 c y = 0 →
            y ∈ LinearMap.ker (dualContr4 c₁) ∨ y ∈ LinearMap.ker (dualContr4 c₂') := by
        intro c hc_ker hc_ne y hy
        -- If `pfaff4 c ≠ 0`, `dualContr4 c` is injective (`y = 0`!).
        by_cases hpf_c : pfaff4 c = 0
        · obtain ⟨a, b, rfl⟩ := hbasis_ker c hc_ker
          have hq : b * (b * pfaff4 c₂ + a * pfaffBilin4 c₁ c₂) = 0 := by
            have := pfaff4_add_smul a b c₁ c₂
            rw [hpf_c, hc₁_pf, mul_zero, zero_add] at this
            linear_combination -this
          rcases mul_eq_zero.mp hq with rfl | hlin
          · left; rw [zero_smul, add_zero] at hc_ne hy
            have ha : a ≠ 0 := fun h0 => hc_ne (by simp [h0])
            rw [LinearMap.mem_ker]
            rw [dualContr4_smul] at hy
            exact (smul_eq_zero.mp hy).resolve_left ha
          · by_cases hB : pfaffBilin4 c₁ c₂ = 0
            · rw [hB, mul_zero, add_zero] at hlin
              have hpf2 : pfaff4 c₂ ≠ 0 := fun h0 => hall_pf ⟨h0, hB⟩
              have hb0 : b = 0 := (mul_eq_zero.mp hlin).resolve_right hpf2
              subst hb0; left; rw [zero_smul, add_zero] at hc_ne hy
              have ha : a ≠ 0 := fun h0 => hc_ne (by simp [h0])
              rw [LinearMap.mem_ker]
              rw [dualContr4_smul] at hy
              exact (smul_eq_zero.mp hy).resolve_left ha
            · right; dsimp only [c₂']; simp only [hB, ↓reduceIte]
              have hB' : a * pfaffBilin4 c₁ c₂ = -(b * pfaff4 c₂) :=
                eq_neg_of_add_eq_zero_right hlin
              have hprop : (pfaffBilin4 c₁ c₂) • (a • c₁ + b • c₂) =
                  b • ((-pfaff4 c₂) • c₁ + (pfaffBilin4 c₁ c₂) • c₂) := by
                ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                linear_combination c₁ i * hB'
              have hb : b ≠ 0 := by
                intro hb0; subst hb0
                rw [zero_smul, add_zero] at hc_ne
                rw [zero_mul, zero_add] at hlin
                exact hc_ne (by rw [(mul_eq_zero.mp hlin).resolve_right hB, zero_smul])
              have hsmul1 : dualContr4 ((pfaffBilin4 c₁ c₂) • (a • c₁ + b • c₂)) y = 0 := by
                rw [dualContr4_smul, hy, smul_zero]
              rw [hprop, dualContr4_smul] at hsmul1
              exact LinearMap.mem_ker.mpr ((smul_eq_zero.mp hsmul1).resolve_left hb)
        · -- `pfaff4 c ≠ 0` forces `y = 0`!
          have hy0 : y = 0 := by
            have h0 := congrFun hy 0; have h1 := congrFun hy 1
            have h2 := congrFun hy 2; have h3 := congrFun hy 3
            simp only [dualContr4, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply] at h0 h1 h2 h3
            ext i; fin_cases i
            · exact (mul_eq_zero.mp (show pfaff4 c * y 0 = 0 by
                unfold pfaff4
                linear_combination -c 0 * h1 - c 1 * h2 - c 2 * h3)).resolve_left hpf_c
            · exact (mul_eq_zero.mp (show pfaff4 c * y 1 = 0 by
                unfold pfaff4
                linear_combination c 0 * h0 - c 3 * h2 - c 4 * h3)).resolve_left hpf_c
            · exact (mul_eq_zero.mp (show pfaff4 c * y 2 = 0 by
                unfold pfaff4
                linear_combination c 1 * h0 + c 3 * h1 - c 5 * h3)).resolve_left hpf_c
            · exact (mul_eq_zero.mp (show pfaff4 c * y 3 = 0 by
                unfold pfaff4
                linear_combination c 2 * h0 + c 4 * h1 + c 5 * h2)).resolve_left hpf_c
          left; rw [hy0]; exact Submodule.zero_mem _
      -- Count: `|(ker c₁ ∪ ker c₂')| ≤ p² + p² - 1`, leaving `≥ p⁴ - 2p² + 1 ≥ p³`!
      let bad₁ : Finset L := Finset.univ.filter fun y : L =>
        (e.repr y : Fin 4 → ZMod p) ∈ LinearMap.ker (dualContr4 c₁)
      let bad₂ : Finset L := Finset.univ.filter fun y : L =>
        (e.repr y : Fin 4 → ZMod p) ∈ LinearMap.ker (dualContr4 c₂')
      let bad : Finset L := bad₁ ∪ bad₂
      have hcard_ker : ∀ c : Fin 6 → ZMod p, c ≠ 0 →
          (Finset.univ.filter fun y : L =>
            (e.repr y : Fin 4 → ZMod p) ∈ LinearMap.ker (dualContr4 c)).card ≤ p ^ 2 := by
        intro c hc
        have hbij :
            (Finset.univ.filter fun y : L =>
              (e.repr y : Fin 4 → ZMod p) ∈ LinearMap.ker (dualContr4 c)).card =
            Nat.card (LinearMap.ker (dualContr4 c)) := by
          rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
          refine Finset.card_bij
            (fun y hy => ⟨(e.repr y : Fin 4 → ZMod p), (Finset.mem_filter.mp hy).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun y₁ _ y₂ _ h => e.repr.injective
              (Finsupp.ext fun i => congrFun (congrArg Subtype.val h) i))
            (fun ⟨v, hv⟩ _ => ⟨e.repr.symm (Finsupp.equivFunOnFinite.symm v),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hv⟩,
              Subtype.ext (by ext i; simp)⟩)
        rw [hbij, natCard_eq_pow_finrank_zmod (p := p) (V := LinearMap.ker (dualContr4 c))]
        exact Nat.pow_le_pow_right hp.pos (finrank_ker_dualContr4_le_two c hc)
      have h0_inter : (0 : L) ∈ bad₁ ∩ bad₂ := by
        simp [bad₁, bad₂, Finset.mem_inter]
      have hbad_le : bad.card + 1 ≤ 2 * p ^ 2 := by
        have h1 := Finset.card_union_add_card_inter bad₁ bad₂
        have h2 : 1 ≤ (bad₁ ∩ bad₂).card := Finset.card_pos.mpr ⟨0, h0_inter⟩
        have hc1 := hcard_ker c₁ hc₁_ne
        have hc2 := hcard_ker c₂' hc₂'_ne
        dsimp only [bad, bad₁, bad₂] at h1 h2 ⊢
        omega
      have hgood_sub : (Finset.univ \ bad).card ≤
          (Finset.univ.filter fun y : L =>
            y ∉ Submodule.span (ZMod p) ({b₁, c₁'} : Set L) ∧
            Module.finrank (ZMod p) (LinearMap.range (β y)) = 3).card := by
        refine Finset.card_le_card fun y hy => ?_
        have hy_not : y ∉ bad := (Finset.mem_sdiff.mp hy).2
        have hy1 : (e.repr y : Fin 4 → ZMod p) ∉ LinearMap.ker (dualContr4 c₁) := fun h =>
          hy_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        have hy2 : (e.repr y : Fin 4 → ZMod p) ∉ LinearMap.ker (dualContr4 c₂') := fun h =>
          hy_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        have hy0 : y ≠ 0 := fun h0 => hy1 (by subst h0; simp)
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ?_, hrho3_of y hy0 fun c hc_ker hc_ne hc0 => ?_⟩
        · rw [hmem_span_bc]; exact hy1
        · rcases hbad_union c hc_ker hc_ne (e.repr y) hc0 with h | h
          · exact hy1 h
          · exact hy2 h
      have hcardL : (Finset.univ : Finset L).card = p ^ 4 := by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
          natCard_eq_pow_finrank_zmod (p := p) (V := L), hL]
      have hsdiff : (Finset.univ \ bad).card = p ^ 4 - bad.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, hcardL]
      have hp2 : 2 ≤ p := hp.two_le
      have hp_ineq : p ^ 3 + 2 * p ^ 2 ≤ p ^ 4 + 1 := by
        have h1 : p ^ 3 * 2 ≤ p ^ 4 := by
          calc p ^ 3 * 2 ≤ p ^ 3 * p := Nat.mul_le_mul_left _ hp2
            _ = p ^ 4 := by ring
        have h2 : 2 * p ^ 2 ≤ p ^ 3 := by
          calc 2 * p ^ 2 ≤ p * p ^ 2 := Nat.mul_le_mul_right _ hp2
            _ = p ^ 3 := by ring
        omega
      omega
  · left
    push Not at hdecomp
    intro y hy
    refine hrho3_of y hy fun c hc_ker hc_ne hc0 => ?_
    have hpf_c : pfaff4 c ≠ 0 := hdecomp c hc_ker hc_ne
    have hy0 : (e.repr y : Fin 4 → ZMod p) = 0 := by
      have h0 := congrFun hc0 0; have h1 := congrFun hc0 1
      have h2 := congrFun hc0 2; have h3 := congrFun hc0 3
      simp only [dualContr4, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply] at h0 h1 h2 h3
      ext i; fin_cases i
      · exact (mul_eq_zero.mp (show pfaff4 c * e.repr y 0 = 0 by
          unfold pfaff4; linear_combination -c 0 * h1 - c 1 * h2 - c 2 * h3)).resolve_left hpf_c
      · exact (mul_eq_zero.mp (show pfaff4 c * e.repr y 1 = 0 by
          unfold pfaff4; linear_combination c 0 * h0 - c 3 * h2 - c 4 * h3)).resolve_left hpf_c
      · exact (mul_eq_zero.mp (show pfaff4 c * e.repr y 2 = 0 by
          unfold pfaff4; linear_combination c 1 * h0 + c 3 * h1 - c 5 * h3)).resolve_left hpf_c
      · exact (mul_eq_zero.mp (show pfaff4 c * e.repr y 3 = 0 by
          unfold pfaff4; linear_combination c 2 * h0 + c 4 * h1 + c 5 * h2)).resolve_left hpf_c
    exact hy (e.repr.injective (Finsupp.ext fun i => by simp [congrFun hy0 i]))

/-- **`t = 5, s = 4` rank-3 count (§27.3):** at least `p^3` vectors `y ∈ L` have `ρ(y) = 3`. -/
theorem card_rho3_of_dim4_t5 {p : ℕ} [Fact p.Prime] {L P : Type*}
    [AddCommGroup L] [Module (ZMod p) L] [Finite L]
    [AddCommGroup P] [Module (ZMod p) P] [Finite P]
    (β : L →ₗ[ZMod p] L →ₗ[ZMod p] P) (hβ : ∀ x, β x x = 0)
    (hspan : Submodule.span (ZMod p) {w : P | ∃ u v, β u v = w} = ⊤)
    (hL : Module.finrank (ZMod p) L = 4) (hP : Module.finrank (ZMod p) P = 5) :
    p ^ 3 ≤ Nat.card {y : L //
      y ≠ 0 ∧ Module.finrank (ZMod p) (LinearMap.range (β y)) = 3} := by
  classical
  have := Fintype.ofFinite L
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hp : p.Prime := Fact.out
  let e := (Module.finBasis (ZMod p) L).reindex (finCongr hL)
  have hskew : ∀ x y : L, β y x = -β x y := fun x y => by
    have h := hβ (y + x)
    rw [map_add β, LinearMap.add_apply, map_add, map_add, hβ, hβ, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  let φ : (Fin 6 → ZMod p) →ₗ[ZMod p] P :=
    { toFun := fun c =>
        c 0 • β (e 0) (e 1) + c 1 • β (e 0) (e 2) + c 2 • β (e 0) (e 3) +
        c 3 • β (e 1) (e 2) + c 4 • β (e 1) (e 3) + c 5 • β (e 2) (e 3)
      map_add' := fun x y => by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
  have hφ_wedge : ∀ u v : L, φ (wedge4 (e.repr u) (e.repr v)) = β u v := by
    intro u v
    have hu : u = e.repr u 0 • e 0 + e.repr u 1 • e 1 + e.repr u 2 • e 2 + e.repr u 3 • e 3 := by
      have h := (e.sum_repr u).symm; rw [Fin.sum_univ_four] at h; exact h
    have hv : v = e.repr v 0 • e 0 + e.repr v 1 • e 1 + e.repr v 2 • e 2 + e.repr v 3 • e 3 := by
      have h := (e.sum_repr v).symm; rw [Fin.sum_univ_four] at h; exact h
    conv_rhs => rw [hu, hv]
    simp only [φ, wedge4, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, hβ, smul_zero, zero_add, add_zero, hskew (e 0) (e 1),
      hskew (e 0) (e 2), hskew (e 0) (e 3), hskew (e 1) (e 2), hskew (e 1) (e 3),
      hskew (e 2) (e 3), smul_add, smul_neg, sub_smul, smul_smul,
      mul_comm (e.repr v 0), mul_comm (e.repr v 1), mul_comm (e.repr v 2), mul_comm (e.repr v 3)]
    abel
  have hφ_surj : LinearMap.range φ = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨u, v, rfl⟩; exact ⟨wedge4 (e.repr u) (e.repr v), hφ_wedge u v⟩
  have hker_dim : Module.finrank (ZMod p) (LinearMap.ker φ) = 1 := by
    have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker φ)
    rw [LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange φ), hφ_surj, finrank_top, hP] at h1
    have h6 : Module.finrank (ZMod p) (Fin 6 → ZMod p) = 6 := by simp
    omega
  obtain ⟨c₀, hc₀_ker, hc₀_ne⟩ : ∃ c₀ ∈ LinearMap.ker φ, c₀ ≠ 0 := by
    have hne : LinearMap.ker φ ≠ ⊥ := fun h0 => by rw [h0, finrank_bot] at hker_dim; omega
    exact Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hker_span : LinearMap.ker φ = ZMod p ∙ c₀ :=
    (Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem c₀ (LinearMap.ker φ)).mpr hc₀_ker)
      (by rw [finrank_span_singleton hc₀_ne, hker_dim])).symm
  have hbad_le : (Finset.univ.filter fun y : L =>
      (e.repr y : Fin 4 → ZMod p) ∈ LinearMap.ker (dualContr4 c₀)).card ≤ p ^ 2 := by
    have hbij : (Finset.univ.filter fun y : L =>
          (e.repr y : Fin 4 → ZMod p) ∈ LinearMap.ker (dualContr4 c₀)).card =
        Nat.card (LinearMap.ker (dualContr4 c₀)) := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      refine Finset.card_bij
        (fun y hy => ⟨(e.repr y : Fin 4 → ZMod p), (Finset.mem_filter.mp hy).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun y₁ _ y₂ _ h => e.repr.injective
          (Finsupp.ext fun i => congrFun (congrArg Subtype.val h) i))
        (fun ⟨v, hv⟩ _ => ⟨e.repr.symm (Finsupp.equivFunOnFinite.symm v),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hv⟩,
          Subtype.ext (by ext i; simp)⟩)
    rw [hbij, natCard_eq_pow_finrank_zmod (p := p) (V := LinearMap.ker (dualContr4 c₀))]
    exact Nat.pow_le_pow_right hp.pos (finrank_ker_dualContr4_le_two c₀ hc₀_ne)
  have hgood_sub : (Finset.univ.filter fun y : L =>
      (e.repr y : Fin 4 → ZMod p) ∉ LinearMap.ker (dualContr4 c₀)).card ≤
      (Finset.univ.filter fun y : L =>
        y ≠ 0 ∧ Module.finrank (ZMod p) (LinearMap.range (β y)) = 3).card := by
    refine Finset.card_le_card fun y hy => ?_
    have hy_not : (e.repr y : Fin 4 → ZMod p) ∉ LinearMap.ker (dualContr4 c₀) :=
      (Finset.mem_filter.mp hy).2
    have hy0 : y ≠ 0 := fun h0 => hy_not (by subst h0; simp)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0, ?_⟩
    have hker_eq : LinearMap.ker (β y) = ZMod p ∙ y := by
      apply le_antisymm
      · intro v hv
        by_contra hv_not
        have hwg_ker : wedge4 (e.repr y) (e.repr v) ∈ LinearMap.ker φ := by
          rw [LinearMap.mem_ker, hφ_wedge]; exact LinearMap.mem_ker.mp hv
        rw [hker_span, Submodule.mem_span_singleton] at hwg_ker
        obtain ⟨a, ha⟩ := hwg_ker
        by_cases ha0 : a = 0
        · rw [ha0, zero_smul] at ha
          have hpair0 : ∀ i j : Fin 4, e.repr y i * e.repr v j - e.repr y j * e.repr v i = 0 := by
            intro i j
            have hc0 := congrFun ha.symm 0; have hc1 := congrFun ha.symm 1
            have hc2 := congrFun ha.symm 2; have hc3 := congrFun ha.symm 3
            have hc4 := congrFun ha.symm 4; have hc5 := congrFun ha.symm 5
            simp only [wedge4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              Pi.zero_apply] at hc0 hc1 hc2 hc3 hc4 hc5
            match i, j with
            | 0, 0 | 1, 1 | 2, 2 | 3, 3 => ring
            | 0, 1 => exact hc0
            | 0, 2 => exact hc1
            | 0, 3 => exact hc2
            | 1, 2 => exact hc3
            | 1, 3 => exact hc4
            | 2, 3 => exact hc5
            | 1, 0 => linear_combination -hc0
            | 2, 0 => linear_combination -hc1
            | 3, 0 => linear_combination -hc2
            | 2, 1 => linear_combination -hc3
            | 3, 1 => linear_combination -hc4
            | 3, 2 => linear_combination -hc5
          obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 4, e.repr y i₀ ≠ 0 := by
            by_contra h0; push Not at h0; apply hy0; apply e.repr.injective; ext i; simp [h0 i]
          let lam := e.repr v i₀ * (e.repr y i₀)⁻¹
          have hv_eq : v = lam • y := e.repr.injective (Finsupp.ext fun j => by
            rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
            have h1 : e.repr y i₀ * e.repr v j = e.repr y j * e.repr v i₀ :=
              sub_eq_zero.mp (hpair0 i₀ j)
            exact mul_left_cancel₀ hi₀ (by rw [h1]; dsimp only [lam]; field_simp [hi₀]))
          exact hv_not (hv_eq ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y))
        · apply hy_not
          rw [LinearMap.mem_ker]
          have h0 : dualContr4 (a • c₀) (e.repr y) = 0 := by
            rw [ha]; exact dualContr4_wedge4 _ _
          rw [dualContr4_smul] at h0
          exact (smul_eq_zero.mp h0).resolve_left ha0
      · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]; exact hβ y
    have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker (β y))
    rw [LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange (β y)), hker_eq,
      finrank_span_singleton hy0, hL] at h1
    omega
  have hcardL : (Finset.univ : Finset L).card = p ^ 4 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      natCard_eq_pow_finrank_zmod (p := p) (V := L), hL]
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset L))
    (fun y : L => (e.repr y : Fin 4 → ZMod p) ∈ LinearMap.ker (dualContr4 c₀))
  have hp2 : 2 ≤ p := hp.two_le
  have hp4 : p ^ 3 + p ^ 2 ≤ p ^ 4 := by
    calc p ^ 3 + p ^ 2 ≤ p ^ 3 + p ^ 3 := Nat.add_le_add_left (by nlinarith [pow_pos hp.pos 2]) _
      _ = 2 * p ^ 3 := by ring
      _ ≤ p * p ^ 3 := Nat.mul_le_mul_right _ hp2
      _ = p ^ 4 := by ring
  omega

end AmitClass3Rank2
