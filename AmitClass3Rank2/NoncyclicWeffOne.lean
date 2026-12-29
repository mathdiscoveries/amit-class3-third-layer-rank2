/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.NoncyclicUnitPair
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 25.1: Universal `w_eff = 1` Fourier positivity on `A = [G, G]`

Proves the Section 25.1 Fourier-positivity theorem for any finite class-`≤ 3` `p`-group `G` with
exponent-`p` third layer `D = thirdLayer ⊤`: for any complex character `ψ` of `A = commutator G`,
letting `M = {g ∈ G | ∀ a ∈ A, ψ [a, g] = 1}`, if `[G : M] ≤ p` then the character sum
`∑ x ∈ A, ∑ y : Fin m → G, ψ (W.eval h3 x y)` is real and nonnegative for every Smith-form
word `W` (arbitrary arity, arbitrary number and valuation of pairs).

As a corollary (`fibreBoundWF_of_weff_le_one`), whenever `D ≅ C_p × C_p` and `w_eff ≤ 1`,
`FibreBoundWF G h3 W` holds unconditionally across all three branches (absorbable, unit, and
intermediate) and all primes `p ≥ 2`.
-/

public section

namespace AmitClass3Rank2

open scoped commutatorElement
open Multiplicative

/-! ### 1. Finite abelian Fourier inversion via `Multiplicative (ZMod N)` -/

section AbelianFourier

/-- A complex number is a nonnegative real. -/
@[expose] def IsNonnegReal (z : ℂ) : Prop := z.im = 0 ∧ 0 ≤ z.re

theorem isNonnegReal_zero : IsNonnegReal 0 := ⟨by simp, by simp⟩

theorem isNonnegReal_natCast (n : ℕ) : IsNonnegReal (n : ℂ) := ⟨by simp, by simp⟩

theorem isNonnegReal_add {z₁ z₂ : ℂ} (h₁ : IsNonnegReal z₁) (h₂ : IsNonnegReal z₂) :
    IsNonnegReal (z₁ + z₂) :=
  ⟨by simp [h₁.1, h₂.1], by simp; linarith [h₁.2, h₂.2]⟩

theorem isNonnegReal_mul {z₁ z₂ : ℂ} (h₁ : IsNonnegReal z₁) (h₂ : IsNonnegReal z₂) :
    IsNonnegReal (z₁ * z₂) :=
  ⟨by simp [Complex.mul_im, h₁.1, h₂.1],
   by simp [Complex.mul_re, h₁.1, h₂.1]; exact mul_nonneg h₁.2 h₂.2⟩

theorem isNonnegReal_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, IsNonnegReal (f i)) : IsNonnegReal (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isNonnegReal_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isNonnegReal_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem isNonnegReal_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, IsNonnegReal (f i)) : IsNonnegReal (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isNonnegReal_natCast 1
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isNonnegReal_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Standard faithful character `Multiplicative (ZMod N) →* ℂ` via `exp (2 π i / N)`. -/
@[expose] noncomputable def zmodCharC (N : ℕ) (hN : N ≠ 0) :
    Multiplicative (ZMod N) →* ℂ where
  toFun z := (Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))) ^ (toAdd z).val
  map_one' := by
    have : NeZero N := ⟨hN⟩
    simp [toAdd_one]
  map_mul' x y := by
    have : NeZero N := ⟨hN⟩
    have hζ := Complex.isPrimitiveRoot_exp N hN
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
    rw [toAdd_mul, ZMod.val_add, ← pow_add]
    have hdiv := (Nat.div_add_mod ((toAdd x).val + (toAdd y).val) N).symm
    conv_rhs => rw [hdiv, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]

theorem zmodCharC_eq_one_iff (N : ℕ) (hN : N ≠ 0) (z : Multiplicative (ZMod N)) :
    zmodCharC N hN z = 1 ↔ z = 1 := by
  have : NeZero N := ⟨hN⟩
  have hζ := Complex.isPrimitiveRoot_exp N hN
  change (Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))) ^ (toAdd z).val = 1 ↔ z = 1
  rw [hζ.pow_eq_one_iff_dvd]
  constructor
  · intro hdvd
    have hlt : (toAdd z).val < N := ZMod.val_lt (toAdd z)
    have h0 : (toAdd z).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    apply toAdd.injective
    rw [toAdd_one]
    exact (ZMod.val_eq_zero (toAdd z)).mp h0
  · rintro rfl
    simp [toAdd_one]

theorem zmodCharC_ne_zero (N : ℕ) (hN : N ≠ 0) (z : Multiplicative (ZMod N)) :
    zmodCharC N hN z ≠ 0 :=
  pow_ne_zero _ (Complex.exp_ne_zero _)

/-- Character orthogonality for `φ : H →* Multiplicative (ZMod N)`. -/
theorem sum_zmodCharC_hom {N : ℕ} (hN : N ≠ 0) {H : Type*} [Group H] [Fintype H]
    (φ : H →* Multiplicative (ZMod N)) :
    (∑ h : H, zmodCharC N hN (φ h)) =
      if ∀ h : H, φ h = 1 then (Fintype.card H : ℂ) else 0 := by
  classical
  split_ifs with hall
  · simp [hall]
  · push Not at hall
    obtain ⟨h₀, hh₀⟩ := hall
    have hne : zmodCharC N hN (φ h₀) ≠ 1 :=
      fun h => hh₀ ((zmodCharC_eq_one_iff N hN _).mp h)
    have hshift : zmodCharC N hN (φ h₀) * (∑ h : H, zmodCharC N hN (φ h)) =
        ∑ h : H, zmodCharC N hN (φ h) := by
      rw [Finset.mul_sum]
      calc ∑ h : H, zmodCharC N hN (φ h₀) * zmodCharC N hN (φ h)
          = ∑ h : H, zmodCharC N hN (φ (h₀ * h)) :=
              Finset.sum_congr rfl fun h _ => by rw [map_mul, map_mul]
        _ = ∑ h : H, zmodCharC N hN (φ h) :=
              Fintype.sum_equiv (Equiv.mulLeft h₀) _ _ fun _ => rfl
    have hzero : (zmodCharC N hN (φ h₀) - 1) * (∑ h : H, zmodCharC N hN (φ h)) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

theorem isNonnegReal_sum_zmodCharC_hom {N : ℕ} (hN : N ≠ 0) {H : Type*} [Group H] [Fintype H]
    (φ : H →* Multiplicative (ZMod N)) :
    IsNonnegReal (∑ h : H, zmodCharC N hN (φ h)) := by
  rw [sum_zmodCharC_hom hN φ]
  split_ifs
  · exact isNonnegReal_natCast _
  · exact isNonnegReal_zero

/-- One-step character extension from `H ≤ A` to `H ⊔ zpowers g` when `∀ a : A, a ^ N = 1`. -/
private theorem extend_char_one_step {A : Type*} [CommGroup A] {N : ℕ} (hN : 0 < N)
    (hN_exp : ∀ a : A, a ^ N = 1) (H : Subgroup A)
    (φ : H →* Multiplicative (ZMod N)) (g : A) :
    ∃ φ' : (H ⊔ Subgroup.zpowers g : Subgroup A) →* Multiplicative (ZMod N),
      ∀ h : H, φ' ⟨h.1, Subgroup.mem_sup_left h.2⟩ = φ h := by
  classical
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have hex : ∃ k : ℕ, 0 < k ∧ g ^ k ∈ H := ⟨N, hN, hN_exp g ▸ one_mem H⟩
  let d : ℕ := Nat.find hex
  have hd_spec : 0 < d ∧ g ^ d ∈ H := Nat.find_spec hex
  have hd_pos : 0 < d := hd_spec.1
  have hd_mem : g ^ d ∈ H := hd_spec.2
  have hd_min : ∀ k : ℕ, 0 < k → k < d → g ^ k ∉ H := fun k hk hlt hmem =>
    Nat.find_min hex hlt ⟨hk, hmem⟩
  have hd_iff : ∀ t : ℤ, g ^ t ∈ H ↔ (d : ℤ) ∣ t := fun t => by
    constructor
    · intro ht
      have hrem_nn : 0 ≤ t % (d : ℤ) :=
        Int.emod_nonneg t (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos))
      have hrem_lt : t % (d : ℤ) < (d : ℤ) :=
        Int.emod_lt_of_pos t (Nat.cast_pos.mpr hd_pos)
      have hdiv_eq : t = (d : ℤ) * (t / (d : ℤ)) + t % (d : ℤ) :=
        (Int.mul_ediv_add_emod t d).symm
      have hrem_mem : g ^ (t % (d : ℤ)) ∈ H := by
        have h1 : g ^ (t % (d : ℤ)) = g ^ t * ((g ^ d) ^ (-(t / (d : ℤ)))) := by
          rw [← zpow_natCast g d, ← zpow_mul, ← zpow_add]
          congr 1; linarith
        rw [h1]
        exact mul_mem ht (zpow_mem hd_mem _)
      have hr0 : t % (d : ℤ) = 0 := by
        by_contra hne
        have hr_pos : 0 < (t % (d : ℤ)).toNat := by omega
        have hr_lt : (t % (d : ℤ)).toNat < d := by omega
        have hcast : ((t % (d : ℤ)).toNat : ℤ) = t % (d : ℤ) := Int.toNat_of_nonneg hrem_nn
        rw [← hcast, zpow_natCast] at hrem_mem
        exact hd_min _ hr_pos hr_lt hrem_mem
      exact Int.dvd_of_emod_eq_zero hr0
    · rintro ⟨q, rfl⟩
      rw [zpow_mul, zpow_natCast]
      exact zpow_mem hd_mem q
  have hd_dvd_N : d ∣ N := by
    have h1 : (d : ℤ) ∣ (N : ℤ) :=
      (hd_iff N).mp (by rw [zpow_natCast, hN_exp]; exact one_mem H)
    exact Int.ofNat_dvd.mp h1
  obtain ⟨q, hNq⟩ := hd_dvd_N
  have hq_pos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    rw [hq0, mul_zero] at hNq
    omega
  let c : ZMod N := toAdd (φ ⟨g ^ d, hd_mem⟩)
  have hqc : q • c = 0 := by
    have h1 : φ ⟨g ^ d, hd_mem⟩ ^ q = 1 := by
      rw [← map_pow]
      have h2 : (⟨g ^ d, hd_mem⟩ : H) ^ q = 1 := Subtype.ext (by
        rw [Subgroup.coe_pow, Subgroup.coe_one, ← pow_mul, ← hNq, hN_exp])
      rw [h2, map_one]
    have h2 := congrArg toAdd h1
    rwa [toAdd_pow, toAdd_one] at h2
  have hd_dvd_c : d ∣ c.val := by
    have h1 : ((q * c.val : ℕ) : ZMod N) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]; exact hqc
    have h2 : N ∣ q * c.val := (ZMod.natCast_eq_zero_iff (q * c.val) N).mp h1
    obtain ⟨m, hm⟩ := h2
    refine ⟨m, ?_⟩
    nlinarith
  let r : ZMod N := ((c.val / d : ℕ) : ZMod N)
  have hdr : d • r = c := by
    change d • ((c.val / d : ℕ) : ZMod N) = c
    rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hd_dvd_c, ZMod.natCast_zmod_val]
  have hrep : ∀ x : (H ⊔ Subgroup.zpowers g : Subgroup A),
      ∃ h : H, ∃ t : ℤ, x.1 = h.1 * g ^ t := fun x => by
    obtain ⟨h, hh, z, hz, hhz⟩ := Subgroup.mem_sup.mp x.2
    obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    exact ⟨⟨h, hh⟩, t, hhz.symm⟩
  have hwd : ∀ (h₁ h₂ : H) (t₁ t₂ : ℤ), h₁.1 * g ^ t₁ = h₂.1 * g ^ t₂ →
      φ h₁ * (ofAdd r) ^ t₁ = φ h₂ * (ofAdd r) ^ t₂ := fun h₁ h₂ t₁ t₂ heq => by
    have hgt : g ^ (t₁ - t₂) ∈ H := by
      have h1 : g ^ (t₁ - t₂) = (h₁⁻¹ * h₂).1 := by
        rw [zpow_sub, Subgroup.coe_mul, Subgroup.coe_inv]
        apply mul_left_cancel (a := h₁.1)
        calc h₁.1 * (g ^ t₁ * (g ^ t₂)⁻¹)
            = (h₁.1 * g ^ t₁) * (g ^ t₂)⁻¹ := by group
          _ = (h₂.1 * g ^ t₂) * (g ^ t₂)⁻¹ := by rw [heq]
          _ = h₂.1 := by group
          _ = h₁.1 * (h₁.1⁻¹ * h₂.1) := by group
      rw [h1]; exact (h₁⁻¹ * h₂).2
    obtain ⟨k, hk⟩ := (hd_iff (t₁ - t₂)).mp hgt
    have hh2 : h₂ = h₁ * ⟨g ^ d, hd_mem⟩ ^ k := Subtype.ext (by
      have hgk : ((⟨g ^ d, hd_mem⟩ : H) ^ k : H).1 = g ^ ((d : ℤ) * k) := by
        rw [Subgroup.coe_zpow]; change (g ^ d) ^ k = g ^ ((d : ℤ) * k)
        rw [← zpow_natCast g d, ← zpow_mul]
      rw [Subgroup.coe_mul, hgk]
      apply mul_right_cancel (b := g ^ t₂)
      rw [← heq, mul_assoc, ← zpow_add]
      congr 2; linarith)
    have hpow_d : (ofAdd r) ^ (d : ℤ) = φ ⟨g ^ d, hd_mem⟩ := by
      apply toAdd.injective
      rw [zpow_natCast, toAdd_pow, toAdd_ofAdd, hdr]
    rw [hh2, map_mul, map_zpow, ← hpow_d, mul_assoc, ← zpow_mul, ← zpow_add]
    congr 2; linarith
  let φ' : (H ⊔ Subgroup.zpowers g : Subgroup A) →* Multiplicative (ZMod N) :=
    { toFun := fun x =>
        let h := Classical.choose (hrep x)
        let t := Classical.choose (Classical.choose_spec (hrep x))
        φ h * (ofAdd r) ^ t
      map_one' := by
        let h := Classical.choose (hrep 1)
        let t := Classical.choose (Classical.choose_spec (hrep 1))
        have hspec : (1 : A) = h.1 * g ^ t :=
          Classical.choose_spec (Classical.choose_spec (hrep 1))
        have heq : h.1 * g ^ t = (1 : H).1 * g ^ (0 : ℤ) := by
          rw [← hspec]; simp
        calc φ h * (ofAdd r) ^ t = φ 1 * (ofAdd r) ^ (0 : ℤ) := hwd h 1 t 0 heq
          _ = 1 := by simp
      map_mul' := fun x y => by
        let hx := Classical.choose (hrep x)
        let tx := Classical.choose (Classical.choose_spec (hrep x))
        have hsx : x.1 = hx.1 * g ^ tx :=
          Classical.choose_spec (Classical.choose_spec (hrep x))
        let hy := Classical.choose (hrep y)
        let ty := Classical.choose (Classical.choose_spec (hrep y))
        have hsy : y.1 = hy.1 * g ^ ty :=
          Classical.choose_spec (Classical.choose_spec (hrep y))
        let hxy := Classical.choose (hrep (x * y))
        let txy := Classical.choose (Classical.choose_spec (hrep (x * y)))
        have hsxy : (x * y).1 = hxy.1 * g ^ txy :=
          Classical.choose_spec (Classical.choose_spec (hrep (x * y)))
        have heq : hxy.1 * g ^ txy = (hx * hy).1 * g ^ (tx + ty) := by
          rw [← hsxy, Subgroup.coe_mul, hsx, hsy, Subgroup.coe_mul, zpow_add]
          ac_rfl
        change φ hxy * (ofAdd r) ^ txy = (φ hx * (ofAdd r) ^ tx) * (φ hy * (ofAdd r) ^ ty)
        rw [hwd hxy (hx * hy) txy (tx + ty) heq, map_mul, zpow_add]
        ac_rfl }
  refine ⟨φ', fun h => ?_⟩
  let x : (H ⊔ Subgroup.zpowers g : Subgroup A) := ⟨h.1, Subgroup.mem_sup_left h.2⟩
  let hx := Classical.choose (hrep x)
  let tx := Classical.choose (Classical.choose_spec (hrep x))
  have hsx : h.1 = hx.1 * g ^ tx := Classical.choose_spec (Classical.choose_spec (hrep x))
  have heq : hx.1 * g ^ tx = h.1 * g ^ (0 : ℤ) := by rw [← hsx]; simp
  change φ hx * (ofAdd r) ^ tx = φ h
  rw [hwd hx h tx 0 heq, zpow_zero, mul_one]

/-- If `0 < N` and `a ^ N = 1` for every `a : A`, extend any `φ : H →* Multiplicative (ZMod N)`
to the finite abelian group `A`. -/
private theorem extend_char_to_top {A : Type*} [CommGroup A] [Finite A] {N : ℕ} (hN : 0 < N)
    (hN_exp : ∀ a : A, a ^ N = 1) (H : Subgroup A)
    (φ : H →* Multiplicative (ZMod N)) :
    ∃ ψ : A →* Multiplicative (ZMod N), ∀ h : H, ψ h.1 = φ h := by
  classical
  have : ∀ k : ℕ, ∀ (H : Subgroup A), Nat.card A - Nat.card H ≤ k →
      ∀ (φ : H →* Multiplicative (ZMod N)),
        ∃ ψ : A →* Multiplicative (ZMod N), ∀ h : H, ψ h.1 = φ h := by
    intro k
    induction k with
    | zero =>
      intro H hle φ
      have hcard_le : Nat.card H ≤ Nat.card A :=
        Nat.card_le_card_of_injective _ H.subtype_injective
      have hcard_eq : Nat.card H = Nat.card A := by omega
      have hH_top : H = ⊤ := Subgroup.eq_top_of_card_eq H (by rw [hcard_eq])
      refine ⟨φ.comp (MonoidHom.codRestrict (MonoidHom.id A) H fun a =>
        hH_top ▸ Subgroup.mem_top a), fun h => rfl⟩
    | succ k ih =>
      intro H hle φ
      by_cases hH_top : H = ⊤
      · refine ⟨φ.comp (MonoidHom.codRestrict (MonoidHom.id A) H fun a =>
            hH_top ▸ Subgroup.mem_top a), fun h => rfl⟩
      · have hex : ∃ g : A, g ∉ H := by
          by_contra hall; push Not at hall
          exact hH_top (eq_top_iff.mpr fun g _ => hall g)
        obtain ⟨g, hg⟩ := hex
        obtain ⟨φ', hφ'⟩ := extend_char_one_step hN hN_exp H φ g
        have hlt : Nat.card H < Nat.card (H ⊔ Subgroup.zpowers g : Subgroup A) := by
          have := Fintype.ofFinite A
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
            Fintype.card_subtype]
          refine Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, fun heq => ?_⟩)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Subgroup.mem_sup_left (Finset.mem_filter.mp hx).2⟩
          · have hg_mem : g ∈ Finset.univ.filter (fun x => x ∈ H ⊔ Subgroup.zpowers g) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Subgroup.mem_sup_right (Subgroup.mem_zpowers g)⟩
            rw [← heq] at hg_mem
            exact hg (Finset.mem_filter.mp hg_mem).2
        obtain ⟨ψ, hψ⟩ := ih (H ⊔ Subgroup.zpowers g) (by omega) φ'
        exact ⟨ψ, fun h => (hψ ⟨h.1, Subgroup.mem_sup_left h.2⟩).trans (hφ' h)⟩
  exact this (Nat.card A - Nat.card H) H le_rfl φ

/-- Point separation for `A →* Multiplicative (ZMod (Nat.card A))` on any finite abelian group. -/
theorem exists_char_ne_one {A : Type*} [CommGroup A] [Finite A] {a : A} (ha : a ≠ 1) :
    ∃ ψ : A →* Multiplicative (ZMod (Nat.card A)), ψ a ≠ 1 := by
  classical
  let N := Nat.card A
  have hN_pos : 0 < N := Nat.card_pos
  have : NeZero N := ⟨Nat.ne_of_gt hN_pos⟩
  have hN_exp : ∀ x : A, x ^ N = 1 := fun x => by
    have := Fintype.ofFinite A
    simp [N, Nat.card_eq_fintype_card]
  let d := orderOf a
  have hd_pos : 0 < d := orderOf_pos a
  have hd_gt1 : 1 < d := by
    by_contra hle; have hd1 : d = 1 := by omega
    exact ha (orderOf_eq_one_iff.mp hd1)
  have hd_dvd : d ∣ N := orderOf_dvd_natCard a
  let r : ZMod N := ((N / d : ℕ) : ZMod N)
  have hr_ne : r ≠ 0 := by
    intro hr0
    have h1 : N ∣ N / d := (ZMod.natCast_eq_zero_iff (N / d) N).mp hr0
    have hlt : N / d < N := Nat.div_lt_self hN_pos hd_gt1
    have h0 : N / d = 0 := Nat.eq_zero_of_dvd_of_lt h1 hlt
    have hpos : 0 < N / d := Nat.div_pos (Nat.le_of_dvd hN_pos hd_dvd) hd_pos
    omega
  have hpow_d : (ofAdd r) ^ (d : ℤ) = 1 := by
    apply toAdd.injective
    rw [zpow_natCast, toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul]
    change (d : ZMod N) * ((N / d : ℕ) : ZMod N) = 0
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hd_dvd, ZMod.natCast_self]
  let H : Subgroup A := Subgroup.zpowers a
  have hwd : ∀ t₁ t₂ : ℤ, a ^ t₁ = a ^ t₂ → (ofAdd r) ^ t₁ = (ofAdd r) ^ t₂ := by
    intro t₁ t₂ heq
    have h1 : a ^ (t₁ - t₂) = 1 := by rw [zpow_sub, heq, mul_inv_cancel]
    have hdvd : (d : ℤ) ∣ (t₁ - t₂) := orderOf_dvd_iff_zpow_eq_one.mpr h1
    obtain ⟨k, hk⟩ := hdvd
    have ht : t₁ = (d : ℤ) * k + t₂ := by linarith
    rw [ht, zpow_add, zpow_mul, hpow_d, one_zpow, one_mul]
  let φ₀ : H →* Multiplicative (ZMod N) :=
    { toFun := fun x => (ofAdd r) ^ (Classical.choose (Subgroup.mem_zpowers_iff.mp x.2))
      map_one' := by
        let t := Classical.choose (Subgroup.mem_zpowers_iff.mp (1 : H).2)
        have ht : a ^ t = 1 := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (1 : H).2)
        exact (hwd t 0 (by simpa using ht)).trans (zpow_zero _)
      map_mul' := fun x y => by
        let tx := Classical.choose (Subgroup.mem_zpowers_iff.mp x.2)
        have htx : a ^ tx = x.1 := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp x.2)
        let ty := Classical.choose (Subgroup.mem_zpowers_iff.mp y.2)
        have hty : a ^ ty = y.1 := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp y.2)
        let txy := Classical.choose (Subgroup.mem_zpowers_iff.mp (x * y).2)
        have htxy : a ^ txy = (x * y).1 :=
          Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (x * y).2)
        have heq : a ^ txy = a ^ (tx + ty) := by
          rw [htxy, Subgroup.coe_mul, ← htx, ← hty, zpow_add]
        exact (hwd txy (tx + ty) heq).trans (zpow_add _ tx ty) }
  obtain ⟨ψ, hψ⟩ := extend_char_to_top hN_pos hN_exp H φ₀
  refine ⟨ψ, ?_⟩
  rw [hψ ⟨a, Subgroup.mem_zpowers a⟩]
  let t := Classical.choose (Subgroup.mem_zpowers_iff.mp (Subgroup.mem_zpowers a))
  have ht : a ^ t = a :=
    Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (Subgroup.mem_zpowers a))
  have h1 : φ₀ ⟨a, Subgroup.mem_zpowers a⟩ = ofAdd r :=
    (hwd t 1 (by simpa using ht)).trans (zpow_one _)
  rw [h1]
  intro h
  exact hr_ne (by simpa using congrArg toAdd h)

/-- Finite abelian Fourier lower bound: if every character sum of `f : Ω → A` is real and
nonnegative, then `|Ω| ≤ |A| * #{ω | f ω = 1}`. -/
theorem card_le_mul_card_zeros_of_nonneg_fourier {A Ω : Type*} [CommGroup A] [Finite A]
    [DecidableEq A] [Fintype Ω] (f : Ω → A)
    (hpos : ∀ ψ : A →* Multiplicative (ZMod (Nat.card A)),
      IsNonnegReal (∑ ω : Ω, zmodCharC (Nat.card A) Nat.card_pos.ne' (ψ (f ω)))) :
    Fintype.card Ω ≤ Nat.card A * (Finset.univ.filter fun ω : Ω => f ω = 1).card := by
  classical
  let N := Nat.card A
  have hN : N ≠ 0 := Nat.card_pos.ne'
  have : NeZero N := ⟨hN⟩
  have := Fintype.ofFinite A
  let DualA := A →* Multiplicative (ZMod N)
  have : Finite DualA :=
    Finite.of_injective (fun ψ : DualA => (ψ : A → Multiplicative (ZMod N)))
      DFunLike.coe_injective
  have := Fintype.ofFinite DualA
  have h_orth : ∀ a : A,
      (∑ ψ : DualA, zmodCharC N hN (ψ a)) =
        if a = 1 then (Fintype.card DualA : ℂ) else 0 := by
    intro a
    split_ifs with ha
    · subst ha; simp
    · obtain ⟨ψ₀, hψ₀⟩ := exists_char_ne_one ha
      have hne : zmodCharC N hN (ψ₀ a) ≠ 1 :=
        fun h => hψ₀ ((zmodCharC_eq_one_iff N hN _).mp h)
      have hshift : zmodCharC N hN (ψ₀ a) * (∑ ψ : DualA, zmodCharC N hN (ψ a)) =
          ∑ ψ : DualA, zmodCharC N hN (ψ a) := by
        rw [Finset.mul_sum]
        calc ∑ ψ : DualA, zmodCharC N hN (ψ₀ a) * zmodCharC N hN (ψ a)
            = ∑ ψ : DualA, zmodCharC N hN ((ψ₀ * ψ) a) :=
                Finset.sum_congr rfl fun ψ _ => by rw [MonoidHom.mul_apply, map_mul]
          _ = ∑ ψ : DualA, zmodCharC N hN (ψ a) :=
                Fintype.sum_equiv (Equiv.mulLeft ψ₀) _ _ fun _ => rfl
      have hzero :
          (zmodCharC N hN (ψ₀ a) - 1) * (∑ ψ : DualA, zmodCharC N hN (ψ a)) = 0 := by
        linear_combination hshift
      exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)
  have hcard_dual : Fintype.card DualA = N := by
    have h1 : (∑ a : A, ∑ ψ : DualA, zmodCharC N hN (ψ a)) = (Fintype.card DualA : ℂ) := by
      simp [h_orth]
    have h2 : (∑ ψ : DualA, ∑ a : A, zmodCharC N hN (ψ a)) = (Fintype.card A : ℂ) := by
      have hinner : ∀ ψ : DualA,
          (∑ a : A, zmodCharC N hN (ψ a)) =
            if ψ = 1 then (Fintype.card A : ℂ) else 0 := fun ψ => by
        rw [sum_zmodCharC_hom hN ψ]
        have : (∀ a : A, ψ a = 1) ↔ ψ = 1 :=
          ⟨fun h => DFunLike.ext _ _ h, fun h a => by rw [h]; rfl⟩
        simp [this]
      simp [hinner]
    rw [Finset.sum_comm] at h1
    have h3 : (Fintype.card DualA : ℂ) = (Fintype.card A : ℂ) := h1.symm.trans h2
    have h4 : Fintype.card DualA = Fintype.card A := Nat.cast_injective h3
    rw [h4, ← Nat.card_eq_fintype_card]
  have htotal : (∑ ψ : DualA, ∑ ω : Ω, zmodCharC N hN (ψ (f ω))) =
      ((N * (Finset.univ.filter fun ω : Ω => f ω = 1).card : ℕ) : ℂ) := by
    rw [Finset.sum_comm]
    simp_rw [h_orth, hcard_dual]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      Nat.cast_mul, mul_comm]
  have hsplit : (∑ ψ : DualA, ∑ ω : Ω, zmodCharC N hN (ψ (f ω))) =
      (Fintype.card Ω : ℂ) +
      ∑ ψ ∈ Finset.univ.erase (1 : DualA), ∑ ω : Ω, zmodCharC N hN (ψ (f ω)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : DualA))]
    have htriv : (∑ ω : Ω, zmodCharC N hN ((1 : DualA) (f ω))) = (Fintype.card Ω : ℂ) := by
      change ∑ _ : Ω, zmodCharC N hN 1 = (Fintype.card Ω : ℂ)
      simp
    rw [htriv]
  have hrem_nn : IsNonnegReal
      (∑ ψ ∈ Finset.univ.erase (1 : DualA), ∑ ω : Ω, zmodCharC N hN (ψ (f ω))) :=
    isNonnegReal_sum _ _ fun ψ _ => hpos ψ
  have hre : (Fintype.card Ω : ℝ) ≤
      ((N * (Finset.univ.filter fun ω : Ω => f ω = 1).card : ℕ) : ℝ) := by
    have h := congrArg Complex.re (htotal.symm.trans hsplit)
    simp only [Complex.natCast_re, Complex.add_re] at h
    linarith [hrem_nn.2]
  exact Nat.cast_le.mp hre

end AbelianFourier

/-! ### 2. The two elementary alternating-bicharacter averaging facts (§25.1) -/

section AveragingFacts

/-- **Averaging Fact 1 (§25.1):** for an alternating bicharacter `B` on a finite abelian group `L`
and a subgroup `J ≤ L` of index `1` or prime `p`, the sum of `B` over any two `J`-cosets is real
and nonnegative. -/
theorem isNonnegReal_sum_altBichar_cosets {p N : ℕ} [Fact p.Prime] (hN : N ≠ 0)
    {L : Type*} [CommGroup L] [Fintype L]
    (J : Subgroup L) [Fintype J] (hJ : Nat.card (L ⧸ J) = 1 ∨ Nat.card (L ⧸ J) = p)
    (B : L →* L →* Multiplicative (ZMod N)) (halt : ∀ x : L, B x x = 1)
    (u₀ v₀ : L) :
    IsNonnegReal (∑ u : J, ∑ v : J, zmodCharC N hN (B (u₀ * u.1) (v₀ * v.1))) := by
  classical
  have hp : p.Prime := Fact.out
  by_cases hu₀ : u₀ ∈ J
  · -- `u₀ ∈ J`: shift `u` by `u₀⁻¹`, then average `u ↦ B u (v₀ * v)` for each `v`.
    have hsum : (∑ u : J, ∑ v : J, zmodCharC N hN (B (u₀ * u.1) (v₀ * v.1))) =
        ∑ v : J, ∑ u : J, zmodCharC N hN (B u.1 (v₀ * v.1)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      exact Fintype.sum_equiv (Equiv.mulLeft (⟨u₀, hu₀⟩ : J)) _ _ fun u => rfl
    rw [hsum]
    refine isNonnegReal_sum _ _ fun v _ => ?_
    exact isNonnegReal_sum_zmodCharC_hom hN ((B.flip (v₀ * v.1)).comp J.subtype)
  · -- `u₀ ∉ J`: `L ⧸ J` has prime order `p`, so `mk' J u₀` generates `L ⧸ J`.
    have hcard_p : Nat.card (L ⧸ J) = p := by
      rcases hJ with h1 | hp'
      · exfalso
        have : Subsingleton (L ⧸ J) := (Nat.card_eq_one_iff_exists.mp h1).elim fun x hx =>
          ⟨fun a b => by rw [hx a, hx b]⟩
        exact hu₀ ((QuotientGroup.eq_one_iff u₀).mp (Subsingleton.elim _ _))
      · exact hp'
    have hmk_ne : QuotientGroup.mk' J u₀ ≠ 1 :=
      fun h => hu₀ ((QuotientGroup.eq_one_iff u₀).mp h)
    have hord : orderOf (QuotientGroup.mk' J u₀) = p := by
      have hdvd : orderOf (QuotientGroup.mk' J u₀) ∣ p :=
        hcard_p ▸ orderOf_dvd_natCard (QuotientGroup.mk' J u₀)
      rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
      · exact absurd (orderOf_eq_one_iff.mp h1) hmk_ne
      · exact hp'
    have hgen : Subgroup.zpowers (QuotientGroup.mk' J u₀) = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, hcard_p])
    have hv_mem : QuotientGroup.mk' J v₀ ∈ Subgroup.zpowers (QuotientGroup.mk' J u₀) :=
      hgen ▸ Subgroup.mem_top _
    obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hv_mem
    have hj₀ : v₀ * (u₀ ^ t)⁻¹ ∈ J := (QuotientGroup.eq_one_iff _).mp (by
      change QuotientGroup.mk' J (v₀ * (u₀ ^ t)⁻¹) = 1
      rw [map_mul, map_inv, map_zpow, ht, mul_inv_cancel])
    -- Shear `v ↦ v' = (u ^ t)⁻¹ * j₀ * v` inside `J`, preserving `B` via `B x (x ^ t) = 1`.
    have hinner : ∀ u : J,
        (∑ v : J, zmodCharC N hN (B (u₀ * u.1) (v₀ * v.1))) =
        ∑ v : J, zmodCharC N hN (B (u₀ * u.1) v.1) := fun u => by
      let c : J :=
        ⟨(u.1 ^ t)⁻¹ * (v₀ * (u₀ ^ t)⁻¹), mul_mem (inv_mem (zpow_mem u.2 t)) hj₀⟩
      refine Fintype.sum_equiv (Equiv.mulLeft c) _ _ fun v => ?_
      congr 1
      have hv_eq : v₀ * v.1 = (u₀ * u.1) ^ t * (c * v).1 := by
        change v₀ * v.1 = (u₀ * u.1) ^ t * ((u.1 ^ t)⁻¹ * (v₀ * (u₀ ^ t)⁻¹) * v.1)
        rw [mul_zpow]
        calc v₀ * v.1
            = (u₀ ^ t * (u₀ ^ t)⁻¹) * (u.1 ^ t * (u.1 ^ t)⁻¹) * (v₀ * v.1) := by
              rw [mul_inv_cancel, mul_inv_cancel, one_mul, one_mul]
          _ = u₀ ^ t * u.1 ^ t * ((u.1 ^ t)⁻¹ * (v₀ * (u₀ ^ t)⁻¹) * v.1) := by ac_rfl
      rw [hv_eq, map_mul, map_zpow, halt, one_zpow, one_mul]
      rfl
    simp_rw [hinner]
    refine isNonnegReal_sum _ _ fun u _ => ?_
    exact isNonnegReal_sum_zmodCharC_hom hN ((B (u₀ * u.1)).comp J.subtype)

/-- **Averaging Fact 2 (§25.1):** on `J × J`, the mean of `B(u, v) * η(u)^c * η(v)^d` is real
and nonnegative for any alternating bicharacter `B`, any single character `η`, and `c, d : ℤ`. -/
theorem isNonnegReal_sum_altBichar_twisted {N : ℕ} (hN : N ≠ 0)
    {J : Type*} [CommGroup J] [Fintype J]
    (B : J →* J →* Multiplicative (ZMod N)) (halt : ∀ x : J, B x x = 1)
    (η : J →* Multiplicative (ZMod N)) (c d : ℤ) :
    IsNonnegReal (∑ u : J, ∑ v : J, zmodCharC N hN (B u v * η u ^ c * η v ^ d)) := by
  classical
  have hskew : ∀ x y : J, B x y = (B y x)⁻¹ := fun x y => by
    have h := halt (x * y)
    rw [map_mul B, MonoidHom.mul_apply, map_mul (B x), map_mul (B y), halt, halt, one_mul,
      mul_one] at h
    exact eq_inv_of_mul_eq_one_left h
  have hbase : ∀ (B : J →* J →* Multiplicative (ZMod N)), (∀ x, B x x = 1) → ∀ c : ℤ,
      IsNonnegReal (∑ u : J, ∑ v : J, zmodCharC N hN (B u v * η u ^ c)) := by
    intro B _ c
    have hfactor : (∑ u : J, ∑ v : J, zmodCharC N hN (B u v * η u ^ c)) =
        (Fintype.card J : ℂ) *
        ∑ u : B.ker, zmodCharC N hN ((zpowGroupHom c).comp (η.comp B.ker.subtype) u) := by
      have hinner : ∀ u : J, (∑ v : J, zmodCharC N hN (B u v * η u ^ c)) =
          zmodCharC N hN (η u ^ c) *
            if u ∈ B.ker then (Fintype.card J : ℂ) else 0 := fun u => by
        have h1 : (∑ v : J, zmodCharC N hN (B u v * η u ^ c)) =
            zmodCharC N hN (η u ^ c) * ∑ v : J, zmodCharC N hN (B u v) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by rw [map_mul, mul_comm]
        rw [h1, sum_zmodCharC_hom hN (B u)]
        have hiff : (∀ v : J, B u v = 1) ↔ u ∈ B.ker :=
          ⟨fun h => DFunLike.ext _ _ h, fun h v => by
            rw [MonoidHom.mem_ker.mp h]; rfl⟩
        simp [hiff]
      simp_rw [hinner]
      rw [Finset.mul_sum]
      calc ∑ u : J,
            zmodCharC N hN (η u ^ c) * (if u ∈ B.ker then (Fintype.card J : ℂ) else 0)
          = ∑ u ∈ Finset.univ.filter (fun u : J => u ∈ B.ker),
              (Fintype.card J : ℂ) * zmodCharC N hN (η u ^ c) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun u _ => ?_
              split_ifs <;> ring
        _ = ∑ u : B.ker, (Fintype.card J : ℂ) *
              zmodCharC N hN ((zpowGroupHom c).comp (η.comp B.ker.subtype) u) := by
              refine Finset.sum_bij (fun u hu => ⟨u, (Finset.mem_filter.mp hu).2⟩)
                (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun u _ => ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩, rfl⟩)
                (fun _ _ => rfl)
    rw [hfactor]
    exact isNonnegReal_mul (isNonnegReal_natCast _)
      (isNonnegReal_sum_zmodCharC_hom hN ((zpowGroupHom c).comp (η.comp B.ker.subtype)))
  suffices hmain : ∀ k : ℕ, ∀ (B : J →* J →* Multiplicative (ZMod N)),
      (∀ x, B x x = 1) →
      ∀ c d : ℤ, c.natAbs + d.natAbs ≤ k →
        IsNonnegReal (∑ u : J, ∑ v : J, zmodCharC N hN (B u v * η u ^ c * η v ^ d)) by
    exact hmain (c.natAbs + d.natAbs) B halt c d le_rfl
  intro k
  induction k with
  | zero =>
    intro B hB c d hle
    have hc0 : c = 0 := by omega
    have hd0 : d = 0 := by omega
    subst hc0 hd0
    simp only [zpow_zero, mul_one]
    exact isNonnegReal_sum _ _ fun u _ => isNonnegReal_sum_zmodCharC_hom hN (B u)
  | succ k ih =>
    intro B hB c d hle
    by_cases hd0 : d = 0
    · subst hd0; simp only [zpow_zero, mul_one]; exact hbase B hB c
    by_cases hc0 : c = 0
    · subst hc0; simp only [zpow_zero, mul_one]
      have hswap : (∑ u : J, ∑ v : J, zmodCharC N hN (B u v * η v ^ d)) =
          ∑ u : J, ∑ v : J, zmodCharC N hN (B.flip u v * η u ^ d) := by
        rw [Finset.sum_comm]; rfl
      rw [hswap]
      exact hbase B.flip hB d
    -- Both `c ≠ 0` and `d ≠ 0`: Euclidean shear reducing `c.natAbs + d.natAbs`.
    by_cases hcd : c.natAbs ≤ d.natAbs
    · let t : ℤ := if 0 < c * d then -1 else 1
      have hdec : c.natAbs + (d + t * c).natAbs ≤ k := by
        dsimp only [t]
        split_ifs with hpos
        · have h1 : (c > 0 ∧ d > 0) ∨ (c < 0 ∧ d < 0) := mul_pos_iff.mp hpos
          rcases h1 with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;> omega
        · have hneg : c * d < 0 := lt_of_le_of_ne (not_lt.mp hpos) (mul_ne_zero hc0 hd0)
          have h1 : (c > 0 ∧ d < 0) ∨ (c < 0 ∧ d > 0) := mul_neg_iff.mp hneg
          rcases h1 with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;> omega
      have hshear : (∑ u : J, ∑ v : J, zmodCharC N hN (B u v * η u ^ c * η v ^ d)) =
          ∑ u : J, ∑ v : J, zmodCharC N hN (B u v * η u ^ c * η v ^ (d + t * c)) := by
        rw [Finset.sum_comm]
        calc ∑ v : J, ∑ u : J, zmodCharC N hN (B u v * η u ^ c * η v ^ d)
            = ∑ v : J, ∑ u : J,
                zmodCharC N hN (B (u * v ^ t) v * η (u * v ^ t) ^ c * η v ^ d) := by
                refine Finset.sum_congr rfl fun v _ => ?_
                exact (Fintype.sum_equiv (Equiv.mulRight (v ^ t)) _ _ fun _ => rfl).symm
          _ = ∑ v : J, ∑ u : J,
                zmodCharC N hN (B u v * η u ^ c * η v ^ (d + t * c)) := by
                refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
                congr 1
                rw [map_mul B, MonoidHom.mul_apply, map_zpow B, MonoidHom.zpow_apply, hB v,
                  one_zpow, mul_one, map_mul η, map_zpow η, mul_zpow, ← zpow_mul,
                  mul_assoc (B u v), mul_assoc (η u ^ c), ← zpow_add, add_comm (t * c) d,
                  ← mul_assoc]
          _ = ∑ u : J, ∑ v : J, zmodCharC N hN (B u v * η u ^ c * η v ^ (d + t * c)) :=
                Finset.sum_comm
      rw [hshear]
      exact ih B hB c (d + t * c) hdec
    · let t : ℤ := if 0 < c * d then -1 else 1
      have hdec : (c + t * d).natAbs + d.natAbs ≤ k := by
        dsimp only [t]
        split_ifs with hpos
        · have h1 : (c > 0 ∧ d > 0) ∨ (c < 0 ∧ d < 0) := mul_pos_iff.mp hpos
          rcases h1 with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;> omega
        · have hneg : c * d < 0 := lt_of_le_of_ne (not_lt.mp hpos) (mul_ne_zero hc0 hd0)
          have h1 : (c > 0 ∧ d < 0) ∨ (c < 0 ∧ d > 0) := mul_neg_iff.mp hneg
          rcases h1 with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;> omega
      have hshear : (∑ u : J, ∑ v : J, zmodCharC N hN (B u v * η u ^ c * η v ^ d)) =
          ∑ u : J, ∑ v : J, zmodCharC N hN (B u v * η u ^ (c + t * d) * η v ^ d) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        calc ∑ v : J, zmodCharC N hN (B u v * η u ^ c * η v ^ d)
            = ∑ v : J, zmodCharC N hN (B u (v * u ^ t) * η u ^ c * η (v * u ^ t) ^ d) :=
                (Fintype.sum_equiv (Equiv.mulRight (u ^ t)) _ _ fun _ => rfl).symm
          _ = ∑ v : J, zmodCharC N hN (B u v * η u ^ (c + t * d) * η v ^ d) := by
                refine Finset.sum_congr rfl fun v _ => ?_
                congr 1
                rw [map_mul (B u), map_zpow (B u), hB u, one_zpow, mul_one, map_mul η,
                  map_zpow η, mul_zpow, ← zpow_mul, mul_assoc (B u v),
                  mul_comm (η v ^ d), ← mul_assoc (η u ^ c), ← zpow_add, mul_assoc]
      rw [hshear]
      exact ih B hB (c + t * d) d hdec

end AveragingFacts

/-! ### 3. Section 25.1 main theorem: cyclic action quotient `[G : M] ≤ p` -/

section CyclicActionQuotient

/-- The action kernel `M = {g ∈ G | ∀ a ∈ A, ψ [a, g] = 1}` for a character `ψ` of `A`. -/
@[expose] def actionKerSubgroup {N : ℕ} {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (ψ : letI := derivedCommGroup h3
      commutator G →* Multiplicative (ZMod N)) : Subgroup G where
  carrier := {g : G | ∀ a : commutator G, ψ (pairOf a.1 g) = 1}
  mul_mem' := fun {g₁ g₂} h₁ h₂ a => by
    let := derivedCommGroup h3
    have hbr : pairOf a.1 (g₁ * g₂) = pairOf a.1 g₁ * pairOf a.1 g₂ :=
      Subtype.ext (bracket_mul_right h3 a.2 g₁ g₂)
    rw [hbr, map_mul, h₁ a, h₂ a, mul_one]
  one_mem' := fun a => by
    have hbr : pairOf a.1 1 = 1 := Subtype.ext (by simp [coe_pairOf])
    rw [hbr, map_one]
  inv_mem' := fun {g} hg a => by
    let := derivedCommGroup h3
    have hbr : pairOf a.1 g⁻¹ = (pairOf a.1 g)⁻¹ := Subtype.ext (by
      have h1 := bracket_mul_right h3 a.2 g g⁻¹
      rw [mul_inv_cancel, commutatorElement_one_right] at h1
      exact eq_inv_of_mul_eq_one_right h1.symm)
    rw [hbr, map_inv, hg a, inv_one]

/-- Helper: `g ^ (∑ i ∈ s, f i) = ∏ i ∈ s, g ^ f i` in any commutative group. -/
private theorem zpow_sum_aux {A ι : Type*} [CommGroup A] (g : A) (s : Finset ι) (f : ι → ℤ) :
    g ^ (∑ i ∈ s, f i) = ∏ i ∈ s, g ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add, ih]

/-- **Section 25.1 active-block untwisting:** on a finite abelian `p`-group `V` with index-`p`
subgroup `J` and coset generator `sV`, any balanced product of active nonunit blocks (ordered by
divisibility of their alternating bicharacters `B k`) is real and nonnegative. -/
private theorem isNonnegReal_sum_active_pairs {p N q : ℕ} [Fact p.Prime] (hN : N ≠ 0)
    {V : Type*} [CommGroup V] [Fintype V] (hVP : IsPGroup p V)
    (J : Subgroup V) [Fintype J] (hJ_idx : Nat.card (V ⧸ J) = p)
    (sV : V) (ηJ : J →* Multiplicative (ZMod N)) (hηJ_pow : ∀ j : J, ηJ j ^ p = 1)
    (ActSet : Finset (Fin q)) (au av : Fin q → Fin p) (cu cv : Fin q → ℤ)
    (B : Fin q → V →* V →* Multiplicative (ZMod N))
    (hBalt : ∀ k ∈ ActSet, ∀ v : V, B k v v = 1)
    (hBpow : ∀ k₁ ∈ ActSet, ∀ k₂ ∈ ActSet, k₁ ≤ k₂ →
      ∃ r : ℤ, ∀ x y : V, B k₁ x y ^ r = B k₂ x y)
    (hact : ∀ k ∈ ActSet, ¬ ((p : ℤ) ∣ cu k ∧ (p : ℤ) ∣ cv k))
    (hbal :
      (p : ℤ) ∣ ∑ k ∈ ActSet, (((au k).val : ℤ) * cu k + ((av k).val : ℤ) * cv k)) :
    IsNonnegReal (∏ k ∈ ActSet, ∑ u : J, ∑ v : J,
      zmodCharC N hN (B k (sV ^ (au k).val * u.1) (sV ^ (av k).val * v.1) *
        ηJ u ^ cu k * ηJ v ^ cv k)) := by
  classical
  have hp : p.Prime := Fact.out
  let eC := zmodCharC N hN
  have hηJ_dvd : ∀ (j : J) (t : ℤ), (p : ℤ) ∣ t → ηJ j ^ t = 1 := by
    rintro j t ⟨r, hr⟩
    rw [hr, zpow_mul, zpow_natCast, hηJ_pow j, one_zpow]
  by_cases hAct_empty : ActSet = ∅
  · rw [hAct_empty, Finset.prod_empty]; simpa using isNonnegReal_natCast 1
  have hAct_ne : ActSet.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAct_empty
  let NV : ℕ := Nat.card V
  have hNV_pow : ∀ v : V, v ^ (NV : ℤ) = 1 := fun v => by
    rw [zpow_natCast]; simp [NV, Nat.card_eq_fintype_card]
  let S_act : ℤ := ∑ k ∈ ActSet, (((au k).val : ℤ) * cu k + ((av k).val : ℤ) * cv k)
  -- Balance `cu, cv` modulo `NV` by adjusting one active coordinate by a multiple of `p`.
  have hex_bal : ∃ (cu' cv' : Fin q → ℤ),
      (∀ k, (p : ℤ) ∣ cu' k - cu k) ∧ (∀ k, (p : ℤ) ∣ cv' k - cv k) ∧
      (NV : ℤ) ∣
        ∑ k ∈ ActSet, (((au k).val : ℤ) * cu' k + ((av k).val : ℤ) * cv' k) := by
    by_cases hall0 : ∀ k ∈ ActSet, (au k).val = 0 ∧ (av k).val = 0
    · refine ⟨cu, cv, fun _ => by simp, fun _ => by simp, ?_⟩
      have h0 : (∑ k ∈ ActSet, (((au k).val : ℤ) * cu k + ((av k).val : ℤ) * cv k)) = 0 :=
        Finset.sum_eq_zero fun k hk => by simp [(hall0 k hk).1, (hall0 k hk).2]
      rw [h0]; exact dvd_zero _
    · push Not at hall0
      obtain ⟨k₀, hk₀, hne⟩ := hall0
      have hinv_of_pos : ∀ a : Fin p, 0 < a.val →
          ∃ b : ℤ, (NV : ℤ) ∣ (a.val : ℤ) * b - 1 := by
        intro a ha_pos
        obtain ⟨e, he⟩ := IsPGroup.iff_card.mp hVP
        have hndvd : ¬ p ∣ a.val := Nat.not_dvd_of_pos_of_lt ha_pos a.2
        have hcop_nat : Nat.Coprime a.val NV := by
          change Nat.Coprime a.val (Nat.card V)
          rw [he]
          exact ((hp.coprime_iff_not_dvd).mpr hndvd).symm.pow_right e
        obtain ⟨b, c_inv, hbc⟩ := Nat.isCoprime_iff_coprime.mpr hcop_nat
        exact ⟨b, -c_inv, by linarith⟩
      by_cases hau0 : (au k₀).val = 0
      · obtain ⟨b, hinv⟩ := hinv_of_pos (av k₀) (Nat.pos_of_ne_zero (hne hau0))
        refine ⟨cu, Function.update cv k₀ (cv k₀ - b * S_act),
          fun _ => by simp, fun k => ?_, ?_⟩
        · by_cases hk : k = k₀
          · subst hk; simp only [Function.update_self, sub_sub_cancel_left]
            exact dvd_neg.mpr (dvd_mul_of_dvd_right hbal b)
          · simp [Function.update_of_ne hk]
        · have hdiff : (∑ k ∈ ActSet, (((au k).val : ℤ) * cu k +
              ((av k).val : ℤ) * Function.update cv k₀ (cv k₀ - b * S_act) k)) =
              S_act + ((av k₀).val : ℤ) * (-(b * S_act)) := by
            rw [← Finset.add_sum_erase ActSet _ hk₀]
            have hrest : (∑ k ∈ ActSet.erase k₀, (((au k).val : ℤ) * cu k +
                ((av k).val : ℤ) * Function.update cv k₀ (cv k₀ - b * S_act) k)) =
              ∑ k ∈ ActSet.erase k₀,
                (((au k).val : ℤ) * cu k + ((av k).val : ℤ) * cv k) :=
              Finset.sum_congr rfl fun k hk => by
                rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
            have hS : S_act = (((au k₀).val : ℤ) * cu k₀ + ((av k₀).val : ℤ) * cv k₀) +
                ∑ k ∈ ActSet.erase k₀,
                  (((au k).val : ℤ) * cu k + ((av k).val : ℤ) * cv k) :=
              (Finset.add_sum_erase ActSet _ hk₀).symm
            rw [hrest, Function.update_self]; linarith
          rw [hdiff, show S_act + ((av k₀).val : ℤ) * (-(b * S_act)) =
            (((av k₀).val : ℤ) * b - 1) * (-S_act) by ring]
          exact dvd_mul_of_dvd_left hinv _
      · obtain ⟨b, hinv⟩ := hinv_of_pos (au k₀) (Nat.pos_of_ne_zero hau0)
        refine ⟨Function.update cu k₀ (cu k₀ - b * S_act), cv,
          fun k => ?_, fun _ => by simp, ?_⟩
        · by_cases hk : k = k₀
          · subst hk; simp only [Function.update_self, sub_sub_cancel_left]
            exact dvd_neg.mpr (dvd_mul_of_dvd_right hbal b)
          · simp [Function.update_of_ne hk]
        · have hdiff : (∑ k ∈ ActSet, (((au k).val : ℤ) *
              Function.update cu k₀ (cu k₀ - b * S_act) k + ((av k).val : ℤ) * cv k)) =
              S_act + ((au k₀).val : ℤ) * (-(b * S_act)) := by
            rw [← Finset.add_sum_erase ActSet _ hk₀]
            have hrest : (∑ k ∈ ActSet.erase k₀, (((au k).val : ℤ) *
                Function.update cu k₀ (cu k₀ - b * S_act) k + ((av k).val : ℤ) * cv k)) =
              ∑ k ∈ ActSet.erase k₀,
                (((au k).val : ℤ) * cu k + ((av k).val : ℤ) * cv k) :=
              Finset.sum_congr rfl fun k hk => by
                rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
            have hS : S_act = (((au k₀).val : ℤ) * cu k₀ + ((av k₀).val : ℤ) * cv k₀) +
                ∑ k ∈ ActSet.erase k₀,
                  (((au k).val : ℤ) * cu k + ((av k).val : ℤ) * cv k) :=
              (Finset.add_sum_erase ActSet _ hk₀).symm
            rw [hrest, Function.update_self]; linarith
          rw [hdiff, show S_act + ((au k₀).val : ℤ) * (-(b * S_act)) =
            (((au k₀).val : ℤ) * b - 1) * (-S_act) by ring]
          exact dvd_mul_of_dvd_left hinv _
  obtain ⟨cu', cv', hcu'_mod, hcv'_mod, hbal'⟩ := hex_bal
  have hη_cu' : ∀ k (j : J), ηJ j ^ cu' k = ηJ j ^ cu k := fun k j => by
    have h1 := hηJ_dvd j _ (hcu'_mod k); rw [zpow_sub, mul_inv_eq_one] at h1; exact h1
  have hη_cv' : ∀ k (j : J), ηJ j ^ cv' k = ηJ j ^ cv k := fun k j => by
    have h1 := hηJ_dvd j _ (hcv'_mod k); rw [zpow_sub, mul_inv_eq_one] at h1; exact h1
  let k_max : Fin q := ActSet.max' hAct_ne
  have hk_max_mem : k_max ∈ ActSet := Finset.max'_mem ActSet hAct_ne
  let term : Fin q → ℂ := fun k => ∑ u : J, ∑ v : J,
    eC (B k (sV ^ (au k).val * u.1) (sV ^ (av k).val * v.1) * ηJ u ^ cu k * ηJ v ^ cv k)
  change IsNonnegReal (∏ k ∈ ActSet, term k)
  by_cases hmax_zero : term k_max = 0
  · rw [Finset.prod_eq_zero hk_max_mem hmax_zero]; exact isNonnegReal_zero
  let BF := B k_max
  have hBF_alt : ∀ x : V, BF x x = 1 := hBalt k_max hk_max_mem
  have hBF_skew : ∀ x y : V, BF x y = (BF y x)⁻¹ := fun x y => by
    have h := hBF_alt (x * y)
    rw [map_mul BF, MonoidHom.mul_apply, map_mul (BF x), map_mul (BF y), hBF_alt, hBF_alt,
      one_mul, mul_one] at h
    exact eq_inv_of_mul_eq_one_left h
  have hex_HV : ∃ HV : V, ∀ j : J, BF HV j.1 = ηJ j := by
    have hmax_ne : (∑ u : J, ∑ v : J,
        eC (BF (sV ^ (au k_max).val * u.1) (sV ^ (av k_max).val * v.1) *
          ηJ u ^ cu' k_max * ηJ v ^ cv' k_max)) ≠ 0 := by
      simpa only [term, hη_cu', hη_cv'] using hmax_zero
    have hact' : ¬ (p : ℤ) ∣ cv' k_max ∨ ¬ (p : ℤ) ∣ cu' k_max := by
      by_contra hall; push Not at hall
      apply hact k_max hk_max_mem
      exact ⟨by simpa using dvd_sub hall.2 (hcu'_mod k_max),
        by simpa using dvd_sub hall.1 (hcv'_mod k_max)⟩
    rcases hact' with hdv | hdu
    · have hex_u : ∃ u : J, (∑ v : J,
          eC (BF (sV ^ (au k_max).val * u.1) (sV ^ (av k_max).val * v.1) *
            ηJ u ^ cu' k_max * ηJ v ^ cv' k_max)) ≠ 0 := by
        by_contra hall; push Not at hall; exact hmax_ne (Finset.sum_eq_zero fun u _ => hall u)
      obtain ⟨u, hu⟩ := hex_u
      let uV : V := sV ^ (au k_max).val * u.1
      let φv : J →* Multiplicative (ZMod N) :=
        ((BF uV).comp J.subtype) * ((zpowGroupHom (cv' k_max)).comp ηJ)
      have hφv_ne : (∑ v : J, eC (φv v)) ≠ 0 := by
        intro h0; apply hu
        have hpull : (∑ v : J, eC (BF uV (sV ^ (av k_max).val * v.1) *
              ηJ u ^ cu' k_max * ηJ v ^ cv' k_max)) =
            eC (BF uV (sV ^ (av k_max).val) * ηJ u ^ cu' k_max) * ∑ v : J, eC (φv v) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← map_mul]; congr 1
          change BF uV (sV ^ (av k_max).val * v.1) * _ * _ = _ * (BF uV v.1 * ηJ v ^ cv' k_max)
          rw [map_mul (BF uV)]; ac_rfl
        rw [hpull, h0, mul_zero]
      have hφv_triv : ∀ v : J, BF uV v.1 * ηJ v ^ cv' k_max = 1 := by
        by_contra hnot
        have hnot' : ¬ ∀ v : J, φv v = 1 := hnot
        have hs := sum_zmodCharC_hom hN φv
        rw [ite_eq_right hnot'] at hs
        exact hφv_ne hs
      obtain ⟨r1, r2, hr⟩ :=
        (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr hdv
      refine ⟨uV ^ (-r2), fun v => ?_⟩
      have h1 := congrArg (· ^ (-r2)) (hφv_triv v)
      rw [mul_zpow, one_zpow, ← zpow_mul, ← MonoidHom.zpow_apply (BF uV) (-r2) v.1,
        ← map_zpow BF uV (-r2)] at h1
      have h2 : ηJ v ^ (cv' k_max * (-r2)) = (ηJ v)⁻¹ := by
        have hexp : cv' k_max * (-r2) = -1 + r1 * (p : ℤ) := by linarith
        rw [hexp, zpow_add, zpow_neg_one, mul_comm r1 (p : ℤ), zpow_mul, zpow_natCast,
          hηJ_pow v, one_zpow, mul_one]
      rw [h2] at h1; exact mul_inv_eq_one.mp h1
    · rw [Finset.sum_comm] at hmax_ne
      have hex_v : ∃ v : J, (∑ u : J,
          eC (BF (sV ^ (au k_max).val * u.1) (sV ^ (av k_max).val * v.1) *
            ηJ u ^ cu' k_max * ηJ v ^ cv' k_max)) ≠ 0 := by
        by_contra hall; push Not at hall; exact hmax_ne (Finset.sum_eq_zero fun v _ => hall v)
      obtain ⟨v, hv⟩ := hex_v
      let vV : V := sV ^ (av k_max).val * v.1
      let φu : J →* Multiplicative (ZMod N) :=
        ((BF.flip vV).comp J.subtype) * ((zpowGroupHom (cu' k_max)).comp ηJ)
      have hφu_ne : (∑ u : J, eC (φu u)) ≠ 0 := by
        intro h0; apply hv
        have hpull : (∑ u : J, eC (BF (sV ^ (au k_max).val * u.1) vV *
              ηJ u ^ cu' k_max * ηJ v ^ cv' k_max)) =
            eC (BF (sV ^ (au k_max).val) vV * ηJ v ^ cv' k_max) * ∑ u : J, eC (φu u) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← map_mul]; congr 1
          change BF (sV ^ (au k_max).val * u.1) vV * _ * _ = _ * (BF u.1 vV * ηJ u ^ cu' k_max)
          rw [map_mul BF, MonoidHom.mul_apply]; ac_rfl
        rw [hpull, h0, mul_zero]
      have hφu_triv : ∀ u : J, BF u.1 vV * ηJ u ^ cu' k_max = 1 := by
        by_contra hnot
        have hnot' : ¬ ∀ u : J, φu u = 1 := hnot
        have hs := sum_zmodCharC_hom hN φu
        rw [ite_eq_right hnot'] at hs
        exact hφu_ne hs
      obtain ⟨r1, r2, hr⟩ :=
        (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr hdu
      refine ⟨vV ^ r2, fun u => ?_⟩
      have h1 : BF vV u.1 = ηJ u ^ cu' k_max := by
        have h := hφu_triv u; rw [hBF_skew u.1 vV] at h; exact inv_mul_eq_one.mp h
      have h2 := congrArg (· ^ r2) h1
      rw [← MonoidHom.zpow_apply (BF vV) r2 u.1, ← map_zpow BF vV r2, ← zpow_mul] at h2
      have hexp : cu' k_max * r2 = 1 + (-r1) * (p : ℤ) := by linarith
      rw [h2, hexp, zpow_add, zpow_one, mul_comm (-r1) (p : ℤ), zpow_mul, zpow_natCast,
        hηJ_pow u, one_zpow, mul_one]
  obtain ⟨HV, hHV⟩ := hex_HV
  let θ : V →* Multiplicative (ZMod N) := BF HV
  have hθ_bal : (∏ k ∈ ActSet,
      eC (θ sV ^ (((au k).val : ℤ) * cu' k + ((av k).val : ℤ) * cv' k))) = 1 := by
    rw [← map_prod, ← zpow_sum_aux]
    obtain ⟨t, ht⟩ := hbal'
    rw [ht, zpow_mul, ← map_zpow θ, hNV_pow sV, map_one, one_zpow, map_one]
  have hrew : (∏ k ∈ ActSet, term k) = ∏ k ∈ ActSet,
      eC (θ sV ^ (((au k).val : ℤ) * cu' k + ((av k).val : ℤ) * cv' k)) * term k := by
    rw [Finset.prod_mul_distrib, hθ_bal, one_mul]
  rw [hrew]
  refine isNonnegReal_prod _ _ fun k hk => ?_
  obtain ⟨rk, hrk⟩ := hBpow k hk k_max hk_max_mem (Finset.le_max' ActSet k hk)
  have hBk_alt : ∀ x : V, B k x x = 1 := hBalt k hk
  have hBk_skew : ∀ x y : V, B k x y = (B k y x)⁻¹ := fun x y => by
    have h := hBk_alt (x * y)
    rw [map_mul (B k), MonoidHom.mul_apply, map_mul (B k x), map_mul (B k y), hBk_alt, hBk_alt,
      one_mul, mul_one] at h
    exact eq_inv_of_mul_eq_one_left h
  let hkV : V := HV ^ rk
  have hBk_hkV : ∀ y : V, B k hkV y = θ y := fun y => by
    change B k (HV ^ rk) y = BF HV y
    rw [map_zpow (B k), MonoidHom.zpow_apply, hrk HV y]
  have huntwist : ∀ (x y : V) (c1 d1 : ℤ),
      B k (x * hkV ^ d1) (y * hkV ^ (-c1)) = B k x y * θ x ^ c1 * θ y ^ d1 := fun x y c1 d1 => by
    rw [map_mul (B k), MonoidHom.mul_apply, map_mul (B k x), map_mul (B k (hkV ^ d1)),
      map_zpow (B k) hkV d1, MonoidHom.zpow_apply, MonoidHom.zpow_apply,
      map_zpow (B k x) hkV (-c1), map_zpow (B k hkV) hkV (-c1), hBk_alt hkV, one_zpow, one_zpow,
      mul_one, hBk_skew x hkV, hBk_hkV x, hBk_hkV y, inv_zpow, zpow_neg, inv_inv]
  have hshift_eq : eC (θ sV ^ (((au k).val : ℤ) * cu' k + ((av k).val : ℤ) * cv' k)) * term k =
      ∑ u : J, ∑ v : J,
        eC (B k ((sV ^ (au k).val * hkV ^ cv' k) * u.1)
          ((sV ^ (av k).val * hkV ^ (-cu' k)) * v.1)) := by
    dsimp only [term]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← map_mul]; congr 1
    rw [← hη_cu' k u, ← hη_cv' k v, ← hHV u, ← hHV v]
    have h1 : (sV ^ (au k).val * hkV ^ cv' k) * u.1 = (sV ^ (au k).val * u.1) * hkV ^ cv' k := by
      ac_rfl
    have h2 : (sV ^ (av k).val * hkV ^ (-cu' k)) * v.1 =
        (sV ^ (av k).val * v.1) * hkV ^ (-cu' k) := by ac_rfl
    rw [h1, h2, huntwist (sV ^ (au k).val * u.1) (sV ^ (av k).val * v.1) (cu' k) (cv' k)]
    change θ sV ^ (((au k).val : ℤ) * cu' k + ((av k).val : ℤ) * cv' k) *
        (B k (sV ^ (au k).val * u.1) (sV ^ (av k).val * v.1) *
          θ u.1 ^ cu' k * θ v.1 ^ cv' k) =
      B k (sV ^ (au k).val * u.1) (sV ^ (av k).val * v.1) *
        θ (sV ^ (au k).val * u.1) ^ cu' k * θ (sV ^ (av k).val * v.1) ^ cv' k
    apply toAdd.injective
    simp only [map_mul θ, map_pow θ, mul_zpow, toAdd_mul, toAdd_zpow, toAdd_pow,
      zsmul_eq_mul, nsmul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    ring
  rw [hshift_eq]
  exact isNonnegReal_sum_altBichar_cosets (p := p) hN J (Or.inr hJ_idx) (B k) hBk_alt _ _

private def splitFinPairs {α : Type*} {m q : ℕ} (hq : 2 * q ≤ m) :
    (Fin m → α) ≃ (Fin q → α × α) × ({i : Fin m // 2 * q ≤ i.val} → α) where
  toFun y :=
    (fun k => (y ⟨2 * k.val, by omega⟩, y ⟨2 * k.val + 1, by omega⟩), fun i => y i.1)
  invFun p i :=
    if h : i.val < 2 * q then
      if i.val % 2 = 0 then (p.1 ⟨i.val / 2, by omega⟩).1
      else (p.1 ⟨i.val / 2, by omega⟩).2
    else p.2 ⟨i, by omega⟩
  left_inv y := funext fun i => by
    dsimp only
    by_cases h : i.val < 2 * q
    · rw [dite_eq_left h]
      by_cases hev : i.val % 2 = 0
      · rw [ite_eq_left hev]; exact congrArg y (Fin.ext (by dsimp only; omega))
      · rw [ite_eq_right hev]; exact congrArg y (Fin.ext (by dsimp only; omega))
    · rw [dite_eq_right h]
  right_inv := fun ⟨pr, sp⟩ => Prod.ext (funext fun k => Prod.ext (by
    dsimp only
    have h1 : 2 * k.val < 2 * q := by omega
    have h2 : (2 * k.val) % 2 = 0 := by omega
    rw [dite_eq_left h1, ite_eq_left h2]
    exact congrArg (fun k' => (pr k').1) (Fin.ext (by dsimp only; omega))) (by
    dsimp only
    have h1 : 2 * k.val + 1 < 2 * q := by omega
    have h2 : ¬ ((2 * k.val + 1) % 2 = 0) := by omega
    rw [dite_eq_left h1, ite_eq_right h2]
    exact congrArg (fun k' => (pr k').2) (Fin.ext (by dsimp only; omega)))) (funext fun i => by
    dsimp only
    have h1 : ¬ (i.1.val < 2 * q) := by have := i.2; omega
    rw [dite_eq_right h1])

private theorem prod_finm_split {M : Type*} [CommMonoid M] {m q : ℕ} (hq : 2 * q ≤ m)
    (f : Fin m → M) :
    (∏ t : Fin m, f t) =
      (∏ k : Fin q, f ⟨2 * k.val, by omega⟩ * f ⟨2 * k.val + 1, by omega⟩) *
      (∏ i : {i : Fin m // 2 * q ≤ i.val}, f i.1) := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : Fin m => t.val < 2 * q)]
  congr 1
  · rw [Finset.prod_mul_distrib]
    rw [← Finset.prod_filter_mul_prod_filter_not
      (Finset.univ.filter (fun t : Fin m => t.val < 2 * q))
      (fun t : Fin m => t.val % 2 = 0)]
    congr 1
    · refine Finset.prod_bij (fun t ht => ⟨t.val / 2, by
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun t₁ ht₁ t₂ ht₂ heq => Fin.ext (by
          have h1 := (Finset.mem_filter.mp ht₁).2
          have h2 := (Finset.mem_filter.mp ht₂).2
          have hq' := congrArg Fin.val heq; dsimp at hq'; omega))
        (fun k _ => ⟨⟨2 * k.val, by omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩)
        (fun t ht => congrArg f (Fin.ext (by
          have h1 := (Finset.mem_filter.mp ht).2; dsimp; omega)))
    · refine Finset.prod_bij (fun t ht => ⟨t.val / 2, by
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun t₁ ht₁ t₂ ht₂ heq => Fin.ext (by
          have h1 := (Finset.mem_filter.mp ht₁).2
          have h2 := (Finset.mem_filter.mp ht₂).2
          have hq' := congrArg Fin.val heq; dsimp at hq'; omega))
        (fun k _ => ⟨⟨2 * k.val + 1, by omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩)
        (fun t ht => congrArg f (Fin.ext (by
          have h1 := (Finset.mem_filter.mp ht).2; dsimp; omega)))
  · refine Finset.prod_bij (fun t ht => ⟨t, by
        have h1 := (Finset.mem_filter.mp ht).2; omega⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun i _ => ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := i.2; omega⟩, rfl⟩)
      (fun _ _ => rfl)

private theorem sum_finm_split {M : Type*} [AddCommMonoid M] {m q : ℕ} (hq : 2 * q ≤ m)
    (f : Fin m → M) :
    (∑ t : Fin m, f t) =
      (∑ k : Fin q, (f ⟨2 * k.val, by omega⟩ + f ⟨2 * k.val + 1, by omega⟩)) +
      (∑ i : {i : Fin m // 2 * q ≤ i.val}, f i.1) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin m => t.val < 2 * q)]
  congr 1
  · rw [Finset.sum_add_distrib]
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun t : Fin m => t.val < 2 * q))
      (fun t : Fin m => t.val % 2 = 0)]
    congr 1
    · refine Finset.sum_bij (fun t ht => ⟨t.val / 2, by
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun t₁ ht₁ t₂ ht₂ heq => Fin.ext (by
          have h1 := (Finset.mem_filter.mp ht₁).2
          have h2 := (Finset.mem_filter.mp ht₂).2
          have hq' := congrArg Fin.val heq; dsimp at hq'; omega))
        (fun k _ => ⟨⟨2 * k.val, by omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩)
        (fun t ht => congrArg f (Fin.ext (by
          have h1 := (Finset.mem_filter.mp ht).2; dsimp; omega)))
    · refine Finset.sum_bij (fun t ht => ⟨t.val / 2, by
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun t₁ ht₁ t₂ ht₂ heq => Fin.ext (by
          have h1 := (Finset.mem_filter.mp ht₁).2
          have h2 := (Finset.mem_filter.mp ht₂).2
          have hq' := congrArg Fin.val heq; dsimp at hq'; omega))
        (fun k _ => ⟨⟨2 * k.val + 1, by omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩)
        (fun t ht => congrArg f (Fin.ext (by
          have h1 := (Finset.mem_filter.mp ht).2; dsimp; omega)))
  · refine Finset.sum_bij (fun t ht => ⟨t, by
        have h1 := (Finset.mem_filter.mp ht).2; omega⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun i _ => ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := i.2; omega⟩, rfl⟩)
      (fun _ _ => rfl)

private theorem evalA_smith_eq {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {W : WordForm m}
    (hsmith : IsSmithForm W q hq diag) (x : commutator G) (y : Fin m → G) :
    let : CommGroup (commutator G) := derivedCommGroup h3
    (⟨W.eval h3 x.1 y, by
      unfold WordForm.eval
      exact mul_mem (zpow_mem x.2 _) (Subtype.property _)⟩ : commutator G) =
      (x ^ W.n * ∏ i : Fin m, pairOf x.1 (y i) ^ W.b i) *
      (∏ k : Fin q,
        pairOf (y ⟨2 * k.val, by omega⟩) (y ⟨2 * k.val + 1, by omega⟩) ^ diag k) *
      (∏ r : Fin m × Fin m × Fin m,
        tripleOf (y r.1) (y r.2.1) (y r.2.2) ^ W.c (r.1.succ, r.2.1.succ, r.2.2.succ)) := by
  let : CommGroup (commutator G) := derivedCommGroup h3
  have htriple_x : ∀ r : Fin (m + 1) × Fin (m + 1) × Fin (m + 1),
      r.1 = 0 ∨ r.2.1 = 0 ∨ r.2.2 = 0 →
      tripleOf ((Fin.cons x.1 y : Fin (m + 1) → G) r.1)
        ((Fin.cons x.1 y : Fin (m + 1) → G) r.2.1)
        ((Fin.cons x.1 y : Fin (m + 1) → G) r.2.2) = 1 := by
    intro r hr
    rcases hr with h | h | h
    · rw [h, Fin.cons_zero]
      have := tripleOf_mul_commutator_left h3 1 x.2
        ((Fin.cons x.1 y : Fin (m + 1) → G) r.2.1)
        ((Fin.cons x.1 y : Fin (m + 1) → G) r.2.2)
      rw [one_mul] at this
      rw [this]; exact Subtype.ext (by simp [coe_tripleOf])
    · rw [h, Fin.cons_zero]
      have := tripleOf_mul_commutator_mid h3
        ((Fin.cons x.1 y : Fin (m + 1) → G) r.1) 1 x.2
        ((Fin.cons x.1 y : Fin (m + 1) → G) r.2.2)
      rw [one_mul] at this
      rw [this]; exact Subtype.ext (by simp [coe_tripleOf])
    · rw [h, Fin.cons_zero]
      have := tripleOf_mul_commutator_right h3
        ((Fin.cons x.1 y : Fin (m + 1) → G) r.1)
        ((Fin.cons x.1 y : Fin (m + 1) → G) r.2.1) 1 x.2
      rw [one_mul] at this
      rw [this]; exact Subtype.ext (by simp [coe_tripleOf])
  have htri : (∏ r : Fin (m + 1) × Fin (m + 1) × Fin (m + 1),
        tripleOf ((Fin.cons x.1 y : Fin (m + 1) → G) r.1)
          ((Fin.cons x.1 y : Fin (m + 1) → G) r.2.1)
          ((Fin.cons x.1 y : Fin (m + 1) → G) r.2.2) ^ W.c r) =
      ∏ r : Fin m × Fin m × Fin m,
        tripleOf (y r.1) (y r.2.1) (y r.2.2) ^ W.c (r.1.succ, r.2.1.succ, r.2.2.succ) := by
    let emb : (Fin m × Fin m × Fin m) ↪ Fin (m + 1) × Fin (m + 1) × Fin (m + 1) :=
      ⟨fun r => (r.1.succ, r.2.1.succ, r.2.2.succ), fun r₁ r₂ h => by
        have h1 : r₁.1 = r₂.1 := Fin.succ_injective _ (congrArg Prod.fst h)
        have h2 : r₁.2.1 = r₂.2.1 := Fin.succ_injective _ (congrArg (fun p => p.2.1) h)
        have h3' : r₁.2.2 = r₂.2.2 := Fin.succ_injective _ (congrArg (fun p => p.2.2) h)
        exact Prod.ext h1 (Prod.ext h2 h3')⟩
    rw [← Finset.prod_subset (s₁ := Finset.univ.map emb) (Finset.subset_univ _)]
    · rw [Finset.prod_map]; rfl
    · intro r _ hr_not
      have hzero : r.1 = 0 ∨ r.2.1 = 0 ∨ r.2.2 = 0 := by
        by_contra hall; push Not at hall
        obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hall.1
        obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hall.2.1
        obtain ⟨l, hl⟩ := Fin.exists_succ_eq.mpr hall.2.2
        apply hr_not
        exact Finset.mem_map.mpr ⟨(i, j, l), Finset.mem_univ _,
          Prod.ext hi (Prod.ext hj hl)⟩
      rw [htriple_x r hzero, one_zpow]
  apply Subtype.ext
  change W.eval h3 x.1 y = _
  unfold WordForm.eval
  dsimp only
  rw [smith_pair_prod hsmith y h3, htri]
  simp only [Subgroup.coe_mul, Subgroup.coe_zpow]
  group

private theorem exists_altBichar_on_quot {N : ℕ} {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (ψ : letI := derivedCommGroup h3; commutator G →* Multiplicative (ZMod N))
    (e : ℤ)
    (he : ∀ d : thirdLayer (⊤ : Subgroup G),
      ψ ⟨d.1, thirdLayer_le_commutator d.2⟩ ^ e = 1) :
    let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
    ∃ B : (G ⧸ commutator G) →* (G ⧸ commutator G) →* Multiplicative (ZMod N),
      (∀ x y : G, B (QuotientGroup.mk' (commutator G) x) (QuotientGroup.mk' (commutator G) y) =
        ψ (pairOf x y ^ e)) ∧
      (∀ v : G ⧸ commutator G, B v v = 1) := by
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (commutator G ⧸ derivedThirdLayer G) := derivedThirdQuotCommGroup h3
  let ψ_W : (commutator G ⧸ derivedThirdLayer G) →* Multiplicative (ZMod N) :=
    QuotientGroup.lift (derivedThirdLayer G) ((zpowGroupHom e).comp ψ) fun a ha => by
      change ψ a ^ e = 1
      exact he ⟨a.1, ha⟩
  let B : (G ⧸ commutator G) →* (G ⧸ commutator G) →* Multiplicative (ZMod N) :=
    { toFun := fun v₁ => ψ_W.comp (pairW h3 v₁)
      map_one' := MonoidHom.ext fun v₂ => by
        change ψ_W (pairW h3 1 v₂) = 1
        rw [map_one (pairW h3), MonoidHom.one_apply, map_one]
      map_mul' := fun u₁ u₂ => MonoidHom.ext fun v₂ => by
        change ψ_W (pairW h3 (u₁ * u₂) v₂) =
          ψ_W (pairW h3 u₁ v₂) * ψ_W (pairW h3 u₂ v₂)
        rw [map_mul (pairW h3), MonoidHom.mul_apply, map_mul] }
  refine ⟨B, fun x y => ?_, fun v => ?_⟩
  · change ψ_W (pairW h3 (QuotientGroup.mk' (commutator G) x)
      (QuotientGroup.mk' (commutator G) y)) = ψ (pairOf x y ^ e)
    rw [pairW_mk h3 x y]
    change ψ (pairOf x y) ^ e = ψ (pairOf x y ^ e)
    rw [map_zpow]
  · change ψ_W (pairW h3 v v) = 1
    rw [pairW_self h3 v, map_one]

private theorem exists_altBichar_on_J {N : ℕ} {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (ψ : letI := derivedCommGroup h3; commutator G →* Multiplicative (ZMod N))
    (e : ℤ) :
    let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
    let M := actionKerSubgroup h3 ψ
    let J := M.map (QuotientGroup.mk' (commutator G))
    let πJ : M →* J :=
      ((QuotientGroup.mk' (commutator G)).comp M.subtype).codRestrict J
        fun m' => ⟨m'.1, m'.2, rfl⟩
    ∃ B : J →* J →* Multiplicative (ZMod N),
      (∀ u v : M, B (πJ u) (πJ v) = ψ (pairOf u.1 v.1 ^ e)) ∧
      (∀ j : J, B j j = 1) := by
  classical
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (commutator G) := derivedCommGroup h3
  let A := commutator G
  let M := actionKerSubgroup h3 ψ
  let J := M.map (QuotientGroup.mk' A)
  let πJ : M →* J :=
    ((QuotientGroup.mk' A).comp M.subtype).codRestrict J fun m' => ⟨m'.1, m'.2, rfl⟩
  have hA_le_M : A ≤ M := fun a' ha' a => by
    have h1 : pairOf a.1 a' = 1 := Subtype.ext (by
      rw [coe_pairOf, Subgroup.coe_one, commutatorElement_eq_one_iff_mul_comm]
      exact congrArg Subtype.val (mul_comm a ⟨a', ha'⟩))
    rw [h1, map_one]
  have hψ_pair_M : ∀ (a : A) (g : G), g ∈ M → ψ (pairOf a.1 g) = 1 := fun a g hg => hg a
  have hψ_pair_M_left : ∀ (g : G) (a : A), g ∈ M → ψ (pairOf g a.1) = 1 := fun g a hg => by
    have h1 : pairOf g a.1 = (pairOf a.1 g)⁻¹ := Subtype.ext (by
      rw [coe_pairOf, Subgroup.coe_inv, coe_pairOf, commutatorElement_inv])
    rw [h1, map_inv, hg a, inv_one]
  have hπJ_surj : Function.Surjective πJ := fun j => by
    obtain ⟨g, hg, hgj⟩ := j.2; exact ⟨⟨g, hg⟩, Subtype.ext hgj⟩
  have hmulL : ∀ u₁ u₂ v : M, ψ (pairOf (u₁.1 * u₂.1) v.1) =
      ψ (pairOf u₁.1 v.1) * ψ (pairOf u₂.1 v.1) := fun u₁ u₂ v => by
    have ht : ψ (tripleOf u₂.1 v.1 u₁.1) = 1 := hψ_pair_M (pairOf u₂.1 v.1) u₁.1 u₁.2
    rw [pairOf_mul_left h3, map_mul, map_mul, map_inv, ht, inv_one, mul_one]
  have hmulR : ∀ u v₁ v₂ : M, ψ (pairOf u.1 (v₁.1 * v₂.1)) =
      ψ (pairOf u.1 v₁.1) * ψ (pairOf u.1 v₂.1) := fun u v₁ v₂ => by
    have ht : ψ (tripleOf u.1 v₂.1 v₁.1) = 1 := hψ_pair_M (pairOf u.1 v₂.1) v₁.1 v₁.2
    rw [pairOf_mul_right h3, map_mul, map_mul, map_inv, ht, inv_one, mul_one]
  have hwd : ∀ u₁ u₂ v₁ v₂ : M, πJ u₁ = πJ u₂ → πJ v₁ = πJ v₂ →
      ψ (pairOf u₁.1 v₁.1) = ψ (pairOf u₂.1 v₂.1) := fun u₁ u₂ v₁ v₂ hu hv => by
    have hmu : QuotientGroup.mk' A u₁.1 = QuotientGroup.mk' A u₂.1 := congrArg Subtype.val hu
    have hmv : QuotientGroup.mk' A v₁.1 = QuotientGroup.mk' A v₂.1 := congrArg Subtype.val hv
    have hau : u₁.1⁻¹ * u₂.1 ∈ A := (QuotientGroup.eq_one_iff _).mp (by
      change QuotientGroup.mk' A (u₁.1⁻¹ * u₂.1) = 1
      rw [map_mul, map_inv, hmu, inv_mul_cancel])
    have hav : v₁.1⁻¹ * v₂.1 ∈ A := (QuotientGroup.eq_one_iff _).mp (by
      change QuotientGroup.mk' A (v₁.1⁻¹ * v₂.1) = 1
      rw [map_mul, map_inv, hmv, inv_mul_cancel])
    have hu2 : u₂ = u₁ * ⟨u₁.1⁻¹ * u₂.1, hA_le_M hau⟩ := Subtype.ext (by
      change u₂.1 = u₁.1 * (u₁.1⁻¹ * u₂.1); group)
    have hv2 : v₂ = v₁ * ⟨v₁.1⁻¹ * v₂.1, hA_le_M hav⟩ := Subtype.ext (by
      change v₂.1 = v₁.1 * (v₁.1⁻¹ * v₂.1); group)
    rw [hu2, Subgroup.coe_mul, hmulL u₁ ⟨u₁.1⁻¹ * u₂.1, hA_le_M hau⟩ v₂,
      hv2, Subgroup.coe_mul, hmulR u₁ v₁ ⟨v₁.1⁻¹ * v₂.1, hA_le_M hav⟩,
      hmulR ⟨u₁.1⁻¹ * u₂.1, hA_le_M hau⟩ v₁ ⟨v₁.1⁻¹ * v₂.1, hA_le_M hav⟩,
      hψ_pair_M ⟨_, hau⟩ v₁.1 v₁.2, hψ_pair_M ⟨_, hau⟩ _ (hA_le_M hav),
      hψ_pair_M_left u₁.1 ⟨_, hav⟩ u₁.2, mul_one, mul_one, mul_one]
  let liftJ : J → M := fun j => Classical.choose (hπJ_surj j)
  have hliftJ : ∀ j : J, πJ (liftJ j) = j := fun j => Classical.choose_spec (hπJ_surj j)
  let B : J →* J →* Multiplicative (ZMod N) :=
    { toFun := fun j₁ =>
        { toFun := fun j₂ => ψ (pairOf (liftJ j₁).1 (liftJ j₂).1 ^ e)
          map_one' := by
            rw [map_zpow, hwd (liftJ j₁) (liftJ j₁) (liftJ 1) 1 rfl (by rw [hliftJ, map_one])]
            have h1 : pairOf (liftJ j₁).1 (1 : M).1 = 1 := Subtype.ext (by simp [coe_pairOf])
            rw [h1, map_one, one_zpow]
          map_mul' := fun y₁ y₂ => by
            rw [map_zpow, map_zpow, map_zpow,
              hwd (liftJ j₁) (liftJ j₁) (liftJ (y₁ * y₂)) (liftJ y₁ * liftJ y₂) rfl
                (by rw [hliftJ, map_mul, hliftJ, hliftJ]),
              Subgroup.coe_mul, hmulR (liftJ j₁) (liftJ y₁) (liftJ y₂), mul_zpow] }
      map_one' := MonoidHom.ext fun j₂ => by
        change ψ (pairOf (liftJ 1).1 (liftJ j₂).1 ^ e) = 1
        rw [map_zpow, hwd (liftJ 1) 1 (liftJ j₂) (liftJ j₂) (by rw [hliftJ, map_one]) rfl]
        have h1 : pairOf (1 : M).1 (liftJ j₂).1 = 1 := Subtype.ext (by simp [coe_pairOf])
        rw [h1, map_one, one_zpow]
      map_mul' := fun x₁ x₂ => MonoidHom.ext fun j₂ => by
        change ψ (pairOf (liftJ (x₁ * x₂)).1 (liftJ j₂).1 ^ e) =
          ψ (pairOf (liftJ x₁).1 (liftJ j₂).1 ^ e) *
          ψ (pairOf (liftJ x₂).1 (liftJ j₂).1 ^ e)
        rw [map_zpow, map_zpow, map_zpow,
          hwd (liftJ (x₁ * x₂)) (liftJ x₁ * liftJ x₂) (liftJ j₂) (liftJ j₂)
            (by rw [hliftJ, map_mul, hliftJ, hliftJ]) rfl,
          Subgroup.coe_mul, hmulL (liftJ x₁) (liftJ x₂) (liftJ j₂), mul_zpow] }
  refine ⟨B, fun u v => ?_, fun j => ?_⟩
  · change ψ (pairOf (liftJ (πJ u)).1 (liftJ (πJ v)).1 ^ e) = ψ (pairOf u.1 v.1 ^ e)
    rw [map_zpow, map_zpow, hwd (liftJ (πJ u)) u (liftJ (πJ v)) v (hliftJ _) (hliftJ _)]
  · change ψ (pairOf (liftJ j).1 (liftJ j).1 ^ e) = 1
    have h1 : pairOf (liftJ j).1 (liftJ j).1 = 1 := Subtype.ext (by simp [coe_pairOf])
    rw [h1, one_zpow, map_one]

private theorem isNonnegReal_sum_wordForm_of_actionKer_top {p N : ℕ} [Fact p.Prime] (hN : N ≠ 0)
    {G : Type*} [Group G] [Fintype G] [Fintype (commutator G)]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {W : WordForm m}
    (hsmith : IsSmithForm W q hq diag)
    (ψ : letI := derivedCommGroup h3; commutator G →* Multiplicative (ZMod N))
    (hM_top : actionKerSubgroup h3 ψ = ⊤) :
    IsNonnegReal (let := derivedCommGroup h3
      ∑ x : commutator G, ∑ y : Fin m → G,
        zmodCharC N hN (ψ ⟨W.eval h3 x.1 y, by
          unfold WordForm.eval; exact mul_mem (zpow_mem x.2 _) (Subtype.property _)⟩)) := by
  classical
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (commutator G) := derivedCommGroup h3
  let A := commutator G
  let D := thirdLayer (⊤ : Subgroup G)
  let V := G ⧸ A
  let eC := zmodCharC N hN
  let evalA : A → (Fin m → G) → A := fun x y =>
    ⟨W.eval h3 x.1 y, by
      unfold WordForm.eval; exact mul_mem (zpow_mem x.2 _) (Subtype.property _)⟩
  have hψ_pair : ∀ (a : A) (g : G), ψ (pairOf a.1 g) = 1 := fun a g =>
    (hM_top ▸ Subgroup.mem_top g : g ∈ actionKerSubgroup h3 ψ) a
  have hψD_triv : ∀ d : D, ψ ⟨d.1, thirdLayer_le_commutator d.2⟩ = 1 := fun d => by
    have hmem : d ∈ Subgroup.closure {t : D | ∃ (a : A) (v : V), bracketAV h3 a v = t} := by
      rw [closure_bracketAV h3]; trivial
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨a, v, rfl⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective A v
      have h1 : (⟨(bracketAV h3 a (QuotientGroup.mk' A g) : G),
          thirdLayer_le_commutator (bracketAV h3 a (QuotientGroup.mk' A g)).2⟩ : A) =
          pairOf a.1 g := Subtype.ext rfl
      rw [h1]; exact hψ_pair a g
    · exact map_one ψ
    · intro x y _ _ hx hy
      change ψ (⟨x.1, thirdLayer_le_commutator x.2⟩ *
        ⟨y.1, thirdLayer_le_commutator y.2⟩) = 1
      rw [map_mul, hx, hy, mul_one]
    · intro x _ hx
      change ψ (⟨x.1, thirdLayer_le_commutator x.2⟩⁻¹) = 1
      rw [map_inv, hx, inv_one]
  have heval0 : ∀ (x : A) (y : Fin m → G),
      ψ (evalA x y) = ψ (x ^ W.n) *
        ∏ k : Fin q,
          ψ (pairOf (y ⟨2 * k.val, by omega⟩) (y ⟨2 * k.val + 1, by omega⟩) ^ diag k) := by
    intro x y
    dsimp only [evalA]
    rw [evalA_smith_eq h3 hsmith, map_mul, map_mul, map_mul, map_prod, map_prod, map_prod]
    have hb1 : (∏ i : Fin m, ψ (pairOf x.1 (y i) ^ W.b i)) = 1 :=
      Finset.prod_eq_one fun i _ => by rw [map_zpow, hψ_pair x (y i), one_zpow]
    have ht1 : (∏ r : Fin m × Fin m × Fin m,
        ψ (tripleOf (y r.1) (y r.2.1) (y r.2.2) ^
          W.c (r.1.succ, r.2.1.succ, r.2.2.succ))) = 1 :=
      Finset.prod_eq_one fun r _ => by
        have htr : tripleOf (y r.1) (y r.2.1) (y r.2.2) =
            pairOf (pairOf (y r.1) (y r.2.1)).1 (y r.2.2) := Subtype.ext rfl
        rw [map_zpow, htr, hψ_pair (pairOf _ _) _, one_zpow]
    rw [hb1, mul_one, ht1, mul_one]
  let SpareIdx := {i : Fin m // 2 * q ≤ i.val}
  have hfact : (∑ x : A, ∑ y : Fin m → G, eC (ψ (evalA x y))) =
      (∑ x : A, eC (ψ (x ^ W.n))) *
      (∏ k : Fin q, ∑ uv : G × G, eC (ψ (pairOf uv.1 uv.2 ^ diag k))) *
      (Fintype.card (SpareIdx → G) : ℂ) := by
    simp_rw [heval0, map_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [mul_assoc]
    congr 1
    calc ∑ y : Fin m → G, eC (∏ k : Fin q,
            ψ (pairOf (y ⟨2 * k.val, by omega⟩) (y ⟨2 * k.val + 1, by omega⟩) ^ diag k))
        = ∑ p : (Fin q → G × G) × (SpareIdx → G),
            ∏ k : Fin q, eC (ψ (pairOf (p.1 k).1 (p.1 k).2 ^ diag k)) := by
            refine Fintype.sum_equiv (splitFinPairs hq) _ _ fun y => ?_
            rw [map_prod]; rfl
      _ = (∑ pr : Fin q → G × G, ∏ k : Fin q, eC (ψ (pairOf (pr k).1 (pr k).2 ^ diag k))) *
            (Fintype.card (SpareIdx → G) : ℂ) := by
            rw [Fintype.sum_prod_type]
            dsimp only
            simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
            ring
      _ = _ := by
            congr 1
            exact (Fintype.prod_sum
              (fun k (uv : G × G) => eC (ψ (pairOf uv.1 uv.2 ^ diag k)))).symm
  change IsNonnegReal (∑ x : A, ∑ y : Fin m → G, eC (ψ (evalA x y)))
  rw [hfact]
  refine isNonnegReal_mul (isNonnegReal_mul ?_ ?_) (isNonnegReal_natCast _)
  · exact isNonnegReal_sum_zmodCharC_hom hN (ψ.comp (zpowGroupHom W.n))
  · refine isNonnegReal_prod _ _ fun k _ => ?_
    obtain ⟨B, hB, hBalt⟩ :=
      exists_altBichar_on_quot h3 ψ (diag k) fun d => by rw [hψD_triv d, one_zpow]
    have hfib : ∀ (f : V → ℂ), (∑ g : G, f (QuotientGroup.mk' A g)) =
        (Fintype.card A : ℂ) * ∑ v : V, f v := fun f => by
      let liftV : V → G := fun v => Classical.choose (QuotientGroup.mk'_surjective A v)
      have hlift : ∀ v : V, QuotientGroup.mk' A (liftV v) = v := fun v =>
        Classical.choose_spec (QuotientGroup.mk'_surjective A v)
      let eVA : V × A ≃ G :=
        { toFun := fun va => liftV va.1 * va.2.1
          invFun := fun g =>
            (QuotientGroup.mk' A g, ⟨(liftV (QuotientGroup.mk' A g))⁻¹ * g,
              (QuotientGroup.eq_one_iff _).mp (by
                change QuotientGroup.mk' A ((liftV (QuotientGroup.mk' A g))⁻¹ * g) = 1
                rw [map_mul, map_inv, hlift, inv_mul_cancel])⟩)
          left_inv := fun ⟨v, a⟩ => by
            have hmk : QuotientGroup.mk' A (liftV v * a.1) = v := by
              have ha1 : QuotientGroup.mk' A a.1 = 1 := (QuotientGroup.eq_one_iff a.1).mpr a.2
              rw [map_mul, hlift, ha1, mul_one]
            refine Prod.ext hmk (Subtype.ext ?_)
            change (liftV (QuotientGroup.mk' A (liftV v * a.1)))⁻¹ * (liftV v * a.1) = a.1
            rw [hmk]; group
          right_inv := fun g => by change liftV _ * ((liftV _)⁻¹ * g) = g; group }
      calc ∑ g : G, f (QuotientGroup.mk' A g)
          = ∑ va : V × A, f (QuotientGroup.mk' A (liftV va.1 * va.2.1)) :=
              (Fintype.sum_equiv eVA _ _ fun _ => rfl).symm
        _ = ∑ va : V × A, f va.1 := Finset.sum_congr rfl fun ⟨v, a⟩ _ => by
              have ha1 : QuotientGroup.mk' A a.1 = 1 := (QuotientGroup.eq_one_iff a.1).mpr a.2
              rw [map_mul, hlift, ha1, mul_one]
        _ = (Fintype.card A : ℂ) * ∑ v : V, f v := by
              rw [Fintype.sum_prod_type]
              simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    have hG_to_V : (∑ uv : G × G, eC (ψ (pairOf uv.1 uv.2 ^ diag k))) =
        ((Fintype.card A * Fintype.card A : ℕ) : ℂ) *
          ∑ u : (⊤ : Subgroup V), ∑ v : (⊤ : Subgroup V), eC (B (1 * u.1) (1 * v.1)) := by
      have hinner : ∀ u : G,
          (∑ v : G, eC (B (QuotientGroup.mk' A u) (QuotientGroup.mk' A v))) =
          (Fintype.card A : ℂ) * ∑ v : V, eC (B (QuotientGroup.mk' A u) v) := fun u =>
        hfib (fun v : V => eC (B (QuotientGroup.mk' A u) v))
      calc ∑ uv : G × G, eC (ψ (pairOf uv.1 uv.2 ^ diag k))
          = ∑ u : G, ∑ v : G, eC (B (QuotientGroup.mk' A u) (QuotientGroup.mk' A v)) := by
              rw [Fintype.sum_prod_type]
              exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [hB]
        _ = (Fintype.card A : ℂ) * ∑ u : V, (Fintype.card A : ℂ) * ∑ v : V, eC (B u v) := by
              simp_rw [hinner]
              exact hfib (fun u => (Fintype.card A : ℂ) * ∑ v : V, eC (B u v))
        _ = ((Fintype.card A * Fintype.card A : ℕ) : ℂ) *
              ∑ u : (⊤ : Subgroup V), ∑ v : (⊤ : Subgroup V),
                eC (B (1 * u.1) (1 * v.1)) := by
              simp_rw [← Finset.mul_sum, one_mul, Nat.cast_mul, mul_assoc]
              congr 1; congr 1
              refine Fintype.sum_equiv (Subgroup.topEquiv (G := V)).symm.toEquiv _ _ fun u => ?_
              exact Fintype.sum_equiv (Subgroup.topEquiv (G := V)).symm.toEquiv _ _ fun v => rfl
    rw [hG_to_V]
    have htop1 : Nat.card (V ⧸ (⊤ : Subgroup V)) = 1 := by
      rw [Nat.card_eq_one_iff_exists]
      exact ⟨1, fun x => by
        obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective (⊤ : Subgroup V) x
        exact (QuotientGroup.eq_one_iff v).mpr (Subgroup.mem_top v)⟩
    exact isNonnegReal_mul (isNonnegReal_natCast _)
      (isNonnegReal_sum_altBichar_cosets (p := p) hN (⊤ : Subgroup V) (Or.inl htop1) B hBalt 1 1)

open scoped Classical in
private theorem sum_evalA_eq_sum_goodY {p N : ℕ} [Fact p.Prime] (hN : N ≠ 0)
    {G : Type*} [Group G] [Fintype G] [Fintype (commutator G)]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (hD_exp : ∀ d : thirdLayer (⊤ : Subgroup G), d ^ p = 1)
    {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {W : WordForm m}
    (hsmith : IsSmithForm W q hq diag)
    (ψ : letI := derivedCommGroup h3; commutator G →* Multiplicative (ZMod N))
    (x : commutator G) :
    let : CommGroup (commutator G) := derivedCommGroup h3
    let M := actionKerSubgroup h3 ψ
    let evalA : commutator G → (Fin m → G) → commutator G := fun x y =>
      ⟨W.eval h3 x.1 y, by
      unfold WordForm.eval; exact mul_mem (zpow_mem x.2 _) (Subtype.property _)⟩
    let GoodY : Finset (Fin m → G) := Finset.univ.filter fun y : Fin m → G =>
      ∀ k : Fin q, ¬ (p : ℤ) ∣ diag k →
        y ⟨2 * k.val, by omega⟩ ∈ M ∧ y ⟨2 * k.val + 1, by omega⟩ ∈ M
    (∑ y : Fin m → G, zmodCharC N hN (ψ (evalA x y))) =
      ∑ y ∈ GoodY, zmodCharC N hN (ψ (evalA x y)) := by
  classical
  have hp : p.Prime := Fact.out
  let : CommGroup (commutator G) := derivedCommGroup h3
  let A := commutator G
  let D := thirdLayer (⊤ : Subgroup G)
  let M := actionKerSubgroup h3 ψ
  let eC := zmodCharC N hN
  let evalA : A → (Fin m → G) → A := fun x y =>
    ⟨W.eval h3 x.1 y, by
      unfold WordForm.eval; exact mul_mem (zpow_mem x.2 _) (Subtype.property _)⟩
  let GoodY : Finset (Fin m → G) := Finset.univ.filter fun y : Fin m → G =>
    ∀ k : Fin q, ¬ (p : ℤ) ∣ diag k →
      y ⟨2 * k.val, by omega⟩ ∈ M ∧ y ⟨2 * k.val + 1, by omega⟩ ∈ M
  have hψD_pow : ∀ d : D, ψ ⟨d.1, thirdLayer_le_commutator d.2⟩ ^ p = 1 := fun d => by
    rw [← map_pow]
    have h1 : (⟨d.1, thirdLayer_le_commutator d.2⟩ : A) ^ p = 1 := Subtype.ext (by
      simpa using congrArg Subtype.val (hD_exp d))
    rw [h1, map_one]
  have hψ_pair_M : ∀ (a : A) (g : G), g ∈ M → ψ (pairOf a.1 g) = 1 := fun a g hg => hg a
  have hψ_pair_M_left : ∀ (g : G) (a : A), g ∈ M → ψ (pairOf g a.1) = 1 := fun g a hg => by
    have h1 : pairOf g a.1 = (pairOf a.1 g)⁻¹ := Subtype.ext (by
      rw [coe_pairOf, Subgroup.coe_inv, coe_pairOf, commutatorElement_inv])
    rw [h1, map_inv, hg a, inv_one]
  let shiftY : (Fin m → A) → (Fin m → G) → (Fin m → G) := fun a y i =>
    if h : ∃ hq' : i.val / 2 < q, ¬ (p : ℤ) ∣ diag ⟨i.val / 2, hq'⟩ then y i * (a i).1
    else y i
  have hshift_bij : ∀ a : Fin m → A, Function.Bijective (shiftY a) := fun a =>
    Function.bijective_iff_has_inverse.mpr ⟨shiftY (fun i => (a i)⁻¹),
      fun y => funext fun i => by dsimp only [shiftY]; split_ifs with h <;> simp,
      fun y => funext fun i => by dsimp only [shiftY]; split_ifs with h <;> simp⟩
  have hshift_eval : ∀ (a : Fin m → A) (y : Fin m → G),
      ψ (evalA x (shiftY a y)) = ψ (evalA x y) *
        ∏ k ∈ Finset.univ.filter (fun k : Fin q => ¬ (p : ℤ) ∣ diag k),
          (ψ (pairOf (a ⟨2 * k.val, by omega⟩).1 (y ⟨2 * k.val + 1, by omega⟩) ^ diag k) *
           ψ (pairOf (y ⟨2 * k.val, by omega⟩)
             (a ⟨2 * k.val + 1, by omega⟩).1 ^ diag k)) := by
    intro a y
    dsimp only [evalA]
    rw [evalA_smith_eq h3 hsmith, evalA_smith_eq h3 hsmith]
    have hxb : (∏ i : Fin m, pairOf x.1 (shiftY a y i) ^ W.b i) =
        ∏ i : Fin m, pairOf x.1 (y i) ^ W.b i := by
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [shiftY]
      split_ifs with h
      · rw [pairOf_mul_commutator_right h3 _ _ (a i).2]
        have h1 : pairOf x.1 (a i).1 = 1 := Subtype.ext (by
          rw [coe_pairOf, Subgroup.coe_one, commutatorElement_eq_one_iff_mul_comm]
          exact congrArg Subtype.val (mul_comm x (a i)))
        rw [h1, mul_one]
      · rfl
    have htri : (∏ r : Fin m × Fin m × Fin m,
          tripleOf (shiftY a y r.1) (shiftY a y r.2.1) (shiftY a y r.2.2) ^
            W.c (r.1.succ, r.2.1.succ, r.2.2.succ)) =
        ∏ r : Fin m × Fin m × Fin m,
          tripleOf (y r.1) (y r.2.1) (y r.2.2) ^ W.c (r.1.succ, r.2.1.succ, r.2.2.succ) := by
      refine Finset.prod_congr rfl fun r _ => ?_
      have hslot : ∀ i : Fin m, ∃ c : G, c ∈ A ∧ shiftY a y i = y i * c := fun i => by
        dsimp only [shiftY]; split_ifs with h
        · exact ⟨(a i).1, (a i).2, rfl⟩
        · exact ⟨1, one_mem A, (mul_one _).symm⟩
      obtain ⟨c₁, hc₁, h1⟩ := hslot r.1
      obtain ⟨c₂, hc₂, h2⟩ := hslot r.2.1
      obtain ⟨c₃, hc₃, h3'⟩ := hslot r.2.2
      rw [h1, h2, h3', tripleOf_mul_commutator_left h3 _ hc₁,
        tripleOf_mul_commutator_mid h3 _ _ hc₂, tripleOf_mul_commutator_right h3 _ _ _ hc₃]
    have hpairs : (∏ k : Fin q,
          pairOf (shiftY a y ⟨2 * k.val, by omega⟩)
            (shiftY a y ⟨2 * k.val + 1, by omega⟩) ^ diag k) =
        (∏ k : Fin q,
          pairOf (y ⟨2 * k.val, by omega⟩) (y ⟨2 * k.val + 1, by omega⟩) ^ diag k) *
        ∏ k ∈ Finset.univ.filter (fun k : Fin q => ¬ (p : ℤ) ∣ diag k),
          (pairOf (a ⟨2 * k.val, by omega⟩).1 (y ⟨2 * k.val + 1, by omega⟩) ^ diag k *
           pairOf (y ⟨2 * k.val, by omega⟩) (a ⟨2 * k.val + 1, by omega⟩).1 ^ diag k) := by
      rw [Finset.prod_filter, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hu : ¬ (p : ℤ) ∣ diag k
      · rw [ite_eq_left hu]
        have hcond0 : ∃ hq' : (2 * k.val) / 2 < q,
            ¬ (p : ℤ) ∣ diag ⟨(2 * k.val) / 2, hq'⟩ :=
          ⟨by omega, by
            have hk' : (⟨(2 * k.val) / 2, by omega⟩ : Fin q) = k :=
              Fin.ext (by dsimp only; omega)
            rwa [hk']⟩
        have hcond1 : ∃ hq' : (2 * k.val + 1) / 2 < q,
            ¬ (p : ℤ) ∣ diag ⟨(2 * k.val + 1) / 2, hq'⟩ :=
          ⟨by omega, by
            have hk' : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin q) = k :=
              Fin.ext (by dsimp only; omega)
            rwa [hk']⟩
        dsimp only [shiftY]
        rw [dite_eq_left hcond0, dite_eq_left hcond1]
        rw [pairOf_mul_commutator_left h3 _ (a _).2, pairOf_mul_commutator_right h3 _ _ (a _).2,
          pairOf_mul_commutator_right h3 _ _ (a _).2]
        have haa : pairOf (a ⟨2 * k.val, by omega⟩).1
            (a ⟨2 * k.val + 1, by omega⟩).1 = 1 := Subtype.ext (by
          rw [coe_pairOf, Subgroup.coe_one, commutatorElement_eq_one_iff_mul_comm]
          exact congrArg Subtype.val
            (mul_comm (a ⟨2 * k.val, by omega⟩) (a ⟨2 * k.val + 1, by omega⟩)))
        rw [haa, mul_one, mul_zpow, mul_zpow]
        ac_rfl
      · rw [ite_eq_right hu, mul_one]
        have hcond0 : ¬ ∃ hq' : (2 * k.val) / 2 < q,
            ¬ (p : ℤ) ∣ diag ⟨(2 * k.val) / 2, hq'⟩ := by
          rintro ⟨hq', h'⟩
          have hk' : (⟨(2 * k.val) / 2, hq'⟩ : Fin q) = k := Fin.ext (by dsimp only; omega)
          exact h' (hk'.symm ▸ not_not.mp hu)
        have hcond1 : ¬ ∃ hq' : (2 * k.val + 1) / 2 < q,
            ¬ (p : ℤ) ∣ diag ⟨(2 * k.val + 1) / 2, hq'⟩ := by
          rintro ⟨hq', h'⟩
          have hk' : (⟨(2 * k.val + 1) / 2, hq'⟩ : Fin q) = k := Fin.ext (by dsimp only; omega)
          exact h' (hk'.symm ▸ not_not.mp hu)
        dsimp only [shiftY]
        rw [dite_eq_right hcond0, dite_eq_right hcond1]
    rw [hxb, htri, hpairs]
    simp only [map_mul, map_prod]
    ac_rfl
  have havg : ∀ y : Fin m → G,
      (∑ a : Fin m → A, eC (ψ (evalA x (shiftY a y)))) =
      if y ∈ GoodY then (Fintype.card (Fin m → A) : ℂ) * eC (ψ (evalA x y)) else 0 := by
    intro y
    let φy : (Fin m → A) →* Multiplicative (ZMod N) :=
      { toFun := fun a =>
          ∏ k ∈ Finset.univ.filter (fun k : Fin q => ¬ (p : ℤ) ∣ diag k),
            (ψ (pairOf (a ⟨2 * k.val, by omega⟩).1
                (y ⟨2 * k.val + 1, by omega⟩) ^ diag k) *
             ψ (pairOf (y ⟨2 * k.val, by omega⟩)
                (a ⟨2 * k.val + 1, by omega⟩).1 ^ diag k))
        map_one' := Finset.prod_eq_one fun k _ => by
          have h1 : pairOf (1 : G) (y ⟨2 * k.val + 1, by omega⟩) = 1 :=
            Subtype.ext (by simp [coe_pairOf])
          have h2 : pairOf (y ⟨2 * k.val, by omega⟩) (1 : G) = 1 :=
            Subtype.ext (by simp [coe_pairOf])
          simp only [Pi.one_apply, Subgroup.coe_one, h1, h2, one_zpow, map_one, mul_one]
        map_mul' := fun a₁ a₂ => by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun k _ => ?_
          simp only [Pi.mul_apply, Subgroup.coe_mul]
          rw [pairOf_mul_commutator_left h3 _ (a₂ _).2,
            pairOf_mul_commutator_right h3 _ _ (a₂ _).2, mul_zpow, mul_zpow, map_mul, map_mul]
          ac_rfl }
    have hrewrite : (∑ a : Fin m → A, eC (ψ (evalA x (shiftY a y)))) =
        eC (ψ (evalA x y)) * ∑ a : Fin m → A, eC (φy a) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [hshift_eval a y, map_mul]; rfl
    rw [hrewrite, sum_zmodCharC_hom hN φy]
    have htriv_iff : (∀ a : Fin m → A, φy a = 1) ↔ y ∈ GoodY := by
      constructor
      · intro hall
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk => ?_⟩
        have hcop : ∀ d : D, ψ ⟨d.1, thirdLayer_le_commutator d.2⟩ ^ diag k = 1 →
            ψ ⟨d.1, thirdLayer_le_commutator d.2⟩ = 1 := fun d hpow => by
          have hcop' : IsCoprime (p : ℤ) (diag k) :=
            (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr hk
          obtain ⟨u, v, huv⟩ := hcop'
          calc ψ ⟨d.1, thirdLayer_le_commutator d.2⟩
              = ψ ⟨d.1, thirdLayer_le_commutator d.2⟩ ^ (u * (p : ℤ) + v * diag k) := by
                  rw [huv, zpow_one]
            _ = (ψ ⟨d.1, thirdLayer_le_commutator d.2⟩ ^ (p : ℤ)) ^ u *
                  (ψ ⟨d.1, thirdLayer_le_commutator d.2⟩ ^ diag k) ^ v := by
                  rw [zpow_add, mul_comm u (p : ℤ), zpow_mul, mul_comm v (diag k), zpow_mul]
            _ = 1 := by rw [zpow_natCast, hψD_pow d, hpow, one_zpow, one_zpow, mul_one]
        let i0 : Fin m := ⟨2 * k.val, by omega⟩
        let i1 : Fin m := ⟨2 * k.val + 1, by omega⟩
        constructor
        · intro a₀
          have h1 := hall (Function.update 1 i1 a₀)
          have hφ_eq : φy (Function.update 1 i1 a₀) =
              ψ (pairOf (y ⟨2 * k.val, by omega⟩) a₀.1 ^ diag k) := by
            change
              (∏ k' ∈ Finset.univ.filter (fun k' : Fin q => ¬ (p : ℤ) ∣ diag k'), _) = _
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)]
            have hrest : (∏ k' ∈ (Finset.univ.filter
                (fun k' : Fin q => ¬ (p : ℤ) ∣ diag k')).erase k,
                (ψ (pairOf (Function.update (1 : Fin m → A) i1 a₀
                    ⟨2 * k'.val, by omega⟩).1 (y ⟨2 * k'.val + 1, by omega⟩) ^ diag k') *
                 ψ (pairOf (y ⟨2 * k'.val, by omega⟩)
                    (Function.update (1 : Fin m → A) i1 a₀
                      ⟨2 * k'.val + 1, by omega⟩).1 ^ diag k'))) = 1 :=
              Finset.prod_eq_one fun k' hk' => by
              have hne : k' ≠ k := (Finset.mem_erase.mp hk').1
              have hn0 : (⟨2 * k'.val, by omega⟩ : Fin m) ≠ i1 := fun h => by
                have := congrArg Fin.val h; dsimp [i1] at this; omega
              have hn1 : (⟨2 * k'.val + 1, by omega⟩ : Fin m) ≠ i1 := fun h => by
                have := congrArg Fin.val h
                dsimp [i1] at this; exact hne (Fin.ext (by omega))
              rw [Function.update_of_ne hn0, Function.update_of_ne hn1]
              have hp1 : pairOf (1 : G) (y ⟨2 * k'.val + 1, by omega⟩) = 1 :=
                Subtype.ext (by simp [coe_pairOf])
              have hp2 : pairOf (y ⟨2 * k'.val, by omega⟩) (1 : G) = 1 :=
                Subtype.ext (by simp [coe_pairOf])
              simp only [Pi.one_apply, Subgroup.coe_one, hp1, hp2, one_zpow, map_one, mul_one]
            rw [hrest, mul_one]
            have hn0 : i0 ≠ i1 := fun h => by
              have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
            have hself0 : Function.update (1 : Fin m → A) i1 a₀ i0 = 1 :=
              Function.update_of_ne hn0 _ _
            have hself1 : Function.update (1 : Fin m → A) i1 a₀ i1 = a₀ :=
              Function.update_self _ _ _
            change ψ (pairOf (Function.update (1 : Fin m → A) i1 a₀ i0).1 _ ^ diag k) *
              ψ (pairOf _ (Function.update (1 : Fin m → A) i1 a₀ i1).1 ^ diag k) = _
            rw [hself0, hself1, Subgroup.coe_one]
            have hp1 : pairOf (1 : G) (y ⟨2 * k.val + 1, by omega⟩) = 1 :=
              Subtype.ext (by simp [coe_pairOf])
            rw [hp1, one_zpow, map_one, one_mul]
          rw [hφ_eq, map_zpow] at h1
          have hDmem : (pairOf (y ⟨2 * k.val, by omega⟩) a₀.1 : G) ∈ D :=
            bracket_commutator_mem_thirdLayer _ a₀.2
          have hinv := hcop ⟨_, hDmem⟩ h1
          have hfl : pairOf a₀.1 (y ⟨2 * k.val, by omega⟩) =
              (pairOf (y ⟨2 * k.val, by omega⟩) a₀.1)⁻¹ := Subtype.ext (by
            rw [coe_pairOf, Subgroup.coe_inv, coe_pairOf, commutatorElement_inv])
          rw [hfl, map_inv, hinv, inv_one]
        · intro a₀
          have h1 := hall (Function.update 1 i0 a₀)
          have hφ_eq : φy (Function.update 1 i0 a₀) =
              ψ (pairOf a₀.1 (y ⟨2 * k.val + 1, by omega⟩) ^ diag k) := by
            change
              (∏ k' ∈ Finset.univ.filter (fun k' : Fin q => ¬ (p : ℤ) ∣ diag k'), _) = _
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)]
            have hrest : (∏ k' ∈ (Finset.univ.filter
                (fun k' : Fin q => ¬ (p : ℤ) ∣ diag k')).erase k,
                (ψ (pairOf (Function.update (1 : Fin m → A) i0 a₀
                    ⟨2 * k'.val, by omega⟩).1 (y ⟨2 * k'.val + 1, by omega⟩) ^ diag k') *
                 ψ (pairOf (y ⟨2 * k'.val, by omega⟩)
                    (Function.update (1 : Fin m → A) i0 a₀
                      ⟨2 * k'.val + 1, by omega⟩).1 ^ diag k'))) = 1 :=
              Finset.prod_eq_one fun k' hk' => by
              have hne : k' ≠ k := (Finset.mem_erase.mp hk').1
              have hn0 : (⟨2 * k'.val, by omega⟩ : Fin m) ≠ i0 := fun h => by
                have := congrArg Fin.val h
                dsimp [i0] at this; exact hne (Fin.ext (by omega))
              have hn1 : (⟨2 * k'.val + 1, by omega⟩ : Fin m) ≠ i0 := fun h => by
                have := congrArg Fin.val h; dsimp [i0] at this; omega
              rw [Function.update_of_ne hn0, Function.update_of_ne hn1]
              have hp1 : pairOf (1 : G) (y ⟨2 * k'.val + 1, by omega⟩) = 1 :=
                Subtype.ext (by simp [coe_pairOf])
              have hp2 : pairOf (y ⟨2 * k'.val, by omega⟩) (1 : G) = 1 :=
                Subtype.ext (by simp [coe_pairOf])
              simp only [Pi.one_apply, Subgroup.coe_one, hp1, hp2, one_zpow, map_one, mul_one]
            rw [hrest, mul_one]
            have hn1 : i1 ≠ i0 := fun h => by
              have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
            have hself0 : Function.update (1 : Fin m → A) i0 a₀ i0 = a₀ :=
              Function.update_self _ _ _
            have hself1 : Function.update (1 : Fin m → A) i0 a₀ i1 = 1 :=
              Function.update_of_ne hn1 _ _
            change ψ (pairOf (Function.update (1 : Fin m → A) i0 a₀ i0).1 _ ^ diag k) *
              ψ (pairOf _ (Function.update (1 : Fin m → A) i0 a₀ i1).1 ^ diag k) = _
            rw [hself0, hself1, Subgroup.coe_one]
            have hp2 : pairOf (y ⟨2 * k.val, by omega⟩) (1 : G) = 1 :=
              Subtype.ext (by simp [coe_pairOf])
            rw [hp2, one_zpow, map_one, mul_one]
          rw [hφ_eq, map_zpow] at h1
          have hDmem : (pairOf a₀.1 (y ⟨2 * k.val + 1, by omega⟩) : G) ∈ D := by
            rw [coe_pairOf, ← commutatorElement_inv]
            exact inv_mem (bracket_commutator_mem_thirdLayer _ a₀.2)
          exact hcop ⟨_, hDmem⟩ h1
      · intro hy a
        have hy' := (Finset.mem_filter.mp hy).2
        dsimp only [φy, MonoidHom.coe_mk, OneHom.coe_mk]
        refine Finset.prod_eq_one fun k hk => ?_
        have hMpair := hy' k (Finset.mem_filter.mp hk).2
        rw [map_zpow, map_zpow, hψ_pair_M _ _ hMpair.2, hψ_pair_M_left _ _ hMpair.1,
          one_zpow, mul_one]
    by_cases hy : y ∈ GoodY
    · rw [ite_eq_left (htriv_iff.mpr hy), ite_eq_left hy]; ring
    · rw [ite_eq_right (mt htriv_iff.mp hy), ite_eq_right hy, mul_zero]
  have hcard_pos : ((Fintype.card (Fin m → A) : ℂ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ hcard_pos
  calc (Fintype.card (Fin m → A) : ℂ) * ∑ y : Fin m → G, eC (ψ (evalA x y))
      = ∑ a : Fin m → A, ∑ y : Fin m → G, eC (ψ (evalA x (shiftY a y))) := by
          have hconst : ∀ a : Fin m → A,
              (∑ y : Fin m → G, eC (ψ (evalA x (shiftY a y)))) =
              ∑ y : Fin m → G, eC (ψ (evalA x y)) := fun a =>
            Fintype.sum_equiv (Equiv.ofBijective (shiftY a) (hshift_bij a)) _ _ fun _ => rfl
          simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ y : Fin m → G, ∑ a : Fin m → A, eC (ψ (evalA x (shiftY a y))) := Finset.sum_comm
    _ = ∑ y : Fin m → G,
          if y ∈ GoodY then (Fintype.card (Fin m → A) : ℂ) * eC (ψ (evalA x y)) else 0 :=
          Finset.sum_congr rfl fun y _ => havg y
    _ = (Fintype.card (Fin m → A) : ℂ) * ∑ y ∈ GoodY, eC (ψ (evalA x y)) := by
          rw [← Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr (by ext y; simp) fun _ _ => rfl

open scoped Classical in
private theorem isNonnegReal_sum_coset_box {p N : ℕ} [Fact p.Prime] (hN : N ≠ 0)
    {G : Type*} [Group G] [Fintype G] [Fintype (commutator G)]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (hD_exp : ∀ d : thirdLayer (⊤ : Subgroup G), d ^ p = 1)
    {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {W : WordForm m}
    (hsmith : IsSmithForm W q hq diag)
    (ψ : letI := derivedCommGroup h3; commutator G →* Multiplicative (ZMod N))
    (hM_card_p : Nat.card (G ⧸ actionKerSubgroup h3 ψ) = p)
    (s : G) (a : Fin m → Fin p)
    (ha_unit : ∀ k : Fin q, ¬ (p : ℤ) ∣ diag k →
      (a ⟨2 * k.val, by omega⟩).val = 0 ∧ (a ⟨2 * k.val + 1, by omega⟩).val = 0) :
    IsNonnegReal (let := derivedCommGroup h3
      ∑ x : commutator G, ∑ mf : Fin m → actionKerSubgroup h3 ψ,
        zmodCharC N hN (ψ ⟨W.eval h3 x.1 (fun i => s ^ (a i).val * (mf i).1), by
          unfold WordForm.eval; exact mul_mem (zpow_mem x.2 _) (Subtype.property _)⟩)) := by
  classical
  have hp : p.Prime := Fact.out
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  let A := commutator G
  let D := thirdLayer (⊤ : Subgroup G)
  let V := G ⧸ A
  let M := actionKerSubgroup h3 ψ
  let eC := zmodCharC N hN
  let evalA : A → (Fin m → G) → A := fun x y =>
    ⟨W.eval h3 x.1 y, by
      unfold WordForm.eval; exact mul_mem (zpow_mem x.2 _) (Subtype.property _)⟩
  have hA_le_M : A ≤ M := fun a' ha' a₀ => by
    have h1 : pairOf a₀.1 a' = 1 := Subtype.ext (by
      rw [coe_pairOf, Subgroup.coe_one, commutatorElement_eq_one_iff_mul_comm]
      exact congrArg Subtype.val (mul_comm a₀ ⟨a', ha'⟩))
    rw [h1, map_one]
  have hM_normal : M.Normal :=
    { conj_mem := fun g hg x => by
        have hcomm : x * g * x⁻¹ * g⁻¹ ∈ A := bracket_mem x g
        have h1 : x * g * x⁻¹ = (x * g * x⁻¹ * g⁻¹) * g := by group
        rw [h1]; exact mul_mem (hA_le_M hcomm) hg }
  have hψD_pow : ∀ d : D, ψ ⟨d.1, thirdLayer_le_commutator d.2⟩ ^ p = 1 := fun d => by
    rw [← map_pow]
    have h1 : (⟨d.1, thirdLayer_le_commutator d.2⟩ : A) ^ p = 1 := Subtype.ext (by
      simpa using congrArg Subtype.val (hD_exp d))
    rw [h1, map_one]
  have hψD_zpow_dvd : ∀ (d : D) (k : ℤ), (p : ℤ) ∣ k →
      ψ ⟨d.1, thirdLayer_le_commutator d.2⟩ ^ k = 1 := fun d k ⟨r, hr⟩ => by
    rw [hr, zpow_mul, zpow_natCast, hψD_pow d, one_zpow]
  have hψ_pair_M : ∀ (a₀ : A) (g : G), g ∈ M → ψ (pairOf a₀.1 g) = 1 :=
    fun a₀ g hg => hg a₀
  have hψ_triple_M3 : ∀ (x y z : G), z ∈ M → ψ (tripleOf x y z) = 1 := fun x y z hz =>
    hψ_pair_M (pairOf x y) z hz
  -- Define `J := M / A ≤ V`, `sV := mk' A s`, and `πJ : M →* J`.
  let J : Subgroup V := M.map (QuotientGroup.mk' A)
  have hJ_mem : ∀ g : G, QuotientGroup.mk' A g ∈ J ↔ g ∈ M := fun g => by
    constructor
    · rintro ⟨g', hg', heq⟩
      have hdiff : g'⁻¹ * g ∈ A := (QuotientGroup.eq_one_iff _).mp (by
        change QuotientGroup.mk' A (g'⁻¹ * g) = 1
        rw [map_mul, map_inv, heq, inv_mul_cancel])
      have h1 : g = g' * (g'⁻¹ * g) := by group
      rw [h1]; exact mul_mem hg' (hA_le_M hdiff)
    · intro hg; exact ⟨g, hg, rfl⟩
  have hJ_idx : Nat.card (V ⧸ J) = p := by
    let φJM : (G ⧸ M) ≃* (V ⧸ J) :=
      { toFun := QuotientGroup.lift M ((QuotientGroup.mk' J).comp (QuotientGroup.mk' A))
          fun g hg => by
            change QuotientGroup.mk' J (QuotientGroup.mk' A g) = 1
            exact (QuotientGroup.eq_one_iff _).mpr ((hJ_mem g).mpr hg)
        invFun := QuotientGroup.lift J (QuotientGroup.lift A (QuotientGroup.mk' M) fun a₀ ha₀ =>
            (QuotientGroup.eq_one_iff a₀).mpr (hA_le_M ha₀)) fun v hv => by
          obtain ⟨g, hg, rfl⟩ := hv
          change QuotientGroup.mk' M g = 1
          exact (QuotientGroup.eq_one_iff g).mpr hg
        left_inv := fun x => by obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M x; rfl
        right_inv := fun y => by
          obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective J y
          obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective A v
          rfl
        map_mul' := map_mul _ }
    rw [← Nat.card_congr φJM.toEquiv, hM_card_p]
  let sV : V := QuotientGroup.mk' A s
  let πJ : M →* J :=
    ((QuotientGroup.mk' A).comp M.subtype).codRestrict J fun m' => ⟨m'.1, m'.2, rfl⟩
  have hπJ_surj : Function.Surjective πJ := fun j => by
    obtain ⟨g, hg, hgj⟩ := j.2; exact ⟨⟨g, hg⟩, Subtype.ext hgj⟩
  have hfib_M : ∀ f : J → ℂ,
      (∑ m' : M, f (πJ m')) = (Fintype.card A : ℂ) * ∑ j : J, f j := by
    intro f
    let liftJ : J → M := fun j => Classical.choose (hπJ_surj j)
    have hliftJ : ∀ j : J, πJ (liftJ j) = j := fun j => Classical.choose_spec (hπJ_surj j)
    let eJA : J × A ≃ M :=
      { toFun := fun ja => liftJ ja.1 * ⟨ja.2.1, hA_le_M ja.2.2⟩
        invFun := fun m' => (πJ m', ⟨((liftJ (πJ m')).1)⁻¹ * m'.1,
          (QuotientGroup.eq_one_iff _).mp (by
          change QuotientGroup.mk' A (((liftJ (πJ m')).1)⁻¹ * m'.1) = 1
          rw [map_mul, map_inv]
          have h1 : QuotientGroup.mk' A (liftJ (πJ m')).1 = QuotientGroup.mk' A m'.1 :=
            congrArg Subtype.val (hliftJ (πJ m'))
          rw [h1, inv_mul_cancel])⟩)
        left_inv := fun ⟨j, a'⟩ => by
          have ha1 : QuotientGroup.mk' A a'.1 = 1 := (QuotientGroup.eq_one_iff a'.1).mpr a'.2
          have hmk : πJ (liftJ j * ⟨a'.1, hA_le_M a'.2⟩) = j := Subtype.ext (by
            change QuotientGroup.mk' A ((liftJ j).1 * a'.1) = j.1
            rw [map_mul, ha1, mul_one]
            exact congrArg Subtype.val (hliftJ j))
          refine Prod.ext hmk (Subtype.ext ?_)
          change ((liftJ (πJ (liftJ j * ⟨a'.1, hA_le_M a'.2⟩))).1)⁻¹ *
            ((liftJ j).1 * a'.1) = a'.1
          rw [hmk]; group
        right_inv := fun m' => Subtype.ext (by
          change (liftJ (πJ m')).1 * (((liftJ (πJ m')).1)⁻¹ * m'.1) = m'.1; group) }
    calc ∑ m' : M, f (πJ m')
        = ∑ ja : J × A, f (πJ (liftJ ja.1 * ⟨ja.2.1, hA_le_M ja.2.2⟩)) :=
            (Fintype.sum_equiv eJA _ _ fun _ => rfl).symm
      _ = ∑ ja : J × A, f ja.1 := Finset.sum_congr rfl fun ⟨j, a'⟩ _ => by
            congr 1; apply Subtype.ext
            change QuotientGroup.mk' A ((liftJ j).1 * a'.1) = j.1
            have ha1 : QuotientGroup.mk' A a'.1 = 1 := (QuotientGroup.eq_one_iff a'.1).mpr a'.2
            rw [map_mul, ha1, mul_one]
            exact congrArg Subtype.val (hliftJ j)
      _ = (Fintype.card A : ℂ) * ∑ j : J, f j := by
            rw [Fintype.sum_prod_type]
            simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  -- Twist character `ηJ : J →* Multiplicative (ZMod N)` given by `j ↦ ψ (tripleV sV j sV)`.
  let ψD : D →* Multiplicative (ZMod N) := ψ.comp (Subgroup.inclusion thirdLayer_le_commutator)
  let ηJ : J →* Multiplicative (ZMod N) :=
    { toFun := fun j => ψD (tripleV h3 sV j.1 sV)
      map_one' := by
        change ψD (tripleV h3 sV 1 sV) = 1
        rw [map_one (tripleV h3 sV), MonoidHom.one_apply, map_one]
      map_mul' := fun j₁ j₂ => by
        change ψD (tripleV h3 sV (j₁.1 * j₂.1) sV) =
          ψD (tripleV h3 sV j₁.1 sV) * ψD (tripleV h3 sV j₂.1 sV)
        rw [map_mul (tripleV h3 sV), MonoidHom.mul_apply, map_mul] }
  have hηJ_pow : ∀ j : J, ηJ j ^ p = 1 := fun j => hψD_pow (tripleV h3 sV j.1 sV)
  have hηJ_zpow_dvd : ∀ (j : J) (t : ℤ), (p : ℤ) ∣ t → ηJ j ^ t = 1 := by
    rintro j t ⟨r, hr⟩
    rw [hr, zpow_mul, zpow_natCast, hηJ_pow j, one_zpow]
  have htriple_M3 : ∀ (u v : V) (j : J), ψD (tripleV h3 u v j.1) = 1 := fun u v j => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective A u
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective A v
    obtain ⟨z, hz, hzj⟩ := j.2
    rw [← hzj]
    have h1 : (Subgroup.inclusion thirdLayer_le_commutator)
        (tripleV h3 (QuotientGroup.mk' A x) (QuotientGroup.mk' A y) (QuotientGroup.mk' A z)) =
        tripleOf x y z := Subtype.ext rfl
    change ψ _ = 1; rw [h1]; exact hψ_triple_M3 x y z hz
  have htriple_MM : ∀ (j₁ j₂ : J) (w : V), ψD (tripleV h3 j₁.1 j₂.1 w) = 1 := by
    intro j₁ j₂ w
    have hjac := congrArg ψD (tripleV_jacobi h3 j₁.1 j₂.1 w)
    rw [map_mul, map_mul, map_one, htriple_M3 j₂.1 w j₁, htriple_M3 w j₁.1 j₂,
      mul_one, mul_one] at hjac
    exact hjac
  have htriple_ss : ∀ (u : V), ψD (tripleV h3 sV sV u) = 1 := fun u => by
    rw [tripleV_self h3 sV u, map_one]
  have htriple_ms : ∀ j : J, ψD (tripleV h3 j.1 sV sV) = (ηJ j)⁻¹ := fun j => by
    have h1 : tripleV h3 j.1 sV sV = (tripleV h3 sV j.1 sV)⁻¹ := by
      obtain ⟨g, _, hgj⟩ := j.2
      rw [← hgj, show sV = QuotientGroup.mk' A s from rfl, tripleV_eq_bracketAV,
        tripleV_eq_bracketAV]
      have hpair : pairOf g s = (pairOf s g)⁻¹ := Subtype.ext (by
        rw [coe_pairOf, Subgroup.coe_inv, coe_pairOf, commutatorElement_inv])
      rw [hpair, map_inv, MonoidHom.inv_apply]
    rw [h1, map_inv]; rfl
  -- Exact expansion of triples in coset coordinates.
  let aZ : Fin m → ℤ := fun i => ((a i).val : ℤ)
  have htriple_expand : ∀ (i j l : Fin m) (mf : Fin m → M),
      ψ (tripleOf (s ^ (a i).val * (mf i).1) (s ^ (a j).val * (mf j).1)
        (s ^ (a l).val * (mf l).1)) =
      ηJ (πJ (mf j)) ^ (aZ i * aZ l) * ηJ (πJ (mf i)) ^ (-(aZ j * aZ l)) := by
    intro i j l mf
    have hmk : ∀ t : Fin m, QuotientGroup.mk' A (s ^ (a t).val * (mf t).1) =
        sV ^ (a t).val * (πJ (mf t)).1 := fun t => by rw [map_mul, map_pow]; rfl
    change ψD (tripleV h3 (QuotientGroup.mk' A (s ^ (a i).val * (mf i).1))
      (QuotientGroup.mk' A (s ^ (a j).val * (mf j).1))
      (QuotientGroup.mk' A (s ^ (a l).val * (mf l).1))) = _
    rw [hmk i, hmk j, hmk l]
    rw [map_mul (tripleV h3 _ _), map_mul, htriple_M3 _ _ (πJ (mf l)), mul_one]
    rw [map_mul (tripleV h3), MonoidHom.mul_apply, MonoidHom.mul_apply, map_mul,
      map_mul (tripleV h3 _), MonoidHom.mul_apply, map_mul (tripleV h3 _), MonoidHom.mul_apply,
      map_mul, map_mul, htriple_MM (πJ (mf i)) (πJ (mf j)), mul_one]
    rw [map_pow (tripleV h3), MonoidHom.pow_apply, MonoidHom.pow_apply,
      map_pow (tripleV h3 sV), MonoidHom.pow_apply, map_pow (tripleV h3 sV sV),
      map_pow, map_pow, map_pow, htriple_ss, one_pow, one_pow, one_pow, one_mul]
    rw [MonoidHom.pow_apply, MonoidHom.pow_apply,
      map_pow (tripleV h3 sV (πJ (mf j)).1), map_pow, map_pow]
    rw [map_pow (tripleV h3 (πJ (mf i)).1), MonoidHom.pow_apply,
      map_pow (tripleV h3 (πJ (mf i)).1 sV), map_pow, map_pow, htriple_ms]
    have h1 : ψD (tripleV h3 sV (πJ (mf j)).1 sV) = ηJ (πJ (mf j)) := rfl
    rw [h1]
    simp only [aZ, ← zpow_natCast, ← zpow_mul, zpow_neg, inv_zpow]
    congr 1
    · congr 1; ring
    · congr 2; ring
  let d : Fin m → ℤ := fun t =>
    (∑ r : Fin m × Fin m × Fin m,
      if r.2.1 = t then W.c (r.1.succ, r.2.1.succ, r.2.2.succ) * (aZ r.1 * aZ r.2.2) else 0) +
    (∑ r : Fin m × Fin m × Fin m,
      if r.1 = t then W.c (r.1.succ, r.2.1.succ, r.2.2.succ) * (-(aZ r.2.1 * aZ r.2.2)) else 0)
  have hd_balance : ∑ t : Fin m, aZ t * d t = 0 := by
    have h1 : (∑ t : Fin m, aZ t * ∑ r : Fin m × Fin m × Fin m,
          if r.2.1 = t then W.c (r.1.succ, r.2.1.succ, r.2.2.succ) * (aZ r.1 * aZ r.2.2) else 0) =
        ∑ r : Fin m × Fin m × Fin m,
          aZ r.2.1 * (W.c (r.1.succ, r.2.1.succ, r.2.2.succ) * (aZ r.1 * aZ r.2.2)) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have h2 : (∑ t : Fin m, aZ t * ∑ r : Fin m × Fin m × Fin m,
          if r.1 = t then W.c (r.1.succ, r.2.1.succ, r.2.2.succ) * (-(aZ r.2.1 * aZ r.2.2))
          else 0) =
        ∑ r : Fin m × Fin m × Fin m,
          aZ r.1 * (W.c (r.1.succ, r.2.1.succ, r.2.2.succ) * (-(aZ r.2.1 * aZ r.2.2))) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [d, mul_add, Finset.sum_add_distrib]
    rw [h1, h2, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun r _ => by ring
  have htriple_prod : ∀ mf : Fin m → M,
      (∏ r : Fin m × Fin m × Fin m,
        ψ (tripleOf (s ^ (a r.1).val * (mf r.1).1) (s ^ (a r.2.1).val * (mf r.2.1).1)
          (s ^ (a r.2.2).val * (mf r.2.2).1) ^ W.c (r.1.succ, r.2.1.succ, r.2.2.succ))) =
      ∏ t : Fin m, ηJ (πJ (mf t)) ^ d t := by
    intro mf
    simp_rw [map_zpow, htriple_expand, mul_zpow, ← zpow_mul, Finset.prod_mul_distrib]
    have hA1 : (∏ r : Fin m × Fin m × Fin m,
        ηJ (πJ (mf r.2.1)) ^ (aZ r.1 * aZ r.2.2 * W.c (r.1.succ, r.2.1.succ, r.2.2.succ))) =
        ∏ t : Fin m, ηJ (πJ (mf t)) ^ (∑ r : Fin m × Fin m × Fin m,
          if r.2.1 = t then W.c (r.1.succ, r.2.1.succ, r.2.2.succ) * (aZ r.1 * aZ r.2.2)
          else 0) := by
      have h1 : ∀ t : Fin m, ηJ (πJ (mf t)) ^ (∑ r : Fin m × Fin m × Fin m,
            if r.2.1 = t then W.c (r.1.succ, r.2.1.succ, r.2.2.succ) * (aZ r.1 * aZ r.2.2)
            else 0) =
          ∏ r : Fin m × Fin m × Fin m,
            if r.2.1 = t then
              ηJ (πJ (mf r.2.1)) ^ (aZ r.1 * aZ r.2.2 * W.c (r.1.succ, r.2.1.succ, r.2.2.succ))
            else 1 := fun t => by
        rw [zpow_sum_aux]
        refine Finset.prod_congr rfl fun r _ => ?_
        split_ifs with h
        · rw [h, mul_comm (W.c _)]
        · rw [zpow_zero]
      simp_rw [h1]; rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun r _ => by
        rw [Finset.prod_ite_eq]; exact (ite_eq_left (Finset.mem_univ _)).symm
    have hA2 : (∏ r : Fin m × Fin m × Fin m,
        ηJ (πJ (mf r.1)) ^ (-(aZ r.2.1 * aZ r.2.2) * W.c (r.1.succ, r.2.1.succ, r.2.2.succ))) =
        ∏ t : Fin m, ηJ (πJ (mf t)) ^ (∑ r : Fin m × Fin m × Fin m,
          if r.1 = t then W.c (r.1.succ, r.2.1.succ, r.2.2.succ) * (-(aZ r.2.1 * aZ r.2.2))
          else 0) := by
      have h1 : ∀ t : Fin m, ηJ (πJ (mf t)) ^ (∑ r : Fin m × Fin m × Fin m,
            if r.1 = t then W.c (r.1.succ, r.2.1.succ, r.2.2.succ) * (-(aZ r.2.1 * aZ r.2.2))
            else 0) =
          ∏ r : Fin m × Fin m × Fin m,
            if r.1 = t then
              ηJ (πJ (mf r.1)) ^ (-(aZ r.2.1 * aZ r.2.2) * W.c (r.1.succ, r.2.1.succ, r.2.2.succ))
            else 1 := fun t => by
        rw [zpow_sum_aux]
        refine Finset.prod_congr rfl fun r _ => ?_
        split_ifs with h
        · rw [h, mul_comm (W.c _)]
        · rw [zpow_zero]
      simp_rw [h1]; rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun r _ => by
        rw [Finset.prod_ite_eq]; exact (ite_eq_left (Finset.mem_univ _)).symm
    rw [hA1, hA2, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun t _ => by rw [← zpow_add]
  -- Pull out the `x`-character `φx : A →* Multiplicative (ZMod N)` and factor the box.
  let φx : A →* Multiplicative (ZMod N) :=
    { toFun := fun x => ψ (x ^ W.n * ∏ i : Fin m, pairOf x.1 (s ^ (a i).val) ^ W.b i)
      map_one' := by
        simp only [one_zpow, one_mul, Subgroup.coe_one]
        have h1 : (∏ i : Fin m, pairOf (1 : G) (s ^ (a i).val) ^ W.b i) = 1 :=
          Finset.prod_eq_one fun i _ => by
            have hp1 : pairOf (1 : G) (s ^ (a i).val) = 1 := Subtype.ext (by simp [coe_pairOf])
            rw [hp1, one_zpow]
        rw [h1, map_one]
      map_mul' := fun x₁ x₂ => by
        rw [mul_zpow]
        have hpr : (∏ i : Fin m, pairOf (x₁.1 * x₂.1) (s ^ (a i).val) ^ W.b i) =
            (∏ i : Fin m, pairOf x₁.1 (s ^ (a i).val) ^ W.b i) *
            (∏ i : Fin m, pairOf x₂.1 (s ^ (a i).val) ^ W.b i) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ => by
            rw [pairOf_mul_commutator_left h3 _ x₂.2, mul_zpow]
        change ψ ((x₁ ^ W.n * x₂ ^ W.n) *
          ∏ i : Fin m, pairOf (x₁.1 * x₂.1) (s ^ (a i).val) ^ W.b i) = _
        rw [hpr, map_mul, map_mul, map_mul, map_mul, map_mul]
        ac_rfl }
  have hx_indep : ∀ (x : A) (mf : Fin m → M),
      ψ (x ^ W.n * ∏ i : Fin m, pairOf x.1 (s ^ (a i).val * (mf i).1) ^ W.b i) = φx x := by
    intro x mf
    rw [map_mul, map_prod]
    change ψ (x ^ W.n) * _ = ψ (x ^ W.n * _)
    rw [map_mul, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have hbr : pairOf x.1 (s ^ (a i).val * (mf i).1) =
        pairOf x.1 (s ^ (a i).val) * pairOf x.1 (mf i).1 :=
      Subtype.ext (bracket_mul_right h3 x.2 (s ^ (a i).val) (mf i).1)
    rw [hbr, mul_zpow, map_mul, map_zpow, map_zpow,
      hψ_pair_M x (mf i).1 (mf i).2, one_zpow, mul_one]
  let SpareIdx := {i : Fin m // 2 * q ≤ i.val}
  let pairSum : Fin q → ℂ := fun k =>
    ∑ uv : M × M, eC (ψ (pairOf (s ^ (a ⟨2 * k.val, by omega⟩).val * uv.1.1)
      (s ^ (a ⟨2 * k.val + 1, by omega⟩).val * uv.2.1) ^ diag k) *
      ηJ (πJ uv.1) ^ d ⟨2 * k.val, by omega⟩ *
      ηJ (πJ uv.2) ^ d ⟨2 * k.val + 1, by omega⟩)
  let spareSum : SpareIdx → ℂ := fun i => ∑ z : M, eC (ηJ (πJ z) ^ d i.1)
  have hbox_fact : (∑ x : A, ∑ mf : Fin m → M,
        eC (ψ (evalA x (fun i => s ^ (a i).val * (mf i).1)))) =
      (∑ x : A, eC (φx x)) * (∏ k : Fin q, pairSum k) * (∏ i : SpareIdx, spareSum i) := by
    have hterm : ∀ (x : A) (mf : Fin m → M),
        eC (ψ (evalA x (fun i => s ^ (a i).val * (mf i).1))) =
        eC (φx x) *
        (∏ k : Fin q,
          eC (ψ (pairOf (s ^ (a ⟨2 * k.val, by omega⟩).val * (mf ⟨2 * k.val, by omega⟩).1)
            (s ^ (a ⟨2 * k.val + 1, by omega⟩).val *
              (mf ⟨2 * k.val + 1, by omega⟩).1) ^ diag k) *
          ηJ (πJ (mf ⟨2 * k.val, by omega⟩)) ^ d ⟨2 * k.val, by omega⟩ *
          ηJ (πJ (mf ⟨2 * k.val + 1, by omega⟩)) ^ d ⟨2 * k.val + 1, by omega⟩)) *
        (∏ i : SpareIdx, eC (ηJ (πJ (mf i.1)) ^ d i.1)) := by
      intro x mf
      dsimp only [evalA]
      rw [evalA_smith_eq h3 hsmith, map_mul ψ, map_mul ψ, map_mul eC, map_mul eC,
        hx_indep x mf, map_prod ψ, map_prod ψ, htriple_prod mf,
        prod_finm_split hq (fun t => ηJ (πJ (mf t)) ^ d t)]
      simp only [map_mul, map_prod]
      rw [← mul_assoc (eC (φx x) * ∏ k, _), mul_assoc (eC (φx x)),
        ← Finset.prod_mul_distrib]
      congr 1; congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [mul_assoc]
    have hpull_x : ∀ x : A,
        (∑ mf : Fin m → M, eC (ψ (evalA x (fun i => s ^ (a i).val * (mf i).1)))) =
        eC (φx x) * ∑ mf : Fin m → M,
          (∏ k : Fin q, eC (ψ (pairOf (s ^ (a ⟨2 * k.val, by omega⟩).val *
                (mf ⟨2 * k.val, by omega⟩).1)
              (s ^ (a ⟨2 * k.val + 1, by omega⟩).val *
                (mf ⟨2 * k.val + 1, by omega⟩).1) ^ diag k) *
            ηJ (πJ (mf ⟨2 * k.val, by omega⟩)) ^ d ⟨2 * k.val, by omega⟩ *
            ηJ (πJ (mf ⟨2 * k.val + 1, by omega⟩)) ^ d ⟨2 * k.val + 1, by omega⟩)) *
          (∏ i : SpareIdx, eC (ηJ (πJ (mf i.1)) ^ d i.1)) := fun x => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun mf _ => by rw [hterm x mf, mul_assoc]
    simp_rw [hpull_x, ← Finset.sum_mul]
    rw [mul_assoc (∑ x : A, eC (φx x))]
    congr 1
    calc ∑ mf : Fin m → M,
          (∏ k : Fin q, eC (ψ (pairOf (s ^ (a ⟨2 * k.val, by omega⟩).val *
                (mf ⟨2 * k.val, by omega⟩).1)
              (s ^ (a ⟨2 * k.val + 1, by omega⟩).val *
                (mf ⟨2 * k.val + 1, by omega⟩).1) ^ diag k) *
            ηJ (πJ (mf ⟨2 * k.val, by omega⟩)) ^ d ⟨2 * k.val, by omega⟩ *
            ηJ (πJ (mf ⟨2 * k.val + 1, by omega⟩)) ^ d ⟨2 * k.val + 1, by omega⟩)) *
          (∏ i : SpareIdx, eC (ηJ (πJ (mf i.1)) ^ d i.1))
        = ∑ pr : (Fin q → M × M) × (SpareIdx → M),
            (∏ k : Fin q, eC (ψ (pairOf (s ^ (a ⟨2 * k.val, by omega⟩).val * (pr.1 k).1.1)
                (s ^ (a ⟨2 * k.val + 1, by omega⟩).val * (pr.1 k).2.1) ^ diag k) *
              ηJ (πJ (pr.1 k).1) ^ d ⟨2 * k.val, by omega⟩ *
              ηJ (πJ (pr.1 k).2) ^ d ⟨2 * k.val + 1, by omega⟩)) *
            (∏ i : SpareIdx, eC (ηJ (πJ (pr.2 i)) ^ d i.1)) :=
            Fintype.sum_equiv (splitFinPairs hq) _ _ fun _ => rfl
      _ = (∑ pr : Fin q → M × M, ∏ k : Fin q,
              eC (ψ (pairOf (s ^ (a ⟨2 * k.val, by omega⟩).val * (pr k).1.1)
                  (s ^ (a ⟨2 * k.val + 1, by omega⟩).val * (pr k).2.1) ^ diag k) *
                ηJ (πJ (pr k).1) ^ d ⟨2 * k.val, by omega⟩ *
                ηJ (πJ (pr k).2) ^ d ⟨2 * k.val + 1, by omega⟩)) *
            (∑ sp : SpareIdx → M, ∏ i : SpareIdx, eC (ηJ (πJ (sp i)) ^ d i.1)) := by
            rw [Fintype.sum_prod_type]
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = (∏ k : Fin q, pairSum k) * (∏ i : SpareIdx, spareSum i) := by
            congr 1
            · exact (Fintype.prod_sum (fun k (uv : M × M) =>
                eC (ψ (pairOf (s ^ (a ⟨2 * k.val, by omega⟩).val * uv.1.1)
                    (s ^ (a ⟨2 * k.val + 1, by omega⟩).val * uv.2.1) ^ diag k) *
                  ηJ (πJ uv.1) ^ d ⟨2 * k.val, by omega⟩ *
                  ηJ (πJ uv.2) ^ d ⟨2 * k.val + 1, by omega⟩))).symm
            · exact (Fintype.prod_sum
                (fun (i : SpareIdx) (z : M) => eC (ηJ (πJ z) ^ d i.1))).symm
  change IsNonnegReal (∑ x : A, ∑ mf : Fin m → M,
    eC (ψ (evalA x (fun i => s ^ (a i).val * (mf i).1))))
  rw [hbox_fact]
  have hx_nn : IsNonnegReal (∑ x : A, eC (φx x)) := isNonnegReal_sum_zmodCharC_hom hN φx
  have hspare_nn : ∀ i : SpareIdx, IsNonnegReal (spareSum i) := fun i =>
    isNonnegReal_sum_zmodCharC_hom hN ((zpowGroupHom (d i.1)).comp (ηJ.comp πJ))
  by_cases hspare_zero : ∃ i : SpareIdx, spareSum i = 0
  · obtain ⟨i₀, hi₀⟩ := hspare_zero
    have h0 : (∏ i : SpareIdx, spareSum i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀
    rw [h0, mul_zero]; exact isNonnegReal_zero
  push Not at hspare_zero
  have pairSum_unit_nn : ∀ (k : Fin q), ¬ (p : ℤ) ∣ diag k → IsNonnegReal (pairSum k) := by
    intro k hpk
    obtain ⟨B, hB, hBalt⟩ := exists_altBichar_on_J h3 ψ (diag k)
    have ha0 := ha_unit k hpk
    have hrew : pairSum k = ((Fintype.card A * Fintype.card A : ℕ) : ℂ) *
        ∑ u : J, ∑ v : J, eC (B u v * ηJ u ^ d ⟨2 * k.val, by omega⟩ *
          ηJ v ^ d ⟨2 * k.val + 1, by omega⟩) := by
      dsimp only [pairSum]
      rw [Fintype.sum_prod_type]
      have h0 : ∀ u v : M,
          ψ (pairOf (s ^ (a ⟨2 * k.val, by omega⟩).val * u.1)
            (s ^ (a ⟨2 * k.val + 1, by omega⟩).val * v.1) ^ diag k) =
          B (πJ u) (πJ v) := fun u v => by
        rw [ha0.1, ha0.2, pow_zero, one_mul, one_mul]; exact (hB u v).symm
      simp_rw [h0]
      have h1 : ∀ u : M, (∑ v : M, eC (B (πJ u) (πJ v) *
            ηJ (πJ u) ^ d ⟨2 * k.val, by omega⟩ *
            ηJ (πJ v) ^ d ⟨2 * k.val + 1, by omega⟩)) =
          (Fintype.card A : ℂ) * ∑ v : J, eC (B (πJ u) v *
            ηJ (πJ u) ^ d ⟨2 * k.val, by omega⟩ *
            ηJ v ^ d ⟨2 * k.val + 1, by omega⟩) :=
        fun u => hfib_M (fun v : J => eC (B (πJ u) v *
          ηJ (πJ u) ^ d ⟨2 * k.val, by omega⟩ * ηJ v ^ d ⟨2 * k.val + 1, by omega⟩))
      simp_rw [h1, ← Finset.mul_sum]
      rw [hfib_M (fun u : J => ∑ v : J, eC (B u v *
        ηJ u ^ d ⟨2 * k.val, by omega⟩ * ηJ v ^ d ⟨2 * k.val + 1, by omega⟩)),
        Nat.cast_mul, mul_assoc]
    rw [hrew]
    exact isNonnegReal_mul (isNonnegReal_natCast _)
      (isNonnegReal_sum_altBichar_twisted hN B hBalt ηJ _ _)
  have pairSum_nonunit_eq : ∀ (k : Fin q) (_ : (p : ℤ) ∣ diag k)
      (B : V →* V →* Multiplicative (ZMod N)),
      (∀ x y : G, B (QuotientGroup.mk' A x) (QuotientGroup.mk' A y) =
        ψ (pairOf x y ^ diag k)) →
      pairSum k = ((Fintype.card A * Fintype.card A : ℕ) : ℂ) *
        ∑ u : J, ∑ v : J,
          eC (B (sV ^ (a ⟨2 * k.val, by omega⟩).val * u.1)
                (sV ^ (a ⟨2 * k.val + 1, by omega⟩).val * v.1) *
              ηJ u ^ d ⟨2 * k.val, by omega⟩ *
              ηJ v ^ d ⟨2 * k.val + 1, by omega⟩) := by
    intro k _ B hB
    dsimp only [pairSum]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ u : M,
        (∑ v : M, eC (ψ (pairOf (s ^ (a ⟨2 * k.val, by omega⟩).val * u.1)
            (s ^ (a ⟨2 * k.val + 1, by omega⟩).val * v.1) ^ diag k) *
          ηJ (πJ u) ^ d ⟨2 * k.val, by omega⟩ *
          ηJ (πJ v) ^ d ⟨2 * k.val + 1, by omega⟩)) =
        (Fintype.card A : ℂ) * ∑ v : J,
          eC (B (sV ^ (a ⟨2 * k.val, by omega⟩).val * (πJ u).1)
                (sV ^ (a ⟨2 * k.val + 1, by omega⟩).val * v.1) *
              ηJ (πJ u) ^ d ⟨2 * k.val, by omega⟩ *
              ηJ v ^ d ⟨2 * k.val + 1, by omega⟩) := fun u => by
      rw [← hfib_M (fun v : J => eC (B (sV ^ (a ⟨2 * k.val, by omega⟩).val * (πJ u).1)
        (sV ^ (a ⟨2 * k.val + 1, by omega⟩).val * v.1) *
        ηJ (πJ u) ^ d ⟨2 * k.val, by omega⟩ * ηJ v ^ d ⟨2 * k.val + 1, by omega⟩))]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← hB, map_mul (QuotientGroup.mk' A), map_pow (QuotientGroup.mk' A),
        map_mul (QuotientGroup.mk' A), map_pow (QuotientGroup.mk' A)]
      rfl
    simp_rw [hinner, ← Finset.mul_sum]
    rw [hfib_M (fun u : J => ∑ v : J, eC (B (sV ^ (a ⟨2 * k.val, by omega⟩).val * u.1)
      (sV ^ (a ⟨2 * k.val + 1, by omega⟩).val * v.1) *
      ηJ u ^ d ⟨2 * k.val, by omega⟩ * ηJ v ^ d ⟨2 * k.val + 1, by omega⟩)),
      Nat.cast_mul, mul_assoc]
  -- **Subcase 1a: `ηJ` is trivial.**
  by_cases hη_triv : ∀ j : J, ηJ j = 1
  · refine isNonnegReal_mul (isNonnegReal_mul hx_nn ?_)
      (isNonnegReal_prod _ _ fun i _ => hspare_nn i)
    refine isNonnegReal_prod _ _ fun k _ => ?_
    by_cases hpk : (p : ℤ) ∣ diag k
    · obtain ⟨B, hB, hBalt⟩ :=
        exists_altBichar_on_quot h3 ψ (diag k) fun d' => hψD_zpow_dvd d' (diag k) hpk
      rw [pairSum_nonunit_eq k hpk B hB]
      simp_rw [hη_triv, one_zpow, mul_one]
      exact isNonnegReal_mul (isNonnegReal_natCast _)
        (isNonnegReal_sum_altBichar_cosets (p := p) hN J (Or.inr hJ_idx) B hBalt _ _)
    · exact pairSum_unit_nn k hpk
  -- **Subcase 1b: `ηJ` is nontrivial of exact order `p`.**
  push Not at hη_triv
  obtain ⟨j₀, hj₀⟩ := hη_triv
  have hη_dvd_of_triv : ∀ t : ℤ, (∀ j : J, ηJ j ^ t = 1) → (p : ℤ) ∣ t := by
    intro t hall
    by_contra hndvd
    have hcop : IsCoprime (p : ℤ) t :=
      (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr hndvd
    obtain ⟨u, v, huv⟩ := hcop
    have h1 : ηJ j₀ = 1 := by
      calc ηJ j₀ = ηJ j₀ ^ (u * (p : ℤ) + v * t) := by rw [huv, zpow_one]
        _ = (ηJ j₀ ^ (p : ℤ)) ^ u * (ηJ j₀ ^ t) ^ v := by
              rw [zpow_add, mul_comm u (p : ℤ), zpow_mul, mul_comm v t, zpow_mul]
        _ = 1 := by rw [zpow_natCast, hηJ_pow j₀, hall j₀, one_zpow, one_zpow, mul_one]
    exact hj₀ h1
  have hspare_dvd : ∀ i : SpareIdx, (p : ℤ) ∣ d i.1 := fun i => by
    have hne : spareSum i ≠ 0 := hspare_zero i
    have htriv : ∀ z : M, ((zpowGroupHom (d i.1)).comp (ηJ.comp πJ)) z = 1 := by
      have hs := sum_zmodCharC_hom hN ((zpowGroupHom (d i.1)).comp (ηJ.comp πJ))
      by_contra hnot
      rw [ite_eq_right hnot] at hs
      exact hne hs
    exact hη_dvd_of_triv (d i.1) fun j => by obtain ⟨z, rfl⟩ := hπJ_surj j; exact htriv z
  let UnitSet : Finset (Fin q) := Finset.univ.filter fun k : Fin q => ¬ (p : ℤ) ∣ diag k
  let NonUnitSet : Finset (Fin q) := Finset.univ.filter fun k : Fin q => (p : ℤ) ∣ diag k
  let InactSet : Finset (Fin q) := NonUnitSet.filter fun k : Fin q =>
    (p : ℤ) ∣ d ⟨2 * k.val, by omega⟩ ∧ (p : ℤ) ∣ d ⟨2 * k.val + 1, by omega⟩
  let ActSet : Finset (Fin q) := NonUnitSet.filter fun k : Fin q =>
    ¬ ((p : ℤ) ∣ d ⟨2 * k.val, by omega⟩ ∧ (p : ℤ) ∣ d ⟨2 * k.val + 1, by omega⟩)
  have hpart_q : (∏ k : Fin q, pairSum k) =
      (∏ k ∈ UnitSet, pairSum k) * (∏ k ∈ InactSet, pairSum k) *
      (∏ k ∈ ActSet, pairSum k) := by
    have h1 := Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun k : Fin q => ¬ (p : ℤ) ∣ diag k) pairSum
    have h2 := Finset.prod_filter_mul_prod_filter_not NonUnitSet
      (fun k : Fin q => (p : ℤ) ∣ d ⟨2 * k.val, by omega⟩ ∧
        (p : ℤ) ∣ d ⟨2 * k.val + 1, by omega⟩) pairSum
    have hnu : Finset.univ.filter (fun k : Fin q => ¬ ¬ (p : ℤ) ∣ diag k) = NonUnitSet := by
      ext k; simp [NonUnitSet]
    rw [hnu] at h1; rw [← h1, ← h2, mul_assoc]
  have hunit_nn : IsNonnegReal (∏ k ∈ UnitSet, pairSum k) :=
    isNonnegReal_prod _ _ fun k hk => pairSum_unit_nn k (Finset.mem_filter.mp hk).2
  have hinact_nn : IsNonnegReal (∏ k ∈ InactSet, pairSum k) := by
    refine isNonnegReal_prod _ _ fun k hk => ?_
    have hk_nu := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
    have hk_dv := (Finset.mem_filter.mp hk).2
    obtain ⟨B, hB, hBalt⟩ :=
      exists_altBichar_on_quot h3 ψ (diag k) fun d' => hψD_zpow_dvd d' (diag k) hk_nu
    rw [pairSum_nonunit_eq k hk_nu B hB]
    have hsimp : (∑ u : J, ∑ v : J, eC (B (sV ^ (a ⟨2 * k.val, by omega⟩).val * u.1)
          (sV ^ (a ⟨2 * k.val + 1, by omega⟩).val * v.1) *
        ηJ u ^ d ⟨2 * k.val, by omega⟩ * ηJ v ^ d ⟨2 * k.val + 1, by omega⟩)) =
        ∑ u : J, ∑ v : J, eC (B (sV ^ (a ⟨2 * k.val, by omega⟩).val * u.1)
          (sV ^ (a ⟨2 * k.val + 1, by omega⟩).val * v.1)) :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
        rw [hηJ_zpow_dvd u _ hk_dv.1, hηJ_zpow_dvd v _ hk_dv.2, mul_one, mul_one]
    rw [hsimp]
    exact isNonnegReal_mul (isNonnegReal_natCast _)
      (isNonnegReal_sum_altBichar_cosets (p := p) hN J (Or.inr hJ_idx) B hBalt _ _)
  rw [hpart_q]
  refine isNonnegReal_mul (isNonnegReal_mul hx_nn
    (isNonnegReal_mul (isNonnegReal_mul hunit_nn hinact_nn) ?_))
    (isNonnegReal_prod _ _ fun i _ => hspare_nn i)
  have hS_act_dvd_p : (p : ℤ) ∣ ∑ k ∈ ActSet,
      (aZ ⟨2 * k.val, by omega⟩ * d ⟨2 * k.val, by omega⟩ +
       aZ ⟨2 * k.val + 1, by omega⟩ * d ⟨2 * k.val + 1, by omega⟩) := by
    let gq : Fin q → ℤ := fun k =>
      aZ ⟨2 * k.val, by omega⟩ * d ⟨2 * k.val, by omega⟩ +
      aZ ⟨2 * k.val + 1, by omega⟩ * d ⟨2 * k.val + 1, by omega⟩
    have hq_split : (∑ k : Fin q, gq k) =
        (∑ k ∈ UnitSet, gq k) + (∑ k ∈ InactSet, gq k) + (∑ k ∈ ActSet, gq k) := by
      have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k : Fin q => ¬ (p : ℤ) ∣ diag k) gq
      have h2 := Finset.sum_filter_add_sum_filter_not NonUnitSet
        (fun k : Fin q => (p : ℤ) ∣ d ⟨2 * k.val, by omega⟩ ∧
          (p : ℤ) ∣ d ⟨2 * k.val + 1, by omega⟩) gq
      have hnu : Finset.univ.filter (fun k : Fin q => ¬ ¬ (p : ℤ) ∣ diag k) = NonUnitSet := by
        ext k; simp [NonUnitSet]
      rw [hnu] at h1; rw [← h1, ← h2, add_assoc]
    have hunit0 : (∑ k ∈ UnitSet, gq k) = 0 := Finset.sum_eq_zero fun k hk => by
      have h0 := ha_unit k (Finset.mem_filter.mp hk).2
      simp [gq, aZ, h0.1, h0.2]
    have hinact_p : (p : ℤ) ∣ ∑ k ∈ InactSet, gq k := Finset.dvd_sum fun k hk => by
      have hd' := (Finset.mem_filter.mp hk).2
      exact dvd_add (dvd_mul_of_dvd_right hd'.1 _) (dvd_mul_of_dvd_right hd'.2 _)
    have hspare_p : (p : ℤ) ∣ ∑ i : SpareIdx, aZ i.1 * d i.1 :=
      Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (hspare_dvd i) _
    have hzero : (∑ k ∈ InactSet, gq k) + (∑ k ∈ ActSet, gq k) +
        (∑ i : SpareIdx, aZ i.1 * d i.1) = 0 := by
      have hbal := hd_balance
      rw [sum_finm_split hq (fun t => aZ t * d t)] at hbal
      change (∑ k : Fin q, gq k) + ∑ i : SpareIdx, aZ i.1 * d i.1 = 0 at hbal
      rw [hq_split, hunit0, zero_add] at hbal
      exact hbal
    have hneg : (∑ k ∈ ActSet, gq k) =
        -((∑ k ∈ InactSet, gq k) + ∑ i : SpareIdx, aZ i.1 * d i.1) := by linarith
    change (p : ℤ) ∣ ∑ k ∈ ActSet, gq k
    rw [hneg]
    exact dvd_neg.mpr (dvd_add hinact_p hspare_p)
  let Bfn : Fin q → V →* V →* Multiplicative (ZMod N) := fun k =>
    if hpk : (p : ℤ) ∣ diag k then
      Classical.choose (exists_altBichar_on_quot h3 ψ (diag k)
        fun d0 => hψD_zpow_dvd d0 (diag k) hpk)
    else 1
  have hBfn_spec : ∀ k : Fin q, (hpk : (p : ℤ) ∣ diag k) →
      (∀ x y : G, Bfn k (QuotientGroup.mk' A x) (QuotientGroup.mk' A y) =
        ψ (pairOf x y ^ diag k)) ∧ (∀ v : V, Bfn k v v = 1) := fun k hpk => by
    dsimp only [Bfn]; rw [dite_eq_left hpk]
    exact Classical.choose_spec (exists_altBichar_on_quot h3 ψ (diag k)
      fun d0 => hψD_zpow_dvd d0 (diag k) hpk)
  have hact_prod : (∏ k ∈ ActSet, pairSum k) =
      (∏ _k ∈ ActSet, ((Fintype.card A * Fintype.card A : ℕ) : ℂ)) *
      ∏ k ∈ ActSet, ∑ u : J, ∑ v : J,
        eC (Bfn k (sV ^ (a ⟨2 * k.val, by omega⟩).val * u.1)
              (sV ^ (a ⟨2 * k.val + 1, by omega⟩).val * v.1) *
            ηJ u ^ d ⟨2 * k.val, by omega⟩ * ηJ v ^ d ⟨2 * k.val + 1, by omega⟩) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk_nu : (p : ℤ) ∣ diag k := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
    exact pairSum_nonunit_eq k hk_nu (Bfn k) (hBfn_spec k hk_nu).1
  rw [hact_prod]
  refine isNonnegReal_mul (isNonnegReal_prod _ _ fun _ _ => isNonnegReal_natCast _) ?_
  exact isNonnegReal_sum_active_pairs (p := p) hN (hP.to_quotient A) J hJ_idx sV ηJ hηJ_pow
    ActSet (fun k => a ⟨2 * k.val, by omega⟩) (fun k => a ⟨2 * k.val + 1, by omega⟩)
    (fun k => d ⟨2 * k.val, by omega⟩) (fun k => d ⟨2 * k.val + 1, by omega⟩) Bfn
    (fun k hk => (hBfn_spec k (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2).2)
    (fun k₁ hk₁ k₂ hk₂ hle => by
      obtain ⟨r, hr⟩ := hsmith.2.1 k₁ k₂ hle
      have h1 := (hBfn_spec k₁ (Finset.mem_filter.mp (Finset.mem_filter.mp hk₁).1).2).1
      have h2 := (hBfn_spec k₂ (Finset.mem_filter.mp (Finset.mem_filter.mp hk₂).1).2).1
      refine ⟨r, fun x y => ?_⟩
      obtain ⟨gx, rfl⟩ := QuotientGroup.mk'_surjective A x
      obtain ⟨gy, rfl⟩ := QuotientGroup.mk'_surjective A y
      rw [h1 gx gy, h2 gx gy, ← map_zpow ψ, ← zpow_mul, ← hr])
    (fun k hk => (Finset.mem_filter.mp hk).2) hS_act_dvd_p

/-- **Theorem 25.1:** Let `G` be a finite `p`-group of class `≤ 3` with `D = thirdLayer ⊤` of
exponent `p`, `W` a Smith-form word, and `ψ` a character of `A = commutator G`. If the subgroup
`M = {g ∈ G | ∀ a ∈ A, ψ [a, g] = 1}` has index `[G : M] ≤ p`, then the character sum
`∑ x ∈ A, ∑ y : Fin m → G, ψ (W.eval h3 x y)` is real and nonnegative. -/
theorem isNonnegReal_sum_wordForm_of_index_le_p {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Fintype G] [Fintype (commutator G)]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (hD_exp : ∀ d : thirdLayer (⊤ : Subgroup G), d ^ p = 1)
    {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {W : WordForm m}
    (hsmith : IsSmithForm W q hq diag)
    (ψ : letI := derivedCommGroup h3
      commutator G →* Multiplicative (ZMod (Nat.card (commutator G))))
    (hM_idx : Nat.card (G ⧸ actionKerSubgroup h3 ψ) ≤ p) :
    IsNonnegReal (let := derivedCommGroup h3
      ∑ x : commutator G, ∑ y : Fin m → G,
        zmodCharC (Nat.card (commutator G)) Nat.card_pos.ne'
          (ψ ⟨W.eval h3 x.1 y, by
            unfold WordForm.eval
            exact mul_mem (zpow_mem x.2 _) (Subtype.property _)⟩)) := by
  classical
  have hp : p.Prime := Fact.out
  let : CommGroup (commutator G) := derivedCommGroup h3
  let A := commutator G
  let M := actionKerSubgroup h3 ψ
  let N := Nat.card A
  have hN : N ≠ 0 := Nat.card_pos.ne'
  let eC := zmodCharC N hN
  -- **Case 0: `M = ⊤`.**
  by_cases hM_top : M = ⊤
  · exact isNonnegReal_sum_wordForm_of_actionKer_top (p := p) hN h3 hsmith ψ hM_top
  -- **Case 1: `M ≠ ⊤`, so `[G : M] = p`.**
  have hA_le_M : A ≤ M := fun a' ha' a => by
    have h1 : pairOf a.1 a' = 1 := Subtype.ext (by
      rw [coe_pairOf, Subgroup.coe_one, commutatorElement_eq_one_iff_mul_comm]
      exact congrArg Subtype.val (mul_comm a ⟨a', ha'⟩))
    rw [h1, map_one]
  have hM_normal : M.Normal :=
    { conj_mem := fun g hg x => by
        have hcomm : x * g * x⁻¹ * g⁻¹ ∈ A := bracket_mem x g
        have h1 : x * g * x⁻¹ = (x * g * x⁻¹ * g⁻¹) * g := by group
        rw [h1]; exact mul_mem (hA_le_M hcomm) hg }
  have hM_card_p : Nat.card (G ⧸ M) = p := by
    have hP_GM : IsPGroup p (G ⧸ M) := hP.to_quotient M
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP_GM
    have hne1 : Nat.card (G ⧸ M) ≠ 1 := by
      intro h1
      have : Subsingleton (G ⧸ M) := (Nat.card_eq_one_iff_exists.mp h1).elim fun x hx =>
        ⟨fun a b => by rw [hx a, hx b]⟩
      exact hM_top (eq_top_iff.mpr fun g _ =>
        (QuotientGroup.eq_one_iff g).mp (Subsingleton.elim _ _))
    have hk_ge1 : 1 ≤ k := by
      by_contra h0; have hk0 : k = 0 := by omega
      rw [hk0, pow_zero] at hk; exact hne1 hk
    have hk_le1 : k ≤ 1 := by
      by_contra hgt
      have hle : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos (by omega)
      have hp2 : p < p ^ 2 := by nlinarith [hp.two_le]
      have hidx' : p ^ k ≤ p := hk ▸ hM_idx
      omega
    have hk1 : k = 1 := by omega
    rw [hk, hk1, pow_one]
  -- Coset coordinates `G ≃ Fin p × M` via generator `s` of `G ⧸ M`.
  have hex_s : ∃ s : G, QuotientGroup.mk' M s ≠ 1 := by
    by_contra hall; push Not at hall
    exact hM_top (eq_top_iff.mpr fun g _ => (QuotientGroup.eq_one_iff g).mp (hall g))
  obtain ⟨s, hs_ne⟩ := hex_s
  have hs_ord : orderOf (QuotientGroup.mk' M s) = p := by
    have hdvd : orderOf (QuotientGroup.mk' M s) ∣ p :=
      hM_card_p ▸ orderOf_dvd_natCard (QuotientGroup.mk' M s)
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
    · exact absurd (orderOf_eq_one_iff.mp h1) hs_ne
    · exact hp'
  have hcoset_inj : Function.Injective (fun am : Fin p × M => s ^ am.1.val * am.2.1) := by
    rintro ⟨a₁, m₁⟩ ⟨a₂, m₂⟩ heq
    have hmk := congrArg (QuotientGroup.mk' M) heq
    have hm1 : QuotientGroup.mk' M m₁.1 = 1 := (QuotientGroup.eq_one_iff m₁.1).mpr m₁.2
    have hm2 : QuotientGroup.mk' M m₂.1 = 1 := (QuotientGroup.eq_one_iff m₂.1).mpr m₂.2
    rw [map_mul, map_mul, map_pow, map_pow, hm1, hm2, mul_one, mul_one] at hmk
    have ha : a₁ = a₂ := Fin.ext (by
      have hmod : a₁.val ≡ a₂.val [MOD orderOf (QuotientGroup.mk' M s)] :=
        pow_eq_pow_iff_modEq.mp hmk
      rw [hs_ord] at hmod
      rwa [Nat.ModEq, Nat.mod_eq_of_lt a₁.2, Nat.mod_eq_of_lt a₂.2] at hmod)
    subst ha
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel heq))
  have hcoset_bij : Function.Bijective (fun am : Fin p × M => s ^ am.1.val * am.2.1) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hcoset_inj, ?_⟩
    rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, ← hM_card_p]
    exact (Subgroup.card_eq_card_quotient_mul_card_subgroup M).symm
  let cosetEquiv : Fin p × M ≃ G := Equiv.ofBijective _ hcoset_bij
  have hcoset_mem_M : ∀ (a : Fin p) (m' : M), cosetEquiv (a, m') ∈ M ↔ a.val = 0 := by
    intro a m'
    change s ^ a.val * m'.1 ∈ M ↔ a.val = 0
    have hm1 : QuotientGroup.mk' M m'.1 = 1 := (QuotientGroup.eq_one_iff m'.1).mpr m'.2
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' M (s ^ a.val * m'.1) = 1 ↔ a.val = 0
    rw [map_mul, map_pow, hm1, mul_one, ← orderOf_dvd_iff_pow_eq_one, hs_ord]
    exact ⟨fun hdvd => Nat.eq_zero_of_dvd_of_lt hdvd a.2,
      fun h0 => by rw [h0]; exact dvd_zero p⟩
  let evalA : A → (Fin m → G) → A := fun x y =>
    ⟨W.eval h3 x.1 y, by
      unfold WordForm.eval; exact mul_mem (zpow_mem x.2 _) (Subtype.property _)⟩
  let GoodY : Finset (Fin m → G) := Finset.univ.filter fun y : Fin m → G =>
    ∀ k : Fin q, ¬ (p : ℤ) ∣ diag k →
      y ⟨2 * k.val, by omega⟩ ∈ M ∧ y ⟨2 * k.val + 1, by omega⟩ ∈ M
  let GoodA : Finset (Fin m → Fin p) := Finset.univ.filter fun a : Fin m → Fin p =>
    ∀ k : Fin q, ¬ (p : ℤ) ∣ diag k →
      (a ⟨2 * k.val, by omega⟩).val = 0 ∧ (a ⟨2 * k.val + 1, by omega⟩).val = 0
  have hsum_cosets : (∑ x : A, ∑ y : Fin m → G, eC (ψ (evalA x y))) =
      ∑ a ∈ GoodA, ∑ x : A, ∑ mf : Fin m → M,
        eC (ψ (evalA x (fun i => s ^ (a i).val * (mf i).1))) := by
    have hunit : ∀ x : A, (∑ y : Fin m → G, eC (ψ (evalA x y))) =
        ∑ y ∈ GoodY, eC (ψ (evalA x y)) := fun x =>
      sum_evalA_eq_sum_goodY (p := p) hN h3 hD_exp hsmith ψ x
    have hbij_good : ∀ x : A, (∑ y ∈ GoodY, eC (ψ (evalA x y))) =
        ∑ a ∈ GoodA, ∑ mf : Fin m → M,
          eC (ψ (evalA x (fun i => s ^ (a i).val * (mf i).1))) := by
      intro x
      rw [← Finset.sum_product']
      refine Finset.sum_bij
        (fun y _ => (fun i => (cosetEquiv.symm (y i)).1, fun i => (cosetEquiv.symm (y i)).2))
        (fun y hy => Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun k hk => by
          dsimp only
          have hMpair := (Finset.mem_filter.mp hy).2 k hk
          refine ⟨(hcoset_mem_M _ (cosetEquiv.symm (y ⟨2 * k.val, by omega⟩)).2).mp ?_,
            (hcoset_mem_M _ (cosetEquiv.symm (y ⟨2 * k.val + 1, by omega⟩)).2).mp ?_⟩
          · rw [Prod.mk.eta, cosetEquiv.apply_symm_apply]; exact hMpair.1
          · rw [Prod.mk.eta, cosetEquiv.apply_symm_apply]; exact hMpair.2⟩, Finset.mem_univ _⟩)
        (fun y₁ _ y₂ _ heq => funext fun i => by
          have h1 : (cosetEquiv.symm (y₁ i)).1 = (cosetEquiv.symm (y₂ i)).1 :=
            congrFun (congrArg Prod.fst heq) i
          have h2 : (cosetEquiv.symm (y₁ i)).2 = (cosetEquiv.symm (y₂ i)).2 :=
            congrFun (congrArg Prod.snd heq) i
          exact cosetEquiv.symm.injective (Prod.ext h1 h2))
        (fun am ham => ⟨fun i => cosetEquiv (am.1 i, am.2 i), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun k hk => by
            have ha0 := (Finset.mem_filter.mp (Finset.mem_product.mp ham).1).2 k hk
            exact ⟨(hcoset_mem_M _ _).mpr ha0.1, (hcoset_mem_M _ _).mpr ha0.2⟩⟩,
          Prod.ext (funext fun i => by simp) (funext fun i => by simp)⟩)
        (fun y _ => by
          congr 2; congr 1; funext i
          exact (cosetEquiv.apply_symm_apply (y i)).symm)
    calc ∑ x : A, ∑ y : Fin m → G, eC (ψ (evalA x y))
        = ∑ x : A, ∑ y ∈ GoodY, eC (ψ (evalA x y)) := Finset.sum_congr rfl fun x _ => hunit x
      _ = ∑ x : A, ∑ a ∈ GoodA, ∑ mf : Fin m → M,
            eC (ψ (evalA x (fun i => s ^ (a i).val * (mf i).1))) :=
            Finset.sum_congr rfl fun x _ => hbij_good x
      _ = ∑ a ∈ GoodA, ∑ x : A, ∑ mf : Fin m → M,
            eC (ψ (evalA x (fun i => s ^ (a i).val * (mf i).1))) := Finset.sum_comm
  change IsNonnegReal (∑ x : A, ∑ y : Fin m → G, eC (ψ (evalA x y)))
  rw [hsum_cosets]
  refine isNonnegReal_sum _ _ fun a ha_good => ?_
  exact isNonnegReal_sum_coset_box (p := p) hN hP h3 hD_exp hsmith ψ hM_card_p s a
    (Finset.mem_filter.mp ha_good).2
end CyclicActionQuotient

/-! ### 4. Universal `w_eff ≤ 1` corollary for `D ≅ C_p × C_p` -/

section WeffOneCorollary

/-- In the cyclic group `Multiplicative (ZMod N)` (`0 < N`), the `p`-torsion subgroup has
cardinality at most `p`. -/
theorem card_pTorsion_zmod_le {p N : ℕ} [Fact p.Prime] (hN : 0 < N) :
    Nat.card {z : Multiplicative (ZMod N) // z ^ p = 1} ≤ p := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have h1 : ∀ z : {z : Multiplicative (ZMod N) // z ^ p = 1},
      N ∣ p * (toAdd z.1).val := fun z => by
    have hpow := congrArg toAdd z.2
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ← ZMod.natCast_zmod_val (toAdd z.1),
      ← Nat.cast_mul] at hpow
    exact (ZMod.natCast_eq_zero_iff _ N).mp hpow
  by_cases hdvd : p ∣ N
  · obtain ⟨q, hNq⟩ := hdvd
    have hq_pos : 0 < q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hNq
      omega
    let f : {z : Multiplicative (ZMod N) // z ^ p = 1} → Fin p := fun z =>
      ⟨(toAdd z.1).val / q, by
        have hlt : (toAdd z.1).val < p * q := hNq ▸ ZMod.val_lt (toAdd z.1)
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
    have hf_inj : Function.Injective f := fun z₁ z₂ heq => Subtype.ext (toAdd.injective (by
      have hq1 : q ∣ (toAdd z₁.1).val := by
        obtain ⟨m, hm⟩ := h1 z₁
        refine ⟨m, ?_⟩
        nlinarith [hp.pos]
      have hq2 : q ∣ (toAdd z₂.1).val := by
        obtain ⟨m, hm⟩ := h1 z₂
        refine ⟨m, ?_⟩
        nlinarith [hp.pos]
      have hdiv : (toAdd z₁.1).val / q = (toAdd z₂.1).val / q := congrArg Fin.val heq
      have hval : (toAdd z₁.1).val = (toAdd z₂.1).val := by
        rw [← Nat.mul_div_cancel' hq1, ← Nat.mul_div_cancel' hq2, hdiv]
      exact ZMod.val_injective N hval))
    exact (Nat.card_le_card_of_injective f hf_inj).trans (by simp)
  · have hcop : Nat.Coprime p N := (hp.coprime_iff_not_dvd).mpr hdvd
    have hsub : Subsingleton {z : Multiplicative (ZMod N) // z ^ p = 1} := ⟨fun z₁ z₂ =>
      Subtype.ext (toAdd.injective (by
        have h0 : ∀ z : {z : Multiplicative (ZMod N) // z ^ p = 1}, toAdd z.1 = 0 := fun z => by
          have hd := hcop.symm.dvd_of_dvd_mul_left (h1 z)
          exact (ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt _))
        rw [h0 z₁, h0 z₂]))⟩
    have hle1 : Nat.card {z : Multiplicative (ZMod N) // z ^ p = 1} ≤ 1 := by
      rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_one_iff_subsingleton.mpr hsub
    exact hle1.trans hp.one_lt.le

/-- **Universal `w_eff ≤ 1` closure (§25.1 Corollary):**
For every finite `p`-group `G` (`p ≥ 2` arbitrary) of class `≤ 3` with `D ≅ C_p × C_p`,
`w_eff ≤ 1`, and ANY Smith-form word `W` (arbitrary `q`, unit/nonunit/absorbable pairs, `W.n`),
`FibreBoundWF G h3 W` holds unconditionally. -/
theorem fibreBoundWF_of_weff_le_one {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {W : WordForm m}
    (hsmith : IsSmithForm W q hq diag)
    (hweff : weff (p := p) h3 eD ≤ 1) :
    FibreBoundWF G h3 W := by
  classical
  have hp : p.Prime := Fact.out
  have := Fintype.ofFinite G
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (commutator G ⧸ derivedThirdLayer G) := derivedThirdQuotCommGroup h3
  let A := commutator G
  let D := thirdLayer (⊤ : Subgroup G)
  let N := Nat.card A
  have hN_pos : 0 < N := Nat.card_pos
  have hD_exp : ∀ d : D, d ^ p = 1 := elemThirdLayer_pow_p eD
  -- Since `w_eff = dim(W₁ / R_W) ≤ 1`, a single `a₀ ∈ A` captures `bracketAV`.
  have hex_a0 : ∃ a₀ : A, ∀ a : A, ∃ c : ZMod p, ∀ g : G,
      pairOf a.1 g = pairOf a₀.1 g ^ c.val := by
    let RW := weffSubspace (p := p) h3 eD
    have hex_w0 : ∃ w₀ : W1Space p h3,
        ∀ w : W1Space p h3, ∃ c : ZMod p, w - c • w₀ ∈ RW := by
      let b := Module.finBasis (ZMod p) (W1Space p h3 ⧸ RW)
      by_cases h0 : Module.finrank (ZMod p) (W1Space p h3 ⧸ RW) = 0
      · refine ⟨0, fun w => ⟨0, ?_⟩⟩
        have : Subsingleton (W1Space p h3 ⧸ RW) := Module.finrank_zero_iff.mp h0
        have hq0 : Submodule.Quotient.mk (p := RW) w = 0 := Subsingleton.elim _ _
        simpa using (Submodule.Quotient.mk_eq_zero RW).mp hq0
      · have h1 : Module.finrank (ZMod p) (W1Space p h3 ⧸ RW) = 1 := by
          have : Module.finrank (ZMod p) (W1Space p h3 ⧸ RW) ≤ 1 := hweff; omega
        let idx0 : Fin (Module.finrank (ZMod p) (W1Space p h3 ⧸ RW)) := ⟨0, by omega⟩
        obtain ⟨w₀, hw₀⟩ := Submodule.Quotient.mk_surjective RW (b idx0)
        refine ⟨w₀, fun w => ?_⟩
        let c : ZMod p := b.repr (Submodule.Quotient.mk w) idx0
        refine ⟨c, (Submodule.Quotient.mk_eq_zero RW).mp ?_⟩
        rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, hw₀]
        have hrep : Submodule.Quotient.mk (p := RW) w = c • b idx0 := by
          have hsum := (b.sum_repr (Submodule.Quotient.mk (p := RW) w)).symm
          have huniv : (Finset.univ :
              Finset (Fin (Module.finrank (ZMod p) (W1Space p h3 ⧸ RW)))) = {idx0} := by
            ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
            exact Fin.ext (by have := i.2; dsimp [idx0]; omega)
          rw [huniv, Finset.sum_singleton] at hsum
          exact hsum
        rw [hrep, sub_self]
    obtain ⟨w₀, hw₀⟩ := hex_w0
    obtain ⟨y₀, hy₀⟩ :=
      ModPVec.mk_surjective p (M := commutator G ⧸ derivedThirdLayer G) w₀
    obtain ⟨a₀, ha₀⟩ := QuotientGroup.mk'_surjective (derivedThirdLayer G) y₀
    refine ⟨a₀, fun a => ?_⟩
    obtain ⟨c, hc⟩ := hw₀ (ModPVec.mk p (QuotientGroup.mk' (derivedThirdLayer G) a))
    refine ⟨c, fun g => ?_⟩
    have hgam : gamma1Lin (p := p) h3 eD (ModPVec.mk p (QuotientGroup.mk' A g))
        (ModPVec.mk p (QuotientGroup.mk' (derivedThirdLayer G) a) - c • w₀) = 0 :=
      (Submodule.mem_iInf _).mp hc _
    rw [map_sub, map_smul, sub_eq_zero, ← hy₀, ← ha₀, gamma1Lin_mk, gamma1Lin_mk] at hgam
    have hsmul : c • toAdd (eDToVec eD (bracketAV h3 a₀ (QuotientGroup.mk' A g))) =
        toAdd (eDToVec eD (bracketAV h3 a₀ (QuotientGroup.mk' A g) ^ c.val)) := by
      rw [map_pow, toAdd_pow, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
    rw [hsmul] at hgam
    have hbr := (eDToVec_bijective eD).1 (toAdd.injective hgam)
    exact Subtype.ext (by
      have hval := congrArg Subtype.val hbr
      rw [Subgroup.coe_pow, coe_bracketAV, coe_bracketAV] at hval
      simpa only [Subgroup.coe_pow, coe_pairOf] using hval)
  obtain ⟨a₀, ha₀⟩ := hex_a0
  -- Apply Theorem 25.1 to every character `ψ : A →* Multiplicative (ZMod N)`.
  let evalA : A × (Fin m → G) → A := fun xy =>
    ⟨W.eval h3 xy.1.1 xy.2, by
      unfold WordForm.eval; exact mul_mem (zpow_mem xy.1.2 _) (Subtype.property _)⟩
  have hpos : ∀ ψ : A →* Multiplicative (ZMod N),
      IsNonnegReal (∑ xy : A × (Fin m → G), zmodCharC N hN_pos.ne' (ψ (evalA xy))) := by
    intro ψ
    rw [Fintype.sum_prod_type]
    let Mψ : Subgroup G := actionKerSubgroup h3 ψ
    have hM_idx : Nat.card (G ⧸ Mψ) ≤ p := by
      let φ0 : G →* Multiplicative (ZMod N) :=
        { toFun := fun g => ψ (pairOf a₀.1 g)
          map_one' := by
            have h1 : pairOf a₀.1 1 = 1 := Subtype.ext (by simp [coe_pairOf])
            rw [h1, map_one]
          map_mul' := fun g₁ g₂ => by
            have hbr : pairOf a₀.1 (g₁ * g₂) = pairOf a₀.1 g₁ * pairOf a₀.1 g₂ :=
              Subtype.ext (bracket_mul_right h3 a₀.2 g₁ g₂)
            rw [hbr, map_mul] }
      have hker : φ0.ker = Mψ := by
        ext g; constructor
        · intro hg a
          obtain ⟨c, hc⟩ := ha₀ a
          have h0 : ψ (pairOf a₀.1 g) = 1 := MonoidHom.mem_ker.mp hg
          rw [hc g, map_pow, h0, one_pow]
        · intro hg; exact hg a₀
      have hq : Nat.card (G ⧸ Mψ) = Nat.card φ0.range := by
        rw [← hker]
        exact Nat.card_congr (QuotientGroup.quotientKerEquivRange φ0).toEquiv
      rw [hq]
      let emb : φ0.range → {z : Multiplicative (ZMod N) // z ^ p = 1} := fun z =>
        ⟨z.1, by
          obtain ⟨g, hg⟩ := z.2
          rw [← hg]
          change ψ (pairOf a₀.1 g) ^ p = 1
          rw [← map_pow]
          have hDmem : (pairOf a₀.1 g : G) ∈ D := by
            rw [coe_pairOf, ← commutatorElement_inv]
            exact inv_mem (bracket_commutator_mem_thirdLayer g a₀.2)
          have hpow1 : (pairOf a₀.1 g : A) ^ p = 1 := Subtype.ext (by
            simpa using congrArg Subtype.val (hD_exp ⟨_, hDmem⟩))
          rw [hpow1, map_one]⟩
      have hemb_inj : Function.Injective emb := fun z₁ z₂ h =>
        Subtype.ext (congrArg (fun w : {z : Multiplicative (ZMod N) // z ^ p = 1} => w.1) h)
      exact (Nat.card_le_card_of_injective emb hemb_inj).trans (card_pTorsion_zmod_le hN_pos)
    exact isNonnegReal_sum_wordForm_of_index_le_p hP h3 hD_exp hsmith ψ hM_idx
  -- Apply finite abelian Fourier lower bound on `Ω = A × (Fin m → G)`.
  have hfour := card_le_mul_card_zeros_of_nonneg_fourier evalA hpos
  have hdom : Fintype.card (A × (Fin m → G)) = Nat.card A * Fintype.card G ^ m := by
    rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
  rw [hdom] at hfour
  have hzeros_A : Fintype.card G ^ m ≤
      (Finset.univ.filter fun xy : A × (Fin m → G) => evalA xy = 1).card :=
    Nat.le_of_mul_le_mul_left hfour Nat.card_pos
  unfold FibreBoundWF
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine hzeros_A.trans (Finset.card_le_card_of_injOn (fun xy => (xy.1.1, xy.2)) ?_ ?_)
  · rintro ⟨x, y⟩ hxy
    have heq : evalA (x, y) = 1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hxy)).2
    exact Finset.mem_coe.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Subtype.val heq⟩)
  · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
    rcases Prod.mk.inj heq with ⟨hx, hy⟩
    exact Prod.ext (Subtype.ext hx) hy

end WeffOneCorollary

end AmitClass3Rank2
