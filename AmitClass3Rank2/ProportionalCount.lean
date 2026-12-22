/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.CyclicUnitRow
public import AmitClass3Rank2.ProportionalWitness

import AmitClass3Rank2.OneDigitForms
import AmitClass3Rank2.QuadraticLift
import AmitClass3Rank2.SupportBound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 22.4: Proportional counting engine and moved-slice lifting

Combines the proportional decomposition (`ProportionalDecomp`), the linear-in-`τ` witness theorem
(`ProportionalWitness`), the singular quadratic division loop (`QuadraticLift`), and moved-slice
lifting (`SymplecticShear`) into a unified counting engine over both `H = oneDigitH G p (p ^ r)`
(divisible `x`-row) and `H = commutator G` (arbitrary `x`-row):

1. Coordinate polynomial axis-`0` vanishing for `linPoly`/`quadPoly`, plus 1-step Hensel lifting
   for affine-linear mod-`p` polynomials (`t = 2, a = 0` with `1 ≤ contentR T`).
2. `splitVecEquiv`, `K_W(X)`, and `exists_B_poly_on_KW`: coordinate construction of `B_poly`
   (degree `≤ 2`, vanishing coefficientwise on axis `0`) on the `p ^ r W`-kernel `K_W(X)`.
3. Fixed-`X` density bounds for all four regimes (`a = t`, `a = t - 1`, `0 ≤ a ≤ t - 2`, and
   `t = 2, a = 0` with `1 ≤ contentR T`) and `X`-selection via `PolyMap.card_zeros_system_ne_ge`.
4. Group-level theorems `fibreBoundWF_of_proportional_oneDigitH` and
   `fibreBoundWF_of_proportional_commutator`.
-/

public section

namespace AmitClass3Rank2

open MvPolynomial Multiplicative
open scoped commutatorElement

/-! ### 1. Axis-0 degree bounds and affine-linear Hensel lifting -/

section Axis0Polys

private theorem evalMod_sum' {m N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin N) ℤ) (z : Fin N → ZMod m) :
    evalMod m z (∑ i ∈ s, f i) = ∑ i ∈ s, evalMod m z (f i) := by
  unfold evalMod; simp only [map_sum]

private theorem coeff_add' {σ R : Type*} [CommSemiring R] (P Q : MvPolynomial σ R)
    (d : σ →₀ ℕ) : (P + Q).coeff d = P.coeff d + Q.coeff d :=
  map_add (MvPolynomial.lcoeff R d) P Q

private theorem totalDegree_map_le' {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (P : MvPolynomial σ R) : (map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset f P)

/-- If `φ (g i₀) = 1`, then `linPoly φ g` has zero coefficient on every monomial supported on
`{i₀}` and on every monomial with exponent `≥ 2` in `i₀`. -/
theorem linPoly_coeff_axis0 {H : Type*} [CommGroup H] {N m : ℕ}
    (φ : H →* Multiplicative (ZMod m)) (g : Fin N → H) (i₀ : Fin N) (h0 : φ (g i₀) = 1) :
    (∀ d : Fin N →₀ ℕ, (∀ j ∈ d.support, j = i₀) → (linPoly φ g).coeff d = 0) ∧
    (∀ d : Fin N →₀ ℕ, d i₀ ≥ 2 → (linPoly φ g).coeff d = 0) := by
  classical
  have hterm : ∀ i : Fin N, ∀ d : Fin N →₀ ℕ,
      (MvPolynomial.C ((toAdd (φ (g i))).val : ℤ) * X i).coeff d =
        if d = Finsupp.single i 1 then ((toAdd (φ (g i))).val : ℤ) else 0 := fun i d => by
    rw [← pow_one (X i : MvPolynomial (Fin N) ℤ), X_pow_eq_monomial, C_mul_monomial, mul_one,
      coeff_monomial]
    by_cases h : Finsupp.single i 1 = d
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  constructor
  · intro d hd
    unfold linPoly
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hterm]
    by_cases heq : d = Finsupp.single i 1
    · rw [ite_eq_left heq]
      have hi : i = i₀ := hd i (by rw [heq]; simp)
      subst hi; rw [h0, toAdd_one, ZMod.val_zero, Nat.cast_zero]
    · rw [ite_eq_right heq]
  · intro d hge
    unfold linPoly
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hterm]
    refine ite_eq_right fun heq => ?_
    have hval := congrArg (fun f : Fin N →₀ ℕ => f i₀) heq
    by_cases hi : i = i₀
    · subst hi; simp at hval; omega
    · simp [Finsupp.single_eq_of_ne (Ne.symm hi)] at hval; omega

/-- If `B (g i₀) (g i₀) = 1`, then `quadPoly B g` has zero coefficient on every monomial
supported on `{i₀}` and on every monomial with exponent `≥ 2` in `i₀`. -/
theorem quadPoly_coeff_axis0 {H : Type*} [CommGroup H] {N m : ℕ}
    (B : H →* H →* Multiplicative (ZMod m)) (g : Fin N → H) (i₀ : Fin N)
    (h0 : B (g i₀) (g i₀) = 1) :
    (∀ d : Fin N →₀ ℕ, (∀ j ∈ d.support, j = i₀) → (quadPoly B g).coeff d = 0) ∧
    (∀ d : Fin N →₀ ℕ, d i₀ ≥ 2 → (quadPoly B g).coeff d = 0) := by
  classical
  have hterm : ∀ (i j : Fin N) (d : Fin N →₀ ℕ),
      (MvPolynomial.C ((toAdd (B (g i) (g j))).val : ℤ) * X i * X j).coeff d =
        if d = Finsupp.single i 1 + Finsupp.single j 1 then
          ((toAdd (B (g i) (g j))).val : ℤ) else 0 := fun i j d => by
    rw [mul_assoc, ← pow_one (X i : MvPolynomial (Fin N) ℤ),
      ← pow_one (X j : MvPolynomial (Fin N) ℤ), X_pow_eq_monomial, X_pow_eq_monomial,
      monomial_mul_monomial, one_mul, C_mul_monomial, mul_one, coeff_monomial]
    by_cases h : Finsupp.single i 1 + Finsupp.single j 1 = d
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  constructor
  · intro d hd
    unfold quadPoly
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hterm]
    by_cases heq : d = Finsupp.single i 1 + Finsupp.single j 1
    · rw [ite_eq_left heq]
      have hi : i = i₀ := hd i (by
        rw [heq, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]; omega)
      have hj : j = i₀ := hd j (by
        rw [heq, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]; omega)
      subst hi; subst hj; rw [h0, toAdd_one, ZMod.val_zero, Nat.cast_zero]
    · rw [ite_eq_right heq]
  · intro d hge
    unfold quadPoly
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hterm]
    by_cases heq : d = Finsupp.single i 1 + Finsupp.single j 1
    · rw [ite_eq_left heq]
      have hval := congrArg (fun f : Fin N →₀ ℕ => f i₀) heq
      simp only [Finsupp.add_apply] at hval
      have hi : i = i₀ := by
        by_contra hne
        have h1 : (Finsupp.single i 1 : Fin N →₀ ℕ) i₀ = 0 :=
          Finsupp.single_eq_of_ne (Ne.symm hne)
        have h2 : (Finsupp.single j 1 : Fin N →₀ ℕ) i₀ ≤ 1 := by
          by_cases hj : j = i₀
          · subst hj; simp
          · rw [Finsupp.single_eq_of_ne (Ne.symm hj)]; omega
        omega
      have hj : j = i₀ := by
        by_contra hne
        have h1 : (Finsupp.single j 1 : Fin N →₀ ℕ) i₀ = 0 :=
          Finsupp.single_eq_of_ne (Ne.symm hne)
        have h2 : (Finsupp.single i 1 : Fin N →₀ ℕ) i₀ ≤ 1 := by
          by_cases hi' : i = i₀
          · subst hi'; simp
          · rw [Finsupp.single_eq_of_ne (Ne.symm hi')]; omega
        omega
      subst hi; subst hj; rw [h0, toAdd_one, ZMod.val_zero, Nat.cast_zero]
    · rw [ite_eq_right heq]

/-- **1-step Hensel lifting for a mod-`p` affine-linear cubic in coordinate `0`:**
If `deg F ≤ 3`, every monomial of `F` with `d i₀ ≥ 2` has coefficient divisible by `p`, and
`∂_{i₀} F(0) ≢ 0 mod p`, then `F` has at least `(p ^ 2) ^ N / p ^ 4` zeros modulo `p ^ 2`. -/
theorem card_zeros_affine_axis0_mod_sq_ge {p N : ℕ} [Fact p.Prime] (hN : 1 ≤ N)
    (F : MvPolynomial (Fin N) ℤ) (hdeg : F.totalDegree ≤ 3)
    (haff : ∀ d : Fin N →₀ ℕ, d ⟨0, hN⟩ ≥ 2 → (p : ℤ) ∣ F.coeff d)
    (hder0 : evalMod p (0 : Fin N → ZMod p) (pderiv ⟨0, hN⟩ F) ≠ 0) :
    (p ^ 2) ^ N ≤ p ^ 4 *
      (Finset.univ.filter fun z : Fin N → ZMod (p ^ 2) => evalMod (p ^ 2) z F = 0).card := by
  classical
  have hp : p.Prime := Fact.out
  let i₀ : Fin N := ⟨0, hN⟩
  set Fbar : MvPolynomial (Fin N) (ZMod p) := map (Int.castRingHom (ZMod p)) F
  have hFbar_deg : Fbar.totalDegree ≤ 3 := (totalDegree_map_le' _ _).trans hdeg
  have hFbar_le1 : ∀ d ∈ Fbar.support, d i₀ ≤ 1 := by
    intro d hd
    by_contra hgt
    apply (mem_support_iff.mp hd)
    rw [show Fbar.coeff d = (F.coeff d : ZMod p) from coeff_map _ _ _]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (haff d (by dsimp only [i₀] at hgt; omega))
  let sub0 : Fin N → MvPolynomial (Fin N) (ZMod p) := fun j => if j = i₀ then 0 else X j
  set G₀ : MvPolynomial (Fin N) (ZMod p) := bind₁ sub0 Fbar
  set G₁ : MvPolynomial (Fin N) (ZMod p) := pderiv i₀ Fbar
  have hG₁_deg : G₁.totalDegree ≤ 2 :=
    (totalDegree_pderiv_le i₀ Fbar).trans (by omega)
  have hFbar_split : Fbar = G₀ + G₁ * X i₀ := by
    conv_lhs => rw [Fbar.as_sum]
    simp only [G₀, G₁]
    conv_rhs => rw [Fbar.as_sum, map_sum, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hle := hFbar_le1 d hd
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · rw [pderiv_monomial, h0, Nat.cast_zero, mul_zero, map_zero, zero_mul, add_zero,
        bind₁_monomial]
      have hprod : (∏ j ∈ d.support, sub0 j ^ d j) = monomial d (1 : ZMod p) := by
        rw [monomial_eq, map_one, one_mul, Finsupp.prod]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j ≠ i₀ := fun h => (Finsupp.mem_support_iff.mp hj) (h ▸ h0)
        simp [sub0, hne]
      rw [hprod, C_mul_monomial, mul_one]
    · have hmem : i₀ ∈ d.support := Finsupp.mem_support_iff.mpr (by omega)
      have hb0 : bind₁ sub0 (monomial d (Fbar.coeff d)) = 0 := by
        rw [bind₁_monomial]
        have hprod : (∏ j ∈ d.support, sub0 j ^ d j) = 0 :=
          Finset.prod_eq_zero hmem (by simp [sub0, h1])
        rw [hprod, mul_zero]
      rw [hb0, zero_add, pderiv_monomial, h1, Nat.cast_one, mul_one,
        ← pow_one (X i₀ : MvPolynomial (Fin N) (ZMod p)), X_pow_eq_monomial,
        monomial_mul_monomial, mul_one]
      have h1' : 1 ≤ d i₀ := by omega
      exact congrArg (fun k => monomial k (Fbar.coeff d))
        (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h1')).symm
  have hG₀_indep : ∀ (z : Fin N → ZMod p) (t : ZMod p),
      eval (Function.update z i₀ t) G₀ = eval z G₀ := fun z t => by
    simp only [G₀, eval_bind₁_eq]
    exact congrArg (fun f => eval f Fbar) (funext fun j => by
      by_cases hj : j = i₀
      · subst hj; simp [sub0]
      · simp [sub0, hj])
  have hG₁_indep : ∀ (z : Fin N → ZMod p) (t : ZMod p),
      eval (Function.update z i₀ t) G₁ = eval z G₁ := fun z t => by
    have hcoeff0 : ∀ d ∈ G₁.support, d i₀ = 0 := fun d hd => by
      have hne : (pderiv i₀ Fbar).coeff d ≠ 0 := mem_support_iff.mp hd
      rw [coeff_pderiv] at hne
      have hne' : Fbar.coeff (d + Finsupp.single i₀ 1) ≠ 0 := fun h => by simp [h] at hne
      have hle := hFbar_le1 _ (mem_support_iff.mpr hne')
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
      omega
    rw [G₁.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [eval_monomial]
    congr 1
    unfold Finsupp.prod
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ i₀ := fun h => (Finsupp.mem_support_iff.mp hj) (h ▸ hcoeff0 d hd)
    simp [hne]
  have hG₁_nz : eval (0 : Fin N → ZMod p) G₁ ≠ 0 := by
    simpa [G₁, Fbar, evalMod, pderiv_map] using hder0
  have hdeg_le : G₁.totalDegree ≤ 2 * (p - 1) := by
    have hp2 := hp.two_le
    omega
  have hsupp := card_le_mul_card_support G₁ hdeg_le ⟨0, hG₁_nz⟩
  set S_nz := Finset.univ.filter fun z : Fin N → ZMod p => eval z G₁ ≠ 0
  set S_sm := Finset.univ.filter fun z : Fin N → ZMod p =>
    evalMod p z F = 0 ∧ evalMod p z (pderiv i₀ F) ≠ 0
  let φ : (Fin N → ZMod p) → (Fin N → ZMod p) := fun z =>
    Function.update z i₀ (-(eval z G₀) * (eval z G₁)⁻¹)
  have hφ_mem : ∀ z ∈ S_nz, φ z ∈ S_sm := fun z hz => by
    have h1 : eval z G₁ ≠ 0 := (Finset.mem_filter.mp hz).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · change eval (φ z) Fbar = 0
      rw [hFbar_split, map_add, map_mul, eval_X, hG₀_indep, hG₁_indep]
      simp only [φ, Function.update_self]
      rw [mul_comm (eval z G₁), mul_assoc, inv_mul_cancel₀ h1, mul_one, add_neg_cancel]
    · change eval (φ z) (map (Int.castRingHom (ZMod p)) (pderiv i₀ F)) ≠ 0
      rw [← pderiv_map]
      change eval (φ z) G₁ ≠ 0
      rw [hG₁_indep]; exact h1
  have hSnz_le : S_nz.card ≤ p * S_sm.card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hφ_mem]
    calc (∑ y ∈ S_sm, ∑ _z ∈ S_nz.filter (fun z => φ z = y), 1)
        ≤ ∑ _y ∈ S_sm, p := Finset.sum_le_sum fun y _ => by
          rw [← Finset.card_eq_sum_ones]
          have hinj : Set.InjOn (fun z : Fin N → ZMod p => z i₀)
              (S_nz.filter fun z => φ z = y) := by
            intro z₁ h₁ z₂ h₂ heq
            have hy₁ : φ z₁ = y := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
            have hy₂ : φ z₂ = y := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
            funext j
            by_cases hj : j = i₀
            · subst hj; exact heq
            · have h1 := congrFun (hy₁.trans hy₂.symm) j
              simpa [φ, hj] using h1
          have hle := Finset.card_le_card_of_injOn (fun z : Fin N → ZMod p => z i₀)
            (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
          simpa [ZMod.card] using hle
      _ = p * S_sm.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hlift := card_smooth_lifts_ge (p := p) (s := 2) (by omega) F i₀
  simp only [show 2 - 1 = 1 by norm_num, pow_one] at hlift
  have hN_pow : p ^ N = p * p ^ (N - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ']
  calc (p ^ 2) ^ N = p ^ N * p ^ N := by rw [sq, mul_pow]
    _ = p ^ N * (p * p ^ (N - 1)) := by rw [← hN_pow]
    _ ≤ (p ^ 2 * S_nz.card) * (p * p ^ (N - 1)) := Nat.mul_le_mul_right _ hsupp
    _ ≤ (p ^ 2 * (p * S_sm.card)) * (p * p ^ (N - 1)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hSnz_le)
    _ = p ^ 4 * (S_sm.card * p ^ (N - 1)) := by ring
    _ ≤ p ^ 4 * _ := Nat.mul_le_mul_left _ hlift

/-- Trilinear polynomial at `a = 0` whose axis `i₀` has degree `≤ 1` on EVERY monomial whenever
at least two of `(g₁ i₀, g₂ i₀, g₃ i₀)` equal `1`. -/
private theorem poly_of_trilin_zero_axis0 {p t N : ℕ} [Fact p.Prime] {V : Type*} [CommGroup V]
    (F : V → V → V → ZMod (p ^ t))
    (h1 : ∀ x₁ x₂ y z, F (x₁ * x₂) y z = F x₁ y z + F x₂ y z)
    (h2 : ∀ x y₁ y₂ z, F x (y₁ * y₂) z = F x y₁ z + F x y₂ z)
    (h3 : ∀ x y z₁ z₂, F x y (z₁ * z₂) = F x y z₁ + F x y z₂)
    (h10 : ∀ y z, F 1 y z = 0) (h20 : ∀ x z, F x 1 z = 0) (h30 : ∀ x y, F x y 1 = 0)
    (u₀ v₀ w₀ : V) (g₁ g₂ g₃ : Fin N → V) :
    ∃ P : MvPolynomial (Fin N) ℤ, P.totalDegree ≤ 3 ∧
      (∀ (n : ℕ) [NeZero n] (htn : p ^ t ∣ n) (z : Fin N → ZMod n),
        evalMod (p ^ t) (fun i => ZMod.castHom htn (ZMod (p ^ t)) (z i)) P =
          F (u₀ * ∏ i, g₁ i ^ (z i).val) (v₀ * ∏ i, g₂ i ^ (z i).val)
            (w₀ * ∏ i, g₃ i ^ (z i).val)) ∧
      (∀ i₀ : Fin N,
        ((g₁ i₀ = 1 ∧ g₂ i₀ = 1) ∨ (g₁ i₀ = 1 ∧ g₃ i₀ = 1) ∨ (g₂ i₀ = 1 ∧ g₃ i₀ = 1)) →
        ∀ d : Fin N →₀ ℕ, d i₀ ≥ 2 → P.coeff d = 0) := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  let u' : Option (Fin N) → V := Option.elim' u₀ g₁
  let v' : Option (Fin N) → V := Option.elim' v₀ g₂
  let w' : Option (Fin N) → V := Option.elim' w₀ g₃
  let mon : Option (Fin N) → MvPolynomial (Fin N) ℤ := Option.elim' 1 X
  let e : Option (Fin N) → (Fin N →₀ ℕ) := Option.elim' 0 (fun i => Finsupp.single i 1)
  let P : MvPolynomial (Fin N) ℤ :=
    ∑ o₁ : Option (Fin N), ∑ o₂ : Option (Fin N), ∑ o₃ : Option (Fin N),
      MvPolynomial.C ((F (u' o₁) (v' o₂) (w' o₃)).val : ℤ) * (mon o₁ * mon o₂ * mon o₃)
  have hmon_deg : ∀ o, (mon o).totalDegree ≤ 1 := fun o => by
    cases o <;> simp [mon, totalDegree_one, totalDegree_X]
  refine ⟨P, ?_, ?_, ?_⟩
  · refine totalDegree_finsetSum_le fun o₁ _ => totalDegree_finsetSum_le fun o₂ _ =>
      totalDegree_finsetSum_le fun o₃ _ => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add
      ((totalDegree_mul _ _).trans (Nat.add_le_add (hmon_deg o₁) (hmon_deg o₂))) (hmon_deg o₃))
  · intro n _ htn z
    let zt : Fin N → ZMod (p ^ t) := fun i => ZMod.castHom htn (ZMod (p ^ t)) (z i)
    let coeff : Option (Fin N) → ZMod (p ^ t) := Option.elim' 1 zt
    have hev_m : ∀ o, evalMod (p ^ t) zt (mon o) = coeff o := fun o => by
      cases o <;> simp [mon, coeff, evalMod]
    have hpow1 : ∀ (x y w : V) (k : ℕ), F (x ^ k) y w = (k : ZMod (p ^ t)) * F x y w := by
      intro x y w k; induction k with
      | zero => simp [h10]
      | succ k ih => rw [pow_succ, h1, ih]; push_cast; ring
    have hpow2 : ∀ (x y w : V) (k : ℕ), F x (y ^ k) w = (k : ZMod (p ^ t)) * F x y w := by
      intro x y w k; induction k with
      | zero => simp [h20]
      | succ k ih => rw [pow_succ, h2, ih]; push_cast; ring
    have hpow3 : ∀ (x y w : V) (k : ℕ), F x y (w ^ k) = (k : ZMod (p ^ t)) * F x y w := by
      intro x y w k; induction k with
      | zero => simp [h30]
      | succ k ih => rw [pow_succ, h3, ih]; push_cast; ring
    have hprod1 : ∀ (s : Finset (Fin N)) (f : Fin N → V) (y w : V),
        F (∏ i ∈ s, f i) y w = ∑ i ∈ s, F (f i) y w := fun s f y w => by
      induction s using Finset.induction_on with
      | empty => simp [h10]
      | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, h1, ih]
    have hprod2 : ∀ (s : Finset (Fin N)) (x : V) (f : Fin N → V) (w : V),
        F x (∏ i ∈ s, f i) w = ∑ i ∈ s, F x (f i) w := fun s x f w => by
      induction s using Finset.induction_on with
      | empty => simp [h20]
      | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, h2, ih]
    have hprod3 : ∀ (s : Finset (Fin N)) (x y : V) (f : Fin N → V),
        F x y (∏ i ∈ s, f i) = ∑ i ∈ s, F x y (f i) := fun s x y f => by
      induction s using Finset.induction_on with
      | empty => simp [h30]
      | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, h3, ih]
    have hzt : ∀ i : Fin N, ((z i).val : ZMod (p ^ t)) = zt i := fun i => by
      dsimp only [zt]
      rw [← map_natCast (ZMod.castHom htn (ZMod (p ^ t))), ZMod.natCast_zmod_val]
    have hexp : F (u₀ * ∏ i, g₁ i ^ (z i).val) (v₀ * ∏ i, g₂ i ^ (z i).val)
          (w₀ * ∏ i, g₃ i ^ (z i).val) =
        ∑ o₁ : Option (Fin N), ∑ o₂ : Option (Fin N), ∑ o₃ : Option (Fin N),
          coeff o₁ * coeff o₂ * coeff o₃ * F (u' o₁) (v' o₂) (w' o₃) := by
      have hex1 : ∀ y w, F (u₀ * ∏ i, g₁ i ^ (z i).val) y w =
          ∑ o₁ : Option (Fin N), coeff o₁ * F (u' o₁) y w := fun y w => by
        rw [h1, hprod1, Fintype.sum_option]
        simp only [coeff, u', Option.elim'_none, Option.elim'_some, one_mul]
        congr 1; exact Finset.sum_congr rfl fun i _ => by rw [hpow1, hzt]
      have hex2 : ∀ x w, F x (v₀ * ∏ i, g₂ i ^ (z i).val) w =
          ∑ o₂ : Option (Fin N), coeff o₂ * F x (v' o₂) w := fun x w => by
        rw [h2, hprod2, Fintype.sum_option]
        simp only [coeff, v', Option.elim'_none, Option.elim'_some, one_mul]
        congr 1; exact Finset.sum_congr rfl fun i _ => by rw [hpow2, hzt]
      have hex3 : ∀ x y, F x y (w₀ * ∏ i, g₃ i ^ (z i).val) =
          ∑ o₃ : Option (Fin N), coeff o₃ * F x y (w' o₃) := fun x y => by
        rw [h3, hprod3, Fintype.sum_option]
        simp only [coeff, w', Option.elim'_none, Option.elim'_some, one_mul]
        congr 1; exact Finset.sum_congr rfl fun i _ => by rw [hpow3, hzt]
      rw [hex1]
      refine Finset.sum_congr rfl fun o₁ _ => ?_
      rw [hex2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun o₂ _ => ?_
      rw [hex3, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun o₃ _ => by ring
    rw [hexp]
    change evalMod (p ^ t) zt P = _
    simp only [P, evalMod_sum', evalMod_mul, evalMod_C, hev_m]
    refine Finset.sum_congr rfl fun o₁ _ => Finset.sum_congr rfl fun o₂ _ =>
      Finset.sum_congr rfl fun o₃ _ => ?_
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]; ring
  · intro i₀ hor d hge
    have hmon_eq : ∀ o : Option (Fin N), mon o = monomial (e o) 1 := fun o => by
      cases o with
      | none => simp [mon, e]
      | some i => simp [mon, e, X]
    have hb : ∀ o : Option (Fin N), e o i₀ = if o = some i₀ then 1 else 0 := fun o => by
      cases o with
      | none => simp [e]
      | some j =>
        by_cases hj : j = i₀
        · subst hj; simp [e]
        · simp [e, hj]
    simp only [P, coeff_sum]
    refine Finset.sum_eq_zero fun o₁ _ => Finset.sum_eq_zero fun o₂ _ =>
      Finset.sum_eq_zero fun o₃ _ => ?_
    by_cases h12 : (o₁ = some i₀ ∧ o₂ = some i₀) ∨ (o₁ = some i₀ ∧ o₃ = some i₀) ∨
        (o₂ = some i₀ ∧ o₃ = some i₀)
    · have h0 : F (u' o₁) (v' o₂) (w' o₃) = 0 := by
        rcases hor with ⟨h1', h2'⟩ | ⟨h1', h3'⟩ | ⟨h2', h3'⟩ <;>
          rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [u', h1', h10]
        · simp [u', h1', h10]
        · simp [v', h2', h20]
        · simp [u', h1', h10]
        · simp [u', h1', h10]
        · simp [w', h3', h30]
        · simp [v', h2', h20]
        · simp [w', h3', h30]
        · simp [v', h2', h20]
      simp [h0]
    · push Not at h12
      rw [hmon_eq o₁, hmon_eq o₂, hmon_eq o₃, monomial_mul_monomial, monomial_mul_monomial,
        one_mul, one_mul, C_mul_monomial, mul_one, coeff_monomial]
      refine ite_eq_right fun heq => ?_
      have hv := congrArg (fun f : Fin N →₀ ℕ => f i₀) heq
      simp only [Finsupp.add_apply, hb] at hv
      by_cases c1 : o₁ = some i₀ <;> by_cases c2 : o₂ = some i₀ <;>
        by_cases c3 : o₃ = some i₀
      · exact h12.1 c1 c2
      · exact h12.1 c1 c2
      · exact h12.2.1 c1 c3
      · simp only [c1, c2, c3, ↓reduceIte] at hv; omega
      · exact h12.2.2 c2 c3
      · simp only [c1, c2, c3, ↓reduceIte] at hv; omega
      · simp only [c1, c2, c3, ↓reduceIte] at hv; omega
      · simp only [c1, c2, c3, ↓reduceIte] at hv; omega

/-- When `1 ≤ contentR T` and `t = 2`, `cremEval` lifts to a degree-`≤ 3` polynomial `C_poly`
whose terms of `i₀`-degree `≥ 2` are all divisible by `p` whenever `wg i₀` is supported on a
single coordinate `r₀`. -/
theorem exists_crem_poly_affine_of_contentR_pos {p t m q N : ℕ} [Fact p.Prime] {V : Type*}
    [CommGroup V] (ht : 1 ≤ t) {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0) {hq : 2 * q ≤ m}
    (c : Fin m → Fin m → Fin m → ℤ) (hc1 : 1 ≤ contentR T)
    (w₀ : Fin m → V) (wg : Fin N → Fin m → V)
    (i₀ : Fin N) (r₀ : Fin m) (hr0 : ∀ l : Fin m, l ≠ r₀ → wg i₀ l = 1) :
    ∃ C_poly : MvPolynomial (Fin N) ℤ, C_poly.totalDegree ≤ 3 ∧
      (∀ (n : ℕ) [NeZero n] (htn : p ^ t ∣ n) (z : Fin N → ZMod n),
        evalMod (p ^ t) (fun i => ZMod.castHom htn (ZMod (p ^ t)) (z i)) C_poly =
          cremEval T hq c (fun r => w₀ r * ∏ i, wg i r ^ (z i).val)) ∧
      (∀ z : Fin N → ZMod p,
        evalMod p z C_poly = c0Eval T hq c 0 (fun r => w₀ r * ∏ i, wg i r ^ (z i).val)) ∧
      (∀ d : Fin N →₀ ℕ, d i₀ ≥ 2 → (p : ℤ) ∣ C_poly.coeff d) := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  have hr_dvd : ∀ (d : ℤ) (x y : V),
      p ^ 1 ∣ ((d : ZMod (p ^ t)) * rMap T x y).val := fun d x y => by
    have h1 : p ^ 1 ∣ (rMap T x y).val :=
      dvd_trans (pow_dvd_pow p hc1) (pow_contentR_dvd_rMap T x y)
    have h2 : p ^ 1 ∣ (d : ZMod (p ^ t)).val * (rMap T x y).val := dvd_mul_of_dvd_right h1 _
    rw [ZMod.val_mul]
    exact Nat.dvd_mod_iff (pow_dvd_pow p ht) |>.mpr h2
  have h2R : ∀ r s : Fin m, ∃ P : MvPolynomial (Fin N) ℤ, P.totalDegree ≤ 3 ∧
      ∀ (n : ℕ) [NeZero n] (htn : p ^ t ∣ n) (z : Fin N → ZMod n),
        (p : ZMod (p ^ t)) * evalMod (p ^ t) (fun i => ZMod.castHom htn (ZMod (p ^ t)) (z i)) P =
          if blockOf hq r ≠ blockOf hq s then
            (d2Coeff c r s s : ZMod (p ^ t)) *
              rMap T (w₀ r * ∏ i, wg i r ^ (z i).val) (w₀ s * ∏ i, wg i s ^ (z i).val)
          else 0 := fun r s => by
    by_cases hrs : blockOf hq r ≠ blockOf hq s
    · obtain ⟨P, hdeg, hmod, _, _, _, _⟩ := poly_of_rMap_div ht T (d2Coeff c r s s)
        (hr_dvd (d2Coeff c r s s)) (w₀ r) (w₀ s) (fun i => wg i r) (fun i => wg i s)
      exact ⟨P, hdeg, fun n _ htn z => by
        rw [ite_eq_left hrs]; simpa only [pow_one] using hmod n htn z⟩
    · exact ⟨0, by simp, fun _ _ _ _ => by simp [hrs, evalMod]⟩
  have h2M : ∀ (r : Fin m) (j : Fin q), ∃ P : MvPolynomial (Fin N) ℤ, P.totalDegree ≤ 3 ∧
      ∀ (n : ℕ) [NeZero n] (htn : p ^ t ∣ n) (z : Fin N → ZMod n),
        (p : ZMod (p ^ t)) * evalMod (p ^ t) (fun i => ZMod.castHom htn (ZMod (p ^ t)) (z i)) P =
          if blockOf hq r ≠ pairBlk hq j then
            if p = 2 then
              (d2Mix hq c r j : ZMod (p ^ t)) *
                tAdd T (w₀ r * ∏ i, wg i r ^ (z i).val)
                  (w₀ (pairU hq j) * ∏ i, wg i (pairU hq j) ^ (z i).val)
                  (w₀ (pairV hq j) * ∏ i, wg i (pairV hq j) ^ (z i).val)
            else
              ((inv2Int p t * d2Mix hq c r j : ℤ) : ZMod (p ^ t)) *
                pMap T (w₀ r * ∏ i, wg i r ^ (z i).val)
                  (w₀ (pairU hq j) * ∏ i, wg i (pairU hq j) ^ (z i).val)
                  (w₀ (pairV hq j) * ∏ i, wg i (pairV hq j) ^ (z i).val)
          else 0 := fun r j => by
    by_cases hrj : blockOf hq r ≠ pairBlk hq j
    · let F : V → V → V → ZMod (p ^ t) := fun x u v =>
        if p = 2 then (d2Mix hq c r j : ZMod (p ^ t)) * tAdd T x u v
        else ((inv2Int p t * d2Mix hq c r j : ℤ) : ZMod (p ^ t)) * pMap T x u v
      have hF_div : ∀ x u v : V, p ^ 1 ∣ (F x u v).val := fun x u v => by
        dsimp only [F]
        by_cases hp2 : p = 2
        · rw [ite_eq_left hp2]
          exact pow_dvd_mul_tAdd_of_two hp2 ht hself hjac hnontriv ht (hr_dvd _) x u v
        · rw [ite_eq_right hp2]
          exact pow_dvd_mul_pMap_of_rMap ht (hr_dvd _) x u v
      obtain ⟨P, hdeg, hmod, _, _⟩ := poly_of_trilin_div ht F
        (fun x₁ x₂ u v => by
          dsimp only [F, pMap]; split_ifs <;> simp [tAdd_mul_left] <;> ring)
        (fun x u₁ u₂ v => by
          dsimp only [F, pMap]; split_ifs <;> simp [tAdd_mul_mid, tAdd_mul_right] <;> ring)
        (fun x u v₁ v₂ => by
          dsimp only [F, pMap]; split_ifs <;> simp [tAdd_mul_right, tAdd_mul_mid] <;> ring)
        (fun u v => by dsimp only [F, pMap]; split_ifs <;> simp [tAdd_one_left])
        (fun x v => by dsimp only [F, pMap]; split_ifs <;> simp [tAdd_one_mid, tAdd_one_right])
        (fun x u => by dsimp only [F, pMap]; split_ifs <;> simp [tAdd_one_right, tAdd_one_mid])
        hF_div (w₀ r) (w₀ (pairU hq j)) (w₀ (pairV hq j))
        (fun i => wg i r) (fun i => wg i (pairU hq j)) (fun i => wg i (pairV hq j))
      exact ⟨P, hdeg, fun n _ htn z => by
        rw [ite_eq_left hrj]; simpa only [pow_one] using hmod n htn z⟩
    · exact ⟨0, by simp, fun _ _ _ _ => by simp [hrj, evalMod]⟩
  have h3T : ∀ x y z' : Fin m, ∃ P : MvPolynomial (Fin N) ℤ, P.totalDegree ≤ 3 ∧
      (∀ (n : ℕ) [NeZero n] (htn : p ^ t ∣ n) (z : Fin N → ZMod n),
        evalMod (p ^ t) (fun i => ZMod.castHom htn (ZMod (p ^ t)) (z i)) P =
          if blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z' then
            (e1Coeff c x y z' : ZMod (p ^ t)) *
              tAdd T (w₀ x * ∏ i, wg i x ^ (z i).val) (w₀ y * ∏ i, wg i y ^ (z i).val)
                (w₀ z' * ∏ i, wg i z' ^ (z i).val) +
            (e2Coeff c x y z' : ZMod (p ^ t)) *
              tAdd T (w₀ y * ∏ i, wg i y ^ (z i).val) (w₀ z' * ∏ i, wg i z' ^ (z i).val)
                (w₀ x * ∏ i, wg i x ^ (z i).val)
          else 0) ∧
      (∀ d : Fin N →₀ ℕ, d i₀ ≥ 2 → P.coeff d = 0) := fun x y z' => by
    by_cases hxyz : blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z'
    · let F : V → V → V → ZMod (p ^ t) := fun X Y Z =>
        (e1Coeff c x y z' : ZMod (p ^ t)) * tAdd T X Y Z +
        (e2Coeff c x y z' : ZMod (p ^ t)) * tAdd T Y Z X
      obtain ⟨P, hdeg, hmod, hax⟩ := poly_of_trilin_zero_axis0 F
        (fun X₁ X₂ Y Z => by dsimp only [F]; rw [tAdd_mul_left, tAdd_mul_right]; ring)
        (fun X Y₁ Y₂ Z => by dsimp only [F]; rw [tAdd_mul_mid, tAdd_mul_left]; ring)
        (fun X Y Z₁ Z₂ => by dsimp only [F]; rw [tAdd_mul_right, tAdd_mul_mid]; ring)
        (fun Y Z => by dsimp only [F]; rw [tAdd_one_left, tAdd_one_right]; ring)
        (fun X Z => by dsimp only [F]; rw [tAdd_one_mid, tAdd_one_left]; ring)
        (fun X Y => by dsimp only [F]; rw [tAdd_one_right, tAdd_one_mid]; ring)
        (w₀ x) (w₀ y) (w₀ z') (fun i => wg i x) (fun i => wg i y) (fun i => wg i z')
      refine ⟨P, hdeg, fun n _ htn z => by rw [ite_eq_left hxyz]; exact hmod n htn z, hax i₀ ?_⟩
      have hne1 : x ≠ y := fun h => ne_of_lt hxyz.1 (congrArg _ h)
      have hne2 : x ≠ z' := fun h => ne_of_lt (lt_trans hxyz.1 hxyz.2) (congrArg _ h)
      have hne3 : y ≠ z' := fun h => ne_of_lt hxyz.2 (congrArg _ h)
      by_cases h1 : x = r₀
      · exact Or.inr (Or.inr ⟨hr0 _ (by rw [← h1]; exact hne1.symm),
          hr0 _ (by rw [← h1]; exact hne2.symm)⟩)
      · by_cases h2 : y = r₀
        · exact Or.inr (Or.inl ⟨hr0 _ h1, hr0 _ (by rw [← h2]; exact hne3.symm)⟩)
        · exact Or.inl ⟨hr0 _ h1, hr0 _ h2⟩
    · exact ⟨0, by simp, fun _ _ _ _ => by simp [hxyz, evalMod], fun _ _ => by simp⟩
  choose P2R hP2R_deg hP2R_mod using h2R
  choose P2M hP2M_deg hP2M_mod using h2M
  choose P3T hP3T_deg hP3T_mod hP3T_ax using h3T
  let C₂ : MvPolynomial (Fin N) ℤ :=
    (∑ r : Fin m, ∑ s : Fin m, P2R r s) + (∑ r : Fin m, ∑ j : Fin q, P2M r j)
  let C₃ : MvPolynomial (Fin N) ℤ := ∑ x : Fin m, ∑ y : Fin m, ∑ z' : Fin m, P3T x y z'
  let C_poly : MvPolynomial (Fin N) ℤ := MvPolynomial.C (p : ℤ) * C₂ + C₃
  have hC₂_deg : C₂.totalDegree ≤ 3 :=
    (totalDegree_add _ _).trans (max_le
      (totalDegree_finsetSum_le fun r _ => totalDegree_finsetSum_le fun s _ => hP2R_deg r s)
      (totalDegree_finsetSum_le fun r _ => totalDegree_finsetSum_le fun j _ => hP2M_deg r j))
  have hC₃_deg : C₃.totalDegree ≤ 3 :=
    totalDegree_finsetSum_le fun x _ => totalDegree_finsetSum_le fun y _ =>
      totalDegree_finsetSum_le fun z' _ => hP3T_deg x y z'
  have hmod_all : ∀ (n : ℕ) [NeZero n] (htn : p ^ t ∣ n) (z : Fin N → ZMod n),
      evalMod (p ^ t) (fun i => ZMod.castHom htn (ZMod (p ^ t)) (z i)) C_poly =
        cremEval T hq c (fun r => w₀ r * ∏ i, wg i r ^ (z i).val) := fun n _ htn z => by
    unfold cremEval crem2R crem2Mix crem3
    simp only [C_poly, C₂, C₃, evalMod_add, evalMod_mul, evalMod_C, Int.cast_natCast,
      mul_add, evalMod_sum', Finset.mul_sum]
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
          hP2R_mod r s n htn z
      · exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ =>
          hP2M_mod r j n htn z
    · exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun z' _ => hP3T_mod x y z' n htn z
  refine ⟨C_poly, ?_, hmod_all, ?_, ?_⟩
  · exact (totalDegree_add _ _).trans (max_le
      ((totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hC₂_deg)) hC₃_deg)
  · intro z
    let zt : Fin N → ZMod (p ^ t) := fun i => ((z i).val : ZMod (p ^ t))
    have ht_ne : t ≠ 0 := by omega
    have hred_z : ∀ i, ZMod.castHom (dvd_pow_self p ht_ne) (ZMod p) (zt i) = z i := fun i => by
      simp [zt]
    have hpt : evalMod (p ^ t) zt C_poly =
        cremEval T hq c (fun r => w₀ r * ∏ i, wg i r ^ (z i).val) := by
      have h1 := hmod_all (p ^ t) (dvd_refl (p ^ t)) zt
      have hcast : (fun i => ZMod.castHom (dvd_refl (p ^ t)) (ZMod (p ^ t)) (zt i)) = zt := by
        funext i; simp
      have hval : ∀ i, (zt i).val = (z i).val := fun i => by
        dsimp only [zt]
        exact ZMod.val_natCast_of_lt (lt_of_lt_of_le (z i).val_lt (Nat.le_self_pow ht_ne p))
      rw [hcast] at h1
      simpa only [hval] using h1
    have hcast_eval :
        ZMod.castHom (dvd_pow_self p ht_ne) (ZMod p) (evalMod (p ^ t) zt C_poly) =
          evalMod p z C_poly := by
      unfold evalMod
      rw [MvPolynomial.eval_map, MvPolynomial.eval_map, MvPolynomial.hom_eval₂]
      have hcomp : (ZMod.castHom (dvd_pow_self p ht_ne) (ZMod p)).comp
          (Int.castRingHom (ZMod (p ^ t))) = Int.castRingHom (ZMod p) :=
        RingHom.ext_int _ _
      rw [hcomp]
      exact congrArg (fun f => eval₂ (Int.castRingHom (ZMod p)) f C_poly) (funext hred_z)
    rw [← hcast_eval, hpt]
    unfold c0Eval divP
    simp only [pow_zero, Nat.div_one,
      ← map_natCast (ZMod.castHom (dvd_pow_self p ht_ne) (ZMod p)), ZMod.natCast_zmod_val]
  · intro d hge
    rw [show C_poly = MvPolynomial.C (p : ℤ) * C₂ + C₃ from rfl, coeff_add', coeff_C_mul]
    have h30 : C₃.coeff d = 0 := by
      simp only [C₃, coeff_sum]
      exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
        Finset.sum_eq_zero fun z' _ => hP3T_ax x y z' d hge
    rw [h30, add_zero]
    exact dvd_mul_right _ _

end Axis0Polys

/-! ### 2. Opaque proportional counting engine -/

section PropCountEngine

private theorem isPGroup_prod_aux {p : ℕ} {A B : Type*} [Group A] [Group B]
    (hA : IsPGroup p A) (hB : IsPGroup p B) : IsPGroup p (A × B) := fun ⟨a, b⟩ => by
  obtain ⟨m, hm⟩ := hA a; obtain ⟨n, hn⟩ := hB b
  exact ⟨m + n, Prod.ext
    (by change a ^ (p ^ (m + n)) = 1; rw [pow_add, pow_mul, hm, one_pow])
    (by change b ^ (p ^ (m + n)) = 1; rw [add_comm, pow_add, pow_mul, hn, one_pow])⟩

private theorem isPGroup_fun_aux {p : ℕ} {ι A : Type*} [Finite ι] [Group A]
    (hA : IsPGroup p A) : IsPGroup p (ι → A) := fun f => by
  classical
  have := Fintype.ofFinite ι
  choose e he using fun i => hA (f i)
  refine ⟨Finset.univ.sup e, funext fun i => ?_⟩
  have hle : e i ≤ Finset.univ.sup e := Finset.le_sup (Finset.mem_univ i)
  change f i ^ p ^ Finset.univ.sup e = 1
  rw [← Nat.add_sub_of_le hle, pow_add, pow_mul, he i, one_pow]

variable {p t m q : ℕ} {X_ab V E : Type*} [CommGroup X_ab] [CommGroup V] [CommGroup E]

/-- Embed `linD : X_ab →* (Fin m → V) →* D_t` as a bilinear hom into `E`. -/
@[expose] def linDToE (D_t : Subgroup E) (linD : X_ab →* (Fin m → V) →* D_t) :
    X_ab →* (Fin m → V) →* E :=
  (MonoidHom.compHom D_t.subtype).comp linD

/-- Assemble `(X, v, z)` into a full vector `Fin m → V` (`u_k = X k`, `v_k = v k`,
`z_s = z s`). -/
@[expose] def assembleVec (hq : 2 * q ≤ m) (X v : Fin q → V) (z : Fin (m - 2 * q) → V) :
    Fin m → V :=
  fun r =>
    if hr : r.val < 2 * q then
      if r.val % 2 = 0 then X ⟨r.val / 2, by omega⟩ else v ⟨r.val / 2, by omega⟩
    else z ⟨r.val - 2 * q, by omega⟩

omit [CommGroup V] in
theorem assembleVec_pairU (hq : 2 * q ≤ m) (X v : Fin q → V) (z : Fin (m - 2 * q) → V)
    (k : Fin q) : assembleVec hq X v z (pairU hq k) = X k := by
  unfold assembleVec pairU
  have h1 : 2 * k.val < 2 * q := by omega
  have h2 : (2 * k.val) % 2 = 0 := by omega
  rw [dite_eq_left h1, ite_eq_left h2]
  exact congrArg X (Fin.ext (by dsimp only; omega))

omit [CommGroup V] in
theorem assembleVec_pairV (hq : 2 * q ≤ m) (X v : Fin q → V) (z : Fin (m - 2 * q) → V)
    (k : Fin q) : assembleVec hq X v z (pairV hq k) = v k := by
  unfold assembleVec pairV
  have h1 : 2 * k.val + 1 < 2 * q := by omega
  have h2 : ¬ (2 * k.val + 1) % 2 = 0 := by omega
  rw [dite_eq_left h1, ite_eq_right h2]
  exact congrArg v (Fin.ext (by dsimp only; omega))

omit [CommGroup V] in
theorem assembleVec_spareIdx (hq : 2 * q ≤ m) (X v : Fin q → V) (z : Fin (m - 2 * q) → V)
    (s : Fin (m - 2 * q)) : assembleVec hq X v z (spareIdx hq s) = z s := by
  unfold assembleVec spareIdx
  have h1 : ¬ 2 * q + s.val < 2 * q := by omega
  rw [dite_eq_right h1]
  exact congrArg z (Fin.ext (by dsimp only; omega))

theorem assembleVec_one_eq_basePropVec (hq : 2 * q ≤ m) (X : Fin q → V)
    (z₀ : Fin (m - 2 * q) → V) :
    assembleVec hq X (fun _ => 1) z₀ = basePropVec hq X z₀ := by
  funext r
  by_cases hr : r.val < 2 * q
  · let k : Fin q := ⟨r.val / 2, by omega⟩
    by_cases hm : r.val % 2 = 0
    · have hru : r = pairU hq k := Fin.ext (by dsimp [pairU, k]; omega)
      rw [hru, assembleVec_pairU]; dsimp [basePropVec]; rw [propVec_pairU, zpow_one]
    · have hrv : r = pairV hq k := Fin.ext (by dsimp [pairV, k]; omega)
      rw [hrv, assembleVec_pairV]; dsimp [basePropVec]; rw [propVec_pairV, zpow_zero]
  · let s : Fin (m - 2 * q) := ⟨r.val - 2 * q, by omega⟩
    have hrs : r = spareIdx hq s := Fin.ext (by dsimp [spareIdx, s]; omega)
    rw [hrs, assembleVec_spareIdx]; dsimp [basePropVec]; rw [propVec_spareIdx]

theorem assembleVec_mul (hq : 2 * q ≤ m) (X₁ X₂ v₁ v₂ : Fin q → V)
    (z₁ z₂ : Fin (m - 2 * q) → V) :
    assembleVec hq (X₁ * X₂) (v₁ * v₂) (z₁ * z₂) =
      assembleVec hq X₁ v₁ z₁ * assembleVec hq X₂ v₂ z₂ := by
  funext r
  simp only [assembleVec, Pi.mul_apply]
  split_ifs <;> rfl

/-- Bijection `X_ab × (Fin m → V) ≃ (Fin q → V) × (X_ab × (Fin q → V) × (Fin (m - 2 * q) → V))`. -/
@[expose] def splitSliceEquiv (hq : 2 * q ≤ m) :
    (Fin q → V) × (X_ab × (Fin q → V) × (Fin (m - 2 * q) → V)) ≃ X_ab × (Fin m → V) where
  toFun p := (p.2.1, assembleVec hq p.1 p.2.2.1 p.2.2.2)
  invFun t := (fun k => t.2 (pairU hq k),
    (t.1, fun k => t.2 (pairV hq k), fun s => t.2 (spareIdx hq s)))
  left_inv := fun ⟨X, ⟨x, ⟨v, z⟩⟩⟩ =>
    Prod.ext (funext fun k => assembleVec_pairU hq X v z k)
      (Prod.ext rfl (Prod.ext (funext fun k => assembleVec_pairV hq X v z k)
        (funext fun s => assembleVec_spareIdx hq X v z s)))
  right_inv := fun ⟨x, w⟩ => Prod.ext rfl (funext fun r => by
    dsimp only
    by_cases hr : r.val < 2 * q
    · let k : Fin q := ⟨r.val / 2, by omega⟩
      by_cases hm : r.val % 2 = 0
      · have hru : r = pairU hq k := Fin.ext (by dsimp [pairU, k]; omega)
        rw [hru, assembleVec_pairU]
      · have hrv : r = pairV hq k := Fin.ext (by dsimp [pairV, k]; omega)
        rw [hrv, assembleVec_pairV]
    · let s : Fin (m - 2 * q) := ⟨r.val - 2 * q, by omega⟩
      have hrs : r = spareIdx hq s := Fin.ext (by dsimp [spareIdx, s]; omega)
      rw [hrs, assembleVec_spareIdx])

/-- Homomorphism embedding `(x, v, z) ↦ assembleVec hq 1 v z` (zeros on all `pairU` slots). -/
@[expose] def vecOfY (hq : 2 * q ≤ m) :
    (X_ab × (Fin q → V) × (Fin (m - 2 * q) → V)) →* (Fin m → V) where
  toFun Y := assembleVec hq (1 : Fin q → V) Y.2.1 Y.2.2
  map_one' := by funext r; unfold assembleVec; split_ifs <;> rfl
  map_mul' Y₁ Y₂ := by
    change assembleVec hq (1 : Fin q → V) (Y₁.2.1 * Y₂.2.1) (Y₁.2.2 * Y₂.2.2) = _
    conv_lhs => rw [← one_mul (1 : Fin q → V)]
    rw [assembleVec_mul]

/-- The `W`-projection homomorphism `ψ_X : (x, v, z) ↦ qW (pw x * ∏ cP (X k) (v k) ^ f k)`
whose kernel is `K_W(X)`. -/
@[expose] def wKerHom (D_t : Subgroup E) (pw : X_ab →* E) (cP : V →* V →* E) (f : Fin q → ℤ)
    (X : Fin q → V) : (X_ab × (Fin q → V) × (Fin (m - 2 * q) → V)) →* E ⧸ D_t where
  toFun Y := QuotientGroup.mk' D_t (pw Y.1 * ∏ k : Fin q, cP (X k) (Y.2.1 k) ^ f k)
  map_one' := by
    have h1 : (∏ k : Fin q, cP (X k) (1 : V) ^ f k) = 1 :=
      Finset.prod_eq_one fun k _ => by rw [map_one, one_zpow]
    change QuotientGroup.mk' D_t (pw 1 * ∏ k : Fin q, cP (X k) (1 : V) ^ f k) = 1
    rw [map_one, h1, mul_one, map_one]
  map_mul' Y₁ Y₂ := by
    change QuotientGroup.mk' D_t
        (pw (Y₁.1 * Y₂.1) * ∏ k : Fin q, cP (X k) (Y₁.2.1 k * Y₂.2.1 k) ^ f k) =
      QuotientGroup.mk' D_t (pw Y₁.1 * ∏ k : Fin q, cP (X k) (Y₁.2.1 k) ^ f k) *
      QuotientGroup.mk' D_t (pw Y₂.1 * ∏ k : Fin q, cP (X k) (Y₂.2.1 k) ^ f k)
    have hprod : (∏ k : Fin q, cP (X k) (Y₁.2.1 k * Y₂.2.1 k) ^ f k) =
        (∏ k : Fin q, cP (X k) (Y₁.2.1 k) ^ f k) * (∏ k : Fin q, cP (X k) (Y₂.2.1 k) ^ f k) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ => by rw [map_mul, mul_zpow]
    rw [← map_mul (QuotientGroup.mk' D_t), map_mul pw, hprod]
    congr 1; ac_rfl

theorem mem_wKerHom_ker {D_t : Subgroup E} {pw : X_ab →* E} {cP : V →* V →* E} {f : Fin q → ℤ}
    {X : Fin q → V} {Y : X_ab × (Fin q → V) × (Fin (m - 2 * q) → V)}
    (hY : Y ∈ (wKerHom (m := m) D_t pw cP f X).ker) :
    pw Y.1 * ∏ k : Fin q, cP (X k) (Y.2.1 k) ^ f k ∈ D_t :=
  (QuotientGroup.eq_one_iff _).mp hY

/-- Pullback of a density bound from `Fin N → ZMod (p ^ t)` along a surjective `genHom`
(with `t ≤ E_exp`) to a finite commutative `p`-group `K`. -/
theorem card_le_of_genHom_cast {K : Type*} [CommGroup K] [Finite K] [Fact p.Prime] {N E_exp : ℕ}
    (hle : t ≤ E_exp) (g : Fin N → K) (hg : ∀ i, g i ^ (p ^ E_exp) = 1)
    (hsurj : Function.Surjective (genHom g hg)) (P : K → Prop) (F : MvPolynomial (Fin N) ℤ)
    (hmatch : letI : NeZero (p ^ E_exp) := ⟨pow_ne_zero E_exp (Fact.out : p.Prime).ne_zero⟩
      letI : NeZero (p ^ t) := ⟨pow_ne_zero t (Fact.out : p.Prime).ne_zero⟩
      ∀ z : Fin N → ZMod (p ^ E_exp),
        P (genHom g hg (ofAdd z)) ↔
          evalMod (p ^ t) (fun i => ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ t)) (z i)) F = 0)
    (C : ℕ)
    (hpoly : letI : NeZero (p ^ t) := ⟨pow_ne_zero t (Fact.out : p.Prime).ne_zero⟩
      (p ^ t) ^ N ≤ C *
        (Finset.univ.filter fun z : Fin N → ZMod (p ^ t) => evalMod (p ^ t) z F = 0).card) :
    Nat.card K ≤ C * Nat.card {k : K // P k} := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ E_exp) := ⟨pow_ne_zero E_exp hp.ne_zero⟩
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  let φ := genHom g hg
  let ψ : Multiplicative (Fin N → ZMod (p ^ E_exp)) →* Multiplicative (Fin N → ZMod (p ^ t)) :=
    AddMonoidHom.toMultiplicative
      ((ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ t))).toAddMonoidHom.compLeft (Fin N))
  have hψ : Function.Surjective ψ := fun z => by
    refine ⟨ofAdd fun i => (((toAdd z) i).val : ZMod (p ^ E_exp)),
      toAdd.injective (funext fun i => ?_)⟩
    change ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ t)) (((toAdd z) i).val : ZMod (p ^ E_exp)) =
      toAdd z i
    rw [map_natCast, ZMod.natCast_zmod_val]
  let Q : Multiplicative (Fin N → ZMod (p ^ t)) → Prop := fun z => evalMod (p ^ t) (toAdd z) F = 0
  have hset : Nat.card {z // P (φ z)} = Nat.card {z // Q (ψ z)} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun z => hmatch (toAdd z))
  have h1 := density_of_pullback φ hsurj P C
  have h2 := density_of_pullback ψ hψ Q C
  rw [hset] at h1
  refine h1.mp (h2.mpr ?_)
  have hcard : Nat.card (Multiplicative (Fin N → ZMod (p ^ t))) = (p ^ t) ^ N := by
    rw [Nat.card_congr toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have hcnt : Nat.card {z : Multiplicative (Fin N → ZMod (p ^ t)) // Q z} =
      (Finset.univ.filter fun z : Fin N → ZMod (p ^ t) => evalMod (p ^ t) z F = 0).card := by
    rw [Nat.card_congr (toAdd.subtypeEquiv fun _ => Iff.rfl), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    rfl
  rw [hcard, hcnt]
  exact hpoly

/-- Prepend a distinguished element `s₀ ∈ K` as generator `0` of a surjective `genHom` for `K`. -/
theorem exists_surjective_genHom_with_axis0 {K : Type*} [CommGroup K] [Finite K] [Fact p.Prime]
    (hK : IsPGroup p K) (t : ℕ) (s₀ : K) :
    ∃ (N E_exp : ℕ) (hN : 1 ≤ N) (_ : t ≤ E_exp) (g : Fin N → K)
      (hg : ∀ i, g i ^ (p ^ E_exp) = 1),
      g ⟨0, hN⟩ = s₀ ∧ Function.Surjective (genHom g hg) := by
  have hp : p.Prime := Fact.out
  have := Fintype.ofFinite K
  obtain ⟨M, E_exp, hle, g₀, hg₀, hsurj₀⟩ := exists_surjective_genHom hK t
  have : NeZero (p ^ E_exp) := ⟨pow_ne_zero E_exp hp.ne_zero⟩
  have hs₀ : s₀ ^ (p ^ E_exp) = 1 := by
    obtain ⟨z, rfl⟩ := hsurj₀ s₀
    rw [← map_pow]
    have hz1 : z ^ (p ^ E_exp) = 1 := toAdd.injective (funext fun i => by
      simp only [toAdd_pow, toAdd_one, Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul,
        ZMod.natCast_self, zero_mul])
    rw [hz1, map_one]
  let g : Fin (M + 1) → K := Fin.cons s₀ g₀
  have hg : ∀ i : Fin (M + 1), g i ^ (p ^ E_exp) = 1 := fun i =>
    Fin.cases hs₀ hg₀ i
  refine ⟨M + 1, E_exp, Nat.succ_pos M, hle, g, hg, rfl, fun k => ?_⟩
  obtain ⟨z₀, hz₀⟩ := hsurj₀ k
  refine ⟨ofAdd (Fin.cons 0 (toAdd z₀)), ?_⟩
  rw [genHom_apply, Fin.prod_univ_succ]
  simp only [g, Fin.cons_zero, Fin.cons_succ, ZMod.val_zero, pow_zero, one_mul]
  rw [← genHom_apply g₀ hg₀ (toAdd z₀), ofAdd_toAdd]
  exact hz₀

/-- **Core coordinate `B_poly` construction on `K_W(X)`:**
Given any fixed `X`, base spare vector `z₀`, shift `(r₀, dir, τ₀)` with `S_X ∈ K_W(X)` supported on
`r₀` (`S_X.1 = 1`), and any `genHom` with `g ⟨0, hN⟩ = S_X`, builds `B_poly` of degree `≤ 2`
vanishing coefficientwise on axis `0` (and with `d 0 ≥ 2 → coeff d = 0`) that evaluates to the
`h_pair + linD + b0Eval` part of `slicePoly` at the shifted point `Y₀ * S_X ^ τ₀ * Y`. -/
theorem exists_B_poly_on_KW [Fact p.Prime] {hq : 2 * q ≤ m}
    (D_t : Subgroup E) (eDt : D_t ≃* Multiplicative (ZMod (p ^ t)))
    (pw : X_ab →* E) (linD : X_ab →* (Fin m → V) →* D_t) (cP : V →* V →* E)
    (hcP_self : ∀ v : V, cP v v = 1) (f : Fin q → ℤ)
    (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (hself : ∀ x z, T x x z = 1)
    (c' : Fin m → Fin m → Fin m → ℤ) (X : Fin q → V) (z₀ : Fin (m - 2 * q) → V)
    (r₀ : Fin m) (dir : V) (τ₀ : ℤ)
    (hshift_kind : (∃ i₀ : Fin q, r₀ = pairV hq i₀ ∧ dir = X i₀) ∨
      (∃ s₀ : Fin (m - 2 * q), r₀ = spareIdx hq s₀ ∧ z₀ s₀ = 1))
    {N E_exp : ℕ} (hN : 1 ≤ N) (hle : t ≤ E_exp)
    (S_X : (wKerHom (m := m) D_t pw cP f X).ker)
    (hSX_1 : S_X.1.1 = 1)
    (hSX_vec : vecOfY hq S_X.1 = fun r => if r = r₀ then dir else 1)
    (g : Fin N → (wKerHom (m := m) D_t pw cP f X).ker)
    (hg : ∀ i, g i ^ (p ^ E_exp) = 1) (hg0 : g ⟨0, hN⟩ = S_X) :
    let w₀' : Fin m → V := fun r => basePropVec hq X z₀ r * (if r = r₀ then dir else 1) ^ τ₀
    ∃ B_poly : MvPolynomial (Fin N) ℤ,
      B_poly.totalDegree ≤ 2 ∧
      (∀ d : Fin N →₀ ℕ, (∀ j ∈ d.support, j = ⟨0, hN⟩) → B_poly.coeff d = 0) ∧
      (∀ d : Fin N →₀ ℕ, d ⟨0, hN⟩ ≥ 2 → B_poly.coeff d = 0) ∧
      (∀ (z : Fin N → ZMod (p ^ E_exp)),
        letI : NeZero (p ^ E_exp) := ⟨pow_ne_zero E_exp (Fact.out : p.Prime).ne_zero⟩
        letI : NeZero (p ^ t) := ⟨pow_ne_zero t (Fact.out : p.Prime).ne_zero⟩
        let Y := genHom g hg (ofAdd z)
        let w : Fin m → V := fun r => w₀' r * vecOfY hq Y.1 r
        evalMod (p ^ t) (fun i => ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ t)) (z i)) B_poly =
          toAdd (eDt ⟨pw Y.1.1 * ∏ k : Fin q, cP (X k) (Y.1.2.1 k) ^ f k,
            mem_wKerHom_ker Y.2⟩) +
          toAdd (eDt (linD Y.1.1 w)) + b0Eval T hq c' w) := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ E_exp) := ⟨pow_ne_zero E_exp hp.ne_zero⟩
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  let K := (wKerHom (m := m) D_t pw cP f X).ker
  let w₀' : Fin m → V := fun r => basePropVec hq X z₀ r * (if r = r₀ then dir else 1) ^ τ₀
  have hpair_mem : ∀ Y : K, pw Y.1.1 * ∏ k : Fin q, cP (X k) (Y.1.2.1 k) ^ f k ∈ D_t := fun Y =>
    mem_wKerHom_ker Y.2
  -- Hom 1: `Y ↦ eDt ⟨pw Y.1 * ∏ cP (X k) (Y.v k) ^ f k, _⟩`.
  let hPair : K →* Multiplicative (ZMod (p ^ t)) :=
    eDt.toMonoidHom.comp
      { toFun := fun Y => ⟨pw Y.1.1 * ∏ k : Fin q, cP (X k) (Y.1.2.1 k) ^ f k, hpair_mem Y⟩
        map_one' := Subtype.ext (by
          change pw 1 * ∏ k : Fin q, cP (X k) (1 : V) ^ f k = 1
          rw [map_one, one_mul]; exact Finset.prod_eq_one fun k _ => by rw [map_one, one_zpow])
        map_mul' := fun Y₁ Y₂ => Subtype.ext (by
          change pw (Y₁.1.1 * Y₂.1.1) * ∏ k : Fin q, cP (X k) (Y₁.1.2.1 k * Y₂.1.2.1 k) ^ f k =
            (pw Y₁.1.1 * ∏ k : Fin q, cP (X k) (Y₁.1.2.1 k) ^ f k) *
            (pw Y₂.1.1 * ∏ k : Fin q, cP (X k) (Y₂.1.2.1 k) ^ f k)
          have hprod : (∏ k : Fin q, cP (X k) (Y₁.1.2.1 k * Y₂.1.2.1 k) ^ f k) =
              (∏ k : Fin q, cP (X k) (Y₁.1.2.1 k) ^ f k) *
              (∏ k : Fin q, cP (X k) (Y₂.1.2.1 k) ^ f k) := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun k _ => by rw [map_mul, mul_zpow]
          rw [map_mul pw, hprod]; ac_rfl) }
  have hSX_v : ∀ k : Fin q, S_X.1.2.1 k = if pairV hq k = r₀ then dir else 1 := fun k => by
    have h1 := congrFun hSX_vec (pairV hq k)
    change assembleVec hq (1 : Fin q → V) S_X.1.2.1 S_X.1.2.2 (pairV hq k) = _ at h1
    rwa [assembleVec_pairV] at h1
  have hPair_SX : hPair S_X = 1 := by
    apply eDt.symm.injective
    have h1 : (⟨pw S_X.1.1 * ∏ k : Fin q, cP (X k) (S_X.1.2.1 k) ^ f k,
        hpair_mem S_X⟩ : D_t) = 1 := by
      refine Subtype.ext ?_
      change pw S_X.1.1 * ∏ k : Fin q, cP (X k) (S_X.1.2.1 k) ^ f k = 1
      rw [hSX_1, map_one, one_mul]
      refine Finset.prod_eq_one fun k _ => ?_
      rw [hSX_v k]
      rcases hshift_kind with ⟨i₀, rfl, rfl⟩ | ⟨s₀, rfl, _⟩
      · by_cases hki : k = i₀
        · subst hki; rw [ite_eq_left rfl, hcP_self, one_zpow]
        · have hne : pairV hq k ≠ pairV hq i₀ := fun h => hki (Fin.ext (by
            have := congrArg Fin.val h; dsimp [pairV] at this; omega))
          rw [ite_eq_right hne, map_one, one_zpow]
      · have hne : pairV hq k ≠ spareIdx hq s₀ := fun h => by
          have := congrArg Fin.val h; dsimp [pairV, spareIdx] at this; omega
        rw [ite_eq_right hne, map_one, one_zpow]
    change eDt.symm (eDt ⟨pw S_X.1.1 * ∏ k : Fin q, cP (X k) (S_X.1.2.1 k) ^ f k,
      hpair_mem S_X⟩) = eDt.symm 1
    rw [h1, map_one]
  -- Hom 2: `Y ↦ eDt (linD Y.1 w₀')`.
  let hLin : K →* Multiplicative (ZMod (p ^ t)) :=
    { toFun := fun Y => eDt (linD Y.1.1 w₀')
      map_one' := by change eDt (linD 1 w₀') = 1; rw [map_one, MonoidHom.one_apply, map_one]
      map_mul' := fun Y₁ Y₂ => by
        change eDt (linD (Y₁.1.1 * Y₂.1.1) w₀') = _
        rw [map_mul linD, MonoidHom.mul_apply, map_mul] }
  have hLin_SX : hLin S_X = 1 := by
    change eDt (linD S_X.1.1 w₀') = 1; rw [hSX_1, map_one, MonoidHom.one_apply, map_one]
  -- Hom 3: linear `b0Eval` part `Y ↦ ∏ k, ∏ r, T (X k) (Y.v k) (w₀' r) ^ b0Coeff k r`.
  let hB0 : K →* Multiplicative (ZMod (p ^ t)) :=
    { toFun := fun Y =>
        ∏ k : Fin q, ∏ r : Fin m, T (X k) (Y.1.2.1 k) (w₀' r) ^ b0Coeff p t hq c' k r
      map_one' := Finset.prod_eq_one fun k _ => Finset.prod_eq_one fun r _ => by
        change T (X k) (1 : V) (w₀' r) ^ _ = 1; rw [map_one, MonoidHom.one_apply, one_zpow]
      map_mul' := fun Y₁ Y₂ => by
        simp only [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun r _ => ?_
        change T (X k) (Y₁.1.2.1 k * Y₂.1.2.1 k) (w₀' r) ^ _ = _
        rw [map_mul (T (X k)), MonoidHom.mul_apply, mul_zpow] }
  have hT_SX : ∀ (k : Fin q) (u : V), T (X k) (S_X.1.2.1 k) u = 1 := fun k u => by
    rw [hSX_v k]
    rcases hshift_kind with ⟨i₀, rfl, rfl⟩ | ⟨s₀, rfl, _⟩
    · by_cases hki : k = i₀
      · subst hki; rw [ite_eq_left rfl, hself]
      · have hne : pairV hq k ≠ pairV hq i₀ := fun h => hki (Fin.ext (by
          have := congrArg Fin.val h; dsimp [pairV] at this; omega))
        rw [ite_eq_right hne, map_one, MonoidHom.one_apply]
    · have hne : pairV hq k ≠ spareIdx hq s₀ := fun h => by
        have := congrArg Fin.val h; dsimp [pairV, spareIdx] at this; omega
      rw [ite_eq_right hne, map_one, MonoidHom.one_apply]
  have hB0_SX : hB0 S_X = 1 := by
    change (∏ k : Fin q, ∏ r : Fin m, T (X k) (S_X.1.2.1 k) (w₀' r) ^ b0Coeff p t hq c' k r) = 1
    exact Finset.prod_eq_one fun k _ => Finset.prod_eq_one fun r _ => by rw [hT_SX, one_zpow]
  let φ_all : K →* Multiplicative (ZMod (p ^ t)) := hPair * (hLin * hB0)
  have hφ_SX : φ_all S_X = 1 := by
    change hPair S_X * (hLin S_X * hB0 S_X) = 1
    rw [hPair_SX, hLin_SX, hB0_SX, mul_one, mul_one]
  -- Bilinear 1: `(Y₁, Y₂) ↦ eDt (linD Y₁.1 (vecOfY Y₂))`.
  let BLin : K →* K →* Multiplicative (ZMod (p ^ t)) :=
    MonoidHom.mk' (fun Y₁ => (eDt.toMonoidHom.comp (linD Y₁.1.1)).comp ((vecOfY hq).comp K.subtype))
      fun Y₁ Y₁' => MonoidHom.ext fun Y₂ => by
        change eDt (linD (Y₁.1.1 * Y₁'.1.1) (vecOfY hq Y₂.1)) =
          eDt (linD Y₁.1.1 (vecOfY hq Y₂.1)) * eDt (linD Y₁'.1.1 (vecOfY hq Y₂.1))
        rw [map_mul linD, MonoidHom.mul_apply, map_mul]
  have hBLin_SX : ∀ Y₂ : K, BLin S_X Y₂ = 1 := fun Y₂ => by
    change eDt (linD S_X.1.1 (vecOfY hq Y₂.1)) = 1
    rw [hSX_1, map_one, MonoidHom.one_apply, map_one]
  -- Bilinear 2: `(Y₁, Y₂) ↦ ∏ k, ∏ r, T (X k) (Y₁.v k) (vecOfY Y₂ r) ^ b0Coeff k r`.
  let BB0 : K →* K →* Multiplicative (ZMod (p ^ t)) :=
    MonoidHom.mk' (fun Y₁ =>
      { toFun := fun Y₂ =>
          ∏ k : Fin q, ∏ r : Fin m, T (X k) (Y₁.1.2.1 k) (vecOfY hq Y₂.1 r) ^ b0Coeff p t hq c' k r
        map_one' := Finset.prod_eq_one fun k _ => Finset.prod_eq_one fun r _ => by
          have hv1 : vecOfY hq (1 : X_ab × (Fin q → V) × (Fin (m - 2 * q) → V)) r = 1 := by
            rw [map_one]; rfl
          change T (X k) (Y₁.1.2.1 k) (vecOfY hq 1 r) ^ _ = 1
          rw [hv1, map_one, one_zpow]
        map_mul' := fun Y₂ Y₂' => by
          simp only [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun r _ => ?_
          change T (X k) (Y₁.1.2.1 k) (vecOfY hq (Y₂.1 * Y₂'.1) r) ^ _ = _
          rw [map_mul (vecOfY hq), Pi.mul_apply, map_mul, mul_zpow] })
      fun Y₁ Y₁' => MonoidHom.ext fun Y₂ => by
        change (∏ k : Fin q, ∏ r : Fin m,
            T (X k) (Y₁.1.2.1 k * Y₁'.1.2.1 k) (vecOfY hq Y₂.1 r) ^ b0Coeff p t hq c' k r) =
          (∏ k : Fin q, ∏ r : Fin m,
            T (X k) (Y₁.1.2.1 k) (vecOfY hq Y₂.1 r) ^ b0Coeff p t hq c' k r) *
          (∏ k : Fin q, ∏ r : Fin m,
            T (X k) (Y₁'.1.2.1 k) (vecOfY hq Y₂.1 r) ^ b0Coeff p t hq c' k r)
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun r _ => by
          rw [map_mul (T (X k)), MonoidHom.mul_apply, mul_zpow]
  have hBB0_SX : ∀ Y₂ : K, BB0 S_X Y₂ = 1 := fun Y₂ => by
    change (∏ k : Fin q, ∏ r : Fin m,
      T (X k) (S_X.1.2.1 k) (vecOfY hq Y₂.1 r) ^ b0Coeff p t hq c' k r) = 1
    exact Finset.prod_eq_one fun k _ => Finset.prod_eq_one fun r _ => by rw [hT_SX, one_zpow]
  let B_all : K →* K →* Multiplicative (ZMod (p ^ t)) :=
    MonoidHom.mk' (fun Y₁ => BLin Y₁ * BB0 Y₁) fun Y₁ Y₁' => MonoidHom.ext fun Y₂ => by
      change BLin (Y₁ * Y₁') Y₂ * BB0 (Y₁ * Y₁') Y₂ =
        (BLin Y₁ Y₂ * BB0 Y₁ Y₂) * (BLin Y₁' Y₂ * BB0 Y₁' Y₂)
      rw [map_mul BLin, map_mul BB0, MonoidHom.mul_apply, MonoidHom.mul_apply]; ac_rfl
  have hB_SX : B_all S_X S_X = 1 := by
    change BLin S_X S_X * BB0 S_X S_X = 1; rw [hBLin_SX, hBB0_SX, mul_one]
  let B_poly : MvPolynomial (Fin N) ℤ := linPoly φ_all g + quadPoly B_all g
  have hlin_ax := linPoly_coeff_axis0 φ_all g ⟨0, hN⟩ (by rw [hg0]; exact hφ_SX)
  have hquad_ax := quadPoly_coeff_axis0 B_all g ⟨0, hN⟩ (by rw [hg0]; exact hB_SX)
  refine ⟨B_poly, ?_, ?_, ?_, ?_⟩
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (isHomogeneous_linPoly φ_all g).totalDegree_le.trans (by omega)
    · exact (isHomogeneous_quadPoly B_all g).totalDegree_le
  · intro d hd
    rw [show B_poly = linPoly φ_all g + quadPoly B_all g from rfl, coeff_add',
      hlin_ax.1 d hd, hquad_ax.1 d hd, add_zero]
  · intro d hge
    rw [show B_poly = linPoly φ_all g + quadPoly B_all g from rfl, coeff_add',
      hlin_ax.2 d hge, hquad_ax.2 d hge, add_zero]
  · intro z
    let Y := genHom g hg (ofAdd z)
    let w : Fin m → V := fun r => w₀' r * vecOfY hq Y.1 r
    have hB_ev : evalMod (p ^ t)
        (fun i => ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ t)) (z i)) B_poly =
        toAdd (φ_all Y) + toAdd (B_all Y Y) := by
      simp only [B_poly, evalMod_add]
      rw [← map_genHom_cast hle g hg φ_all z, ← map_quad_genHom_cast hle g hg B_all z]
    have hb0_eq : b0Eval T hq c' w = toAdd (hB0 Y) + toAdd (BB0 Y Y) := by
      unfold b0Eval
      have hw_u : ∀ k : Fin q, w (pairU hq k) = X k := fun k => by
        change (basePropVec hq X z₀ (pairU hq k) *
          (if pairU hq k = r₀ then dir else 1) ^ τ₀) *
          assembleVec hq (1 : Fin q → V) Y.1.2.1 Y.1.2.2 (pairU hq k) = X k
        have hne : pairU hq k ≠ r₀ := by
          rcases hshift_kind with ⟨i₀, rfl, _⟩ | ⟨s₀, rfl, _⟩
          · intro h; have := congrArg Fin.val h; dsimp [pairU, pairV] at this; omega
          · intro h; have := congrArg Fin.val h; dsimp [pairU, spareIdx] at this; omega
        rw [ite_eq_right hne, one_zpow, mul_one, assembleVec_pairU]
        change propVec hq X (fun _ => 1) (fun _ => 0) z₀ (pairU hq k) * 1 = X k
        rw [propVec_pairU, zpow_one, mul_one]
      have hw_v : ∀ (k : Fin q) (u : V), tAdd T (X k) (w (pairV hq k)) u =
          tAdd T (X k) (Y.1.2.1 k) u := fun k u => by
        change tAdd T (X k) ((basePropVec hq X z₀ (pairV hq k) *
            (if pairV hq k = r₀ then dir else 1) ^ τ₀) *
            assembleVec hq (1 : Fin q → V) Y.1.2.1 Y.1.2.2 (pairV hq k)) u = _
        have hbase : basePropVec hq X z₀ (pairV hq k) = 1 := by
          dsimp only [basePropVec]; rw [propVec_pairV, zpow_zero]
        rw [hbase, one_mul, assembleVec_pairV, tAdd_mul_mid]
        have hkill : tAdd T (X k) ((if pairV hq k = r₀ then dir else 1) ^ τ₀) u = 0 := by
          rcases hshift_kind with ⟨i₀, rfl, rfl⟩ | ⟨s₀, rfl, _⟩
          · by_cases hki : k = i₀
            · subst hki; rw [ite_eq_left rfl, tAdd_zpow_mid, tAdd_self T hself, mul_zero]
            · have hne : pairV hq k ≠ pairV hq i₀ := fun h => hki (Fin.ext (by
                have := congrArg Fin.val h; dsimp [pairV] at this; omega))
              rw [ite_eq_right hne, one_zpow, tAdd_one_mid]
          · have hne : pairV hq k ≠ spareIdx hq s₀ := fun h => by
              have := congrArg Fin.val h; dsimp [pairV, spareIdx] at this; omega
            rw [ite_eq_right hne, one_zpow, tAdd_one_mid]
        rw [hkill, zero_add]
      have hB0_toAdd : toAdd (hB0 Y) = ∑ k : Fin q, ∑ r : Fin m,
          (b0Coeff p t hq c' k r : ZMod (p ^ t)) * tAdd T (X k) (Y.1.2.1 k) (w₀' r) := by
        change toAdd (∏ k : Fin q, ∏ r : Fin m, _) = _
        rw [toAdd_prod]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [toAdd_prod]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [toAdd_zpow, zsmul_eq_mul]; rfl
      have hBB0_toAdd : toAdd (BB0 Y Y) = ∑ k : Fin q, ∑ r : Fin m,
          (b0Coeff p t hq c' k r : ZMod (p ^ t)) * tAdd T (X k) (Y.1.2.1 k) (vecOfY hq Y.1 r) := by
        change toAdd (∏ k : Fin q, ∏ r : Fin m, _) = _
        rw [toAdd_prod]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [toAdd_prod]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [toAdd_zpow, zsmul_eq_mul]; rfl
      rw [hB0_toAdd, hBB0_toAdd, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hw_u k, hw_v k, show w r = w₀' r * vecOfY hq Y.1 r from rfl, tAdd_mul_right, mul_add]
    have hlin_eq : toAdd (eDt (linD Y.1.1 w)) = toAdd (hLin Y) + toAdd (BLin Y Y) := by
      have hw_eq : w = w₀' * vecOfY hq Y.1 := rfl
      rw [hw_eq, map_mul (linD Y.1.1), map_mul eDt, toAdd_mul]; rfl
    dsimp only
    change evalMod (p ^ t) (fun i => ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ t)) (z i))
        B_poly = toAdd (hPair Y) + toAdd (eDt (linD Y.1.1 w)) + b0Eval T hq c' w
    rw [hB_ev, hb0_eq, hlin_eq]
    have hφ_sp : toAdd (φ_all Y) = toAdd (hPair Y) + toAdd (hLin Y) + toAdd (hB0 Y) := by
      change toAdd (hPair Y * (hLin Y * hB0 Y)) = _
      rw [toAdd_mul, toAdd_mul, add_assoc]
    have hB_sp : toAdd (B_all Y Y) = toAdd (BLin Y Y) + toAdd (BB0 Y Y) := by
      change toAdd (BLin Y Y * BB0 Y Y) = _; rw [toAdd_mul]
    rw [hφ_sp, hB_sp]; ring

/-- Helper translating a density bound on `K_W(X)` at the shifted point `Y₀ * S_X ^ τ₀ * Y` into
a fiber density bound on `X_ab × (Fin q → V) × (Fin (m - 2 * q) → V)` for fixed `X`. -/
theorem card_fiber_of_KW_shift [Finite X_ab] [Finite V] [Finite E] {hq : 2 * q ≤ m}
    (D_t : Subgroup E) (eDt : D_t ≃* Multiplicative (ZMod (p ^ t)))
    (pw : X_ab →* E) (linD : X_ab →* (Fin m → V) →* D_t) (cP : V →* V →* E)
    (hcP_self : ∀ v : V, cP v v = 1) (f : Fin q → ℤ)
    (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (c' : Fin m → Fin m → Fin m → ℤ)
    (cub : (Fin m → V) →* (Fin m → V) →* (Fin m → V) →* D_t)
    (hcub : ∀ w : Fin m → V, toAdd (eDt (cub w w w)) = cubicEval T c' w)
    (X : Fin q → V) (z₀ : Fin (m - 2 * q) → V) (r₀ : Fin m) (dir : V) (τ₀ : ℤ)
    (hshift_kind : (∃ i₀ : Fin q, r₀ = pairV hq i₀ ∧ dir = X i₀) ∨
      (∃ s₀ : Fin (m - 2 * q), r₀ = spareIdx hq s₀ ∧ z₀ s₀ = 1))
    (C_fib : ℕ)
    (hKW : let w₀' : Fin m → V := fun r => basePropVec hq X z₀ r * (if r = r₀ then dir else 1) ^ τ₀
      Nat.card (wKerHom (m := m) D_t pw cP f X).ker ≤
        C_fib * Nat.card {Y : (wKerHom (m := m) D_t pw cP f X).ker //
          toAdd (eDt ⟨pw Y.1.1 * ∏ k : Fin q, cP (X k) (Y.1.2.1 k) ^ f k,
            mem_wKerHom_ker Y.2⟩) +
          toAdd (eDt (linD Y.1.1 (fun r => w₀' r * vecOfY hq Y.1 r))) +
          cubicEval T c' (fun r => w₀' r * vecOfY hq Y.1 r) = 0}) :
    Nat.card (X_ab × (Fin q → V) × (Fin (m - 2 * q) → V)) ≤
      C_fib * D_t.index * Nat.card {Y : X_ab × (Fin q → V) × (Fin (m - 2 * q) → V) //
        slicePoly D_t pw (linDToE D_t linD) (pairPart hq cP f) cub
          Y.1 (assembleVec hq X Y.2.1 Y.2.2) = 1} := by
  let Y_tot := X_ab × (Fin q → V) × (Fin (m - 2 * q) → V)
  let ψ := wKerHom (m := m) D_t pw cP f X
  let w₀' : Fin m → V := fun r => basePropVec hq X z₀ r * (if r = r₀ then dir else 1) ^ τ₀
  -- Build `Y₀_sh = (1, v_sh, z₀ * z_sh) ∈ ψ.ker`.
  let v_sh : Fin q → V := fun k => if pairV hq k = r₀ then dir ^ τ₀ else 1
  let z_sh : Fin (m - 2 * q) → V := fun s => z₀ s * if spareIdx hq s = r₀ then dir ^ τ₀ else 1
  let Y₀_sh : Y_tot := (1, v_sh, z_sh)
  have hv_pair : ∀ k : Fin q, cP (X k) (v_sh k) = 1 := fun k => by
    dsimp only [v_sh]
    rcases hshift_kind with ⟨i₀, rfl, rfl⟩ | ⟨s₀, rfl, _⟩
    · by_cases hki : k = i₀
      · subst hki; rw [ite_eq_left rfl, map_zpow, hcP_self, one_zpow]
      · have hne : pairV hq k ≠ pairV hq i₀ := fun h => hki (Fin.ext (by
          have := congrArg Fin.val h; dsimp [pairV] at this; omega))
        rw [ite_eq_right hne, map_one]
    · have hne : pairV hq k ≠ spareIdx hq s₀ := fun h => by
        have := congrArg Fin.val h; dsimp [pairV, spareIdx] at this; omega
      rw [ite_eq_right hne, map_one]
  have hvec_sh : ∀ Y : Y_tot,
      assembleVec hq X (Y₀_sh * Y).2.1 (Y₀_sh * Y).2.2 = fun r => w₀' r * vecOfY hq Y r := by
    intro Y; funext r
    change assembleVec hq X (v_sh * Y.2.1) (z_sh * Y.2.2) r =
      (basePropVec hq X z₀ r * (if r = r₀ then dir else 1) ^ τ₀) *
        assembleVec hq (1 : Fin q → V) Y.2.1 Y.2.2 r
    by_cases hr : r.val < 2 * q
    · let k : Fin q := ⟨r.val / 2, by omega⟩
      by_cases hm : r.val % 2 = 0
      · have hru : r = pairU hq k := Fin.ext (by dsimp [pairU, k]; omega)
        have hne : pairU hq k ≠ r₀ := by
          rcases hshift_kind with ⟨i₀, rfl, _⟩ | ⟨s₀, rfl, _⟩
          · intro h; have := congrArg Fin.val h; dsimp [pairU, pairV] at this; omega
          · intro h; have := congrArg Fin.val h; dsimp [pairU, spareIdx] at this; omega
        rw [hru, assembleVec_pairU, assembleVec_pairU, ite_eq_right hne, one_zpow, mul_one]
        change X k = propVec hq X (fun _ => 1) (fun _ => 0) z₀ (pairU hq k) * 1
        rw [propVec_pairU, zpow_one, mul_one]
      · have hrv : r = pairV hq k := Fin.ext (by dsimp [pairV, k]; omega)
        rw [hrv, assembleVec_pairV, assembleVec_pairV]
        change v_sh k * Y.2.1 k =
          (propVec hq X (fun _ => 1) (fun _ => 0) z₀ (pairV hq k) *
            (if pairV hq k = r₀ then dir else 1) ^ τ₀) * Y.2.1 k
        rw [propVec_pairV, zpow_zero, one_mul]
        congr 1; dsimp only [v_sh]; split_ifs <;> simp
    · let s : Fin (m - 2 * q) := ⟨r.val - 2 * q, by omega⟩
      have hrs : r = spareIdx hq s := Fin.ext (by dsimp [spareIdx, s]; omega)
      rw [hrs, assembleVec_spareIdx, assembleVec_spareIdx]
      change z_sh s * Y.2.2 s =
        (propVec hq X (fun _ => 1) (fun _ => 0) z₀ (spareIdx hq s) *
          (if spareIdx hq s = r₀ then dir else 1) ^ τ₀) * Y.2.2 s
      rw [propVec_spareIdx]
      congr 1; dsimp only [z_sh]; split_ifs <;> simp
  have hidx_le : ψ.ker.index ≤ D_t.index := by
    have hq_eq : ψ.ker.index = Nat.card ψ.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv
    rw [hq_eq]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hinj : Nat.card {Y : ψ.ker //
        toAdd (eDt ⟨pw Y.1.1 * ∏ k : Fin q, cP (X k) (Y.1.2.1 k) ^ f k,
          mem_wKerHom_ker Y.2⟩) +
        toAdd (eDt (linD Y.1.1 (fun r => w₀' r * vecOfY hq Y.1 r))) +
        cubicEval T c' (fun r => w₀' r * vecOfY hq Y.1 r) = 0} ≤
      Nat.card {Y : Y_tot //
        slicePoly D_t pw (linDToE D_t linD) (pairPart hq cP f) cub
          Y.1 (assembleVec hq X Y.2.1 Y.2.2) = 1} := by
    refine Nat.card_le_card_of_injective
      (fun Y => ⟨Y₀_sh * Y.1.1, ?_⟩)
      (fun Y₁ Y₂ h => Subtype.ext (Subtype.ext (mul_left_cancel (congrArg Subtype.val h))))
    let w := fun r => w₀' r * vecOfY hq Y.1.1 r
    have hw_eq : assembleVec hq X (Y₀_sh * Y.1.1).2.1 (Y₀_sh * Y.1.1).2.2 = w := hvec_sh Y.1.1
    have h1_eq : (Y₀_sh * Y.1.1).1 = Y.1.1.1 := one_mul Y.1.1.1
    have hpair_eq : pairPart hq cP f w w = ∏ k : Fin q, cP (X k) (Y.1.1.2.1 k) ^ f k := by
      change (∏ k : Fin q, cP (w ⟨2 * k.val, by omega⟩) (w ⟨2 * k.val + 1, by omega⟩) ^ f k) = _
      refine Finset.prod_congr rfl fun k _ => ?_
      have hu : w ⟨2 * k.val, by omega⟩ = X k := by
        rw [← hw_eq]; exact assembleVec_pairU hq _ _ _ k
      have hv : w ⟨2 * k.val + 1, by omega⟩ = v_sh k * Y.1.1.2.1 k := by
        rw [← hw_eq]; exact assembleVec_pairV hq _ _ _ k
      rw [hu, hv, map_mul, hv_pair k, one_mul]
    have hD1 : (⟨pw Y.1.1.1 * ∏ k : Fin q, cP (X k) (Y.1.1.2.1 k) ^ f k,
          mem_wKerHom_ker Y.1.2⟩ : D_t) *
        linD Y.1.1.1 w * cub w w w = 1 := by
      apply eDt.injective; apply toAdd.injective
      rw [map_mul eDt, map_mul eDt, toAdd_mul, toAdd_mul, map_one eDt, toAdd_one, hcub w]
      exact Y.2
    have hval := congrArg (Subtype.val : D_t → E) hD1
    simp only [Subgroup.coe_mul, Subgroup.coe_one] at hval
    unfold slicePoly
    rw [hw_eq, h1_eq]
    change pw Y.1.1.1 * (linD Y.1.1.1 w : E) * (cub w w w : E) * pairPart hq cP f w w = 1
    rw [hpair_eq]
    calc pw Y.1.1.1 * (linD Y.1.1.1 w : E) * (cub w w w : E) *
          (∏ k : Fin q, cP (X k) (Y.1.1.2.1 k) ^ f k)
        = pw Y.1.1.1 * (∏ k : Fin q, cP (X k) (Y.1.1.2.1 k) ^ f k) *
          (linD Y.1.1.1 w : E) * (cub w w w : E) := by ac_rfl
      _ = 1 := hval
  calc Nat.card Y_tot = ψ.ker.index * Nat.card ψ.ker :=
        (Subgroup.index_mul_card ψ.ker).symm
    _ ≤ D_t.index * (C_fib * Nat.card {Y : ψ.ker // _}) := Nat.mul_le_mul hidx_le hKW
    _ ≤ D_t.index * (C_fib * Nat.card {Y : Y_tot // _}) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hinj)
    _ = C_fib * D_t.index * Nat.card {Y : Y_tot // _} := by ring

/-- **Fixed-`X` bound, Case `a = t`:** `cremEval ≡ 0`, so `B_poly` alone gives density `p ^ (-2t)`
on `K_W(X)`. -/
theorem card_KW_zeros_of_propVal_eq_t [Fact p.Prime] [Finite X_ab] [Finite V] [Finite E]
    (hX_P : IsPGroup p X_ab) (hV_P : IsPGroup p V)
    {hq : 2 * q ≤ m} (hq_pos : 0 < q) (D_t : Subgroup E)
    (eDt : D_t ≃* Multiplicative (ZMod (p ^ t))) (pw : X_ab →* E)
    (linD : X_ab →* (Fin m → V) →* D_t) (cP : V →* V →* E) (hcP_self : ∀ v : V, cP v v = 1)
    (f : Fin q → ℤ) (ht : 1 ≤ t)
    (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0)
    (c' : Fin m → Fin m → Fin m → ℤ) (hval : propVal T hq c' = t) (X : Fin q → V) :
    Nat.card (wKerHom (m := m) D_t pw cP f X).ker ≤
      p ^ (2 * t) * Nat.card {Y : (wKerHom (m := m) D_t pw cP f X).ker //
        toAdd (eDt ⟨pw Y.1.1 * ∏ k : Fin q, cP (X k) (Y.1.2.1 k) ^ f k,
          mem_wKerHom_ker Y.2⟩) +
        toAdd (eDt (linD Y.1.1 (fun r => basePropVec hq X (fun _ => 1) r * vecOfY hq Y.1 r))) +
        cubicEval T c' (fun r => basePropVec hq X (fun _ => 1) r * vecOfY hq Y.1 r) = 0} := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  let K := (wKerHom (m := m) D_t pw cP f X).ker
  have hKP : IsPGroup p K :=
    (isPGroup_prod_aux hX_P
      (isPGroup_prod_aux (isPGroup_fun_aux hV_P) (isPGroup_fun_aux hV_P))).to_subgroup K
  let i₀ : Fin q := ⟨0, hq_pos⟩
  let S_X : K := ⟨(1, Pi.mulSingle (M := fun _ => V) i₀ (X i₀), 1), by
    change QuotientGroup.mk' D_t
      (pw 1 * ∏ k : Fin q, cP (X k) (Pi.mulSingle (M := fun _ => V) i₀ (X i₀) k) ^ f k) = 1
    rw [map_one, one_mul]
    have h1 : (∏ k : Fin q, cP (X k) (Pi.mulSingle (M := fun _ => V) i₀ (X i₀) k) ^ f k) = 1 :=
      Finset.prod_eq_one fun k _ => by
        by_cases h : k = i₀
        · subst h; simp [hcP_self]
        · simp [Pi.mulSingle_eq_of_ne h]
    rw [h1, map_one]⟩
  have hSX_vec : vecOfY hq S_X.1 = fun r => if r = pairV hq i₀ then X i₀ else 1 := by
    funext r
    by_cases hr : r.val < 2 * q
    · let k : Fin q := ⟨r.val / 2, by omega⟩
      by_cases hm : r.val % 2 = 0
      · have hru : r = pairU hq k := Fin.ext (by dsimp [pairU, k]; omega)
        have hne : pairU hq k ≠ pairV hq i₀ := fun h => by
          have := congrArg Fin.val h; dsimp [pairU, pairV] at this; omega
        rw [hru, ite_eq_right hne]; exact assembleVec_pairU hq _ _ _ k
      · have hrv : r = pairV hq k := Fin.ext (by dsimp [pairV, k]; omega)
        rw [hrv]
        change assembleVec hq (1 : Fin q → V)
          (Pi.mulSingle (M := fun _ => V) i₀ (X i₀)) 1 (pairV hq k) = _
        rw [assembleVec_pairV]
        by_cases hki : k = i₀
        · rw [hki]; simp
        · have hne : pairV hq k ≠ pairV hq i₀ := fun h => hki (Fin.ext (by
            have := congrArg Fin.val h; dsimp [pairV] at this; omega))
          rw [ite_eq_right hne, Pi.mulSingle_eq_of_ne hki]
    · let s : Fin (m - 2 * q) := ⟨r.val - 2 * q, by omega⟩
      have hrs : r = spareIdx hq s := Fin.ext (by dsimp [spareIdx, s]; omega)
      have hne : spareIdx hq s ≠ pairV hq i₀ := fun h => by
        have := congrArg Fin.val h; dsimp [spareIdx, pairV] at this; omega
      rw [hrs, ite_eq_right hne]; exact assembleVec_spareIdx hq _ _ _ s
  obtain ⟨N, E_exp, hN, hle, g, hg, hg0, hsurj⟩ :=
    exists_surjective_genHom_with_axis0 (p := p) hKP t S_X
  obtain ⟨B_poly, hB_deg, hB_ax, _, hB_ev⟩ := exists_B_poly_on_KW D_t eDt pw linD cP hcP_self f T
    hself c' X (fun _ => 1) (pairV hq i₀) (X i₀) 0 (Or.inl ⟨i₀, rfl, rfl⟩) hN hle S_X rfl hSX_vec
    g hg hg0
  have hB0 : (p : ℤ) ^ t ∣ eval 0 B_poly := by
    have h0 : eval (0 : Fin N → ℤ) B_poly = B_poly.coeff 0 := by rw [eval_zero, constantCoeff_eq]
    rw [h0, hB_ax 0 (by simp)]
    exact dvd_zero _
  refine card_le_of_genHom_cast hle g hg hsurj _ B_poly (fun z => ?_) (p ^ (2 * t))
    (card_zeros_quadratic_ge p t B_poly hB_deg hB0)
  have h1 := hB_ev z
  dsimp only at h1
  simp only [zpow_zero, mul_one] at h1
  rw [cubicEval_eq_b0Eval_add_cremEval T hself hjac hq c',
    cremEval_eq_zero_of_propVal_eq ht hself hjac hnontriv hval, add_zero, ← h1]

/-- **Fixed-`X` bound, Case `a = t - 1`:** when `c0Eval (basePropVec X 1) = 0`, `B + p ^ (t - 1) C`
vanishes at `0` mod `p ^ t` and gives density `p ^ (-(2t + 1))` on `K_W(X)`. -/
theorem card_KW_zeros_of_propVal_eq_pred [Fact p.Prime] [Finite X_ab] [Finite V] [Finite E]
    (hX_P : IsPGroup p X_ab) (hV_P : IsPGroup p V)
    {hq : 2 * q ≤ m} (hq_pos : 0 < q) (D_t : Subgroup E)
    (eDt : D_t ≃* Multiplicative (ZMod (p ^ t))) (pw : X_ab →* E)
    (linD : X_ab →* (Fin m → V) →* D_t) (cP : V →* V →* E) (hcP_self : ∀ v : V, cP v v = 1)
    (f : Fin q → ℤ) (ht : 1 ≤ t)
    (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0)
    (c' : Fin m → Fin m → Fin m → ℤ) (hdiv : PropDivisible T hq c' (t - 1))
    (X : Fin q → V) (hc0 : c0Eval T hq c' (t - 1) (basePropVec hq X (fun _ => 1)) = 0) :
    Nat.card (wKerHom (m := m) D_t pw cP f X).ker ≤
      p ^ (2 * t + 1) * Nat.card {Y : (wKerHom (m := m) D_t pw cP f X).ker //
        toAdd (eDt ⟨pw Y.1.1 * ∏ k : Fin q, cP (X k) (Y.1.2.1 k) ^ f k,
          mem_wKerHom_ker Y.2⟩) +
        toAdd (eDt (linD Y.1.1 (fun r => basePropVec hq X (fun _ => 1) r * vecOfY hq Y.1 r))) +
        cubicEval T c' (fun r => basePropVec hq X (fun _ => 1) r * vecOfY hq Y.1 r) = 0} := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  let K := (wKerHom (m := m) D_t pw cP f X).ker
  have hKP : IsPGroup p K :=
    (isPGroup_prod_aux hX_P
      (isPGroup_prod_aux (isPGroup_fun_aux hV_P) (isPGroup_fun_aux hV_P))).to_subgroup K
  let i₀ : Fin q := ⟨0, hq_pos⟩
  let S_X : K := ⟨(1, Pi.mulSingle (M := fun _ => V) i₀ (X i₀), 1), by
    change QuotientGroup.mk' D_t
      (pw 1 * ∏ k : Fin q, cP (X k) (Pi.mulSingle (M := fun _ => V) i₀ (X i₀) k) ^ f k) = 1
    rw [map_one, one_mul]
    have h1 : (∏ k : Fin q, cP (X k) (Pi.mulSingle (M := fun _ => V) i₀ (X i₀) k) ^ f k) = 1 :=
      Finset.prod_eq_one fun k _ => by
        by_cases h : k = i₀
        · subst h; simp [hcP_self]
        · simp [Pi.mulSingle_eq_of_ne h]
    rw [h1, map_one]⟩
  have hSX_vec : vecOfY hq S_X.1 = fun r => if r = pairV hq i₀ then X i₀ else 1 := by
    funext r
    by_cases hr : r.val < 2 * q
    · let k : Fin q := ⟨r.val / 2, by omega⟩
      by_cases hm : r.val % 2 = 0
      · have hru : r = pairU hq k := Fin.ext (by dsimp [pairU, k]; omega)
        have hne : pairU hq k ≠ pairV hq i₀ := fun h => by
          have := congrArg Fin.val h; dsimp [pairU, pairV] at this; omega
        rw [hru, ite_eq_right hne]; exact assembleVec_pairU hq _ _ _ k
      · have hrv : r = pairV hq k := Fin.ext (by dsimp [pairV, k]; omega)
        rw [hrv]
        change assembleVec hq (1 : Fin q → V)
          (Pi.mulSingle (M := fun _ => V) i₀ (X i₀)) 1 (pairV hq k) = _
        rw [assembleVec_pairV]
        by_cases hki : k = i₀
        · rw [hki]; simp
        · have hne : pairV hq k ≠ pairV hq i₀ := fun h => hki (Fin.ext (by
            have := congrArg Fin.val h; dsimp [pairV] at this; omega))
          rw [ite_eq_right hne, Pi.mulSingle_eq_of_ne hki]
    · let s : Fin (m - 2 * q) := ⟨r.val - 2 * q, by omega⟩
      have hrs : r = spareIdx hq s := Fin.ext (by dsimp [spareIdx, s]; omega)
      have hne : spareIdx hq s ≠ pairV hq i₀ := fun h => by
        have := congrArg Fin.val h; dsimp [spareIdx, pairV] at this; omega
      rw [hrs, ite_eq_right hne]; exact assembleVec_spareIdx hq _ _ _ s
  obtain ⟨N, E_exp, hN, hle, g, hg, hg0, hsurj⟩ :=
    exists_surjective_genHom_with_axis0 (p := p) hKP t S_X
  have : NeZero (p ^ E_exp) := ⟨pow_ne_zero E_exp hp.ne_zero⟩
  obtain ⟨B_poly, hB_deg, hB_ax, _, hB_ev⟩ := exists_B_poly_on_KW D_t eDt pw linD cP hcP_self f T
    hself c' X (fun _ => 1) (pairV hq i₀) (X i₀) 0 (Or.inl ⟨i₀, rfl, rfl⟩) hN hle S_X rfl hSX_vec
    g hg hg0
  let w₀ := basePropVec hq X (fun _ => 1)
  obtain ⟨C_poly, hC_deg, hC_mod, _, _⟩ := exists_crem_poly_of_propVal ht hself hjac hnontriv
    (Nat.sub_le t 1) hdiv w₀ (fun i => vecOfY hq (g i).1)
  let F := B_poly + MvPolynomial.C ((p : ℤ) ^ (t - 1)) * C_poly
  have hF_ev : ∀ z : Fin N → ZMod (p ^ E_exp),
      evalMod (p ^ t) (fun i => ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ t)) (z i)) F =
        toAdd (eDt ⟨pw (genHom g hg (ofAdd z)).1.1 *
            ∏ k : Fin q, cP (X k) ((genHom g hg (ofAdd z)).1.2.1 k) ^ f k,
          mem_wKerHom_ker (genHom g hg (ofAdd z)).2⟩) +
        toAdd (eDt (linD (genHom g hg (ofAdd z)).1.1
          (fun r => w₀ r * vecOfY hq (genHom g hg (ofAdd z)).1 r))) +
        cubicEval T c' (fun r => w₀ r * vecOfY hq (genHom g hg (ofAdd z)).1 r) := fun z => by
    have hB := hB_ev z
    dsimp only at hB
    simp only [zpow_zero, mul_one] at hB
    have hvec : ∀ r : Fin m, vecOfY hq (genHom g hg (ofAdd z)).1 r =
        ∏ i : Fin N, vecOfY hq (g i).1 r ^ (z i).val := fun r => by
      change ((vecOfY hq).comp K.subtype) (genHom g hg (ofAdd z)) r = _
      rw [genHom_apply, map_prod, Finset.prod_apply]
      exact Finset.prod_congr rfl fun i _ => by rw [map_pow, Pi.pow_apply]; rfl
    have hC := hC_mod (p ^ E_exp) (pow_dvd_pow p hle) z
    simp_rw [← hvec] at hC
    simp only [F, evalMod_add, evalMod_mul, evalMod_C, Int.cast_pow, Int.cast_natCast, hB, hC,
      cubicEval_eq_b0Eval_add_cremEval T hself hjac hq c', w₀]
    ring
  have hF0 : (p : ℤ) ^ t ∣ eval 0 F := by
    have h0_eq : evalMod (p ^ t) (0 : Fin N → ZMod (p ^ t)) F = 0 := by
      have hz := hF_ev (0 : Fin N → ZMod (p ^ E_exp))
      have hcast0 : (fun i : Fin N =>
          ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ t))
            ((0 : Fin N → ZMod (p ^ E_exp)) i)) = 0 := by
        funext i; exact map_zero _
      rw [hcast0] at hz
      have hgen0 : genHom g hg (ofAdd (0 : Fin N → ZMod (p ^ E_exp))) = 1 := map_one _
      have hvec0 : (fun r => w₀ r * vecOfY hq (1 : K).1 r) = w₀ := funext fun r => by
        change w₀ r * vecOfY hq 1 r = w₀ r; rw [map_one]; exact mul_one _
      have hcrem0 : cremEval T hq c' w₀ = 0 := by
        have hdvd_a := pow_dvd_cremEval ht hself hjac hnontriv (Nat.sub_le t 1) hdiv w₀
        have hdvd_t : p ^ t ∣ (cremEval T hq c' w₀).val := by
          have h1 := (divP_eq_zero_iff hdvd_a).mp hc0
          rwa [Nat.sub_add_cancel ht] at h1
        exact eq_zero_of_pow_t_dvd hdvd_t
      have hcub0 : cubicEval T c' w₀ = 0 := by
        rw [cubicEval_eq_b0Eval_add_cremEval T hself hjac hq c']
        change b0Eval T hq c' (propVec hq X (fun _ => 1) (fun _ => 0) (fun _ => 1)) +
          cremEval T hq c' w₀ = 0
        rw [b0Eval_propVec T hself, zero_add, hcrem0]
      have hlin0 : linD (1 : K).1.1 w₀ = 1 := by
        change linD 1 w₀ = 1; rw [map_one, MonoidHom.one_apply]
      have hp0 : (⟨pw (1 : K).1.1 * ∏ k : Fin q, cP (X k) ((1 : K).1.2.1 k) ^ f k,
          mem_wKerHom_ker (1 : K).2⟩ : D_t) = 1 := Subtype.ext (by
        change pw 1 * ∏ k : Fin q, cP (X k) (1 : V) ^ f k = 1
        rw [map_one, one_mul]; exact Finset.prod_eq_one fun k _ => by rw [map_one, one_zpow])
      rw [hz, hgen0, hvec0, hcub0, add_zero, hlin0, hp0, map_one, toAdd_one, add_zero]
    have h0' := (evalMod_eq_zero_iff_dvd (p ^ t) 0 F).mp h0_eq
    have h0fn : (fun i : Fin N => (((0 : Fin N → ZMod (p ^ t)) i).val : ℤ)) = 0 :=
      funext fun _ => by simp
    rw [h0fn, Nat.cast_pow] at h0'
    exact h0'
  exact card_le_of_genHom_cast hle g hg hsurj _ F (fun z => by rw [hF_ev z]) (p ^ (2 * t + 1))
    (card_zeros_cubic_div_one_ge p t ht B_poly C_poly hB_deg hC_deg hF0)

/-- **Fixed-`X` bound, Case `0 ≤ a < t` (linear-in-`τ` witness):**
Given `P₃ X = 0` and `P₂ X ≠ 0` along the shift `(r₀, dir)`, translating to `τ₀ = -P₁(X) / P₂(X)`
yields density `p ^ (-(t + a + 4))` on `K_W(X)`. -/
theorem card_KW_zeros_of_linear_tau [Fact p.Prime] [Finite X_ab] [Finite V] [Finite E]
    (hX_P : IsPGroup p X_ab) (hV_P : IsPGroup p V)
    {hq : 2 * q ≤ m} (D_t : Subgroup E) (eDt : D_t ≃* Multiplicative (ZMod (p ^ t)))
    (pw : X_ab →* E) (linD : X_ab →* (Fin m → V) →* D_t) (cP : V →* V →* E)
    (hcP_self : ∀ v : V, cP v v = 1) (f : Fin q → ℤ) (ht : 1 ≤ t)
    (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0)
    (c' : Fin m → Fin m → Fin m → ℤ) {a : ℕ} (hlt : a < t) (hdiv : PropDivisible T hq c' a)
    (X : Fin q → V) (z₀ : Fin (m - 2 * q) → V) (r₀ : Fin m) (dir : V)
    (hshift_kind : (∃ i₀ : Fin q, r₀ = pairV hq i₀ ∧ dir = X i₀) ∨
      (∃ s₀ : Fin (m - 2 * q), r₀ = spareIdx hq s₀ ∧ z₀ s₀ = 1))
    (p₁ p₂ : ZMod p) (hp₂ : p₂ ≠ 0)
    (hquad : ∀ τ : ℤ, c0Eval T hq c' a
        (fun r => basePropVec hq X z₀ r * (if r = r₀ then dir else 1) ^ τ) =
      p₁ + p₂ * (τ : ZMod p))
    (hp₃_sum : (∑ r : Fin m, if blockOf hq r ≠ blockOf hq r₀ then
        divP p a ((d2Coeff c' r r₀ r₀ : ZMod (p ^ t)) *
          rMap T (basePropVec hq X z₀ r) dir) else 0) = 0) :
    let τ₀ : ℤ := ((-p₁ * p₂⁻¹ : ZMod p).val : ℤ)
    let w₀' : Fin m → V := fun r => basePropVec hq X z₀ r * (if r = r₀ then dir else 1) ^ τ₀
    Nat.card (wKerHom (m := m) D_t pw cP f X).ker ≤
      p ^ (t + a + 4) * Nat.card {Y : (wKerHom (m := m) D_t pw cP f X).ker //
        toAdd (eDt ⟨pw Y.1.1 * ∏ k : Fin q, cP (X k) (Y.1.2.1 k) ^ f k,
          mem_wKerHom_ker Y.2⟩) +
        toAdd (eDt (linD Y.1.1 (fun r => w₀' r * vecOfY hq Y.1 r))) +
        cubicEval T c' (fun r => w₀' r * vecOfY hq Y.1 r) = 0} := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  let K := (wKerHom (m := m) D_t pw cP f X).ker
  have hKP : IsPGroup p K :=
    (isPGroup_prod_aux hX_P
      (isPGroup_prod_aux (isPGroup_fun_aux hV_P) (isPGroup_fun_aux hV_P))).to_subgroup K
  let τ₀ : ℤ := ((-p₁ * p₂⁻¹ : ZMod p).val : ℤ)
  let w₀' : Fin m → V := fun r => basePropVec hq X z₀ r * (if r = r₀ then dir else 1) ^ τ₀
  -- Build `S_X ∈ K` with `S_X.1 = 1` and `vecOfY S_X = if r = r₀ then dir else 1`.
  have hex_SX : ∃ S_X : K, S_X.1.1 = 1 ∧ vecOfY hq S_X.1 = fun r => if r = r₀ then dir else 1 := by
    rcases hshift_kind with ⟨i₀, rfl, rfl⟩ | ⟨s₀, rfl, _⟩
    · refine ⟨⟨(1, Pi.mulSingle (M := fun _ => V) i₀ (X i₀), 1), ?_⟩, rfl, ?_⟩
      · change QuotientGroup.mk' D_t
          (pw 1 * ∏ k : Fin q, cP (X k) (Pi.mulSingle (M := fun _ => V) i₀ (X i₀) k) ^ f k) = 1
        rw [map_one, one_mul]
        have h1 : (∏ k : Fin q, cP (X k) (Pi.mulSingle (M := fun _ => V) i₀ (X i₀) k) ^ f k) = 1 :=
          Finset.prod_eq_one fun k _ => by
            by_cases h : k = i₀
            · subst h; simp [hcP_self]
            · simp [Pi.mulSingle_eq_of_ne h]
        rw [h1, map_one]
      · funext r
        by_cases hr : r.val < 2 * q
        · let k : Fin q := ⟨r.val / 2, by omega⟩
          by_cases hm : r.val % 2 = 0
          · have hru : r = pairU hq k := Fin.ext (by dsimp [pairU, k]; omega)
            have hne : pairU hq k ≠ pairV hq i₀ := fun h => by
              have := congrArg Fin.val h; dsimp [pairU, pairV] at this; omega
            rw [hru, ite_eq_right hne]; exact assembleVec_pairU hq _ _ _ k
          · have hrv : r = pairV hq k := Fin.ext (by dsimp [pairV, k]; omega)
            rw [hrv]
            change assembleVec hq (1 : Fin q → V)
              (Pi.mulSingle (M := fun _ => V) i₀ (X i₀)) 1 (pairV hq k) = _
            rw [assembleVec_pairV]
            by_cases hki : k = i₀
            · rw [hki]; simp
            · have hne : pairV hq k ≠ pairV hq i₀ := fun h => hki (Fin.ext (by
                have := congrArg Fin.val h; dsimp [pairV] at this; omega))
              rw [ite_eq_right hne, Pi.mulSingle_eq_of_ne hki]
        · let s : Fin (m - 2 * q) := ⟨r.val - 2 * q, by omega⟩
          have hrs : r = spareIdx hq s := Fin.ext (by dsimp [spareIdx, s]; omega)
          have hne : spareIdx hq s ≠ pairV hq i₀ := fun h => by
            have := congrArg Fin.val h; dsimp [spareIdx, pairV] at this; omega
          rw [hrs, ite_eq_right hne]; exact assembleVec_spareIdx hq _ _ _ s
    · refine ⟨⟨(1, 1, Pi.mulSingle (M := fun _ => V) s₀ dir), ?_⟩, rfl, ?_⟩
      · change QuotientGroup.mk' D_t (pw 1 * ∏ k : Fin q, cP (X k) (1 : V) ^ f k) = 1
        rw [map_one, one_mul]
        have h1 : (∏ k : Fin q, cP (X k) (1 : V) ^ f k) = 1 :=
          Finset.prod_eq_one fun k _ => by rw [map_one, one_zpow]
        rw [h1, map_one]
      · funext r
        by_cases hr : r.val < 2 * q
        · let k : Fin q := ⟨r.val / 2, by omega⟩
          by_cases hm : r.val % 2 = 0
          · have hru : r = pairU hq k := Fin.ext (by dsimp [pairU, k]; omega)
            have hne : pairU hq k ≠ spareIdx hq s₀ := fun h => by
              have := congrArg Fin.val h; dsimp [pairU, spareIdx] at this; omega
            rw [hru, ite_eq_right hne]; exact assembleVec_pairU hq _ _ _ k
          · have hrv : r = pairV hq k := Fin.ext (by dsimp [pairV, k]; omega)
            have hne : pairV hq k ≠ spareIdx hq s₀ := fun h => by
              have := congrArg Fin.val h; dsimp [pairV, spareIdx] at this; omega
            rw [hrv, ite_eq_right hne]; exact assembleVec_pairV hq _ _ _ k
        · let s : Fin (m - 2 * q) := ⟨r.val - 2 * q, by omega⟩
          have hrs : r = spareIdx hq s := Fin.ext (by dsimp [spareIdx, s]; omega)
          rw [hrs]
          change assembleVec hq (1 : Fin q → V) 1
            (Pi.mulSingle (M := fun _ => V) s₀ dir) (spareIdx hq s) = _
          rw [assembleVec_spareIdx]
          by_cases hs : s = s₀
          · rw [hs]; simp
          · have hne : spareIdx hq s ≠ spareIdx hq s₀ := fun h => hs (Fin.ext (by
              have := congrArg Fin.val h; dsimp [spareIdx] at this; omega))
            rw [ite_eq_right hne, Pi.mulSingle_eq_of_ne hs]
  obtain ⟨S_X, hSX_1, hSX_vec⟩ := hex_SX
  obtain ⟨N, E_exp, hN, hle, g, hg, hg0, hsurj⟩ :=
    exists_surjective_genHom_with_axis0 (p := p) hKP t S_X
  have : NeZero (p ^ E_exp) := ⟨pow_ne_zero E_exp hp.ne_zero⟩
  obtain ⟨B_poly, hB_deg, hB_ax, _, hB_ev⟩ := exists_B_poly_on_KW D_t eDt pw linD cP hcP_self f T
    hself c' X z₀ r₀ dir τ₀ hshift_kind hN hle S_X hSX_1 hSX_vec g hg hg0
  let wg : Fin N → Fin m → V := fun i => vecOfY hq (g i).1
  obtain ⟨C_poly, hC_deg, hC_mod, hC_red, hC_ax⟩ := exists_crem_poly_of_propVal ht hself hjac
    hnontriv hlt.le hdiv w₀' wg
  have hwg0 : ∀ l : Fin m, l ≠ r₀ → wg ⟨0, hN⟩ l = 1 := fun l hl => by
    dsimp only [wg]; rw [hg0, hSX_vec]; exact ite_eq_right hl
  have hwg0_r0 : wg ⟨0, hN⟩ r₀ = dir := by
    dsimp only [wg]; rw [hg0, hSX_vec]; exact ite_eq_left rfl
  have hC_no3 := (hC_ax ⟨0, hN⟩ r₀ hwg0).1
  have hC_c2 : (C_poly.coeff (Finsupp.single ⟨0, hN⟩ 2) : ZMod p) = 0 := by
    rw [(hC_ax ⟨0, hN⟩ r₀ hwg0).2, hwg0_r0]
    refine (Finset.sum_congr rfl fun r _ => ?_).trans hp₃_sum
    by_cases hr : blockOf hq r ≠ blockOf hq r₀
    · have hne : r ≠ r₀ := fun h => hr (by rw [h])
      rw [ite_eq_left hr, ite_eq_left hr]
      dsimp only [w₀']
      rw [ite_eq_right hne, one_zpow, mul_one]
    · rw [ite_eq_right hr, ite_eq_right hr]
  have hC_quad : ∀ s : ZMod p,
      evalMod p (Pi.single (M := fun _ => ZMod p) ⟨0, hN⟩ s) C_poly = 0 + p₂ * s + 0 * s ^ 2 := by
    intro s
    rw [hC_red hlt]
    have hvec_s : (fun r => w₀' r * ∏ i : Fin N,
          wg i r ^ (Pi.single (M := fun _ => ZMod p) ⟨0, hN⟩ s i).val) =
        fun r => basePropVec hq X z₀ r * (if r = r₀ then dir else 1) ^ (τ₀ + (s.val : ℤ)) := by
      funext r
      rw [Finset.prod_eq_single ⟨0, hN⟩]
      · simp only [Pi.single_eq_same, w₀', wg, hg0, hSX_vec, zpow_add, mul_assoc, zpow_natCast]
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hvec_s, hquad (τ₀ + (s.val : ℤ))]
    have hτ0 : (τ₀ : ZMod p) = -p₁ * p₂⁻¹ := by
      dsimp only [τ₀]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [Int.cast_add, hτ0, Int.cast_natCast, ZMod.natCast_zmod_val, mul_add]
    have hcancel : p₁ + p₂ * (-p₁ * p₂⁻¹) = 0 := by
      rw [mul_comm (-p₁), ← mul_assoc, mul_inv_cancel₀ hp₂, one_mul, add_neg_cancel]
    linear_combination hcancel
  obtain ⟨hC0, hCder⟩ := eval_and_pderiv_axis0_of_quad hN C_poly hC_no3 0 p₂ 0 hC_c2 hC_quad
  let F := B_poly + MvPolynomial.C ((p : ℤ) ^ a) * C_poly
  have hF_ev : ∀ z : Fin N → ZMod (p ^ E_exp),
      evalMod (p ^ t) (fun i => ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ t)) (z i)) F =
        toAdd (eDt ⟨pw (genHom g hg (ofAdd z)).1.1 *
            ∏ k : Fin q, cP (X k) ((genHom g hg (ofAdd z)).1.2.1 k) ^ f k,
          mem_wKerHom_ker (genHom g hg (ofAdd z)).2⟩) +
        toAdd (eDt (linD (genHom g hg (ofAdd z)).1.1
          (fun r => w₀' r * vecOfY hq (genHom g hg (ofAdd z)).1 r))) +
        cubicEval T c' (fun r => w₀' r * vecOfY hq (genHom g hg (ofAdd z)).1 r) := fun z => by
    have hB := hB_ev z
    have hvec : ∀ r : Fin m, vecOfY hq (genHom g hg (ofAdd z)).1 r =
        ∏ i : Fin N, wg i r ^ (z i).val := fun r => by
      change ((vecOfY hq).comp K.subtype) (genHom g hg (ofAdd z)) r = _
      rw [genHom_apply, map_prod, Finset.prod_apply]
      exact Finset.prod_congr rfl fun i _ => by rw [map_pow, Pi.pow_apply]; rfl
    have hC := hC_mod (p ^ E_exp) (pow_dvd_pow p hle) z
    simp_rw [← hvec] at hC
    simp only [F, evalMod_add, evalMod_mul, evalMod_C, Int.cast_pow, Int.cast_natCast, hB, hC,
      cubicEval_eq_b0Eval_add_cremEval T hself hjac hq c']
    ring
  refine card_le_of_genHom_cast hle g hg hsurj _ F (fun z => by rw [hF_ev z]) (p ^ (t + a + 4))
    (card_zeros_proportional_loop_ge p hN a t hlt B_poly C_poly hB_deg hC_deg
      (fun d hd => by rw [hB_ax d hd]; exact dvd_zero _) hC0 (hCder ▸ hp₂))

/-- **Fixed-`X` bound, Subcase 1.3b at `t = 2, a = 0` (`1 ≤ contentR T`):**
Since `B_poly + C_poly` is strictly affine-linear in axis `0` mod `p` with nonzero derivative `p₂`,
1-step Hensel lifting yields density `p ^ (-4)` on `K_W(X)`. -/
theorem card_KW_zeros_of_affine_t2_a0 [Fact p.Prime] [Finite X_ab] [Finite V] [Finite E]
    (hX_P : IsPGroup p X_ab) (hV_P : IsPGroup p V)
    {hq : 2 * q ≤ m} (D_t : Subgroup E) (eDt : D_t ≃* Multiplicative (ZMod (p ^ 2)))
    (pw : X_ab →* E) (linD : X_ab →* (Fin m → V) →* D_t) (cP : V →* V →* E)
    (hcP_self : ∀ v : V, cP v v = 1) (f : Fin q → ℤ)
    (T : V →* V →* V →* Multiplicative (ZMod (p ^ 2)))
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 (by omega : 1 ≤ 2) T x y z ≠ 0)
    (hc1 : 1 ≤ contentR T)
    (c' : Fin m → Fin m → Fin m → ℤ)
    (X : Fin q → V) (z₀ : Fin (m - 2 * q) → V) (r₀ : Fin m) (dir : V)
    (hshift_kind : (∃ i₀ : Fin q, r₀ = pairV hq i₀ ∧ dir = X i₀) ∨
      (∃ s₀ : Fin (m - 2 * q), r₀ = spareIdx hq s₀ ∧ z₀ s₀ = 1))
    (p₁ p₂ : ZMod p) (hp₂ : p₂ ≠ 0)
    (hquad : ∀ τ : ℤ, c0Eval T hq c' 0
        (fun r => basePropVec hq X z₀ r * (if r = r₀ then dir else 1) ^ τ) =
      p₁ + p₂ * (τ : ZMod p)) :
    Nat.card (wKerHom (m := m) D_t pw cP f X).ker ≤
      p ^ 4 * Nat.card {Y : (wKerHom (m := m) D_t pw cP f X).ker //
        toAdd (eDt ⟨pw Y.1.1 * ∏ k : Fin q, cP (X k) (Y.1.2.1 k) ^ f k,
          mem_wKerHom_ker Y.2⟩) +
        toAdd (eDt (linD Y.1.1 (fun r => basePropVec hq X z₀ r * vecOfY hq Y.1 r))) +
        cubicEval T c' (fun r => basePropVec hq X z₀ r * vecOfY hq Y.1 r) = 0} := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let K := (wKerHom (m := m) D_t pw cP f X).ker
  have hKP : IsPGroup p K :=
    (isPGroup_prod_aux hX_P
      (isPGroup_prod_aux (isPGroup_fun_aux hV_P) (isPGroup_fun_aux hV_P))).to_subgroup K
  let w₀ := basePropVec hq X z₀
  have hex_SX : ∃ S_X : K, S_X.1.1 = 1 ∧ vecOfY hq S_X.1 = fun r => if r = r₀ then dir else 1 := by
    rcases hshift_kind with ⟨i₀, rfl, rfl⟩ | ⟨s₀, rfl, _⟩
    · refine ⟨⟨(1, Pi.mulSingle (M := fun _ => V) i₀ (X i₀), 1), ?_⟩, rfl, ?_⟩
      · change QuotientGroup.mk' D_t
          (pw 1 * ∏ k : Fin q, cP (X k) (Pi.mulSingle (M := fun _ => V) i₀ (X i₀) k) ^ f k) = 1
        rw [map_one, one_mul]
        have h1 : (∏ k : Fin q, cP (X k) (Pi.mulSingle (M := fun _ => V) i₀ (X i₀) k) ^ f k) = 1 :=
          Finset.prod_eq_one fun k _ => by
            by_cases h : k = i₀
            · subst h; simp [hcP_self]
            · simp [Pi.mulSingle_eq_of_ne h]
        rw [h1, map_one]
      · funext r
        by_cases hr : r.val < 2 * q
        · let k : Fin q := ⟨r.val / 2, by omega⟩
          by_cases hm : r.val % 2 = 0
          · have hru : r = pairU hq k := Fin.ext (by dsimp [pairU, k]; omega)
            have hne : pairU hq k ≠ pairV hq i₀ := fun h => by
              have := congrArg Fin.val h; dsimp [pairU, pairV] at this; omega
            rw [hru, ite_eq_right hne]; exact assembleVec_pairU hq _ _ _ k
          · have hrv : r = pairV hq k := Fin.ext (by dsimp [pairV, k]; omega)
            rw [hrv]
            change assembleVec hq (1 : Fin q → V)
              (Pi.mulSingle (M := fun _ => V) i₀ (X i₀)) 1 (pairV hq k) = _
            rw [assembleVec_pairV]
            by_cases hki : k = i₀
            · rw [hki]; simp
            · have hne : pairV hq k ≠ pairV hq i₀ := fun h => hki (Fin.ext (by
                have := congrArg Fin.val h; dsimp [pairV] at this; omega))
              rw [ite_eq_right hne, Pi.mulSingle_eq_of_ne hki]
        · let s : Fin (m - 2 * q) := ⟨r.val - 2 * q, by omega⟩
          have hrs : r = spareIdx hq s := Fin.ext (by dsimp [spareIdx, s]; omega)
          have hne : spareIdx hq s ≠ pairV hq i₀ := fun h => by
            have := congrArg Fin.val h; dsimp [spareIdx, pairV] at this; omega
          rw [hrs, ite_eq_right hne]; exact assembleVec_spareIdx hq _ _ _ s
    · refine ⟨⟨(1, 1, Pi.mulSingle (M := fun _ => V) s₀ dir), ?_⟩, rfl, ?_⟩
      · change QuotientGroup.mk' D_t (pw 1 * ∏ k : Fin q, cP (X k) (1 : V) ^ f k) = 1
        rw [map_one, one_mul]
        have h1 : (∏ k : Fin q, cP (X k) (1 : V) ^ f k) = 1 :=
          Finset.prod_eq_one fun k _ => by rw [map_one, one_zpow]
        rw [h1, map_one]
      · funext r
        by_cases hr : r.val < 2 * q
        · let k : Fin q := ⟨r.val / 2, by omega⟩
          by_cases hm : r.val % 2 = 0
          · have hru : r = pairU hq k := Fin.ext (by dsimp [pairU, k]; omega)
            have hne : pairU hq k ≠ spareIdx hq s₀ := fun h => by
              have := congrArg Fin.val h; dsimp [pairU, spareIdx] at this; omega
            rw [hru, ite_eq_right hne]; exact assembleVec_pairU hq _ _ _ k
          · have hrv : r = pairV hq k := Fin.ext (by dsimp [pairV, k]; omega)
            have hne : pairV hq k ≠ spareIdx hq s₀ := fun h => by
              have := congrArg Fin.val h; dsimp [pairV, spareIdx] at this; omega
            rw [hrv, ite_eq_right hne]; exact assembleVec_pairV hq _ _ _ k
        · let s : Fin (m - 2 * q) := ⟨r.val - 2 * q, by omega⟩
          have hrs : r = spareIdx hq s := Fin.ext (by dsimp [spareIdx, s]; omega)
          rw [hrs]
          change assembleVec hq (1 : Fin q → V) 1
            (Pi.mulSingle (M := fun _ => V) s₀ dir) (spareIdx hq s) = _
          rw [assembleVec_spareIdx]
          by_cases hs : s = s₀
          · rw [hs]; simp
          · have hne : spareIdx hq s ≠ spareIdx hq s₀ := fun h => hs (Fin.ext (by
              have := congrArg Fin.val h; dsimp [spareIdx] at this; omega))
            rw [ite_eq_right hne, Pi.mulSingle_eq_of_ne hs]
  obtain ⟨S_X, hSX_1, hSX_vec⟩ := hex_SX
  obtain ⟨N, E_exp, hN, hle, g, hg, hg0, hsurj⟩ :=
    exists_surjective_genHom_with_axis0 (p := p) hKP 2 S_X
  have : NeZero (p ^ E_exp) := ⟨pow_ne_zero E_exp hp.ne_zero⟩
  obtain ⟨B_poly, hB_deg, hB_ax, hB_deg0, hB_ev⟩ := exists_B_poly_on_KW D_t eDt pw linD cP hcP_self
    f T hself c' X z₀ r₀ dir 0 hshift_kind hN hle S_X hSX_1 hSX_vec g hg hg0
  let wg : Fin N → Fin m → V := fun i => vecOfY hq (g i).1
  have hwg0 : ∀ l : Fin m, l ≠ r₀ → wg ⟨0, hN⟩ l = 1 := fun l hl => by
    dsimp only [wg]; rw [hg0, hSX_vec]; exact ite_eq_right hl
  obtain ⟨C_poly, hC_deg, hC_mod, hC_red, hC_aff⟩ := exists_crem_poly_affine_of_contentR_pos
    (by omega : 1 ≤ 2) hself hjac hnontriv (hq := hq) c' hc1 w₀ wg ⟨0, hN⟩ r₀ hwg0
  let F := B_poly + C_poly
  have hF_deg : F.totalDegree ≤ 3 :=
    (totalDegree_add _ _).trans (max_le (hB_deg.trans (by omega)) hC_deg)
  have hF_aff : ∀ d : Fin N →₀ ℕ, d ⟨0, hN⟩ ≥ 2 → (p : ℤ) ∣ F.coeff d := fun d hge => by
    rw [show F = B_poly + C_poly from rfl, coeff_add', hB_deg0 d hge, zero_add]
    exact hC_aff d hge
  have hF_der0 : evalMod p (0 : Fin N → ZMod p) (pderiv ⟨0, hN⟩ F) ≠ 0 := by
    have hB_der0 : evalMod p (0 : Fin N → ZMod p) (pderiv ⟨0, hN⟩ B_poly) = 0 := by
      unfold evalMod
      rw [eval_zero, constantCoeff_eq, coeff_map, coeff_pderiv]
      have h0 : B_poly.coeff (Finsupp.single ⟨0, hN⟩ 1) = 0 :=
        hB_ax _ (fun j hj => by simpa using Finsupp.support_single_subset hj)
      simp [h0]
    have hC_der0 : evalMod p (0 : Fin N → ZMod p) (pderiv ⟨0, hN⟩ C_poly) = p₂ := by
      -- Direct evaluation of `C_poly` along `s • e₀`: `C_poly (s • e₀) = c₀ + c₁ * s` mod `p`!
      have h0 : evalMod p (Pi.single (M := fun _ => ZMod p) ⟨0, hN⟩ (0 : ZMod p)) C_poly = p₁ := by
        rw [hC_red]
        have hvec0 : (fun r => w₀ r * ∏ i : Fin N, wg i r ^
            (Pi.single (M := fun _ => ZMod p) ⟨0, hN⟩ (0 : ZMod p) i).val) =
            fun r => basePropVec hq X z₀ r * (if r = r₀ then dir else 1) ^ (0 : ℤ) := by
          funext r; rw [Finset.prod_eq_single ⟨0, hN⟩]
          · simp [w₀]
          · intro i _ hi; simp [Pi.single_eq_of_ne hi]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hvec0, hquad 0]; simp
      have h1 : evalMod p (Pi.single (M := fun _ => ZMod p) ⟨0, hN⟩ (1 : ZMod p)) C_poly =
          p₁ + p₂ := by
        rw [hC_red]
        have hvec1 : (fun r => w₀ r * ∏ i : Fin N, wg i r ^
            (Pi.single (M := fun _ => ZMod p) ⟨0, hN⟩ (1 : ZMod p) i).val) =
            fun r => basePropVec hq X z₀ r * (if r = r₀ then dir else 1) ^ (1 : ℤ) := by
          funext r; rw [Finset.prod_eq_single ⟨0, hN⟩]
          · simp [w₀, wg, hg0, hSX_vec, ZMod.val_one]
          · intro i _ hi; simp [Pi.single_eq_of_ne hi]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hvec1, hquad 1]; simp
      have hexp : ∀ s : ZMod p,
          evalMod p (Pi.single (M := fun _ => ZMod p) ⟨0, hN⟩ s) C_poly =
          (C_poly.coeff 0 : ZMod p) + (C_poly.coeff (Finsupp.single ⟨0, hN⟩ 1) : ZMod p) * s := by
        intro s
        unfold evalMod
        conv_lhs => rw [C_poly.as_sum, map_sum, map_sum]
        have hterm : ∀ d ∈ C_poly.support,
            eval (Pi.single (M := fun _ => ZMod p) ⟨0, hN⟩ s)
              (MvPolynomial.map (Int.castRingHom (ZMod p)) (monomial d (C_poly.coeff d))) =
            (if d = 0 then (C_poly.coeff 0 : ZMod p) else 0) +
            (if d = Finsupp.single ⟨0, hN⟩ 1 then
              (C_poly.coeff (Finsupp.single ⟨0, hN⟩ 1) : ZMod p) * s else 0) := by
          intro d _
          rw [map_monomial, eval_monomial, Int.coe_castRingHom]
          dsimp only
          have h10 : Finsupp.single ⟨0, hN⟩ 1 ≠ (0 : Fin N →₀ ℕ) := fun h => by
            have := congrArg (fun f : Fin N →₀ ℕ => f ⟨0, hN⟩) h; simp at this
          by_cases hall : ∀ j ∈ d.support, j = ⟨0, hN⟩
          · by_cases h2 : d ⟨0, hN⟩ ≥ 2
            · have hcoeff0 : (C_poly.coeff d : ZMod p) = 0 :=
                (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hC_aff d h2)
              have hd0 : d ≠ 0 := fun h => by rw [h] at h2; simp at h2
              have hd1 : d ≠ Finsupp.single ⟨0, hN⟩ 1 := fun h => by rw [h] at h2; simp at h2
              rw [hcoeff0, zero_mul, ite_eq_right hd0, ite_eq_right hd1, add_zero]
            · have hd_eq : d = Finsupp.single ⟨0, hN⟩ (d ⟨0, hN⟩) := by
                ext j; by_cases hj : j = ⟨0, hN⟩
                · subst hj; simp
                · rw [Finsupp.notMem_support_iff.mp (fun h => hj (hall j h)),
                    Finsupp.single_eq_of_ne hj]
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : d ⟨0, hN⟩ ≤ 1) with hz | ho
              · have hd0 : d = 0 := by rw [hd_eq, hz, Finsupp.single_zero]
                subst hd0; simp [h10.symm]
              · have hd1 : d = Finsupp.single ⟨0, hN⟩ 1 := by rw [hd_eq, ho]
                subst hd1; simp [h10, Finsupp.prod_single_index]
          · push Not at hall
            obtain ⟨j, hj, hji⟩ := hall
            have hprod0 :
                d.prod (fun l k => (Pi.single (M := fun _ => ZMod p) ⟨0, hN⟩ s) l ^ k) = 0 := by
              unfold Finsupp.prod
              exact Finset.prod_eq_zero hj (by
                dsimp only; rw [Pi.single_eq_of_ne hji, zero_pow (Finsupp.mem_support_iff.mp hj)])
            have hd0 : d ≠ 0 := fun h => by rw [h] at hj; simp at hj
            have hd1 : d ≠ Finsupp.single ⟨0, hN⟩ 1 := fun h => hji (by
              rw [h] at hj; simpa using Finsupp.support_single_subset hj)
            rw [hprod0, mul_zero, ite_eq_right hd0, ite_eq_right hd1, add_zero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        have hsum_pt : ∀ (m : Fin N →₀ ℕ) (v : ZMod p), (C_poly.coeff m = 0 → v = 0) →
            (∑ d ∈ C_poly.support, if d = m then v else 0) = v := fun m v hv => by
          by_cases hm : m ∈ C_poly.support
          · rw [Finset.sum_eq_single m]
            · simp
            · intro d _ hdm; simp [hdm]
            · intro h; exact absurd hm h
          · rw [Finset.sum_eq_zero fun d hd => ite_eq_right (fun h : d = m => hm (h ▸ hd))]
            exact (hv (notMem_support_iff.mp hm)).symm
        rw [hsum_pt 0 _ (fun h => by simp [h]), hsum_pt (Finsupp.single ⟨0, hN⟩ 1) _
          (fun h => by simp [h])]
      have hder_eq : evalMod p (0 : Fin N → ZMod p) (pderiv ⟨0, hN⟩ C_poly) =
          (C_poly.coeff (Finsupp.single ⟨0, hN⟩ 1) : ZMod p) := by
        unfold evalMod; rw [eval_zero, constantCoeff_eq, coeff_map, coeff_pderiv]; simp
      rw [hder_eq]
      have e0 := (hexp 0).symm.trans h0
      have e1 := (hexp 1).symm.trans h1
      linear_combination e1 - e0
    rw [show F = B_poly + C_poly from rfl, map_add, evalMod_add, hB_der0, zero_add, hC_der0]
    exact hp₂
  have hF_ev : ∀ z : Fin N → ZMod (p ^ E_exp),
      evalMod (p ^ 2) (fun i => ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ 2)) (z i)) F =
        toAdd (eDt ⟨pw (genHom g hg (ofAdd z)).1.1 *
            ∏ k : Fin q, cP (X k) ((genHom g hg (ofAdd z)).1.2.1 k) ^ f k,
          mem_wKerHom_ker (genHom g hg (ofAdd z)).2⟩) +
        toAdd (eDt (linD (genHom g hg (ofAdd z)).1.1
          (fun r => w₀ r * vecOfY hq (genHom g hg (ofAdd z)).1 r))) +
        cubicEval T c' (fun r => w₀ r * vecOfY hq (genHom g hg (ofAdd z)).1 r) := fun z => by
    have hB := hB_ev z
    dsimp only at hB
    simp only [zpow_zero, mul_one] at hB
    have hvec : ∀ r : Fin m, vecOfY hq (genHom g hg (ofAdd z)).1 r =
        ∏ i : Fin N, wg i r ^ (z i).val := fun r => by
      change ((vecOfY hq).comp K.subtype) (genHom g hg (ofAdd z)) r = _
      rw [genHom_apply, map_prod, Finset.prod_apply]
      exact Finset.prod_congr rfl fun i _ => by rw [map_pow, Pi.pow_apply]; rfl
    have hC := hC_mod (p ^ E_exp) (pow_dvd_pow p hle) z
    simp_rw [← hvec] at hC
    simp only [F, evalMod_add, hB, hC, cubicEval_eq_b0Eval_add_cremEval T hself hjac hq c', w₀]
    ring
  exact card_le_of_genHom_cast hle g hg hsurj _ F (fun z => by rw [hF_ev z]) (p ^ 4)
    (card_zeros_affine_axis0_mod_sq_ge hN F hF_deg hF_aff hF_der0)

/-! ### 3. `X`-selection polynomial maps and unified slice density -/

/-- `X ↦ c0Eval T hq c' a (basePropVec hq X 1)` is a polynomial map of degree at most `3`. -/
theorem isPolyMap_c0Eval_basePropVec [Fact p.Prime] (ht : 1 ≤ t)
    {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0) {hq : 2 * q ≤ m}
    (c' : Fin m → Fin m → Fin m → ℤ) {a : ℕ} (hlt : a < t) (hdiv : PropDivisible T hq c' a) :
    IsPolyMap p 3 (fun X : Fin q → V => c0Eval T hq c' a (basePropVec hq X (fun _ => 1))) := by
  have heq : (fun X : Fin q → V => c0Eval T hq c' a (basePropVec hq X (fun _ => 1))) =
      fun X =>
        (∑ i : Fin q, ∑ j : Fin q, if i ≠ j then
          norm2Coeff T a (d2Coeff c' (pairU hq i) (pairU hq j) (pairU hq j)) *
            r0Map T (X i) (X j) else 0) +
        (∑ x : Fin m, ∑ y : Fin m, ∑ z' : Fin m,
          if blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z' then
            norm3Map T c' a x y z' (basePropVec hq X (fun _ => 1) x)
              (basePropVec hq X (fun _ => 1) y) (basePropVec hq X (fun _ => 1) z')
          else 0) := by
    funext X
    change c0Eval T hq c' a (propVec hq X (fun _ => 1) (fun _ => 0) (fun _ => 1)) = _
    rw [c0Eval_propVec ht hself hjac hnontriv hlt hdiv]
    have h2_0 : (∑ i : Fin q, ∑ s : Fin (m - 2 * q),
        (((1 : ℤ) : ZMod p) *
            norm2Coeff T a (d2Coeff c' (pairU hq i) (spareIdx hq s) (spareIdx hq s)) +
         ((0 : ℤ) : ZMod p) *
            norm2Coeff T a (d2Coeff c' (pairV hq i) (spareIdx hq s) (spareIdx hq s))) *
          r0Map T (X i) 1) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun s _ => by
        rw [r0Map_one_right, mul_zero]
    have h3_0 : (∑ s : Fin (m - 2 * q), ∑ j : Fin q,
        quadBlk T hq c' a (spareIdx hq s) j ((1 : ℤ) : ZMod p) ((0 : ℤ) : ZMod p) *
          r0Map T 1 (X j)) = 0 :=
      Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun j _ => by
        rw [r0Map_one_left, mul_zero]
    have h4_0 : (∑ r : Fin (m - 2 * q), ∑ s : Fin (m - 2 * q),
        if r ≠ s then norm2Coeff T a (d2Coeff c' (spareIdx hq r) (spareIdx hq s) (spareIdx hq s)) *
          r0Map T 1 1 else 0) = 0 :=
      Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => by
        split_ifs <;> simp [r0Map_one_left]
    rw [h2_0, h3_0, h4_0, add_zero, add_zero, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i ≠ j
    · rw [ite_eq_left hij, ite_eq_left hij]; unfold pairFormA quadBlk
      push_cast; ring
    · rw [ite_eq_right hij, ite_eq_right hij]
  rw [heq]
  refine IsPolyMap.add ?_ ?_
  · refine IsPolyMap.sum Finset.univ fun i _ => IsPolyMap.sum Finset.univ fun j _ => ?_
    by_cases hij : i ≠ j
    · simp_rw [ite_eq_left hij]
      by_cases hca : contentR T ≤ a
      · have hc : contentR T < t := by omega
        have hconst := IsPolyMap.const (H := Fin q → V)
          (norm2Coeff T a (d2Coeff c' (pairU hq i) (pairU hq j) (pairU hq j)))
        have hr : IsPolyMap p 3 (fun X : Fin q → V => r0Map T (X i) (X j)) :=
          (isPolyMap_r0Map_prod T hc).comp ((Pi.evalMonoidHom (fun _ : Fin q => V) i).prod
            (Pi.evalMonoidHom (fun _ : Fin q => V) j))
        simpa only [zero_add] using hconst.mul hr
      · have h0 : (fun X : Fin q → V =>
            norm2Coeff T a (d2Coeff c' (pairU hq i) (pairU hq j) (pairU hq j)) *
              r0Map T (X i) (X j)) = fun _ => 0 := funext fun _ => by
          unfold norm2Coeff; simp [hca]
        rw [h0]; exact (IsPolyMap.const 0).mono (by omega)
    · simp_rw [ite_eq_right hij]; exact (IsPolyMap.const 0).mono (by omega)
  · let baseHom : Fin m → ((Fin q → V) →* V) := fun r =>
      if hr : r.val < 2 * q then
        if r.val % 2 = 0 then Pi.evalMonoidHom (fun _ : Fin q => V) ⟨r.val / 2, by omega⟩ else 1
      else 1
    have hbase : ∀ (r : Fin m) (X : Fin q → V), basePropVec hq X (fun _ => 1) r = baseHom r X := by
      intro r X
      dsimp only [basePropVec, propVec, baseHom]
      split_ifs <;> simp
    refine IsPolyMap.sum Finset.univ fun x _ => IsPolyMap.sum Finset.univ fun y _ =>
      IsPolyMap.sum Finset.univ fun z' _ => ?_
    by_cases hxyz : blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z'
    · simp only [hxyz, and_self, ↓reduceIte, hbase]
      obtain ⟨G, hG⟩ := norm3Map_trilin hlt hdiv hxyz.1 hxyz.2
      have hG_eq : (fun X : Fin q → V => norm3Map T c' a x y z' (baseHom x X) (baseHom y X)
          (baseHom z' X)) = fun X => toAdd (G (baseHom x X) (baseHom y X) (baseHom z' X)) :=
        funext fun X => (hG _ _ _).symm
      rw [hG_eq]
      exact IsPolyMap.trilin G (baseHom x) (baseHom y) (baseHom z')
    · simp only [hxyz, ↓reduceIte]; exact (IsPolyMap.const 0).mono (by omega)

/-- On a single-pair input `X = Pi.mulSingle 0 v`, `c0Eval T hq c' a (basePropVec hq X 1) = 0`. -/
theorem c0Eval_basePropVec_single_zero [Fact p.Prime] (ht : 1 ≤ t)
    {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0) {hq : 2 * q ≤ m} (hq_pos : 0 < q)
    (c' : Fin m → Fin m → Fin m → ℤ) {a : ℕ} (hlt : a < t) (hdiv : PropDivisible T hq c' a)
    (v : V) :
    c0Eval T hq c' a
      (basePropVec hq (Pi.mulSingle (M := fun _ => V) ⟨0, hq_pos⟩ v) (fun _ => 1)) = 0 := by
  let X := Pi.mulSingle (M := fun _ => V) (⟨0, hq_pos⟩ : Fin q) v
  change c0Eval T hq c' a (propVec hq X (fun _ => 1) (fun _ => 0) (fun _ => 1)) = 0
  rw [c0Eval_propVec ht hself hjac hnontriv hlt hdiv]
  have h1 : (∑ i : Fin q, ∑ j : Fin q, if i ≠ j then
      pairFormA T hq c' a i j ((1 : ℤ) : ZMod p) ((0 : ℤ) : ZMod p)
        ((1 : ℤ) : ZMod p) ((0 : ℤ) : ZMod p) * r0Map T (X i) (X j) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      by_cases hij : i ≠ j
      · rw [ite_eq_left hij]
        by_cases hi : i = ⟨0, hq_pos⟩
        · have hj : j ≠ ⟨0, hq_pos⟩ := by rw [← hi]; exact hij.symm
          simp [X, Pi.mulSingle_eq_of_ne hj, r0Map_one_right]
        · simp [X, Pi.mulSingle_eq_of_ne hi, r0Map_one_left]
      · rw [ite_eq_right hij]
  have h2 : (∑ i : Fin q, ∑ s : Fin (m - 2 * q),
      (((1 : ℤ) : ZMod p) *
          norm2Coeff T a (d2Coeff c' (pairU hq i) (spareIdx hq s) (spareIdx hq s)) +
       ((0 : ℤ) : ZMod p) *
          norm2Coeff T a (d2Coeff c' (pairV hq i) (spareIdx hq s) (spareIdx hq s))) *
        r0Map T (X i) 1) = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by rw [r0Map_one_right, mul_zero]
  have h3 : (∑ s : Fin (m - 2 * q), ∑ j : Fin q,
      quadBlk T hq c' a (spareIdx hq s) j ((1 : ℤ) : ZMod p) ((0 : ℤ) : ZMod p) *
        r0Map T 1 (X j)) = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by rw [r0Map_one_left, mul_zero]
  have h4 : (∑ r : Fin (m - 2 * q), ∑ s : Fin (m - 2 * q),
      if r ≠ s then norm2Coeff T a (d2Coeff c' (spareIdx hq r) (spareIdx hq s) (spareIdx hq s)) *
        r0Map T 1 1 else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      split_ifs <;> simp [r0Map_one_left]
  have h5 : (∑ x : Fin m, ∑ y : Fin m, ∑ z' : Fin m,
      if blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z' then
        norm3Map T c' a x y z' (propVec hq X (fun _ => 1) (fun _ => 0) (fun _ => 1) x)
          (propVec hq X (fun _ => 1) (fun _ => 0) (fun _ => 1) y)
          (propVec hq X (fun _ => 1) (fun _ => 0) (fun _ => 1) z')
      else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z' _ => by
      by_cases hord : blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z'
      · rw [ite_eq_left hord]
        have hy1 : propVec hq X (fun _ => 1) (fun _ => 0) (fun _ => 1) y = 1 := by
          by_cases hy : y.val < 2 * q
          · let k : Fin q := ⟨y.val / 2, by omega⟩
            have hbk : blockOf hq y = pairBlk hq k := by
              unfold blockOf pairBlk; rw [dite_eq_left hy]
            have hk0 : k ≠ ⟨0, hq_pos⟩ := fun hk => by
              have hlt0 : (blockOf hq x).val < (pairBlk hq ⟨0, hq_pos⟩).val := by
                rw [← hk, ← hbk]; exact hord.1
              dsimp [pairBlk] at hlt0; omega
            by_cases hm : y.val % 2 = 0
            · have hyu : y = pairU hq k := Fin.ext (by dsimp [pairU, k]; omega)
              rw [hyu, propVec_pairU, zpow_one]
              exact Pi.mulSingle_eq_of_ne (M := fun _ => V) hk0 v
            · have hyv : y = pairV hq k := Fin.ext (by dsimp [pairV, k]; omega)
              rw [hyv, propVec_pairV, zpow_zero]
          · let s : Fin (m - 2 * q) := ⟨y.val - 2 * q, by omega⟩
            have hys : y = spareIdx hq s := Fin.ext (by dsimp [spareIdx, s]; omega)
            rw [hys, propVec_spareIdx]
        rw [hy1]; unfold norm3Map
        rw [tAdd_one_mid, tAdd_one_left, mul_zero, mul_zero, add_zero, divP_zero]
      · rw [ite_eq_right hord]
  rw [h1, h2, h3, h4, h5, add_zero, add_zero, add_zero, add_zero]

/-- **X-selection density helper:**
Given `P₃` (deg `d₃`), `P₂` (deg `d₂`), `d₂ + d₃ ≤ 3`, and a witness `X*` with `P₃ X* = 0`,
`P₂ X* ≠ 0`, and (`needK → X* 0 ∉ kerLast`), the good `X`-set has density at least
`p ^ (-(3 + if needK then 1 else 0))`. -/
theorem card_good_X_of_witness [Fact p.Prime] [Finite V] (hV_P : IsPGroup p V)
    (ht : 1 ≤ t) {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))} {hq_pos : 0 < q}
    {P₂ P₃ : (Fin q → V) → ZMod p} {d₂ d₃ : ℕ} (hd : d₂ + d₃ ≤ 3)
    (hP₂ : IsPolyMap p d₂ P₂) (hP₃ : IsPolyMap p d₃ P₃) (needK : Bool)
    (X_star : Fin q → V) (h3 : P₃ X_star = 0) (h2 : P₂ X_star ≠ 0)
    (hK : needK = true → X_star ⟨0, hq_pos⟩ ∉ kerLast ht T) :
    Nat.card (Fin q → V) ≤
      p ^ (3 + if needK then 1 else 0) *
        Nat.card {X : Fin q → V // P₃ X = 0 ∧ P₂ X ≠ 0 ∧
          (needK = true → X ⟨0, hq_pos⟩ ∉ kerLast ht T)} := by
  have hp : p.Prime := Fact.out
  have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
  have hFq_P : IsPGroup p (Fin q → V) := isPGroup_fun_aux hV_P
  by_cases hneed : needK = true
  · subst hneed
    have hnot := hK rfl
    rw [mem_kerLast] at hnot
    push Not at hnot
    obtain ⟨u₀, v₀, huv⟩ := hnot
    let kHom : (Fin q → V) →* Multiplicative (ZMod p) :=
      { toFun := fun X => ofAdd (tMod1 ht T u₀ v₀ (X ⟨0, hq_pos⟩))
        map_one' := by simp [tMod1, tAdd_one_right]
        map_mul' := fun X₁ X₂ => by
          change ofAdd (tMod1 ht T u₀ v₀ (X₁ ⟨0, hq_pos⟩ * X₂ ⟨0, hq_pos⟩)) = _
          unfold tMod1; rw [tAdd_mul_right, map_add, ofAdd_add] }
    have hk_poly : IsPolyMap p 1 (fun X : Fin q → V => tMod1 ht T u₀ v₀ (X ⟨0, hq_pos⟩)) :=
      IsPolyMap.hom kHom
    let u : (Fin q → V) → ZMod p := fun X => P₂ X * tMod1 ht T u₀ v₀ (X ⟨0, hq_pos⟩)
    have hu_poly : IsPolyMap p (d₂ + 1) u := hP₂.mul hk_poly
    have hcnt := card_zeros_system_ne_ge (p := p) (ι := Unit) hFq_P
      (f := fun _ => P₃) (k := fun _ => d₃) (fun _ => hP₃)
      (u := u) (d := d₂ + 1) (r := d₂ + 1) hu_poly (by nlinarith)
      X_star (fun _ => h3) (mul_ne_zero h2 huv)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, smul_eq_mul, one_mul] at hcnt
    refine hcnt.trans (Nat.mul_le_mul ?_ ?_)
    · exact Nat.pow_le_pow_right hp.pos (by simp; omega)
    · refine Nat.card_le_card_of_injective (fun X => ⟨X.1, X.2.1 (), (mul_ne_zero_iff.mp X.2.2).1,
        fun _ hmem => (mul_ne_zero_iff.mp X.2.2).2 (hmem u₀ v₀)⟩)
        (fun a b h => by cases a; cases b; simp only [Subtype.mk.injEq] at h ⊢; exact h)
  · have hfalse : needK = false := Bool.eq_false_iff.mpr hneed
    subst hfalse
    have hcnt := card_zeros_system_ne_ge (p := p) (ι := Unit) hFq_P
      (f := fun _ => P₃) (k := fun _ => d₃) (fun _ => hP₃)
      (u := P₂) (d := d₂) (r := d₂) hP₂ (by nlinarith) X_star (fun _ => h3) h2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, smul_eq_mul, one_mul] at hcnt
    refine hcnt.trans (Nat.mul_le_mul ?_ ?_)
    · exact Nat.pow_le_pow_right hp.pos (by simp; omega)
    · refine Nat.card_le_card_of_injective (fun X => ⟨X.1, X.2.1 (), X.2.2, fun h => by cases h⟩)
        (fun a b h => by cases a; cases b; simp only [Subtype.mk.injEq] at h ⊢; exact h)

omit [CommGroup X_ab] [CommGroup V] in
/-- Combine `X`-selection density `C_X` and fixed-`X` fiber density `C_fib * D_t.index` into a
total density bound on `X_ab × (Fin m → V)`. -/
theorem card_slicePoly_of_X_and_fiber [Finite X_ab] [Finite V] {hq : 2 * q ≤ m}
    (hq_pos : 0 < q) (goodX : (Fin q → V) → Prop) (good0 : V → Prop)
    (hgood : ∀ X, goodX X → good0 (X ⟨0, hq_pos⟩))
    (P_slice : X_ab → (Fin m → V) → Prop) (C_X C_fib : ℕ)
    (hX : Nat.card (Fin q → V) ≤ C_X * Nat.card {X : Fin q → V // goodX X})
    (hfib : ∀ X : Fin q → V, goodX X →
      Nat.card (X_ab × (Fin q → V) × (Fin (m - 2 * q) → V)) ≤
        C_fib * Nat.card {Y : X_ab × (Fin q → V) × (Fin (m - 2 * q) → V) //
          P_slice Y.1 (assembleVec hq X Y.2.1 Y.2.2)}) :
    Nat.card (X_ab × (Fin m → V)) ≤
      (C_X * C_fib) * Nat.card {t : X_ab × (Fin m → V) //
        good0 (t.2 ⟨0, by omega⟩) ∧ P_slice t.1 t.2} := by
  let Y_tot := X_ab × (Fin q → V) × (Fin (m - 2 * q) → V)
  have hagg := card_le_mul_card_of_fiberwise
    (fun (X : {X : Fin q → V // goodX X}) (Y : Y_tot) =>
      P_slice Y.1 (assembleVec hq X.1 Y.2.1 Y.2.2))
    C_fib fun X => hfib X.1 X.2
  have hinj : Nat.card {z : {X : Fin q → V // goodX X} × Y_tot //
        P_slice z.2.1 (assembleVec hq z.1.1 z.2.2.1 z.2.2.2)} ≤
      Nat.card {t : X_ab × (Fin m → V) // good0 (t.2 ⟨0, by omega⟩) ∧ P_slice t.1 t.2} := by
    refine Nat.card_le_card_of_injective
      (fun z => ⟨splitSliceEquiv hq (z.1.1.1, z.1.2), ?_, z.2⟩) ?_
    · change good0 (assembleVec hq z.1.1.1 z.1.2.2.1 z.1.2.2.2 (pairU hq ⟨0, hq_pos⟩))
      rw [assembleVec_pairU]; exact hgood z.1.1.1 z.1.1.2
    · intro a b hab
      have h1 : (a.1.1.1, a.1.2) = (b.1.1.1, b.1.2) :=
        (splitSliceEquiv hq).injective (congrArg Subtype.val hab)
      have hfst := congrArg Prod.fst h1
      have hsnd := congrArg Prod.snd h1
      exact Subtype.ext (Prod.ext (Subtype.ext hfst) hsnd)
  calc Nat.card (X_ab × (Fin m → V))
      = Nat.card ((Fin q → V) × Y_tot) := (Nat.card_congr (splitSliceEquiv hq)).symm
    _ = Nat.card (Fin q → V) * Nat.card Y_tot := Nat.card_prod _ _
    _ ≤ (C_X * Nat.card {X : Fin q → V // goodX X}) * Nat.card Y_tot := Nat.mul_le_mul_right _ hX
    _ = C_X * Nat.card ({X : Fin q → V // goodX X} × Y_tot) := by rw [mul_assoc, ← Nat.card_prod]
    _ ≤ C_X * (C_fib * Nat.card {z : {X : Fin q → V // goodX X} × Y_tot // _}) :=
        Nat.mul_le_mul_left _ hagg
    _ ≤ C_X * (C_fib * Nat.card {t : X_ab × (Fin m → V) // _}) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hinj)
    _ = (C_X * C_fib) * Nat.card {t : X_ab × (Fin m → V) // _} := by ring

/-- **Unified Section 22.4 opaque density theorem (`2 ≤ t`):**
For ANY `2 ≤ t`, any `c`, and `needK : Bool`, produces a symplectic move `L` such that the moved
`slicePoly` (with `linD_L` for `L`) satisfies the density bound
`p ^ (2 * t + 5 + if needK then 1 else 0) * D_t.index`. -/
theorem card_slicePoly_proportional_ge [Fact p.Prime] [Finite X_ab] [Finite V] [Finite E]
    (hX_P : IsPGroup p X_ab) (hV_P : IsPGroup p V)
    {hq : 2 * q ≤ m} (hq_pos : 0 < q) {diag : Fin q → ℤ} {E_exp : ℤ}
    (hdiag_div : ∀ i j : Fin q, i < j → ∃ η : ℤ, E_exp ∣ diag i * η - diag j)
    (D_t : Subgroup E) (eDt : D_t ≃* Multiplicative (ZMod (p ^ t)))
    (pw : X_ab →* E) (cP : V →* V →* E) (hcP_self : ∀ v : V, cP v v = 1) (f : Fin q → ℤ)
    (ht2 : 2 ≤ t) (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 (by omega : 1 ≤ t) T x y z ≠ 0)
    (c : Fin m → Fin m → Fin m → ℤ)
    (linD : List (SympStep hq diag E_exp) → X_ab →* (Fin m → V) →* D_t)
    (cub : List (SympStep hq diag E_exp) → (Fin m → V) →* (Fin m → V) →* (Fin m → V) →* D_t)
    (hcub : ∀ L (w : Fin m → V),
      toAdd (eDt (cub L w w w)) = cubicEval T (transCoeff (moveMat L) c) w)
    (needK : Bool) :
    ∃ L : List (SympStep hq diag E_exp),
      Nat.card (X_ab × (Fin m → V)) ≤
        p ^ (2 * t + 5 + if needK then 1 else 0) * D_t.index *
          Nat.card {s : X_ab × (Fin m → V) //
            (needK = true → s.2 ⟨0, by omega⟩ ∉ kerLast (by omega : 1 ≤ t) T) ∧
            slicePoly D_t pw (linDToE D_t (linD L)) (pairPart hq cP f) (cub L)
              s.1 s.2 = 1} := by
  have hp : p.Prime := Fact.out
  have ht1 : 1 ≤ t := by omega
  set a := minOrbitPropVal T hq diag E_exp c
  have ha_le : a ≤ t := (minOrbitPropVal_le T hq diag E_exp c []).trans (propVal_le _ _ _)
  by_cases hat : a = t
  · obtain ⟨L, hL⟩ := exists_minOrbitPropVal T hq diag E_exp c
    have hval : propVal T hq (transCoeff (moveMat L) c) = t := hL.trans hat
    have ⟨a₀, b₀, vK, hvK⟩ := hnontriv
    let goodX : (Fin q → V) → Prop := fun X => needK = true → X ⟨0, hq_pos⟩ ∉ kerLast ht1 T
    have hX_cnt : Nat.card (Fin q → V) ≤
        p ^ (if needK then 1 else 0) * Nat.card {X : Fin q → V // goodX X} := by
      by_cases hneed : needK = true
      · subst hneed
        let kHom : (Fin q → V) →* Multiplicative (ZMod p) :=
          { toFun := fun X => ofAdd (tMod1 ht1 T a₀ b₀ (X ⟨0, hq_pos⟩))
            map_one' := by simp [tMod1, tAdd_one_right]
            map_mul' := fun X₁ X₂ => by
              change ofAdd (tMod1 ht1 T a₀ b₀ (X₁ ⟨0, hq_pos⟩ * X₂ ⟨0, hq_pos⟩)) = _
              unfold tMod1; rw [tAdd_mul_right, map_add, ofAdd_add] }
        have hker_ne : kHom.ker ≠ ⊤ := fun htop => by
          have hmem : Pi.mulSingle (M := fun _ => V) (⟨0, hq_pos⟩ : Fin q) vK ∈ kHom.ker :=
            htop ▸ Subgroup.mem_top _
          have h0 : tMod1 ht1 T a₀ b₀ vK = 0 := by
            have := ofAdd.injective hmem
            simpa [kHom] using this
          exact hvK h0
        have h1 := card_le_mul_card_not_mem (isPGroup_fun_aux hV_P) hker_ne
        simp only [↓reduceIte, pow_one]
        refine h1.trans (Nat.mul_le_mul_left p (Nat.card_le_card_of_injective
          (fun X => ⟨X.1, fun _ hmem => X.2 (by
            change ofAdd (tMod1 ht1 T a₀ b₀ (X.1 ⟨0, hq_pos⟩)) = 1
            rw [hmem a₀ b₀, ofAdd_zero])⟩)
          (fun x y h => by cases x; cases y; simp only [Subtype.mk.injEq] at h ⊢; exact h)))
      · have hfalse : needK = false := Bool.eq_false_iff.mpr hneed
        subst hfalse
        simp only [Bool.false_eq_true, ↓reduceIte, pow_zero, one_mul]
        exact le_of_eq (Nat.card_congr (Equiv.subtypeUnivEquiv fun _ h => by cases h)).symm
    refine ⟨L, ?_⟩
    have hmain := card_slicePoly_of_X_and_fiber hq_pos goodX
      (fun v => needK = true → v ∉ kerLast ht1 T) (fun _ h => h)
      (fun x w => slicePoly D_t pw (linDToE D_t (linD L)) (pairPart hq cP f) (cub L) x w = 1)
      (p ^ (if needK then 1 else 0)) (p ^ (2 * t) * D_t.index) hX_cnt fun X _ =>
      card_fiber_of_KW_shift D_t eDt pw (linD L) cP hcP_self f T (transCoeff (moveMat L) c)
        (cub L) (hcub L) X (fun _ => 1) (pairV hq ⟨0, hq_pos⟩) (X ⟨0, hq_pos⟩) 0
        (Or.inl ⟨⟨0, hq_pos⟩, rfl, rfl⟩) (p ^ (2 * t))
        (by
          have h := card_KW_zeros_of_propVal_eq_t hX_P hV_P hq_pos D_t eDt pw (linD L) cP
            hcP_self f ht1 T hself hjac hnontriv (transCoeff (moveMat L) c) hval X
          simpa only [zpow_zero, mul_one] using h)
    refine hmain.trans (Nat.mul_le_mul_right _ ?_)
    have hexp : p ^ (if needK then 1 else 0) * p ^ (2 * t) ≤
        p ^ (2 * t + 5 + if needK then 1 else 0) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right hp.pos (by omega)
    calc p ^ (if needK then 1 else 0) * (p ^ (2 * t) * D_t.index)
        = (p ^ (if needK then 1 else 0) * p ^ (2 * t)) * D_t.index := by ring
      _ ≤ p ^ (2 * t + 5 + if needK then 1 else 0) * D_t.index := Nat.mul_le_mul_right _ hexp
  · by_cases hap : a = t - 1
    · obtain ⟨L, hL⟩ := exists_minOrbitPropVal T hq diag E_exp c
      set c' := transCoeff (moveMat L) c
      have hL' : propVal T hq c' = a := hL
      have hdiv : PropDivisible T hq c' (t - 1) := by
        rw [← hap, ← hL']; exact propDivisible_propVal T hq c'
      have hlt : t - 1 < t := by omega
      have ⟨a₀, b₀, vK, hvK⟩ := hnontriv
      have hvK_not : vK ∉ kerLast ht1 T := fun h => hvK (h a₀ b₀)
      have hX_cnt := card_good_X_of_witness (p := p) (t := t) hV_P ht1 (hq_pos := hq_pos)
        (P₂ := fun _ => 1) (P₃ := fun X => c0Eval T hq c' (t - 1) (basePropVec hq X (fun _ => 1)))
        (d₂ := 0) (d₃ := 3) (by omega) (IsPolyMap.const 1)
        (isPolyMap_c0Eval_basePropVec ht1 hself hjac hnontriv c' hlt hdiv) needK
        (Pi.mulSingle (M := fun _ => V) ⟨0, hq_pos⟩ vK)
        (c0Eval_basePropVec_single_zero ht1 hself hjac hnontriv hq_pos c' hlt hdiv vK)
        one_ne_zero (fun _ => by simpa using hvK_not)
      refine ⟨L, ?_⟩
      have hmain := card_slicePoly_of_X_and_fiber hq_pos
        (fun X => c0Eval T hq c' (t - 1) (basePropVec hq X (fun _ => 1)) = 0 ∧
          (1 : ZMod p) ≠ 0 ∧ (needK = true → X ⟨0, hq_pos⟩ ∉ kerLast ht1 T))
        (fun v => needK = true → v ∉ kerLast ht1 T) (fun _ h => h.2.2)
        (fun x w => slicePoly D_t pw (linDToE D_t (linD L)) (pairPart hq cP f) (cub L) x w = 1)
        (p ^ (3 + if needK then 1 else 0)) (p ^ (2 * t + 1) * D_t.index) hX_cnt fun X hX =>
        card_fiber_of_KW_shift D_t eDt pw (linD L) cP hcP_self f T c' (cub L) (hcub L) X
          (fun _ => 1) (pairV hq ⟨0, hq_pos⟩) (X ⟨0, hq_pos⟩) 0 (Or.inl ⟨⟨0, hq_pos⟩, rfl, rfl⟩)
          (p ^ (2 * t + 1))
          (by
            have h := card_KW_zeros_of_propVal_eq_pred hX_P hV_P hq_pos D_t eDt pw (linD L) cP
              hcP_self f ht1 T hself hjac hnontriv c' hdiv X hX.1
            simpa only [zpow_zero, mul_one] using h)
      refine hmain.trans (Nat.mul_le_mul_right _ ?_)
      have hexp : p ^ (3 + if needK then 1 else 0) * p ^ (2 * t + 1) ≤
          p ^ (2 * t + 5 + if needK then 1 else 0) := by
        rw [← pow_add]; exact Nat.pow_le_pow_right hp.pos (by omega)
      calc p ^ (3 + if needK then 1 else 0) * (p ^ (2 * t + 1) * D_t.index)
          = (p ^ (3 + if needK then 1 else 0) * p ^ (2 * t + 1)) * D_t.index := by ring
        _ ≤ p ^ (2 * t + 5 + if needK then 1 else 0) * D_t.index := Nat.mul_le_mul_right _ hexp
    · have ha_le_t2 : a ≤ t - 2 := by omega
      have ha_lt : a < t := by omega
      obtain ⟨L, z₀, r₀, dir, P₁, P₂, P₃, d₂, d₃, hL_val, hd_le, hP₂, hP₃, hX_eq, hkind,
          X_star, hX3, hX2, hXK⟩ :=
        exists_linear_tau_witness ht1 hself hjac hnontriv hq_pos hdiag_div c ha_lt needK
      set c' := transCoeff (moveMat L) c
      have hL' : propVal T hq c' = a := hL_val
      have hdiv : PropDivisible T hq c' a := by rw [← hL']; exact propDivisible_propVal T hq c'
      have hX_cnt := card_good_X_of_witness (p := p) (t := t) hV_P ht1 (hq_pos := hq_pos)
        hd_le hP₂ hP₃ needK X_star hX3 hX2 hXK
      refine ⟨L, ?_⟩
      have hmain := card_slicePoly_of_X_and_fiber hq_pos
        (fun X => P₃ X = 0 ∧ P₂ X ≠ 0 ∧ (needK = true → X ⟨0, hq_pos⟩ ∉ kerLast ht1 T))
        (fun v => needK = true → v ∉ kerLast ht1 T) (fun _ h => h.2.2)
        (fun x w => slicePoly D_t pw (linDToE D_t (linD L)) (pairPart hq cP f) (cub L) x w = 1)
        (p ^ (3 + if needK then 1 else 0)) (p ^ (t + a + 4) * D_t.index) hX_cnt fun X hX => by
        have hkX : (∃ i₀ : Fin q, r₀ = pairV hq i₀ ∧ dir X = X i₀) ∨
            (∃ s₀ : Fin (m - 2 * q), r₀ = spareIdx hq s₀ ∧ z₀ s₀ = 1) := by
          rcases hkind with ⟨i₀, hr, hd⟩ | ⟨s₀, w₀, hr, hd, hz⟩
          · exact Or.inl ⟨i₀, hr, by rw [hd]⟩
          · exact Or.inr ⟨s₀, hr, hz⟩
        have hquadX : ∀ τ : ℤ, c0Eval T hq c' a
            (fun r => basePropVec hq X z₀ r * (if r = r₀ then dir X else 1) ^ τ) =
            P₁ X + P₂ X * (τ : ZMod p) := fun τ => by
          have h := (hX_eq X).1 τ
          rw [hX.1, zero_mul, add_zero] at h; exact h
        have hp3X := (hX_eq X).2.symm.trans hX.1
        exact card_fiber_of_KW_shift D_t eDt pw (linD L) cP hcP_self f T c' (cub L) (hcub L) X z₀
          r₀ (dir X) ((-P₁ X * (P₂ X)⁻¹ : ZMod p).val : ℤ) hkX (p ^ (t + a + 4))
          (card_KW_zeros_of_linear_tau hX_P hV_P D_t eDt pw (linD L) cP hcP_self f ht1 T hself
            hjac hnontriv c' ha_lt hdiv X z₀ r₀ (dir X) hkX (P₁ X) (P₂ X) hX.2.1 hquadX hp3X)
      refine hmain.trans (Nat.mul_le_mul_right _ ?_)
      have hexp : p ^ (3 + if needK then 1 else 0) * p ^ (t + a + 4) ≤
          p ^ (2 * t + 5 + if needK then 1 else 0) := by
        rw [← pow_add]; exact Nat.pow_le_pow_right hp.pos (by omega)
      calc p ^ (3 + if needK then 1 else 0) * (p ^ (t + a + 4) * D_t.index)
          = (p ^ (3 + if needK then 1 else 0) * p ^ (t + a + 4)) * D_t.index := by ring
        _ ≤ p ^ (2 * t + 5 + if needK then 1 else 0) * D_t.index := Nat.mul_le_mul_right _ hexp

/-- **Opaque density theorem for Subcase 1.3b at `t = 2`, `a ∈ {0, 2}` (`1 ≤ contentR T`):**
Costs at most `p ^ (7 + if needK then 1 else 0) * D_t.index`. -/
theorem card_slicePoly_t2_a0_or_a2_ge [Fact p.Prime] [Finite X_ab] [Finite V] [Finite E]
    (hX_P : IsPGroup p X_ab) (hV_P : IsPGroup p V)
    {hq : 2 * q ≤ m} (hq_pos : 0 < q) {diag : Fin q → ℤ} {E_exp : ℤ}
    (hdiag_div : ∀ i j : Fin q, i < j → ∃ η : ℤ, E_exp ∣ diag i * η - diag j)
    (D_t : Subgroup E) (eDt : D_t ≃* Multiplicative (ZMod (p ^ 2)))
    (pw : X_ab →* E) (cP : V →* V →* E) (hcP_self : ∀ v : V, cP v v = 1) (f : Fin q → ℤ)
    (T : V →* V →* V →* Multiplicative (ZMod (p ^ 2)))
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 (by omega : 1 ≤ 2) T x y z ≠ 0)
    (hc1 : 1 ≤ contentR T)
    (c : Fin m → Fin m → Fin m → ℤ)
    (ha02 : minOrbitPropVal T hq diag E_exp c = 0 ∨ minOrbitPropVal T hq diag E_exp c = 2)
    (linD : List (SympStep hq diag E_exp) → X_ab →* (Fin m → V) →* D_t)
    (cub : List (SympStep hq diag E_exp) → (Fin m → V) →* (Fin m → V) →* (Fin m → V) →* D_t)
    (hcub : ∀ L (w : Fin m → V),
      toAdd (eDt (cub L w w w)) = cubicEval T (transCoeff (moveMat L) c) w)
    (needK : Bool) :
    ∃ L : List (SympStep hq diag E_exp),
      Nat.card (X_ab × (Fin m → V)) ≤
        p ^ (7 + if needK then 1 else 0) * D_t.index *
          Nat.card {s : X_ab × (Fin m → V) //
            (needK = true → s.2 ⟨0, by omega⟩ ∉ kerLast (by omega : 1 ≤ 2) T) ∧
            slicePoly D_t pw (linDToE D_t (linD L)) (pairPart hq cP f) (cub L)
              s.1 s.2 = 1} := by
  have hp : p.Prime := Fact.out
  have ht1 : 1 ≤ 2 := by omega
  rcases ha02 with ha0 | ha2
  · obtain ⟨L, z₀, r₀, dir, P₁, P₂, P₃, d₂, d₃, _, hd_le, hP₂, hP₃, hX_eq, hkind,
        X_star, hX3, hX2, hXK⟩ :=
      exists_linear_tau_witness (V := V) ht1 hself hjac hnontriv hq_pos hdiag_div c
        (by rw [ha0]; omega) needK
    set c' := transCoeff (moveMat L) c
    have hX_cnt := card_good_X_of_witness (p := p) (t := 2) hV_P ht1 (hq_pos := hq_pos)
      hd_le hP₂ hP₃ needK X_star hX3 hX2 hXK
    refine ⟨L, ?_⟩
    have hmain := card_slicePoly_of_X_and_fiber hq_pos
      (fun X => P₃ X = 0 ∧ P₂ X ≠ 0 ∧ (needK = true → X ⟨0, hq_pos⟩ ∉ kerLast ht1 T))
      (fun v => needK = true → v ∉ kerLast ht1 T) (fun _ h => h.2.2)
      (fun x w => slicePoly D_t pw (linDToE D_t (linD L)) (pairPart hq cP f) (cub L) x w = 1)
      (p ^ (3 + if needK then 1 else 0)) (p ^ 4 * D_t.index) hX_cnt fun X hX => by
      have hkX : (∃ i₀ : Fin q, r₀ = pairV hq i₀ ∧ dir X = X i₀) ∨
          (∃ s₀ : Fin (m - 2 * q), r₀ = spareIdx hq s₀ ∧ z₀ s₀ = 1) := by
        rcases hkind with ⟨i₀, hr, hd⟩ | ⟨s₀, w₀, hr, hd, hz⟩
        · exact Or.inl ⟨i₀, hr, by rw [hd]⟩
        · exact Or.inr ⟨s₀, hr, hz⟩
      have hquadX : ∀ τ : ℤ, c0Eval T hq c' 0
          (fun r => basePropVec hq X z₀ r * (if r = r₀ then dir X else 1) ^ τ) =
          P₁ X + P₂ X * (τ : ZMod p) := fun τ => by
        have h := (hX_eq X).1 τ
        rw [ha0, hX.1, zero_mul, add_zero] at h; exact h
      exact card_fiber_of_KW_shift D_t eDt pw (linD L) cP hcP_self f T c' (cub L) (hcub L) X z₀
        r₀ (dir X) 0 hkX (p ^ 4)
        (by
          have h := card_KW_zeros_of_affine_t2_a0 hX_P hV_P D_t eDt pw (linD L) cP hcP_self f T
            hself hjac hnontriv hc1 c' X z₀ r₀ (dir X) hkX (P₁ X) (P₂ X) hX.2.1 hquadX
          simpa only [zpow_zero, mul_one] using h)
    refine hmain.trans (Nat.mul_le_mul_right _ ?_)
    have hexp : p ^ (3 + if needK then 1 else 0) * p ^ 4 = p ^ (7 + if needK then 1 else 0) := by
      rw [← pow_add]; congr 1; omega
    rw [← mul_assoc, hexp]
  · obtain ⟨L, hL⟩ := exists_minOrbitPropVal T hq diag E_exp c
    have hval : propVal T hq (transCoeff (moveMat L) c) = 2 := hL.trans ha2
    have ⟨a₀, b₀, vK, hvK⟩ := hnontriv
    have hvK_not : vK ∉ kerLast ht1 T := fun h => hvK (h a₀ b₀)
    have hX_cnt := card_good_X_of_witness (p := p) (t := 2) hV_P ht1 (hq_pos := hq_pos)
      (P₂ := fun _ => 1) (P₃ := fun _ => 0) (d₂ := 0) (d₃ := 0) (by omega)
      (IsPolyMap.const 1) (IsPolyMap.const 0) needK (Pi.mulSingle (M := fun _ => V) ⟨0, hq_pos⟩ vK)
      rfl one_ne_zero (fun _ => by simpa using hvK_not)
    refine ⟨L, ?_⟩
    have hmain := card_slicePoly_of_X_and_fiber hq_pos
      (fun X => (0 : ZMod p) = 0 ∧ (1 : ZMod p) ≠ 0 ∧
        (needK = true → X ⟨0, hq_pos⟩ ∉ kerLast ht1 T))
      (fun v => needK = true → v ∉ kerLast ht1 T) (fun _ h => h.2.2)
      (fun x w => slicePoly D_t pw (linDToE D_t (linD L)) (pairPart hq cP f) (cub L) x w = 1)
      (p ^ (3 + if needK then 1 else 0)) (p ^ 4 * D_t.index) hX_cnt fun X _ =>
      card_fiber_of_KW_shift D_t eDt pw (linD L) cP hcP_self f T (transCoeff (moveMat L) c)
        (cub L) (hcub L) X (fun _ => 1) (pairV hq ⟨0, hq_pos⟩) (X ⟨0, hq_pos⟩) 0
        (Or.inl ⟨⟨0, hq_pos⟩, rfl, rfl⟩) (p ^ 4)
        (by
          have h := card_KW_zeros_of_propVal_eq_t hX_P hV_P hq_pos D_t eDt pw (linD L) cP
            hcP_self f ht1 T hself hjac hnontriv (transCoeff (moveMat L) c) hval X
          simpa only [zpow_zero, mul_one] using h)
    refine hmain.trans (Nat.mul_le_mul_right _ ?_)
    have hexp : p ^ (3 + if needK then 1 else 0) * p ^ 4 = p ^ (7 + if needK then 1 else 0) := by
      rw [← pow_add]; congr 1; omega
    rw [← mul_assoc, hexp]

end PropCountEngine

/-! ### 4. Group-level theorems on `oneDigitH` and `commutator G` -/

section GroupProportional

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
  (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
include hP h3

omit [Fact p.Prime] [Finite G] hP in
/-- Helper: `bracketAb ^ p` lands inside `oneDigitThirdLayer`. -/
private theorem bracketAb_pow_p_mem_thirdLayer {e : ℤ} {N : ℕ} (H : Subgroup G)
    (hHA : ∀ x ∈ H, ∀ a ∈ commutator G, ⁅x, a⁆ ∈ endpointPowerAmbient h3 e)
    (htrip : ∀ x ∈ H, ∀ g₁ g₂ : G, ⁅⁅x, g₁⁆, g₂⁆ ∈ endpointPowerAmbient h3 e)
    (hHp : ∀ x ∈ H, x ^ p ∈ commutator G)
    (hHN : letI := commutatorQuotientCommGroup G
      ∀ x ∈ H, QuotientGroup.mk' (commutator G) x ∈
        (powMonoidHom N : G ⧸ commutator G →* G ⧸ commutator G).range)
    (x : H ⧸ commutator H) (v : G ⧸ commutator G) :
    letI := endpointQuotCommGroup h3 e
    bracketAb h3 e H hHA htrip hHN x v ^ p ∈ oneDigitThirdLayer h3 e N := by
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
  obtain ⟨xh, rfl⟩ := QuotientGroup.mk'_surjective (commutator H) x
  obtain ⟨vg, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
  let a : commutator G := ⟨(xh : G) ^ p, hHp xh xh.2⟩
  refine ⟨bracketAV h3 a (QuotientGroup.mk' (commutator G) vg), ?_⟩
  change thirdLayerMod h3 e (bracketAV h3 a (QuotientGroup.mk' (commutator G) vg)) =
    (bracketAb h3 e H hHA htrip hHN (QuotientGroup.mk' (commutator H) xh)
      (QuotientGroup.mk' (commutator G) vg) : commutator G ⧸ endpointPower h3 e) ^ p
  rw [coe_bracketAb_mk, bracketHV_mk, ← map_pow]
  have hpow := pairOf_zpow_left h3 (xh : G) vg (p : ℤ)
  have htr : tripleOf (xh : G) vg (xh : G) ∈ endpointPower h3 e :=
    mem_endpointPower_of_coe h3 e (by rw [coe_tripleOf]; exact htrip xh xh.2 vg (xh : G))
  have hpa : Subgroup.inclusion thirdLayer_le_commutator
      (bracketAV h3 a (QuotientGroup.mk' (commutator G) vg)) =
      pairOf ((xh : G) ^ (p : ℤ)) vg := Subtype.ext (by
    rw [Subgroup.coe_inclusion, coe_bracketAV, coe_pairOf, zpow_natCast])
  have htr1 : QuotientGroup.mk' (endpointPower h3 e) (tripleOf (xh : G) vg (xh : G)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr htr
  change QuotientGroup.mk' (endpointPower h3 e) _ =
    QuotientGroup.mk' (endpointPower h3 e) (pairOf (xh : G) vg ^ p)
  rw [hpa, hpow, map_mul, ← zpow_natCast, map_zpow, map_zpow, map_inv,
    htr1, inv_one, one_zpow, mul_one]

omit [Fact p.Prime] [Finite G] hP in
/-- Helper: `bracketAb` on `H = commutator G` lands directly in `oneDigitThirdLayer`. -/
theorem bracketAb_commutator_mem_thirdLayer {e : ℤ} {N : ℕ}
    (hHA : ∀ x ∈ commutator G, ∀ a ∈ commutator G, ⁅x, a⁆ ∈ endpointPowerAmbient h3 e)
    (htrip : ∀ x ∈ commutator G, ∀ g₁ g₂ : G, ⁅⁅x, g₁⁆, g₂⁆ ∈ endpointPowerAmbient h3 e)
    (hHN : letI := commutatorQuotientCommGroup G
      ∀ x ∈ commutator G, QuotientGroup.mk' (commutator G) x ∈
        (powMonoidHom N : G ⧸ commutator G →* G ⧸ commutator G).range)
    (x : commutator G ⧸ commutator (commutator G)) (v : G ⧸ commutator G) :
    letI := endpointQuotCommGroup h3 e
    bracketAb h3 e (commutator G) hHA htrip hHN x v ∈ oneDigitThirdLayer h3 e N := by
  let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
  obtain ⟨xh, rfl⟩ := QuotientGroup.mk'_surjective (commutator (commutator G)) x
  obtain ⟨vg, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
  refine ⟨bracketAV h3 xh (QuotientGroup.mk' (commutator G) vg), ?_⟩
  change thirdLayerMod h3 e (bracketAV h3 xh (QuotientGroup.mk' (commutator G) vg)) =
    (bracketAb h3 e (commutator G) hHA htrip hHN
      (QuotientGroup.mk' (commutator (commutator G)) xh)
      (QuotientGroup.mk' (commutator G) vg) : commutator G ⧸ endpointPower h3 e)
  rw [coe_bracketAb_mk, bracketHV_mk]
  exact congrArg (QuotientGroup.mk' (endpointPower h3 e)) (Subtype.ext rfl)

/-- Helper: nontriviality of `tMod1` and `v ∉ kerLast → Surjective (bracketAV · v)` for the
induced trilinear map `T` on `D_t ≃* Multiplicative (ZMod (p ^ t))`. -/
theorem tripleV_mod_dt_props (hcyc : IsCyclic (thirdLayer (⊤ : Subgroup G)))
    {e : ℤ} {N t : ℕ} (ht : 1 ≤ t) (ht_card : Nat.card (thirdLayerMod h3 e).range = p ^ t)
    (hpe : (p : ℤ) ∣ e)
    (eDt : letI := endpointQuotCommGroup h3 e
      oneDigitThirdLayer h3 e N ≃* Multiplicative (ZMod (p ^ t))) :
    letI := commutatorQuotientCommGroup G
    letI := endpointQuotCommGroup h3 e
    letI := thirdLayerCommGroup h3
    let liftDt : thirdLayer (⊤ : Subgroup G) →* oneDigitThirdLayer h3 e N :=
      ((thirdLayerMod h3 e).codRestrict (oneDigitSubgroup h3 e N)
        (fun d => Subgroup.mem_sup_right
          (show thirdLayerMod h3 e d ∈ (thirdLayerMod h3 e).range from ⟨d, rfl⟩))).codRestrict
        (oneDigitThirdLayer h3 e N)
        (fun d => (⟨d, rfl⟩ : thirdLayerMod h3 e d ∈ (thirdLayerMod h3 e).range))
    let T : (G ⧸ commutator G) →* (G ⧸ commutator G) →* (G ⧸ commutator G) →*
        Multiplicative (ZMod (p ^ t)) :=
      (MonoidHom.compHom (MonoidHom.compHom (eDt.toMonoidHom.comp liftDt))).comp (tripleV h3)
    (∀ x z, T x x z = 1) ∧
    (∀ x y z, T x y z * T y z x * T z x y = 1) ∧
    (∃ x y z, tMod1 ht T x y z ≠ 0) ∧
    (∀ v, v ∉ kerLast ht T → Function.Surjective (fun a => bracketAV h3 a v)) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
  let liftDt : thirdLayer (⊤ : Subgroup G) →* oneDigitThirdLayer h3 e N :=
    ((thirdLayerMod h3 e).codRestrict (oneDigitSubgroup h3 e N)
      (fun d => Subgroup.mem_sup_right
        (show thirdLayerMod h3 e d ∈ (thirdLayerMod h3 e).range from ⟨d, rfl⟩))).codRestrict
      (oneDigitThirdLayer h3 e N)
      (fun d => (⟨d, rfl⟩ : thirdLayerMod h3 e d ∈ (thirdLayerMod h3 e).range))
  let T : (G ⧸ commutator G) →* (G ⧸ commutator G) →* (G ⧸ commutator G) →*
      Multiplicative (ZMod (p ^ t)) :=
    (MonoidHom.compHom (MonoidHom.compHom (eDt.toMonoidHom.comp liftDt))).comp (tripleV h3)
  have hlift_surj : Function.Surjective liftDt := fun ⟨_, ⟨d, hd⟩⟩ =>
    ⟨d, Subtype.ext (Subtype.ext hd)⟩
  have hdvd_p : ∀ d : thirdLayer (⊤ : Subgroup G),
      ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt ht)) (ZMod p) (toAdd (eDt (liftDt d))) = 0 ↔
        ∃ d' : thirdLayer (⊤ : Subgroup G), d' ^ p = d := fun d => by
    constructor
    · intro h0
      have hp_dvd : p ∣ (toAdd (eDt (liftDt d))).val := by
        refine (ZMod.natCast_eq_zero_iff _ _).mp ?_
        rw [← map_natCast (ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt ht)) (ZMod p)),
          ZMod.natCast_zmod_val]
        exact h0
      obtain ⟨k, hk⟩ := hp_dvd
      obtain ⟨d₁, hd₁⟩ := hlift_surj (eDt.symm (ofAdd (k : ZMod (p ^ t))))
      have hpow_eq : liftDt (d₁ ^ p) = liftDt d := by
        apply eDt.injective; apply toAdd.injective
        rw [map_pow liftDt, map_pow eDt, hd₁, MulEquiv.apply_symm_apply, toAdd_pow, toAdd_ofAdd,
          nsmul_eq_mul, ← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]
      have hker : thirdLayerMod h3 e (d * (d₁ ^ p)⁻¹) = 1 := by
        rw [map_mul, map_inv, mul_inv_eq_one]
        exact (congrArg (fun z : oneDigitThirdLayer h3 e N => (z.1 : commutator G ⧸
          endpointPower h3 e)) hpow_eq).symm
      obtain ⟨d₂, hd₂⟩ := (mem_endpointPower h3).mp ((QuotientGroup.eq_one_iff _).mp hker)
      obtain ⟨e', he'⟩ := hpe
      refine ⟨d₁ * d₂ ^ e', ?_⟩
      rw [mul_pow, ← zpow_natCast (d₂ ^ e'), ← zpow_mul, mul_comm e' (p : ℤ), ← he']
      apply Subtype.ext
      have hval : ((d : G) * ((d₁ ^ p : thirdLayer (⊤ : Subgroup G)) : G)⁻¹) = (d₂ : G) ^ e := by
        simpa using hd₂.symm
      calc ((d₁ ^ p : thirdLayer (⊤ : Subgroup G)) : G) *
            ((d₂ ^ e : thirdLayer (⊤ : Subgroup G)) : G)
          = ((d₁ ^ p : thirdLayer (⊤ : Subgroup G)) : G) *
              ((d : G) * ((d₁ ^ p : thirdLayer (⊤ : Subgroup G)) : G)⁻¹) := by
            rw [Subgroup.coe_zpow, hval]
        _ = (d : G) := by
            have hcomm := Subgroup.mem_center_iff.mp (h3 d.2)
              ((d₁ ^ p : thirdLayer (⊤ : Subgroup G)) : G)
            rw [← mul_assoc, hcomm, mul_assoc, mul_inv_cancel, mul_one]
    · rintro ⟨d', rfl⟩
      rw [map_pow liftDt, map_pow eDt, toAdd_pow, nsmul_eq_mul, map_mul, map_natCast,
        ZMod.natCast_self, zero_mul]
  refine ⟨fun x z => by
      change eDt (liftDt (tripleV h3 x x z)) = 1; rw [tripleV_self, map_one, map_one],
    fun x y z => by
      change eDt (liftDt (tripleV h3 x y z)) * eDt (liftDt (tripleV h3 y z x)) *
        eDt (liftDt (tripleV h3 z x y)) = 1
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, tripleV_jacobi, map_one, map_one],
    ?_, ?_⟩
  · obtain ⟨x, y, z, hnot⟩ := exists_tripleV_not_mem_pow_p hP h3 hcyc ht ht_card
    exact ⟨x, y, z, fun h0 => hnot ((hdvd_p _).mp h0)⟩
  · intro v hv
    rw [mem_kerLast] at hv; push Not at hv
    obtain ⟨x, y, hxy⟩ := hv
    have hnot : ¬ ∃ d' : thirdLayer (⊤ : Subgroup G), d' ^ p = tripleV h3 x y v := fun h =>
      hxy ((hdvd_p _).mpr h)
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) x
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) y
    rw [tripleV_eq_bracketAV h3 g₁ g₂ v] at hnot
    exact surj_bracketAV_of_not_mem_pow_Dt hP h3 hcyc
      (not_mem_pow_Dt_of_not_mem_pow_D hP h3 hcyc ht ht_card hnot)

omit [Fact p.Prime] [Finite G] hP in
/-- Helper: matching `toAdd (eDt (cubicSubMove h3 e N c L w w w))` to
`cubicEval T (transCoeff (moveMat L) c) w`. -/
theorem cubicSubMove_eq_cubicEval {e : ℤ} {N m q t : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ}
    {E_exp : ℤ} (c : Fin m → Fin m → Fin m → ℤ) (L : List (SympStep hq diag E_exp))
    (eDt : letI := endpointQuotCommGroup h3 e
      oneDigitThirdLayer h3 e N ≃* Multiplicative (ZMod (p ^ t)))
    (w : Fin m → G ⧸ commutator G) :
    letI := commutatorQuotientCommGroup G
    letI := endpointQuotCommGroup h3 e
    letI := thirdLayerCommGroup h3
    let liftDt : thirdLayer (⊤ : Subgroup G) →* oneDigitThirdLayer h3 e N :=
      ((thirdLayerMod h3 e).codRestrict (oneDigitSubgroup h3 e N)
        (fun d => Subgroup.mem_sup_right
          (show thirdLayerMod h3 e d ∈ (thirdLayerMod h3 e).range from ⟨d, rfl⟩))).codRestrict
        (oneDigitThirdLayer h3 e N)
        (fun d => (⟨d, rfl⟩ : thirdLayerMod h3 e d ∈ (thirdLayerMod h3 e).range))
    let T : (G ⧸ commutator G) →* (G ⧸ commutator G) →* (G ⧸ commutator G) →*
        Multiplicative (ZMod (p ^ t)) :=
      (MonoidHom.compHom (MonoidHom.compHom (eDt.toMonoidHom.comp liftDt))).comp (tripleV h3)
    toAdd (eDt (cubicSubMove h3 e N c L w w w)) =
      cubicEval T (transCoeff (moveMat L) c) w := by
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
  dsimp only
  let liftDt : thirdLayer (⊤ : Subgroup G) →* oneDigitThirdLayer h3 e N :=
    ((thirdLayerMod h3 e).codRestrict (oneDigitSubgroup h3 e N)
      (fun d => Subgroup.mem_sup_right
        (show thirdLayerMod h3 e d ∈ (thirdLayerMod h3 e).range from ⟨d, rfl⟩))).codRestrict
      (oneDigitThirdLayer h3 e N)
      (fun d => (⟨d, rfl⟩ : thirdLayerMod h3 e d ∈ (thirdLayerMod h3 e).range))
  let T : (G ⧸ commutator G) →* (G ⧸ commutator G) →* (G ⧸ commutator G) →*
      Multiplicative (ZMod (p ^ t)) :=
    (MonoidHom.compHom (MonoidHom.compHom (eDt.toMonoidHom.comp liftDt))).comp (tripleV h3)
  change toAdd (eDt (cubicSubMove h3 e N c L w w w)) = cubicEval T (transCoeff (moveMat L) c) w
  rw [cubicEval_transCoeff T (moveMat L) c w]
  set u := matActV (moveMat L) w
  have heq : cubicSub h3 e N c u u u =
      liftDt (∏ r : Fin m, ∏ l : Fin m, ∏ s : Fin m, tripleV h3 (u r) (u l) (u s) ^ c r l s) :=
    Subtype.ext (Subtype.ext (coe_cubicSub h3 e N c u u u))
  change toAdd (eDt (cubicSub h3 e N c u u u)) = _
  rw [heq, map_prod liftDt, map_prod eDt, toAdd_prod]
  unfold cubicEval
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_prod liftDt, map_prod eDt, toAdd_prod]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_prod liftDt, map_prod eDt, toAdd_prod]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_zpow liftDt, map_zpow eDt, toAdd_zpow, zsmul_eq_mul]; rfl

/-- **Section 22.4 main theorem on `H = oneDigitH G p (p ^ r)` (divisible `x`-row, `2 ≤ t`):**
Under the arithmetic budget `p ^ (t + 5 + δ) ≤ |W[p ^ r]| * |Ω|` (where `δ = 1` if `|D ^ e| > 1`,
else `0`), every Smith-form word with divisible `x`-row satisfies `FibreBoundWF G h3 W`. -/
theorem fibreBoundWF_of_proportional_oneDigitH (hcyc : IsCyclic (thirdLayer (⊤ : Subgroup G)))
    {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {W : WordForm m}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    {e u_e : ℤ} {f : Fin q → ℤ} {r t : ℕ}
    (he_eq : e = diag ⟨0, hq_pos⟩) (hf : ∀ k, diag k = e * f k)
    (he : e = ((p ^ r : ℕ) : ℤ) * u_e) (hu_e : ¬ (p : ℤ) ∣ u_e)
    (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (hr : 1 ≤ r) (ht2 : 2 ≤ t)
    (ht_card : Nat.card (thirdLayerMod h3 e).range = p ^ t)
    (hdiv : ∀ i : Fin m, (p : ℤ) ∣ W.b i)
    (hbudget : letI := derivedThirdQuotCommGroup h3
      p ^ (t + 5 + if Nat.card (endpointPower h3 e) = 1 then 0 else 1) ≤
        Nat.card (powMonoidHom (p ^ r) : (commutator G ⧸ derivedThirdLayer G) →*
          commutator G ⧸ derivedThirdLayer G).ker * Nat.card (oneDigitOmega G p (p ^ r))) :
    FibreBoundWF G h3 W := by
  classical
  have hp : p.Prime := Fact.out
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
  let : CommGroup (commutator G ⧸ derivedThirdLayer G) := derivedThirdQuotCommGroup h3
  let N := p ^ r
  let H := oneDigitH G p N
  let : CommGroup (H ⧸ commutator H) := commutatorQuotientCommGroup H
  let D_t := oneDigitThirdLayer h3 e N
  have hHe := oneDigitH_class_zpow G hP he hu_e
  have hHA := commutator_mem_of_class_zpow h3 e H hHe
  have htrip := triple_mem_of_class_zpow h3 e H hHe
  have hHp : ∀ x ∈ H, x ^ p ∈ commutator G := oneDigitH_pow_mem G p N
  have hpn : ((p * N : ℕ) : ℤ) ∣ W.n := by
    rw [show p * N = p ^ (r + 1) by dsimp [N]; rw [pow_succ']]; exact hn
  have hpow : ∀ x ∈ H, x ^ W.n ∈ commutator G :=
    zpow_mem_of_pow_mem H hHp (dvd_trans (Int.ofNat_dvd.mpr (dvd_mul_right p N)) hpn)
  have hsq : ((p * p : ℕ) : ℤ) ∣ W.n := by
    refine dvd_trans ?_ hn
    exact_mod_cast show p * p ∣ p ^ (r + 1) by
      rw [show r + 1 = (r - 1) + 2 by omega, pow_add, pow_two]; exact dvd_mul_left _ _
  have hcorr : ∀ x ∈ H, ∀ y ∈ H, ⁅y, x⁆ ^ choose2 W.n ∈ endpointPowerAmbient h3 e :=
    corr_mem_of_pow_mem h3 e H hHA htrip hHp (dvd_choose2_of_sq_dvd hsq)
  have hHN := oneDigitH_mem_pow_range G p N
  have hNe : ((p ^ r : ℕ) : ℤ) ∣ e := ⟨u_e, he⟩
  have hpe : (p : ℤ) ∣ e :=
    dvd_trans (Int.ofNat_dvd.mpr (dvd_pow_self p (by omega : r ≠ 0))) hNe
  have hDt_P : IsPGroup p D_t := (((hP.to_subgroup _).to_quotient _).to_subgroup _).to_subgroup _
  have hDt_cyc : IsCyclic D_t := by
    have h1 : IsCyclic (thirdLayerMod h3 e).range :=
      isCyclic_of_surjective (thirdLayerMod h3 e).rangeRestrict
        (thirdLayerMod h3 e).rangeRestrict_surjective
    exact isCyclic_of_injective
      ((Subgroup.subgroupOfEquivOfLe (le_sup_right : (thirdLayerMod h3 e).range ≤
        oneDigitSubgroup h3 e N)).toMonoidHom)
      (Subgroup.subgroupOfEquivOfLe _).injective
  obtain ⟨t', ht'_card, ⟨eDt'⟩⟩ := exists_mulEquiv_zmod_pow_of_isCyclic hDt_P hDt_cyc
  have ht_eq : t' = t := Nat.pow_right_injective hp.two_le (show p ^ t' = p ^ t by
    rw [← ht'_card, card_oneDigitThirdLayer, ht_card])
  subst ht_eq
  let liftDt : thirdLayer (⊤ : Subgroup G) →* D_t :=
    ((thirdLayerMod h3 e).codRestrict (oneDigitSubgroup h3 e N)
      (fun d => Subgroup.mem_sup_right
        (show thirdLayerMod h3 e d ∈ (thirdLayerMod h3 e).range from ⟨d, rfl⟩))).codRestrict D_t
      (fun d => (⟨d, rfl⟩ : thirdLayerMod h3 e d ∈ (thirdLayerMod h3 e).range))
  let T : (G ⧸ commutator G) →* (G ⧸ commutator G) →* (G ⧸ commutator G) →*
      Multiplicative (ZMod (p ^ t')) :=
    (MonoidHom.compHom (MonoidHom.compHom (eDt'.toMonoidHom.comp liftDt))).comp (tripleV h3)
  obtain ⟨hself, hjac, hnontriv, hsurj_ker⟩ :=
    tripleV_mod_dt_props hP h3 hcyc (by omega : 1 ≤ t') ht_card hpe eDt'
  let β := bracketAb h3 e H hHA htrip hHN
  let linD : List (SympStep hq diag (Nat.card (commutator G))) →
      (H ⧸ commutator H) →* (Fin m → G ⧸ commutator G) →* D_t := fun L =>
    MonoidHom.mk' (fun x => (linPart β (movedRow W.b L) x).codRestrict D_t fun w =>
      Subgroup.prod_mem D_t fun j _ => by
        obtain ⟨bj, hbj⟩ := movedRow_dvd hdiv L j
        rw [hbj, zpow_mul, zpow_natCast]
        exact Subgroup.zpow_mem D_t
          (bracketAb_pow_p_mem_thirdLayer h3 H hHA htrip hHp hHN x (w j)) bj)
      fun x₁ x₂ => MonoidHom.ext fun w => Subtype.ext (by
        change linPart β (movedRow W.b L) (x₁ * x₂) w =
          linPart β (movedRow W.b L) x₁ w * linPart β (movedRow W.b L) x₂ w
        rw [map_mul, MonoidHom.mul_apply])
  let c₀ : Fin m → Fin m → Fin m → ℤ := fun r l s => W.c (r.succ, l.succ, s.succ)
  let needK : Bool := decide (Nat.card (endpointPower h3 e) ≠ 1)
  have hdiag_div : ∀ i j : Fin q, i < j →
      ∃ η : ℤ, (Nat.card (commutator G) : ℤ) ∣ diag i * η - diag j := fun i j hij => by
    obtain ⟨η, hη⟩ := hsmith.2.1 i j (le_of_lt hij)
    exact ⟨η, by rw [hη, sub_self]; exact dvd_zero _⟩
  obtain ⟨L, hdens⟩ := card_slicePoly_proportional_ge
    ((hP.to_subgroup H).to_quotient (commutator H)) (hP.to_quotient (commutator G))
    hq_pos hdiag_div D_t eDt' (powSliceAb h3 e H hHp hpn htrip hpow hcorr)
    (pairPowSub h3 e hNe) (fun v => Subtype.ext (pairPow_self h3 e v)) f ht2 T hself hjac hnontriv
    c₀ linD (fun L => cubicSubMove h3 e N c₀ L)
    (fun L w => cubicSubMove_eq_cubicEval h3 c₀ L eDt' w) needK
  let δ : ℕ := if Nat.card (endpointPower h3 e) = 1 then 0 else 1
  have hδ_eq : (if needK then 1 else 0) = δ := by
    dsimp only [needK, δ]; by_cases h : Nat.card (endpointPower h3 e) = 1 <;> simp [h]
  have hlin_eq : linDToE D_t (linD L) = linPart β (movedRow W.b L) :=
    MonoidHom.ext fun _ => MonoidHom.ext fun _ => rfl
  rw [hδ_eq, hlin_eq] at hdens
  refine fibreBoundWF_of_move_oneDigitH hP h3 hcyc hsmith hq_pos he_eq hf hdiv L hHA htrip hHp
    hpn hpow hcorr hHN hNe (fun v => needK = true → v ∉ kerLast (by omega : 1 ≤ t') T) ?_
    (p ^ (2 * t' + 5 + δ) * D_t.index)
    (Nat.mul_pos (pow_pos hp.pos _) (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)) ?_ hdens
  · by_cases h1 : Nat.card (endpointPower h3 e) = 1
    · exact Or.inl h1
    · exact Or.inr fun v hv => hsurj_ker v (hv (by simp [needK, h1]))
  · rw [card_oneDigitH, card_commutator_eq_oneDigit h3 e N, ht_card]
    have hpow_mul : p ^ (2 * t' + 5 + δ) = p ^ t' * p ^ (t' + 5 + δ) := by
      rw [← pow_add]; congr 1; omega
    calc p ^ (2 * t' + 5 + δ) * D_t.index * Nat.card (endpointPower h3 e)
        = Nat.card (endpointPower h3 e) * p ^ t' * D_t.index * p ^ (t' + 5 + δ) := by
            rw [hpow_mul]; ring
      _ ≤ Nat.card (endpointPower h3 e) * p ^ t' * D_t.index *
            (Nat.card (powMonoidHom (p ^ r) : (commutator G ⧸ derivedThirdLayer G) →*
              commutator G ⧸ derivedThirdLayer G).ker * Nat.card (oneDigitOmega G p (p ^ r))) :=
          Nat.mul_le_mul_left _ hbudget
      _ = Nat.card (endpointPower h3 e) * p ^ t' * D_t.index *
            Nat.card (powMonoidHom (p ^ r) : (commutator G ⧸ derivedThirdLayer G) →*
              commutator G ⧸ derivedThirdLayer G).ker * Nat.card (oneDigitOmega G p (p ^ r)) := by
          ring

/-- **Section 22.4 theorem on `H = commutator G` (arbitrary `x`-row, for Subcase 1.3b at
`t ≥ 3`):** under `p ^ (t + 5 + δ) ≤ |W[p ^ r]|`, `FibreBoundWF G h3 W` holds with NO
divisibility hypothesis on `W.b`. -/
theorem fibreBoundWF_of_proportional_commutator (hcyc : IsCyclic (thirdLayer (⊤ : Subgroup G)))
    {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {W : WordForm m}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    {e u_e : ℤ} {f : Fin q → ℤ} {r t : ℕ}
    (he_eq : e = diag ⟨0, hq_pos⟩) (hf : ∀ k, diag k = e * f k)
    (he : e = ((p ^ r : ℕ) : ℤ) * u_e)
    (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (hr : 1 ≤ r) (ht2 : 2 ≤ t)
    (ht_card : Nat.card (thirdLayerMod h3 e).range = p ^ t)
    (hbudget : letI := derivedThirdQuotCommGroup h3
      p ^ (t + 5 + if Nat.card (endpointPower h3 e) = 1 then 0 else 1) ≤
        Nat.card (powMonoidHom (p ^ r) : (commutator G ⧸ derivedThirdLayer G) →*
          commutator G ⧸ derivedThirdLayer G).ker) :
    FibreBoundWF G h3 W := by
  classical
  have hp : p.Prime := Fact.out
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
  let : CommGroup (commutator G ⧸ derivedThirdLayer G) := derivedThirdQuotCommGroup h3
  let : CommGroup (commutator G ⧸ commutator (commutator G)) :=
    commutatorQuotientCommGroup (commutator G)
  let N := p ^ r
  let D_t := oneDigitThirdLayer h3 e N
  have hNe : ((p ^ r : ℕ) : ℤ) ∣ e := ⟨u_e, he⟩
  have hpe : (p : ℤ) ∣ e :=
    dvd_trans (Int.ofNat_dvd.mpr (dvd_pow_self p (by omega : r ≠ 0))) hNe
  have hpn : ((p * N : ℕ) : ℤ) ∣ W.n := by
    rw [show p * N = p ^ (r + 1) by dsimp [N]; rw [pow_succ']]; exact hn
  have hHA : ∀ x ∈ commutator G, ∀ a ∈ commutator G, ⁅x, a⁆ ∈ endpointPowerAmbient h3 e :=
    fun x hx a ha => by
      have : ⁅x, a⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
        (congrArg Subtype.val (mul_comm (⟨x, hx⟩ : commutator G) ⟨a, ha⟩))
      rw [this]; exact one_mem _
  have htrip : ∀ x ∈ commutator G, ∀ g₁ g₂ : G, ⁅⁅x, g₁⁆, g₂⁆ ∈ endpointPowerAmbient h3 e :=
    fun x hx g₁ g₂ => by
      have hmem : ⁅x, g₁⁆ ∈ thirdLayer (⊤ : Subgroup G) :=
        Subgroup.commutator_mem_commutator hx (Subgroup.mem_top g₁)
      have : ⁅⁅x, g₁⁆, g₂⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
        ((Subgroup.mem_center_iff.mp (h3 hmem) g₂).symm)
      rw [this]; exact one_mem _
  have hHp : ∀ x ∈ commutator G, x ^ p ∈ commutator G := fun _ hx => pow_mem hx p
  have hpow : ∀ x ∈ commutator G, x ^ W.n ∈ commutator G := fun _ hx => zpow_mem hx W.n
  have hcorr : ∀ x ∈ commutator G, ∀ y ∈ commutator G,
      ⁅y, x⁆ ^ choose2 W.n ∈ endpointPowerAmbient h3 e := fun x hx y hy => by
    have : ⁅y, x⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
      (congrArg Subtype.val (mul_comm (⟨y, hy⟩ : commutator G) ⟨x, hx⟩))
    rw [this, one_zpow]; exact one_mem _
  have hHN : ∀ x ∈ commutator G, QuotientGroup.mk' (commutator G) x ∈
      (powMonoidHom N : G ⧸ commutator G →* G ⧸ commutator G).range := fun x hx =>
    ⟨1, by rw [powMonoidHom_apply, one_pow]; exact ((QuotientGroup.eq_one_iff x).mpr hx).symm⟩
  have hDt_P : IsPGroup p D_t := (((hP.to_subgroup _).to_quotient _).to_subgroup _).to_subgroup _
  have hDt_cyc : IsCyclic D_t := by
    have h1 : IsCyclic (thirdLayerMod h3 e).range :=
      isCyclic_of_surjective (thirdLayerMod h3 e).rangeRestrict
        (thirdLayerMod h3 e).rangeRestrict_surjective
    exact isCyclic_of_injective
      ((Subgroup.subgroupOfEquivOfLe (le_sup_right : (thirdLayerMod h3 e).range ≤
        oneDigitSubgroup h3 e N)).toMonoidHom)
      (Subgroup.subgroupOfEquivOfLe _).injective
  obtain ⟨t', ht'_card, ⟨eDt'⟩⟩ := exists_mulEquiv_zmod_pow_of_isCyclic hDt_P hDt_cyc
  have ht_eq : t' = t := Nat.pow_right_injective hp.two_le (show p ^ t' = p ^ t by
    rw [← ht'_card, card_oneDigitThirdLayer, ht_card])
  subst ht_eq
  let liftDt : thirdLayer (⊤ : Subgroup G) →* D_t :=
    ((thirdLayerMod h3 e).codRestrict (oneDigitSubgroup h3 e N)
      (fun d => Subgroup.mem_sup_right
        (show thirdLayerMod h3 e d ∈ (thirdLayerMod h3 e).range from ⟨d, rfl⟩))).codRestrict D_t
      (fun d => (⟨d, rfl⟩ : thirdLayerMod h3 e d ∈ (thirdLayerMod h3 e).range))
  let T : (G ⧸ commutator G) →* (G ⧸ commutator G) →* (G ⧸ commutator G) →*
      Multiplicative (ZMod (p ^ t')) :=
    (MonoidHom.compHom (MonoidHom.compHom (eDt'.toMonoidHom.comp liftDt))).comp (tripleV h3)
  obtain ⟨hself, hjac, hnontriv, hsurj_ker⟩ :=
    tripleV_mod_dt_props hP h3 hcyc (by omega : 1 ≤ t') ht_card hpe eDt'
  let β := bracketAb h3 e (commutator G) hHA htrip hHN
  let linD : List (SympStep hq diag (Nat.card (commutator G))) →
      (commutator G ⧸ commutator (commutator G)) →* (Fin m → G ⧸ commutator G) →* D_t := fun L =>
    MonoidHom.mk' (fun x => (linPart β (movedRow W.b L) x).codRestrict D_t fun w =>
      Subgroup.prod_mem D_t fun j _ =>
        Subgroup.zpow_mem D_t
          (bracketAb_commutator_mem_thirdLayer h3 hHA htrip hHN x (w j)) _)
      fun x₁ x₂ => MonoidHom.ext fun w => Subtype.ext (by
        change linPart β (movedRow W.b L) (x₁ * x₂) w =
          linPart β (movedRow W.b L) x₁ w * linPart β (movedRow W.b L) x₂ w
        rw [map_mul, MonoidHom.mul_apply])
  let c₀ : Fin m → Fin m → Fin m → ℤ := fun r l s => W.c (r.succ, l.succ, s.succ)
  let needK : Bool := decide (Nat.card (endpointPower h3 e) ≠ 1)
  have hdiag_div : ∀ i j : Fin q, i < j →
      ∃ η : ℤ, (Nat.card (commutator G) : ℤ) ∣ diag i * η - diag j := fun i j hij => by
    obtain ⟨η, hη⟩ := hsmith.2.1 i j (le_of_lt hij)
    exact ⟨η, by rw [hη, sub_self]; exact dvd_zero _⟩
  obtain ⟨L, hdens⟩ := card_slicePoly_proportional_ge
    ((hP.to_subgroup (commutator G)).to_quotient (commutator (commutator G)))
    (hP.to_quotient (commutator G))
    hq_pos hdiag_div D_t eDt' (powSliceAb h3 e (commutator G) hHp hpn htrip hpow hcorr)
    (pairPowSub h3 e hNe) (fun v => Subtype.ext (pairPow_self h3 e v)) f ht2 T hself hjac hnontriv
    c₀ linD (fun L => cubicSubMove h3 e N c₀ L)
    (fun L w => cubicSubMove_eq_cubicEval h3 c₀ L eDt' w) needK
  let δ : ℕ := if Nat.card (endpointPower h3 e) = 1 then 0 else 1
  have hδ_eq : (if needK then 1 else 0) = δ := by
    dsimp only [needK, δ]; by_cases h : Nat.card (endpointPower h3 e) = 1 <;> simp [h]
  have hlin_eq : linDToE D_t (linD L) = linPart β (movedRow W.b L) :=
    MonoidHom.ext fun _ => MonoidHom.ext fun _ => rfl
  rw [hδ_eq, hlin_eq] at hdens
  refine fibreBoundWF_of_move_commutator (p := p) h3 hsmith hq_pos he_eq hf hNe hpn L
    (fun v => needK = true → v ∉ kerLast (by omega : 1 ≤ t') T) ?_
    (p ^ (2 * t' + 5 + δ) * D_t.index)
    (Nat.mul_pos (pow_pos hp.pos _) (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)) ?_ hdens
  · by_cases h1 : Nat.card (endpointPower h3 e) = 1
    · exact Or.inl h1
    · exact Or.inr fun v hv => hsurj_ker v (hv (by simp [needK, h1]))
  · rw [card_commutator_eq_oneDigit h3 e N, ht_card]
    have hpow_mul : p ^ (2 * t' + 5 + δ) = p ^ t' * p ^ (t' + 5 + δ) := by
      rw [← pow_add]; congr 1; omega
    calc p ^ (2 * t' + 5 + δ) * D_t.index * Nat.card (endpointPower h3 e)
        = Nat.card (endpointPower h3 e) * p ^ t' * D_t.index * p ^ (t' + 5 + δ) := by
            rw [hpow_mul]; ring
      _ ≤ Nat.card (endpointPower h3 e) * p ^ t' * D_t.index *
            Nat.card (powMonoidHom (p ^ r) : (commutator G ⧸ derivedThirdLayer G) →*
              commutator G ⧸ derivedThirdLayer G).ker :=
          Nat.mul_le_mul_left _ hbudget

/-- **Subcase 1.3b at `t = 2`, `a ∈ {0, 2}` on `H = commutator G`:**
When `∀ y z, tripleV h3 y z y ∈ D ^ p` (so `1 ≤ contentR T`) and `minOrbitPropVal ∈ {0, 2}` and
`p ^ (5 + δ) ≤ |W[p ^ r]|`, `FibreBoundWF G h3 W` holds. -/
theorem fibreBoundWF_of_commutator_t2_a0_or_a2 (hcyc : IsCyclic (thirdLayer (⊤ : Subgroup G)))
    {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {W : WordForm m}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    {e u_e : ℤ} {f : Fin q → ℤ} {r : ℕ}
    (he_eq : e = diag ⟨0, hq_pos⟩) (hf : ∀ k, diag k = e * f k)
    (he : e = ((p ^ r : ℕ) : ℤ) * u_e)
    (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (hr : 1 ≤ r)
    (ht_card : Nat.card (thirdLayerMod h3 e).range = p ^ 2)
    (halt : letI := thirdLayerCommGroup h3
      ∀ y z : G ⧸ commutator G, ∃ d : thirdLayer (⊤ : Subgroup G), d ^ p = tripleV h3 y z y)
    (hbudget : letI := derivedThirdQuotCommGroup h3
      p ^ (5 + if Nat.card (endpointPower h3 e) = 1 then 0 else 1) ≤
        Nat.card (powMonoidHom (p ^ r) : (commutator G ⧸ derivedThirdLayer G) →*
          commutator G ⧸ derivedThirdLayer G).ker)
    (eDt : letI := endpointQuotCommGroup h3 e
      oneDigitThirdLayer h3 e (p ^ r) ≃* Multiplicative (ZMod (p ^ 2)))
    (ha02 : letI := commutatorQuotientCommGroup G
      letI := endpointQuotCommGroup h3 e
      letI := thirdLayerCommGroup h3
      let liftDt : thirdLayer (⊤ : Subgroup G) →* oneDigitThirdLayer h3 e (p ^ r) :=
        ((thirdLayerMod h3 e).codRestrict (oneDigitSubgroup h3 e (p ^ r))
          (fun d => Subgroup.mem_sup_right
            (show thirdLayerMod h3 e d ∈ (thirdLayerMod h3 e).range from ⟨d, rfl⟩))).codRestrict
          (oneDigitThirdLayer h3 e (p ^ r))
          (fun d => (⟨d, rfl⟩ : thirdLayerMod h3 e d ∈ (thirdLayerMod h3 e).range))
      let T : (G ⧸ commutator G) →* (G ⧸ commutator G) →* (G ⧸ commutator G) →*
          Multiplicative (ZMod (p ^ 2)) :=
        (MonoidHom.compHom (MonoidHom.compHom (eDt.toMonoidHom.comp liftDt))).comp (tripleV h3)
      let c₀ : Fin m → Fin m → Fin m → ℤ := fun r l s => W.c (r.succ, l.succ, s.succ)
      minOrbitPropVal T hq diag (Nat.card (commutator G)) c₀ = 0 ∨
        minOrbitPropVal T hq diag (Nat.card (commutator G)) c₀ = 2) :
    FibreBoundWF G h3 W := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
  let : CommGroup (commutator G ⧸ derivedThirdLayer G) := derivedThirdQuotCommGroup h3
  let : CommGroup (commutator G ⧸ commutator (commutator G)) :=
    commutatorQuotientCommGroup (commutator G)
  let N := p ^ r
  let D_t := oneDigitThirdLayer h3 e N
  have hNe : ((p ^ r : ℕ) : ℤ) ∣ e := ⟨u_e, he⟩
  have hpe : (p : ℤ) ∣ e :=
    dvd_trans (Int.ofNat_dvd.mpr (dvd_pow_self p (by omega : r ≠ 0))) hNe
  have hpn : ((p * N : ℕ) : ℤ) ∣ W.n := by
    rw [show p * N = p ^ (r + 1) by dsimp [N]; rw [pow_succ']]; exact hn
  have hHA : ∀ x ∈ commutator G, ∀ a ∈ commutator G, ⁅x, a⁆ ∈ endpointPowerAmbient h3 e :=
    fun x hx a ha => by
      have : ⁅x, a⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
        (congrArg Subtype.val (mul_comm (⟨x, hx⟩ : commutator G) ⟨a, ha⟩))
      rw [this]; exact one_mem _
  have htrip : ∀ x ∈ commutator G, ∀ g₁ g₂ : G, ⁅⁅x, g₁⁆, g₂⁆ ∈ endpointPowerAmbient h3 e :=
    fun x hx g₁ g₂ => by
      have hmem : ⁅x, g₁⁆ ∈ thirdLayer (⊤ : Subgroup G) :=
        Subgroup.commutator_mem_commutator hx (Subgroup.mem_top g₁)
      have : ⁅⁅x, g₁⁆, g₂⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
        ((Subgroup.mem_center_iff.mp (h3 hmem) g₂).symm)
      rw [this]; exact one_mem _
  have hHp : ∀ x ∈ commutator G, x ^ p ∈ commutator G := fun _ hx => pow_mem hx p
  have hpow : ∀ x ∈ commutator G, x ^ W.n ∈ commutator G := fun _ hx => zpow_mem hx W.n
  have hcorr : ∀ x ∈ commutator G, ∀ y ∈ commutator G,
      ⁅y, x⁆ ^ choose2 W.n ∈ endpointPowerAmbient h3 e := fun x hx y hy => by
    have : ⁅y, x⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
      (congrArg Subtype.val (mul_comm (⟨y, hy⟩ : commutator G) ⟨x, hx⟩))
    rw [this, one_zpow]; exact one_mem _
  have hHN : ∀ x ∈ commutator G, QuotientGroup.mk' (commutator G) x ∈
      (powMonoidHom N : G ⧸ commutator G →* G ⧸ commutator G).range := fun x hx =>
    ⟨1, by rw [powMonoidHom_apply, one_pow]; exact ((QuotientGroup.eq_one_iff x).mpr hx).symm⟩
  let liftDt : thirdLayer (⊤ : Subgroup G) →* D_t :=
    ((thirdLayerMod h3 e).codRestrict (oneDigitSubgroup h3 e N)
      (fun d => Subgroup.mem_sup_right
        (show thirdLayerMod h3 e d ∈ (thirdLayerMod h3 e).range from ⟨d, rfl⟩))).codRestrict D_t
      (fun d => (⟨d, rfl⟩ : thirdLayerMod h3 e d ∈ (thirdLayerMod h3 e).range))
  let T : (G ⧸ commutator G) →* (G ⧸ commutator G) →* (G ⧸ commutator G) →*
      Multiplicative (ZMod (p ^ 2)) :=
    (MonoidHom.compHom (MonoidHom.compHom (eDt.toMonoidHom.comp liftDt))).comp (tripleV h3)
  obtain ⟨hself, hjac, hnontriv, hsurj_ker⟩ :=
    tripleV_mod_dt_props hP h3 hcyc (by omega : 1 ≤ 2) ht_card hpe eDt
  have hc1 : 1 ≤ contentR T := by
    have hmem : 1 ∈ (Finset.range (2 + 1)).filter
        (fun k => ∀ x y : G ⧸ commutator G, p ^ k ∣ (rMap T x y).val) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun x y => ?_⟩
      obtain ⟨d, hd⟩ := halt y x
      have hswap : tripleV h3 x y y = (tripleV h3 y x y)⁻¹ := by
        have h1 := tripleV_self h3 (x * y) y
        rw [map_mul (tripleV h3), MonoidHom.mul_apply, MonoidHom.mul_apply,
          map_mul (tripleV h3 x), map_mul (tripleV h3 y),
          MonoidHom.mul_apply, MonoidHom.mul_apply,
          tripleV_self h3, tripleV_self h3, one_mul, mul_one] at h1
        exact eq_inv_of_mul_eq_one_left h1
      have hpow_r : T x y y = (eDt (liftDt d⁻¹)) ^ p := by
        change eDt (liftDt (tripleV h3 x y y)) = _
        rw [hswap, ← hd, ← inv_pow, map_pow liftDt, map_pow eDt]
      have h0 : ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p) (rMap T x y) = 0 := by
        change ZMod.castHom _ (ZMod p) (toAdd (T x y y)) = 0
        rw [hpow_r, toAdd_pow, nsmul_eq_mul, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
      rw [pow_one]
      refine (ZMod.natCast_eq_zero_iff _ _).mp ?_
      rw [← map_natCast (ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p)),
        ZMod.natCast_zmod_val]
      exact h0
    exact Finset.le_max' _ 1 hmem
  let β := bracketAb h3 e (commutator G) hHA htrip hHN
  let linD : List (SympStep hq diag (Nat.card (commutator G))) →
      (commutator G ⧸ commutator (commutator G)) →* (Fin m → G ⧸ commutator G) →* D_t := fun L =>
    MonoidHom.mk' (fun x => (linPart β (movedRow W.b L) x).codRestrict D_t fun w =>
      Subgroup.prod_mem D_t fun j _ =>
        Subgroup.zpow_mem D_t
          (bracketAb_commutator_mem_thirdLayer h3 hHA htrip hHN x (w j)) _)
      fun x₁ x₂ => MonoidHom.ext fun w => Subtype.ext (by
        change linPart β (movedRow W.b L) (x₁ * x₂) w =
          linPart β (movedRow W.b L) x₁ w * linPart β (movedRow W.b L) x₂ w
        rw [map_mul, MonoidHom.mul_apply])
  let c₀ : Fin m → Fin m → Fin m → ℤ := fun r l s => W.c (r.succ, l.succ, s.succ)
  let needK : Bool := decide (Nat.card (endpointPower h3 e) ≠ 1)
  have hdiag_div : ∀ i j : Fin q, i < j →
      ∃ η : ℤ, (Nat.card (commutator G) : ℤ) ∣ diag i * η - diag j := fun i j hij => by
    obtain ⟨η, hη⟩ := hsmith.2.1 i j (le_of_lt hij)
    exact ⟨η, by rw [hη, sub_self]; exact dvd_zero _⟩
  obtain ⟨L, hdens⟩ := card_slicePoly_t2_a0_or_a2_ge
    ((hP.to_subgroup (commutator G)).to_quotient (commutator (commutator G)))
    (hP.to_quotient (commutator G))
    hq_pos hdiag_div D_t eDt (powSliceAb h3 e (commutator G) hHp hpn htrip hpow hcorr)
    (pairPowSub h3 e hNe) (fun v => Subtype.ext (pairPow_self h3 e v)) f T hself hjac hnontriv hc1
    c₀ ha02 linD (fun L => cubicSubMove h3 e N c₀ L)
    (fun L w => cubicSubMove_eq_cubicEval h3 c₀ L eDt w) needK
  let δ : ℕ := if Nat.card (endpointPower h3 e) = 1 then 0 else 1
  have hδ_eq : (if needK then 1 else 0) = δ := by
    dsimp only [needK, δ]; by_cases h : Nat.card (endpointPower h3 e) = 1 <;> simp [h]
  have hlin_eq : linDToE D_t (linD L) = linPart β (movedRow W.b L) :=
    MonoidHom.ext fun _ => MonoidHom.ext fun _ => rfl
  rw [hδ_eq, hlin_eq] at hdens
  refine fibreBoundWF_of_move_commutator (p := p) h3 hsmith hq_pos he_eq hf hNe hpn L
    (fun v => needK = true → v ∉ kerLast (by omega : 1 ≤ 2) T) ?_
    (p ^ (7 + δ) * D_t.index)
    (Nat.mul_pos (pow_pos hp.pos _) (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)) ?_ hdens
  · by_cases h1 : Nat.card (endpointPower h3 e) = 1
    · exact Or.inl h1
    · exact Or.inr fun v hv => hsurj_ker v (hv (by simp [needK, h1]))
  · rw [card_commutator_eq_oneDigit h3 e N, ht_card]
    have hpow_mul : p ^ (7 + δ) = p ^ 2 * p ^ (5 + δ) := by rw [← pow_add]; congr 1; omega
    calc p ^ (7 + δ) * D_t.index * Nat.card (endpointPower h3 e)
        = Nat.card (endpointPower h3 e) * p ^ 2 * D_t.index * p ^ (5 + δ) := by
            rw [hpow_mul]; ring
      _ ≤ Nat.card (endpointPower h3 e) * p ^ 2 * D_t.index *
            Nat.card (powMonoidHom (p ^ r) : (commutator G ⧸ derivedThirdLayer G) →*
              commutator G ⧸ derivedThirdLayer G).ker :=
          Nat.mul_le_mul_left _ hbudget

end GroupProportional

end AmitClass3Rank2
