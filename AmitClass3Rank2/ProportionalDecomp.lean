/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.PolyMap
public import AmitClass3Rank2.SymplecticShear

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 21.1: Proportional decomposition and coordinate polynomials

For an alternating-Jacobi trilinear form `T : V →* V →* V →* Multiplicative (ZMod (p ^ t))`
on a finite abelian `p`-group `V` (`T₁ = T mod p ≠ 0`) and a cubic coefficient tensor
`c : Fin m → Fin m → Fin m → ℤ` with `q` paired blocks (`2 * q ≤ m`) and `m - 2 * q` spare
singletons:

1. `divP` / `divP_add` / `divP_int_mul` / `divP_eq_zero_iff`: exact `p ^ a`-division modulo `p`.
2. `RMap`, `PMap`, `contentR`, `R0`, `P0`, `kerLast`: normalized repeated-slot form `R₀`
   (with `contentR = 0` at `p = 2` and at `rank Γ₁ = 1`), `R₀`-shift identity, avoiding `K`,
   killing the reverse value, and `rank_one_struct` (`T₁ = (γ ∧ ξ) ⊗ γ`).
3. Canonical block decomposition `cubicEval = B0Eval + CremEval` separating `B₀` terms
   `T(u_k, v_k, z)` from canonical 2-block (`R`, `Q₂`) and 3-block (`e₁ T(x,y,z) + e₂ T(y,z,x)`)
   terms, together with `propVal` (`0 ≤ propVal ≤ t`) and proportional evaluation `C0_eval`.
4. `IsPolyMap` instances for `R₀` (degree 3, 2, 1) and normalized 3-block tensors, plus the
   exact coordinate polynomial bridge `exists_coord_polys_of_propVal` feeding
   `QuadraticLift.card_zeros_proportional_loop_ge` in `CyclicComplete.lean`.
-/

public section

namespace AmitClass3Rank2

open Multiplicative MvPolynomial

private theorem evalMod_zero (m : ℕ) {N : ℕ} (z : Fin N → ZMod m) :
    evalMod m z (0 : MvPolynomial (Fin N) ℤ) = 0 := by
  unfold evalMod; simp

private theorem evalMod_one (m : ℕ) {N : ℕ} (z : Fin N → ZMod m) :
    evalMod m z (1 : MvPolynomial (Fin N) ℤ) = 1 := by
  unfold evalMod; simp

private theorem evalMod_pow (m : ℕ) {N : ℕ} (z : Fin N → ZMod m)
    (F : MvPolynomial (Fin N) ℤ) (k : ℕ) :
    evalMod m z (F ^ k) = evalMod m z F ^ k := by
  unfold evalMod; simp

private theorem evalMod_sum {ι : Type*} (s : Finset ι) (m : ℕ) {N : ℕ} (z : Fin N → ZMod m)
    (F : ι → MvPolynomial (Fin N) ℤ) :
    evalMod m z (∑ i ∈ s, F i) = ∑ i ∈ s, evalMod m z (F i) := by
  unfold evalMod; simp [map_sum]

private theorem poly_coeff_add {N : ℕ} (P Q : MvPolynomial (Fin N) ℤ) (d : Fin N →₀ ℕ) :
    (P + Q).coeff d = P.coeff d + Q.coeff d :=
  map_add (MvPolynomial.lcoeff ℤ d) P Q

private theorem poly_coeff_zero {N : ℕ} (d : Fin N →₀ ℕ) :
    (0 : MvPolynomial (Fin N) ℤ).coeff d = 0 :=
  map_zero (MvPolynomial.lcoeff ℤ d)

/-! ### 1. Exact division by `p ^ a` in `ZMod (p ^ t)` -/

section DivPow

variable {p t : ℕ}

/-- Extract the `p ^ a`-digit of `z : ZMod (p ^ t)` modulo `p`. -/
@[expose] def divP (p a : ℕ) {t : ℕ} (z : ZMod (p ^ t)) : ZMod p :=
  ((z.val / p ^ a : ℕ) : ZMod p)

theorem divP_zero (a : ℕ) : divP p a (0 : ZMod (p ^ t)) = 0 := by
  simp [divP]

theorem pow_dvd_add_val [Fact p.Prime] {a : ℕ} (ha : a ≤ t) {z₁ z₂ : ZMod (p ^ t)}
    (h₁ : p ^ a ∣ z₁.val) (h₂ : p ^ a ∣ z₂.val) : p ^ a ∣ (z₁ + z₂).val := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  rw [ZMod.val_add]
  exact (Nat.dvd_mod_iff (pow_dvd_pow p ha)).mpr (dvd_add h₁ h₂)

theorem pow_dvd_neg_val [Fact p.Prime] {a : ℕ} (ha : a ≤ t) {z : ZMod (p ^ t)}
    (h : p ^ a ∣ z.val) : p ^ a ∣ (-z).val := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  by_cases hz : z = 0
  · subst hz; simp
  · rw [ZMod.neg_val, ite_eq_right hz]
    exact Nat.dvd_sub (pow_dvd_pow p ha) h

theorem pow_dvd_nat_mul_val [Fact p.Prime] {a : ℕ} (ha : a ≤ t) (n : ℕ) {z : ZMod (p ^ t)}
    (h : p ^ a ∣ z.val) : p ^ a ∣ ((n : ZMod (p ^ t)) * z).val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    exact pow_dvd_add_val ha ih h

theorem pow_dvd_int_mul_val [Fact p.Prime] {a : ℕ} (ha : a ≤ t) (k : ℤ) {z : ZMod (p ^ t)}
    (h : p ^ a ∣ z.val) : p ^ a ∣ ((k : ZMod (p ^ t)) * z).val := by
  cases k with
  | ofNat n => simpa using pow_dvd_nat_mul_val ha n h
  | negSucc n =>
    rw [Int.cast_negSucc, neg_mul]
    exact pow_dvd_neg_val ha (pow_dvd_nat_mul_val ha (n + 1) h)

theorem divP_add [Fact p.Prime] {a : ℕ} (ha : a < t) {z₁ z₂ : ZMod (p ^ t)}
    (h₁ : p ^ a ∣ z₁.val) (h₂ : p ^ a ∣ z₂.val) :
    divP p a (z₁ + z₂) = divP p a z₁ + divP p a z₂ := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  have hpa_pos : 0 < p ^ a := pow_pos hp.pos a
  have hmod := Nat.div_add_mod (z₁.val + z₂.val) (p ^ t)
  have hpt : p ^ t = p ^ a * p ^ (t - a) := by rw [← pow_add, Nat.add_sub_of_le ha.le]
  have h1 : z₁.val = p ^ a * (z₁.val / p ^ a) := (Nat.mul_div_cancel' h₁).symm
  have h2 : z₂.val = p ^ a * (z₂.val / p ^ a) := (Nat.mul_div_cancel' h₂).symm
  have h12 : p ^ a ∣ (z₁ + z₂).val := pow_dvd_add_val ha.le h₁ h₂
  have h3 : (z₁ + z₂).val = p ^ a * ((z₁ + z₂).val / p ^ a) := (Nat.mul_div_cancel' h12).symm
  have hval : (z₁ + z₂).val = (z₁.val + z₂.val) % p ^ t := ZMod.val_add z₁ z₂
  have heq : p ^ a * ((z₁.val + z₂.val) / p ^ t * p ^ (t - a) + (z₁ + z₂).val / p ^ a) =
      p ^ a * (z₁.val / p ^ a + z₂.val / p ^ a) := by
    calc p ^ a * ((z₁.val + z₂.val) / p ^ t * p ^ (t - a) + (z₁ + z₂).val / p ^ a)
        = (p ^ a * p ^ (t - a)) * ((z₁.val + z₂.val) / p ^ t) +
            p ^ a * ((z₁ + z₂).val / p ^ a) := by ring
      _ = p ^ t * ((z₁.val + z₂.val) / p ^ t) + (z₁.val + z₂.val) % p ^ t := by
            rw [← hpt, ← h3, hval]
      _ = z₁.val + z₂.val := hmod
      _ = p ^ a * (z₁.val / p ^ a) + p ^ a * (z₂.val / p ^ a) := congrArg₂ (· + ·) h1 h2
      _ = p ^ a * (z₁.val / p ^ a + z₂.val / p ^ a) := by ring
  have hnat : (z₁.val + z₂.val) / p ^ t * p ^ (t - a) + (z₁ + z₂).val / p ^ a =
      z₁.val / p ^ a + z₂.val / p ^ a := Nat.eq_of_mul_eq_mul_left hpa_pos heq
  have hcast := congrArg (Nat.cast (R := ZMod p)) hnat
  have hp0 : ((p ^ (t - a) : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_pow, ZMod.natCast_self, zero_pow (by omega)]
  simp only [Nat.cast_add, Nat.cast_mul, hp0, mul_zero, zero_add] at hcast
  exact hcast

theorem divP_neg [Fact p.Prime] {a : ℕ} (ha : a < t) {z : ZMod (p ^ t)} (h : p ^ a ∣ z.val) :
    divP p a (-z) = -divP p a z := by
  have h0 := divP_add ha h (pow_dvd_neg_val ha.le h)
  rw [add_neg_cancel, divP_zero] at h0
  exact eq_neg_of_add_eq_zero_right h0.symm

theorem divP_sub [Fact p.Prime] {a : ℕ} (ha : a < t) {z₁ z₂ : ZMod (p ^ t)}
    (h₁ : p ^ a ∣ z₁.val) (h₂ : p ^ a ∣ z₂.val) :
    divP p a (z₁ - z₂) = divP p a z₁ - divP p a z₂ := by
  rw [sub_eq_add_neg, divP_add ha h₁ (pow_dvd_neg_val ha.le h₂), divP_neg ha h₂, sub_eq_add_neg]

theorem divP_sum [Fact p.Prime] {ι : Type*} (s : Finset ι) {a : ℕ} (ha : a < t)
    (f : ι → ZMod (p ^ t)) (hf : ∀ i ∈ s, p ^ a ∣ (f i).val) :
    p ^ a ∣ (∑ i ∈ s, f i).val ∧ divP p a (∑ i ∈ s, f i) = ∑ i ∈ s, divP p a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [divP_zero]
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨pow_dvd_add_val ha.le h1 h2.1, (divP_add ha h1 h2.1).trans (congrArg _ h2.2)⟩

theorem divP_nat_mul [Fact p.Prime] {a : ℕ} (ha : a < t) (n : ℕ) {z : ZMod (p ^ t)}
    (h : p ^ a ∣ z.val) : divP p a ((n : ZMod (p ^ t)) * z) = (n : ZMod p) * divP p a z := by
  induction n with
  | zero => simp [divP_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, divP_add ha (pow_dvd_nat_mul_val ha.le n h) h, ih,
      Nat.cast_succ, add_mul, one_mul]

theorem divP_int_mul [Fact p.Prime] {a : ℕ} (ha : a < t) (k : ℤ) {z : ZMod (p ^ t)}
    (h : p ^ a ∣ z.val) : divP p a ((k : ZMod (p ^ t)) * z) = (k : ZMod p) * divP p a z := by
  cases k with
  | ofNat n => simpa using divP_nat_mul ha n h
  | negSucc n =>
    rw [Int.cast_negSucc, neg_mul, divP_neg ha (pow_dvd_nat_mul_val ha.le (n + 1) h),
      divP_nat_mul ha (n + 1) h, Int.cast_negSucc, neg_mul]

theorem divP_eq_zero_iff [Fact p.Prime] {a : ℕ} {z : ZMod (p ^ t)} (h : p ^ a ∣ z.val) :
    divP p a z = 0 ↔ p ^ (a + 1) ∣ z.val := by
  have hp : p.Prime := Fact.out
  unfold divP
  rw [ZMod.natCast_eq_zero_iff]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    calc z.val = p ^ a * (z.val / p ^ a) := (Nat.mul_div_cancel' h).symm
      _ = p ^ a * (p * q) := by rw [hq]
      _ = p ^ (a + 1) * q := by rw [pow_succ, mul_assoc]
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hmul : p ^ a * (z.val / p ^ a) = p ^ a * (p * q) := by
      rw [Nat.mul_div_cancel' h, hq, pow_succ, mul_assoc]
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos a) hmul

theorem pow_mul_div_eq [Fact p.Prime] {a : ℕ} {z : ZMod (p ^ t)} (h : p ^ a ∣ z.val) :
    (p : ZMod (p ^ t)) ^ a * ((z.val / p ^ a : ℕ) : ZMod (p ^ t)) = z := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.mul_div_cancel' h, ZMod.natCast_zmod_val]

theorem divP_pow_mul_nat [Fact p.Prime] {a : ℕ} (ha : a < t) (n : ℕ) :
    divP p a ((p : ZMod (p ^ t)) ^ a * (n : ZMod (p ^ t))) = (n : ZMod p) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  have h1 : p ^ a ∣ ((p : ZMod (p ^ t)) ^ a).val := by
    rw [← Nat.cast_pow, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff (pow_dvd_pow p ha.le)).mpr (dvd_refl _)
  have h2 : divP p a ((p : ZMod (p ^ t)) ^ a) = 1 := by
    unfold divP
    rw [← Nat.cast_pow, ZMod.val_natCast,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right hp.one_lt ha), Nat.div_self (pow_pos hp.pos a),
      Nat.cast_one]
  rw [mul_comm, divP_nat_mul ha n h1, h2, mul_one]

theorem divP_pow_mul_int [Fact p.Prime] {a : ℕ} (ha : a < t) (k : ℤ) :
    divP p a ((p : ZMod (p ^ t)) ^ a * (k : ZMod (p ^ t))) = (k : ZMod p) := by
  cases k with
  | ofNat n => simpa using divP_pow_mul_nat ha n
  | negSucc n =>
    have hp : p.Prime := Fact.out
    have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
    have h1 : p ^ a ∣ ((p : ZMod (p ^ t)) ^ a).val := by
      rw [← Nat.cast_pow, ZMod.val_natCast]
      exact (Nat.dvd_mod_iff (pow_dvd_pow p ha.le)).mpr (dvd_refl _)
    rw [Int.cast_negSucc, mul_neg, divP_neg ha (by
      rw [mul_comm]; exact pow_dvd_nat_mul_val ha.le (n + 1) h1),
      divP_pow_mul_nat ha (n + 1), Int.cast_negSucc]

theorem eq_zero_of_pow_t_dvd [Fact p.Prime] {z : ZMod (p ^ t)} (h : p ^ t ∣ z.val) : z = 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  have hlt : z.val < p ^ t := z.val_lt
  have hz : z.val = 0 := Nat.eq_zero_of_dvd_of_lt h hlt
  exact (ZMod.val_eq_zero z).mp hz

/-- Canonical integer inverse of `2` modulo `p ^ t` for odd `p`. -/
@[expose] def inv2Int (p t : ℕ) : ℤ := (((p ^ t + 1) / 2 : ℕ) : ℤ)

theorem two_mul_inv2Int_zmod [Fact p.Prime] (hp2 : p ≠ 2) :
    (2 : ZMod (p ^ t)) * (inv2Int p t : ZMod (p ^ t)) = 1 := by
  have hp : p.Prime := Fact.out
  have hodd : Odd (p ^ t) := (hp.odd_of_ne_two hp2).pow
  obtain ⟨k, hk⟩ := hodd
  have hdiv : (p ^ t + 1) / 2 = k + 1 := by omega
  have hmul : 2 * ((p ^ t + 1) / 2) = p ^ t + 1 := by omega
  unfold inv2Int
  rw [Int.cast_natCast, ← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, hmul, Nat.cast_add,
    ZMod.natCast_self, zero_add, Nat.cast_one]

theorem two_mul_inv2Int_mod_p [Fact p.Prime] (hp2 : p ≠ 2) (ht : 1 ≤ t) :
    (2 : ZMod p) * (inv2Int p t : ZMod p) = 1 := by
  have hp : p.Prime := Fact.out
  have hdvd : p ∣ p ^ t := dvd_pow_self p (by omega)
  have h := congrArg (ZMod.castHom hdvd (ZMod p)) (two_mul_inv2Int_zmod (t := t) hp2)
  simpa only [map_mul, map_ofNat, map_intCast, map_one] using h

end DivPow

/-! ### 2. Abstract alternating-Jacobi trilinear form `T`, `R₀`, and `K = ker Γ₁` -/

section AbstractForm

variable {p t : ℕ} {V : Type*} [CommGroup V]

/-- Additive view of `T : V →* V →* V →* Multiplicative (ZMod (p ^ t))`. -/
@[expose] def tAdd (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (x y z : V) : ZMod (p ^ t) :=
  toAdd (T x y z)

/-- Reduction of `T` modulo `p` (valid when `1 ≤ t`). -/
@[expose] def tMod1 (ht : 1 ≤ t) (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (x y z : V) : ZMod p :=
  ZMod.castHom (dvd_pow_self p (show t ≠ 0 by omega)) (ZMod p) (tAdd T x y z)

/-- Repeated-slot map `R(x, y) = T(x, y, y)`. -/
@[expose] def rMap (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (x y : V) : ZMod (p ^ t) :=
  tAdd T x y y

/-- Polarized repeated-slot map `P(x, u, v) = T(x, u, v) + T(x, v, u)`. -/
@[expose] def pMap (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (x u v : V) : ZMod (p ^ t) :=
  tAdd T x u v + tAdd T x v u

theorem tAdd_one_left (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (y z : V) :
    tAdd T 1 y z = 0 := by simp [tAdd]

theorem tAdd_one_mid (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (x z : V) :
    tAdd T x 1 z = 0 := by simp [tAdd]

theorem tAdd_one_right (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (x y : V) :
    tAdd T x y 1 = 0 := by simp [tAdd]

theorem tAdd_mul_left (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (x₁ x₂ y z : V) :
    tAdd T (x₁ * x₂) y z = tAdd T x₁ y z + tAdd T x₂ y z := by
  simp [tAdd, map_mul]

theorem tAdd_mul_mid (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (x y₁ y₂ z : V) :
    tAdd T x (y₁ * y₂) z = tAdd T x y₁ z + tAdd T x y₂ z := by
  simp [tAdd, map_mul]

theorem tAdd_mul_right (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (x y z₁ z₂ : V) :
    tAdd T x y (z₁ * z₂) = tAdd T x y z₁ + tAdd T x y z₂ := by
  simp [tAdd, map_mul]

theorem tAdd_zpow_left (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (x y z : V) (k : ℤ) :
    tAdd T (x ^ k) y z = (k : ZMod (p ^ t)) * tAdd T x y z := by
  simp [tAdd, map_zpow, zsmul_eq_mul]

theorem tAdd_zpow_mid (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (x y z : V) (k : ℤ) :
    tAdd T x (y ^ k) z = (k : ZMod (p ^ t)) * tAdd T x y z := by
  simp [tAdd, map_zpow, zsmul_eq_mul]

theorem tAdd_zpow_right (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (x y z : V) (k : ℤ) :
    tAdd T x y (z ^ k) = (k : ZMod (p ^ t)) * tAdd T x y z := by
  simp [tAdd, map_zpow, zsmul_eq_mul]

theorem tAdd_self (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hself : ∀ x z, T x x z = 1) (x z : V) : tAdd T x x z = 0 := by
  simp [tAdd, hself]

theorem tAdd_swap (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hself : ∀ x z, T x x z = 1) (x y z : V) : tAdd T y x z = -tAdd T x y z := by
  have h := tAdd_self T hself (x * y) z
  rw [tAdd_mul_left, tAdd_mul_mid, tAdd_mul_mid, tAdd_self T hself, tAdd_self T hself,
    zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

theorem tAdd_jac (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1) (x y z : V) :
    tAdd T x y z + tAdd T y z x + tAdd T z x y = 0 := by
  have h := congrArg toAdd (hjac x y z)
  simpa [tAdd, toAdd_mul] using h

theorem pMap_eq_polar (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (x u v : V) :
    pMap T x u v = rMap T x (u * v) - rMap T x u - rMap T x v := by
  unfold pMap rMap
  rw [tAdd_mul_mid, tAdd_mul_right, tAdd_mul_right]
  ring

theorem rMap_self (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hself : ∀ x z, T x x z = 1) (x : V) : rMap T x x = 0 := tAdd_self T hself x x

theorem rMap_mul_left (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (x₁ x₂ y : V) :
    rMap T (x₁ * x₂) y = rMap T x₁ y + rMap T x₂ y := tAdd_mul_left T x₁ x₂ y y

theorem rMap_zpow_left (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (x y : V) (k : ℤ) :
    rMap T (x ^ k) y = (k : ZMod (p ^ t)) * rMap T x y := tAdd_zpow_left T x y y k

theorem rMap_zpow_right (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (x y : V) (k : ℤ) :
    rMap T x (y ^ k) = (k : ZMod (p ^ t)) ^ 2 * rMap T x y := by
  unfold rMap
  rw [tAdd_zpow_mid, tAdd_zpow_right]
  ring

theorem rMap_shift (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hself : ∀ x z, T x x z = 1) (x y : V) (k : ℤ) :
    rMap T x (y * x ^ k) = rMap T x y - (k : ZMod (p ^ t)) * rMap T y x := by
  unfold rMap
  rw [tAdd_mul_mid, tAdd_mul_right, tAdd_mul_right, tAdd_zpow_mid, tAdd_zpow_right,
    tAdd_zpow_right, tAdd_zpow_mid, tAdd_self T hself, tAdd_self T hself, mul_zero, mul_zero,
    add_zero, add_zero, tAdd_swap T hself y x x]
  ring

theorem rMap_shift_left (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hself : ∀ x z, T x x z = 1) (x y : V) (k : ℤ) :
    rMap T (x * y ^ k) y = rMap T x y := by
  rw [rMap_mul_left, rMap_zpow_left, rMap_self T hself, mul_zero, add_zero]

theorem pMap_self (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (x y : V) :
    pMap T x y y = 2 * rMap T x y := by
  unfold pMap rMap; ring

theorem two_block_split_odd [Fact p.Prime] (hp2 : p ≠ 2)
    (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (μ ν : ℤ) (x u v : V) :
    (μ : ZMod (p ^ t)) * tAdd T x u v + (ν : ZMod (p ^ t)) * tAdd T x v u =
      ((inv2Int p t * (μ + ν) : ℤ) : ZMod (p ^ t)) * pMap T x u v +
      ((inv2Int p t * (ν - μ) : ℤ) : ZMod (p ^ t)) * tAdd T u v x := by
  have hJ : tAdd T u v x = tAdd T x v u - tAdd T x u v := by
    have h1 := tAdd_jac T hjac x u v
    have h2 := tAdd_swap T hself x v u
    linear_combination h1 - h2
  have h2inv := two_mul_inv2Int_zmod (t := t) hp2
  unfold pMap
  rw [hJ]
  push_cast
  have h : (inv2Int p t : ZMod (p ^ t)) * ((μ : ZMod (p ^ t)) + ν) *
        (tAdd T x u v + tAdd T x v u) +
      (inv2Int p t : ZMod (p ^ t)) * ((ν : ZMod (p ^ t)) - μ) *
        (tAdd T x v u - tAdd T x u v) =
      (2 * (inv2Int p t : ZMod (p ^ t))) *
        ((μ : ZMod (p ^ t)) * tAdd T x u v + (ν : ZMod (p ^ t)) * tAdd T x v u) := by ring
  rw [h, h2inv, one_mul]

theorem two_block_split_two (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (μ ν : ℤ) (x u v : V) :
    (μ : ZMod (p ^ t)) * tAdd T x u v + (ν : ZMod (p ^ t)) * tAdd T x v u =
      (((μ + ν : ℤ) : ZMod (p ^ t)) * tAdd T x u v) +
      ((ν : ZMod (p ^ t)) * tAdd T u v x) := by
  have hJ : tAdd T u v x = tAdd T x v u - tAdd T x u v := by
    have h1 := tAdd_jac T hjac x u v
    have h2 := tAdd_swap T hself x v u
    linear_combination h1 - h2
  rw [hJ]
  push_cast
  ring

/-- The kernel `K = ker Γ₁ = {z ∈ V | ∀ x y, T₁(x, y, z) = 0}`. -/
@[expose] def kerLast (ht : 1 ≤ t)
    (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) : Subgroup V where
  carrier := {z : V | ∀ x y : V, tMod1 ht T x y z = 0}
  one_mem' x y := by simp [tMod1, tAdd_one_right]
  mul_mem' {z₁ z₂} h₁ h₂ x y := by
    have h1 : tMod1 ht T x y z₁ = 0 := h₁ x y
    have h2 : tMod1 ht T x y z₂ = 0 := h₂ x y
    change tMod1 ht T x y (z₁ * z₂) = 0
    unfold tMod1 at h1 h2 ⊢
    rw [tAdd_mul_right, map_add, h1, h2, add_zero]
  inv_mem' {z} hz x y := by
    have h1 : tMod1 ht T x y z = 0 := hz x y
    change tMod1 ht T x y z⁻¹ = 0
    unfold tMod1 at h1 ⊢
    have hinv : tAdd T x y z⁻¹ = -tAdd T x y z := by
      have h := tAdd_mul_right T x y z z⁻¹
      rw [mul_inv_cancel, tAdd_one_right] at h
      exact eq_neg_of_add_eq_zero_right h.symm
    rw [hinv, map_neg, h1, neg_zero]

theorem mem_kerLast {ht : 1 ≤ t} {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))} {z : V} :
    z ∈ kerLast ht T ↔ ∀ x y : V, tMod1 ht T x y z = 0 := Iff.rfl

theorem pow_p_mem_kerLast (ht : 1 ≤ t) (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (z : V) :
    z ^ p ∈ kerLast ht T := by
  intro x y
  unfold tMod1
  have h : tAdd T x y (z ^ p) = (p : ZMod (p ^ t)) * tAdd T x y z := by
    simpa [zpow_natCast] using tAdd_zpow_right T x y z (p : ℤ)
  rw [h, map_mul, map_natCast, ZMod.natCast_self, zero_mul]

/-- The `p`-adic content `c ∈ {0, ..., t}` of `R(x, y) = T(x, y, y)`. -/
@[expose] noncomputable def contentR (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) : ℕ := by
  classical
  exact ((Finset.range (t + 1)).filter fun c => ∀ x y : V, p ^ c ∣ (rMap T x y).val).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos t), fun _ _ => by simp⟩⟩

theorem contentR_le (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) : contentR T ≤ t := by
  classical
  have hm := Finset.max'_mem
    ((Finset.range (t + 1)).filter fun c => ∀ x y : V, p ^ c ∣ (rMap T x y).val)
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos t), fun _ _ => by simp⟩⟩
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)

theorem pow_contentR_dvd_rMap (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (x y : V) :
    p ^ contentR T ∣ (rMap T x y).val := by
  classical
  have hm := Finset.max'_mem
    ((Finset.range (t + 1)).filter fun c => ∀ x y : V, p ^ c ∣ (rMap T x y).val)
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos t), fun _ _ => by simp⟩⟩
  exact (Finset.mem_filter.mp hm).2 x y

theorem pow_contentR_dvd_pMap [Fact p.Prime] (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (x u v : V) : p ^ contentR T ∣ (pMap T x u v).val := by
  rw [pMap_eq_polar, sub_eq_add_neg, sub_eq_add_neg]
  exact pow_dvd_add_val (contentR_le T)
    (pow_dvd_add_val (contentR_le T) (pow_contentR_dvd_rMap T x (u * v))
      (pow_dvd_neg_val (contentR_le T) (pow_contentR_dvd_rMap T x u)))
    (pow_dvd_neg_val (contentR_le T) (pow_contentR_dvd_rMap T x v))

theorem exists_not_dvd_rMap_of_contentR_lt (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hc : contentR T < t) :
    ∃ x y : V, ¬ p ^ (contentR T + 1) ∣ (rMap T x y).val := by
  classical
  by_contra h
  push Not at h
  have hmem : contentR T + 1 ∈
      (Finset.range (t + 1)).filter fun c => ∀ x y : V, p ^ c ∣ (rMap T x y).val :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩
  have hle : contentR T + 1 ≤ contentR T := Finset.le_max' _ _ hmem
  omega

/-- Normalized repeated-slot form `R₀ : V → V → ZMod p`. -/
@[expose]
noncomputable def r0Map (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (x y : V) : ZMod p :=
  divP p (contentR T) (rMap T x y)

/-- Normalized polarized repeated-slot form `P₀ : V → V → V → ZMod p`. -/
@[expose]
noncomputable def p0Map (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (x u v : V) : ZMod p :=
  divP p (contentR T) (pMap T x u v)

theorem exists_r0Map_ne_zero [Fact p.Prime] (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hc : contentR T < t) : ∃ x y : V, r0Map T x y ≠ 0 := by
  obtain ⟨x, y, hxy⟩ := exists_not_dvd_rMap_of_contentR_lt T hc
  exact ⟨x, y, fun h0 => hxy ((divP_eq_zero_iff (pow_contentR_dvd_rMap T x y)).mp h0)⟩

theorem r0Map_self (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hself : ∀ x z, T x x z = 1) (x : V) : r0Map T x x = 0 := by
  unfold r0Map; rw [rMap_self T hself, divP_zero]

theorem r0Map_one_left (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (y : V) :
    r0Map T 1 y = 0 := by
  unfold r0Map rMap; rw [tAdd_one_left, divP_zero]

theorem r0Map_one_right (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (x : V) :
    r0Map T x 1 = 0 := by
  unfold r0Map rMap; rw [tAdd_one_mid, divP_zero]

theorem r0Map_mul_left [Fact p.Prime] (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hc : contentR T < t) (x₁ x₂ y : V) :
    r0Map T (x₁ * x₂) y = r0Map T x₁ y + r0Map T x₂ y := by
  unfold r0Map
  rw [rMap_mul_left, divP_add hc (pow_contentR_dvd_rMap T x₁ y) (pow_contentR_dvd_rMap T x₂ y)]

theorem r0Map_zpow_left [Fact p.Prime] (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hc : contentR T < t) (x y : V) (k : ℤ) :
    r0Map T (x ^ k) y = (k : ZMod p) * r0Map T x y := by
  unfold r0Map
  rw [rMap_zpow_left, divP_int_mul hc k (pow_contentR_dvd_rMap T x y)]

theorem r0Map_zpow_right [Fact p.Prime] (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hc : contentR T < t) (x y : V) (k : ℤ) :
    r0Map T x (y ^ k) = (k : ZMod p) ^ 2 * r0Map T x y := by
  unfold r0Map
  have hk2 : ((k : ZMod (p ^ t)) ^ 2) = ((k ^ 2 : ℤ) : ZMod (p ^ t)) := by push_cast; rfl
  rw [rMap_zpow_right, hk2, divP_int_mul hc (k ^ 2) (pow_contentR_dvd_rMap T x y)]
  push_cast; rfl

theorem r0Map_mul_right [Fact p.Prime] (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hc : contentR T < t) (x u v : V) :
    r0Map T x (u * v) = r0Map T x u + r0Map T x v + p0Map T x u v := by
  unfold r0Map p0Map
  have h := pMap_eq_polar T x u v
  have h1 : rMap T x (u * v) = rMap T x u + rMap T x v + pMap T x u v := by linear_combination -h
  rw [h1, divP_add hc (pow_dvd_add_val hc.le (pow_contentR_dvd_rMap T x u)
      (pow_contentR_dvd_rMap T x v)) (pow_contentR_dvd_pMap T x u v),
    divP_add hc (pow_contentR_dvd_rMap T x u) (pow_contentR_dvd_rMap T x v)]

theorem r0Map_shift [Fact p.Prime] (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hself : ∀ x z, T x x z = 1) (hc : contentR T < t) (x y : V) (k : ℤ) :
    r0Map T x (y * x ^ k) = r0Map T x y - (k : ZMod p) * r0Map T y x := by
  unfold r0Map
  rw [rMap_shift T hself x y k,
    divP_sub hc (pow_contentR_dvd_rMap T x y)
      (pow_dvd_int_mul_val hc.le k (pow_contentR_dvd_rMap T y x)),
    divP_int_mul hc k (pow_contentR_dvd_rMap T y x)]

theorem r0Map_shift_left (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hself : ∀ x z, T x x z = 1) (x y : V) (k : ℤ) :
    r0Map T (x * y ^ k) y = r0Map T x y := by
  unfold r0Map; rw [rMap_shift_left T hself x y k]

theorem p0Map_mul_left [Fact p.Prime] (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hc : contentR T < t) (x₁ x₂ u v : V) :
    p0Map T (x₁ * x₂) u v = p0Map T x₁ u v + p0Map T x₂ u v := by
  unfold p0Map
  have h : pMap T (x₁ * x₂) u v = pMap T x₁ u v + pMap T x₂ u v := by
    unfold pMap; rw [tAdd_mul_left, tAdd_mul_left]; ring
  rw [h, divP_add hc (pow_contentR_dvd_pMap T x₁ u v) (pow_contentR_dvd_pMap T x₂ u v)]

theorem p0Map_mul_mid [Fact p.Prime] (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hc : contentR T < t) (x u₁ u₂ v : V) :
    p0Map T x (u₁ * u₂) v = p0Map T x u₁ v + p0Map T x u₂ v := by
  unfold p0Map
  have h : pMap T x (u₁ * u₂) v = pMap T x u₁ v + pMap T x u₂ v := by
    unfold pMap; rw [tAdd_mul_mid, tAdd_mul_right]; ring
  rw [h, divP_add hc (pow_contentR_dvd_pMap T x u₁ v) (pow_contentR_dvd_pMap T x u₂ v)]

theorem p0Map_mul_right [Fact p.Prime] (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hc : contentR T < t) (x u v₁ v₂ : V) :
    p0Map T x u (v₁ * v₂) = p0Map T x u v₁ + p0Map T x u v₂ := by
  unfold p0Map
  have h : pMap T x u (v₁ * v₂) = pMap T x u v₁ + pMap T x u v₂ := by
    unfold pMap; rw [tAdd_mul_right, tAdd_mul_mid]; ring
  rw [h, divP_add hc (pow_contentR_dvd_pMap T x u v₁) (pow_contentR_dvd_pMap T x u v₂)]

theorem p0Map_one_left (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (u v : V) :
    p0Map T 1 u v = 0 := by
  unfold p0Map pMap; rw [tAdd_one_left, tAdd_one_left, add_zero, divP_zero]

theorem p0Map_one_mid (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (x v : V) :
    p0Map T x 1 v = 0 := by
  unfold p0Map pMap; rw [tAdd_one_mid, tAdd_one_right, add_zero, divP_zero]

theorem p0Map_one_right (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (x u : V) :
    p0Map T x u 1 = 0 := by
  unfold p0Map pMap; rw [tAdd_one_right, tAdd_one_mid, add_zero, divP_zero]

theorem p0Map_self [Fact p.Prime] (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hc : contentR T < t) (x y : V) : p0Map T x y y = 2 * r0Map T x y := by
  unfold p0Map r0Map
  rw [pMap_self, show (2 : ZMod (p ^ t)) * rMap T x y = ((2 : ℤ) : ZMod (p ^ t)) * rMap T x y
    by norm_num, divP_int_mul hc 2 (pow_contentR_dvd_rMap T x y)]
  norm_num

/-- At `p = 2`, if `T₁ ≠ 0`, then `contentR T = 0`. -/
theorem contentR_eq_zero_of_two [Fact p.Prime] (hp2 : p = 2) (ht : 1 ≤ t)
    (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0) :
    contentR T = 0 := by
  by_contra hc0
  have h1 : 1 ≤ contentR T := Nat.pos_of_ne_zero hc0
  obtain ⟨u, v, x, huvx⟩ := hnontriv
  have hp_dvd : p ∣ (pMap T x u v).val :=
    dvd_trans (dvd_pow_self p hc0) (pow_contentR_dvd_pMap T x u v)
  have hp_zero :
      ZMod.castHom (dvd_pow_self p (show t ≠ 0 by omega)) (ZMod p) (pMap T x u v) = 0 := by
    have hp : p.Prime := Fact.out
    have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
    rw [← ZMod.natCast_zmod_val (pMap T x u v), map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hp_dvd
  have hJ : tAdd T u v x = tAdd T x v u - tAdd T x u v := by
    have h1 := tAdd_jac T hjac x u v
    have h2 := tAdd_swap T hself x v u
    linear_combination h1 - h2
  have hchar2 : ∀ a : ZMod p, -a = a := by
    subst hp2
    intro a; fin_cases a <;> rfl
  have heq : tMod1 ht T u v x =
      ZMod.castHom (dvd_pow_self p (show t ≠ 0 by omega)) (ZMod p) (pMap T x u v) := by
    unfold tMod1 pMap
    rw [hJ, map_sub, map_add, sub_eq_add_neg, hchar2, add_comm]
  exact huvx (heq.trans hp_zero)

/-- Whenever `contentR T < t` and `T₁ ≠ 0`, there is `y ∉ K` with `R₀(·, y) ≠ 0`. -/
theorem exists_not_mem_kerLast_r0Map_ne [Fact p.Prime] (ht : 1 ≤ t)
    (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0) (hc : contentR T < t) :
    ∃ x y : V, y ∉ kerLast ht T ∧ r0Map T x y ≠ 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨x₀, w₀, hxw⟩ := exists_r0Map_ne_zero T hc
  by_cases hw : w₀ ∈ kerLast ht T
  · by_cases hp2 : p = 2
    · exfalso
      have hc0 : contentR T = 0 := contentR_eq_zero_of_two hp2 ht T hself hjac hnontriv
      have hr : r0Map T x₀ w₀ = tMod1 ht T x₀ w₀ w₀ := by
        have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
        unfold r0Map divP tMod1 rMap
        rw [hc0, pow_zero, Nat.div_one]
        conv_rhs => rw [← ZMod.natCast_zmod_val (tAdd T x₀ w₀ w₀), map_natCast]
      exact hxw (hr.trans (mem_kerLast.mp hw x₀ w₀))
    · obtain ⟨a₀, b₀, v₀, hv₀⟩ := hnontriv
      have hv₀_not : v₀ ∉ kerLast ht T := fun h => hv₀ (mem_kerLast.mp h a₀ b₀)
      have hv_plus : v₀ * w₀ ∉ kerLast ht T := fun h =>
        hv₀_not (by simpa using (kerLast ht T).mul_mem h ((kerLast ht T).inv_mem hw))
      have hv_minus : v₀ * w₀⁻¹ ∉ kerLast ht T := fun h =>
        hv₀_not (by simpa using (kerLast ht T).mul_mem h hw)
      by_cases h0 : r0Map T x₀ v₀ ≠ 0
      · exact ⟨x₀, v₀, hv₀_not, h0⟩
      · by_cases h1 : r0Map T x₀ (v₀ * w₀) ≠ 0
        · exact ⟨x₀, v₀ * w₀, hv_plus, h1⟩
        · by_cases h2 : r0Map T x₀ (v₀ * w₀⁻¹) ≠ 0
          · exact ⟨x₀, v₀ * w₀⁻¹, hv_minus, h2⟩
          · exfalso
            push Not at h0 h1 h2
            have hplus := r0Map_mul_right T hc x₀ v₀ w₀
            have hminus := r0Map_mul_right T hc x₀ v₀ w₀⁻¹
            have hw_inv : r0Map T x₀ w₀⁻¹ = r0Map T x₀ w₀ := by
              have h := r0Map_zpow_right T hc x₀ w₀ (-1)
              simpa using h
            have hp_inv : p0Map T x₀ v₀ w₀⁻¹ = -p0Map T x₀ v₀ w₀ := by
              have h := p0Map_mul_right T hc x₀ v₀ w₀ w₀⁻¹
              rw [mul_inv_cancel, p0Map_one_right] at h
              exact eq_neg_of_add_eq_zero_right h.symm
            rw [h0, h1] at hplus
            rw [h0, h2, hw_inv, hp_inv] at hminus
            have h2r : (2 : ZMod p) * r0Map T x₀ w₀ = 0 := by linear_combination -(hplus + hminus)
            have h2ne : (2 : ZMod p) ≠ 0 := by
              intro h; exact hp2 (Nat.Prime.eq_two_or_odd hp |>.resolve_right fun _ => by
                have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
                have hle := Nat.le_of_dvd (by norm_num) hd
                have h2 := hp.two_le
                omega)
            exact hxw ((mul_eq_zero.mp h2r).resolve_left h2ne)
  · exact ⟨x₀, w₀, hw, hxw⟩

/-- For any `y` with `R₀(·, y) ≠ 0`, pick `x` with `R₀(x, y) ≠ 0` and `R₀(y, x) = 0`. -/
theorem exists_r0Map_kill_rev [Fact p.Prime] (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hself : ∀ x z, T x x z = 1) (hc : contentR T < t) {y : V} (hy : ∃ x : V, r0Map T x y ≠ 0) :
    ∃ x : V, r0Map T x y ≠ 0 ∧ r0Map T y x = 0 := by
  obtain ⟨x₀, hx₀⟩ := hy
  let lam : ZMod p := r0Map T y x₀ * (r0Map T x₀ y)⁻¹
  refine ⟨x₀ * y ^ (lam.val : ℤ), ?_, ?_⟩
  · rw [r0Map_shift_left T hself]; exact hx₀
  · rw [r0Map_shift T hself hc, Int.cast_natCast, ZMod.natCast_zmod_val]
    simp [lam, hx₀]

/-- When `|V / K| ≥ p ^ 2` and `R₀(·, y) ≠ 0`, pick `x ∉ K` with `R₀(x, y) ≠ 0` and
`R₀(y, x) = 0`. -/
theorem exists_r0Map_kill_rev_avoid_K [Fact p.Prime] [Finite V] (ht : 1 ≤ t)
    (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hself : ∀ x z, T x x z = 1) (hc : contentR T < t)
    (hK2 : p ^ 2 ≤ (kerLast ht T).index) {y : V} (hy : ∃ x : V, r0Map T x y ≠ 0) :
    ∃ x : V, x ∉ kerLast ht T ∧ r0Map T x y ≠ 0 ∧ r0Map T y x = 0 := by
  have hp : p.Prime := Fact.out
  let K := kerLast ht T
  change p ^ 2 ≤ K.index at hK2
  let φ : V →* Multiplicative (ZMod p) :=
    { toFun := fun x => ofAdd (r0Map T x y)
      map_one' := by rw [r0Map_one_left, ofAdd_zero]
      map_mul' := fun x₁ x₂ => by rw [r0Map_mul_left T hc, ofAdd_add] }
  let Ky : Subgroup V := K ⊔ Subgroup.zpowers y
  have hKy_lt : Ky ≠ ⊤ := by
    intro htop
    let ψ : Subgroup.zpowers y →* V ⧸ K := (QuotientGroup.mk' K).comp (Subgroup.subtype _)
    have hmk : ∀ g : V, g ∈ K → QuotientGroup.mk' K g = 1 := fun g hg => by
      rw [QuotientGroup.mk'_apply]; exact (QuotientGroup.eq_one_iff g).mpr hg
    have hψ_surj : Function.Surjective ψ := fun q => by
      obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective K q
      have hv : v ∈ Ky := by rw [htop]; exact Subgroup.mem_top v
      obtain ⟨k, hk, z, hz, rfl⟩ := Subgroup.mem_sup.mp hv
      refine ⟨⟨z, hz⟩, ?_⟩
      change QuotientGroup.mk' K z = QuotientGroup.mk' K (k * z)
      rw [map_mul, hmk k hk, one_mul]
    have hcard_le : Nat.card (V ⧸ K) ≤ p := by
      let π : Multiplicative (ZMod p) →* V ⧸ K :=
        { toFun := fun a => QuotientGroup.mk' K (y ^ (toAdd a).val)
          map_one' := by simp
          map_mul' := fun a b => by
            have hmod := Nat.div_add_mod ((toAdd a).val + (toAdd b).val) p
            have hpow : y ^ ((toAdd a).val + (toAdd b).val) =
                (y ^ p) ^ (((toAdd a).val + (toAdd b).val) / p) *
                  y ^ (((toAdd a).val + (toAdd b).val) % p) := by
              rw [← pow_mul, ← pow_add, hmod]
            rw [toAdd_mul, ZMod.val_add, ← map_mul, ← pow_add, hpow, map_mul,
              hmk _ (K.pow_mem (pow_p_mem_kerLast ht T y) _), one_mul] }
      have hπ_surj : Function.Surjective π := fun q => by
        obtain ⟨⟨_, k, rfl⟩, hq⟩ := hψ_surj q
        refine ⟨ofAdd (k : ZMod p), ?_⟩
        change QuotientGroup.mk' K (y ^ (k : ZMod p).val) = q
        rw [← hq]
        change QuotientGroup.mk' K (y ^ (k : ZMod p).val) = QuotientGroup.mk' K (y ^ k)
        have hdvd : (p : ℤ) ∣ k - ((k : ZMod p).val : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
        obtain ⟨d, hd⟩ := hdvd
        have heq : k = ((k : ZMod p).val : ℤ) + (p : ℤ) * d := by linarith
        have hyk : y ^ k = y ^ (k : ZMod p).val * (y ^ p) ^ d := by
          conv_lhs => rw [heq]
          rw [zpow_add, zpow_mul, zpow_natCast, zpow_natCast]
        rw [hyk, map_mul, hmk _ (K.zpow_mem (pow_p_mem_kerLast ht T y) d), mul_one]
      have h1 := Nat.card_le_card_of_surjective π hπ_surj
      simpa [Nat.card_eq_fintype_card, ZMod.card] using h1
    have hidx : K.index = Nat.card (V ⧸ K) := rfl
    have hp2 : p < p ^ 2 := by
      calc p = p * 1 := (mul_one p).symm
        _ < p * p := Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
        _ = p ^ 2 := (sq p).symm
    omega
  obtain ⟨x₁, hx₁⟩ := hy
  obtain ⟨a, ha⟩ : ∃ a : V, a ∉ Ky := by
    by_contra h; push Not at h; exact hKy_lt (eq_top_iff.mpr fun v _ => h v)
  have hex : ∃ x₀ : V, x₀ ∉ Ky ∧ r0Map T x₀ y ≠ 0 := by
    by_cases hfa : r0Map T a y ≠ 0
    · exact ⟨a, ha, hfa⟩
    · push Not at hfa
      by_cases hx₁_ky : x₁ ∈ Ky
      · refine ⟨a * x₁, fun h => ha (by simpa using Ky.mul_mem h (Ky.inv_mem hx₁_ky)), ?_⟩
        rw [r0Map_mul_left T hc, hfa, zero_add]; exact hx₁
      · exact ⟨x₁, hx₁_ky, hx₁⟩
  obtain ⟨x₀, hx₀_ky, hx₀_ne⟩ := hex
  let lam : ZMod p := r0Map T y x₀ * (r0Map T x₀ y)⁻¹
  refine ⟨x₀ * y ^ (lam.val : ℤ), ?_, ?_, ?_⟩
  · intro hmem
    apply hx₀_ky
    have h1 : x₀ * y ^ (lam.val : ℤ) ∈ Ky := Subgroup.mem_sup_left hmem
    have h2 : y ^ (-(lam.val : ℤ)) ∈ Ky :=
      Subgroup.mem_sup_right (Subgroup.zpow_mem _ (Subgroup.mem_zpowers y) _)
    simpa [mul_assoc, ← zpow_add] using Ky.mul_mem h1 h2
  · rw [r0Map_shift_left T hself]; exact hx₀_ne
  · rw [r0Map_shift T hself hc, Int.cast_natCast, ZMod.natCast_zmod_val]
    simp [lam, hx₀_ne]

/-- **Rank-1 `Γ₁` structure (`|V / K| = p`):** `T₁(x, y, z) = (γ(x) ξ(y) - ξ(x) γ(y)) γ(z)`
with `(γ, ξ)` surjective, `contentR T = 0`, and any `p ^ a`-divisible 3-block combination
`e₁ T(x, y, z) + e₂ T(y, z, x)` forces `p ^ a ∣ e₁` and `p ^ a ∣ e₂`. -/
theorem rank_one_struct [Fact p.Prime] [Finite V] (ht : 1 ≤ t)
    (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0)
    (hK1 : (kerLast ht T).index = p) :
    ∃ γ ξ : V →* Multiplicative (ZMod p),
      (∀ z : V, z ∈ kerLast ht T ↔ γ z = 1) ∧
      (Function.Surjective fun v : V => (toAdd (γ v), toAdd (ξ v))) ∧
      (∀ x y z : V, tMod1 ht T x y z =
        (toAdd (γ x) * toAdd (ξ y) - toAdd (ξ x) * toAdd (γ y)) * toAdd (γ z)) ∧
      contentR T = 0 ∧
      (∀ (a : ℕ), a ≤ t → ∀ (e₁ e₂ : ℤ),
        (∀ X Y Z : V, p ^ a ∣ ((e₁ : ZMod (p ^ t)) * tAdd T X Y Z +
          (e₂ : ZMod (p ^ t)) * tAdd T Y Z X).val) →
        ((p ^ a : ℕ) : ℤ) ∣ e₁ ∧ ((p ^ a : ℕ) : ℤ) ∣ e₂) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  let K := kerLast ht T
  have : Fintype (V ⧸ K) := Fintype.ofFinite (V ⧸ K)
  have hQcard : Nat.card (V ⧸ K) = p := hK1
  have hQcyc : IsCyclic (V ⧸ K) := isCyclic_of_prime_card hQcard
  obtain ⟨gQ, hgQ⟩ := hQcyc.exists_generator
  have hgQ_ord : orderOf gQ = p := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgQ, hQcard]
  have hgQ_p : gQ ^ p = 1 := by rw [← hgQ_ord, pow_orderOf_eq_one]
  obtain ⟨v₀, hv₀⟩ := QuotientGroup.mk'_surjective K gQ
  let φQ : Multiplicative (ZMod p) →* V ⧸ K :=
    { toFun := fun a => gQ ^ (toAdd a).val
      map_one' := by simp
      map_mul' := fun a b => by
        have hmod := Nat.div_add_mod ((toAdd a).val + (toAdd b).val) p
        have hpow : gQ ^ ((toAdd a).val + (toAdd b).val) =
            (gQ ^ p) ^ (((toAdd a).val + (toAdd b).val) / p) *
              gQ ^ (((toAdd a).val + (toAdd b).val) % p) := by
          rw [← pow_mul, ← pow_add, hmod]
        rw [toAdd_mul, ZMod.val_add, ← pow_add, hpow, hgQ_p, one_pow, one_mul] }
  have hφQ_surj : Function.Surjective φQ := fun q => by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hgQ q)
    refine ⟨ofAdd (k : ZMod p), ?_⟩
    change gQ ^ (k : ZMod p).val = gQ ^ k
    have hdvd : (p : ℤ) ∣ k - ((k : ZMod p).val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
    obtain ⟨d, hd⟩ := hdvd
    have heq : k = ((k : ZMod p).val : ℤ) + (p : ℤ) * d := by linarith
    have hgk : gQ ^ k = gQ ^ (k : ZMod p).val * (gQ ^ p) ^ d := by
      conv_lhs => rw [heq]
      rw [zpow_add, zpow_mul, zpow_natCast, zpow_natCast]
    rw [hgk, hgQ_p, one_zpow, mul_one]
  have hφQ_bij : Function.Bijective φQ :=
    ⟨(Finite.injective_iff_surjective_of_equiv
      (Fintype.equivOfCardEq (by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hQcard,
          Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]))).mpr hφQ_surj,
     hφQ_surj⟩
  let eQ : Multiplicative (ZMod p) ≃* V ⧸ K := MulEquiv.ofBijective φQ hφQ_bij
  let γ : V →* Multiplicative (ZMod p) := eQ.symm.toMonoidHom.comp (QuotientGroup.mk' K)
  have hγ_ker : ∀ z : V, z ∈ K ↔ γ z = 1 := fun z => by
    change z ∈ K ↔ eQ.symm (QuotientGroup.mk' K z) = 1
    rw [map_eq_one_iff eQ.symm eQ.symm.injective, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  have hγ_v0 : toAdd (γ v₀) = 1 := by
    have h1 : eQ (ofAdd 1) = QuotientGroup.mk' K v₀ := by
      change gQ ^ (1 : ZMod p).val = QuotientGroup.mk' K v₀
      rw [ZMod.val_one, pow_one, hv₀]
    have h2 : γ v₀ = ofAdd 1 := by
      change eQ.symm (QuotientGroup.mk' K v₀) = ofAdd 1
      rw [← h1, MulEquiv.symm_apply_apply]
    rw [h2, toAdd_ofAdd]
  have hdecomp : ∀ x : V, ∃ u ∈ K, x = v₀ ^ (toAdd (γ x)).val * u := fun x => by
    refine ⟨(v₀ ^ (toAdd (γ x)).val)⁻¹ * x, ?_, by simp⟩
    rw [hγ_ker, map_mul, map_inv, map_pow]
    apply toAdd.injective
    rw [toAdd_mul, toAdd_inv, toAdd_pow, toAdd_one, hγ_v0, nsmul_eq_mul, mul_one,
      ZMod.natCast_zmod_val, neg_add_cancel]
  let ξ : V →* Multiplicative (ZMod p) :=
    { toFun := fun y => ofAdd (tMod1 ht T v₀ y v₀)
      map_one' := by unfold tMod1; rw [tAdd_one_mid, map_zero, ofAdd_zero]
      map_mul' := fun y₁ y₂ => by
        unfold tMod1; rw [tAdd_mul_mid, map_add, ofAdd_add] }
  have hξ_v0 : toAdd (ξ v₀) = 0 := by
    change tMod1 ht T v₀ v₀ v₀ = 0
    unfold tMod1; rw [tAdd_self T hself, map_zero]
  have hT1_K : ∀ u₁ u₂ : V, u₁ ∈ K → u₂ ∈ K → tMod1 ht T u₁ u₂ v₀ = 0 := fun u₁ u₂ h1 h2 => by
    have hJ := congrArg (ZMod.castHom (dvd_pow_self p (show t ≠ 0 by omega)) (ZMod p))
      (tAdd_jac T hjac u₁ u₂ v₀)
    simp only [map_add, map_zero] at hJ
    change tMod1 ht T u₁ u₂ v₀ + tMod1 ht T u₂ v₀ u₁ + tMod1 ht T v₀ u₁ u₂ = 0 at hJ
    rw [mem_kerLast.mp h1 u₂ v₀, mem_kerLast.mp h2 v₀ u₁, add_zero, add_zero] at hJ
    exact hJ
  have hT1_eq : ∀ x y z : V, tMod1 ht T x y z =
      (toAdd (γ x) * toAdd (ξ y) - toAdd (ξ x) * toAdd (γ y)) * toAdd (γ z) := by
    intro x y z
    obtain ⟨ux, hux, hx⟩ := hdecomp x
    obtain ⟨uy, huy, hy⟩ := hdecomp y
    obtain ⟨uz, huz, hz⟩ := hdecomp z
    have hT1_pow1 : ∀ (a : V) (n : ℕ) (b c : V),
        tMod1 ht T (a ^ n) b c = (n : ZMod p) * tMod1 ht T a b c := fun a n b c => by
      unfold tMod1
      have h := tAdd_zpow_left T a b c (n : ℤ)
      rw [zpow_natCast] at h
      rw [h, map_mul, map_intCast, Int.cast_natCast]
    have hT1_pow2 : ∀ (a b : V) (n : ℕ) (c : V),
        tMod1 ht T a (b ^ n) c = (n : ZMod p) * tMod1 ht T a b c := fun a b n c => by
      unfold tMod1
      have h := tAdd_zpow_mid T a b c (n : ℤ)
      rw [zpow_natCast] at h
      rw [h, map_mul, map_intCast, Int.cast_natCast]
    have hT1_pow3 : ∀ (a b c : V) (n : ℕ),
        tMod1 ht T a b (c ^ n) = (n : ZMod p) * tMod1 ht T a b c := fun a b c n => by
      unfold tMod1
      have h := tAdd_zpow_right T a b c (n : ℤ)
      rw [zpow_natCast] at h
      rw [h, map_mul, map_intCast, Int.cast_natCast]
    have hT1_mul1 : ∀ a₁ a₂ b c : V,
        tMod1 ht T (a₁ * a₂) b c = tMod1 ht T a₁ b c + tMod1 ht T a₂ b c := fun a₁ a₂ b c => by
      unfold tMod1; rw [tAdd_mul_left, map_add]
    have hT1_mul2 : ∀ a b₁ b₂ c : V,
        tMod1 ht T a (b₁ * b₂) c = tMod1 ht T a b₁ c + tMod1 ht T a b₂ c := fun a b₁ b₂ c => by
      unfold tMod1; rw [tAdd_mul_mid, map_add]
    have hT1_mul3 : ∀ a b c₁ c₂ : V,
        tMod1 ht T a b (c₁ * c₂) = tMod1 ht T a b c₁ + tMod1 ht T a b c₂ := fun a b c₁ c₂ => by
      unfold tMod1; rw [tAdd_mul_right, map_add]
    have hT1_self : ∀ a c : V, tMod1 ht T a a c = 0 := fun a c => by
      unfold tMod1; rw [tAdd_self T hself, map_zero]
    have hT1_swap : ∀ a b c : V, tMod1 ht T b a c = -tMod1 ht T a b c := fun a b c => by
      unfold tMod1; rw [tAdd_swap T hself, map_neg]
    have hξx : toAdd (ξ x) = tMod1 ht T v₀ ux v₀ := by
      conv_lhs => rw [hx]
      rw [map_mul, map_pow, toAdd_mul, toAdd_pow, hξ_v0, nsmul_zero, zero_add]; rfl
    have hξy : toAdd (ξ y) = tMod1 ht T v₀ uy v₀ := by
      conv_lhs => rw [hy]
      rw [map_mul, map_pow, toAdd_mul, toAdd_pow, hξ_v0, nsmul_zero, zero_add]; rfl
    conv_lhs => rw [hx, hy, hz]
    rw [hT1_mul3, mem_kerLast.mp huz, add_zero, hT1_pow3, ZMod.natCast_zmod_val,
      hT1_mul1, hT1_mul2, hT1_mul2, hT1_K ux uy hux huy, add_zero,
      hT1_pow1, hT1_pow2, hT1_self, mul_zero, mul_zero, zero_add,
      hT1_pow1, hT1_pow2, hT1_swap v₀ ux v₀, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ← hξx, ← hξy]
    ring
  have hex_u0 : ∃ u₀ : V, toAdd (γ u₀) = 0 ∧ toAdd (ξ u₀) ≠ 0 := by
    obtain ⟨x, y, z, hxyz⟩ := hnontriv
    rw [hT1_eq] at hxyz
    have hξne : ∃ w : V, toAdd (ξ w) ≠ 0 := by
      by_contra hall; push Not at hall
      rw [hall x, hall y] at hxyz; simp at hxyz
    obtain ⟨w, hw⟩ := hξne
    obtain ⟨u, hu, hwu⟩ := hdecomp w
    refine ⟨u, by rw [(hγ_ker u).mp hu, toAdd_one], ?_⟩
    have hξu : toAdd (ξ w) = toAdd (ξ u) := by
      conv_lhs => rw [hwu]
      rw [map_mul, map_pow, toAdd_mul, toAdd_pow, hξ_v0, nsmul_zero, zero_add]
    rwa [← hξu]
  obtain ⟨u₀, hu₀_γ, hu₀_ξ⟩ := hex_u0
  have hsurj : Function.Surjective fun v : V => (toAdd (γ v), toAdd (ξ v)) := by
    rintro ⟨a, b⟩
    let b' : ZMod p := b * (toAdd (ξ u₀))⁻¹
    refine ⟨v₀ ^ a.val * u₀ ^ b'.val, Prod.ext ?_ ?_⟩
    · dsimp only
      rw [map_mul, map_pow, map_pow, toAdd_mul, toAdd_pow, toAdd_pow, hγ_v0, hu₀_γ,
        nsmul_eq_mul, mul_one, nsmul_zero, add_zero, ZMod.natCast_zmod_val]
    · dsimp only
      rw [map_mul, map_pow, map_pow, toAdd_mul, toAdd_pow, toAdd_pow, hξ_v0, nsmul_zero,
        zero_add, nsmul_eq_mul, ZMod.natCast_zmod_val]
      simp [b', hu₀_ξ]
  have hc0 : contentR T = 0 := by
    by_contra hne
    have hp_dvd : p ∣ (rMap T u₀ v₀).val :=
      dvd_trans (dvd_pow_self p hne) (pow_contentR_dvd_rMap T u₀ v₀)
    have h0 : tMod1 ht T u₀ v₀ v₀ = 0 := by
      unfold tMod1
      change ZMod.castHom _ (ZMod p) (rMap T u₀ v₀) = 0
      rw [← ZMod.natCast_zmod_val (rMap T u₀ v₀), map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hp_dvd
    rw [hT1_eq, hu₀_γ, hγ_v0, hξ_v0] at h0
    have : toAdd (ξ u₀) = 0 := by linear_combination -h0
    exact hu₀_ξ this
  have h3div : ∀ (a : ℕ), a ≤ t → ∀ (e₁ e₂ : ℤ),
      (∀ X Y Z : V, p ^ a ∣ ((e₁ : ZMod (p ^ t)) * tAdd T X Y Z +
        (e₂ : ZMod (p ^ t)) * tAdd T Y Z X).val) →
      ((p ^ a : ℕ) : ℤ) ∣ e₁ ∧ ((p ^ a : ℕ) : ℤ) ∣ e₂ := by
    intro a hat e₁ e₂ hdiv
    have hunit : ∀ z : ZMod (p ^ t),
        ZMod.castHom (dvd_pow_self p (show t ≠ 0 by omega)) (ZMod p) z ≠ 0 →
        ∀ e : ℤ, p ^ a ∣ ((e : ZMod (p ^ t)) * z).val → ((p ^ a : ℕ) : ℤ) ∣ e := by
      intro z hz e he
      have hcop : Nat.Coprime (p ^ a) z.val := by
        refine Nat.Coprime.pow_left a (hp.coprime_iff_not_dvd.mpr fun hd => hz ?_)
        rw [← ZMod.natCast_zmod_val z, map_natCast]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr hd
      have hmod : (p ^ a : ℤ) ∣ e * (z.val : ℤ) := by
        have h1 : ((e * (z.val : ℤ) : ℤ) : ZMod (p ^ a)) = 0 := by
          have h2 : ((e : ZMod (p ^ t)) * z : ZMod (p ^ t)) =
              ((e * (z.val : ℤ) : ℤ) : ZMod (p ^ t)) := by
            push_cast; rw [ZMod.natCast_zmod_val]
          have h3 := congrArg (ZMod.castHom (pow_dvd_pow p hat) (ZMod (p ^ a))) h2
          rw [map_intCast] at h3
          rw [← h3, ← ZMod.natCast_zmod_val ((e : ZMod (p ^ t)) * z), map_natCast]
          exact (ZMod.natCast_eq_zero_iff _ _).mpr he
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ a)).mp h1
      have hcopZ : IsCoprime ((p ^ a : ℕ) : ℤ) (z.val : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
      exact hcopZ.dvd_of_dvd_mul_right hmod
    have hz1 :
        ZMod.castHom (dvd_pow_self p (show t ≠ 0 by omega)) (ZMod p) (tAdd T u₀ v₀ v₀) ≠ 0 := by
      change tMod1 ht T u₀ v₀ v₀ ≠ 0
      rw [hT1_eq, hu₀_γ, hγ_v0, hξ_v0]
      simpa using hu₀_ξ
    have hz2 :
        ZMod.castHom (dvd_pow_self p (show t ≠ 0 by omega)) (ZMod p) (tAdd T v₀ u₀ v₀) ≠ 0 := by
      change tMod1 ht T v₀ u₀ v₀ ≠ 0
      rw [hT1_eq, hu₀_γ, hγ_v0, hξ_v0]
      simpa using hu₀_ξ
    have hd1 := hdiv u₀ v₀ v₀
    rw [tAdd_self T hself v₀ u₀, mul_zero, add_zero] at hd1
    have hd2 := hdiv v₀ v₀ u₀
    rw [tAdd_self T hself v₀ u₀, mul_zero, zero_add] at hd2
    exact ⟨hunit _ hz1 e₁ hd1, hunit _ hz2 e₂ hd2⟩
  exact ⟨γ, ξ, hγ_ker, hsurj, hT1_eq, hc0, h3div⟩

end AbstractForm

/-! ### 3. Block indexing and canonical `B₀ + C_rem` decomposition -/

section BlockDecomp

variable {p t m q : ℕ} {V : Type*} [CommGroup V]

/-- Map a letter index `r : Fin m` to its block index in `Fin (m - q)`:
pairs `0..q-1` occupy `{2k, 2k+1}`, spares `q..m-q-1` occupy `{2q..m-1}`. -/
@[expose] def blockOf (hq : 2 * q ≤ m) (r : Fin m) : Fin (m - q) :=
  if h : r.val < 2 * q then ⟨r.val / 2, by omega⟩ else ⟨r.val - q, by omega⟩

/-- First endpoint index `2k` of paired block `k : Fin q`. -/
@[expose] def pairU (hq : 2 * q ≤ m) (k : Fin q) : Fin m := ⟨2 * k.val, by omega⟩

/-- Second endpoint index `2k + 1` of paired block `k : Fin q`. -/
@[expose] def pairV (hq : 2 * q ≤ m) (k : Fin q) : Fin m := ⟨2 * k.val + 1, by omega⟩

/-- Block index of paired block `k : Fin q`. -/
@[expose] def pairBlk (hq : 2 * q ≤ m) (k : Fin q) : Fin (m - q) := ⟨k.val, by omega⟩

/-- Letter index `2q + s` of spare block `s : Fin (m - 2 * q)`. -/
@[expose] def spareIdx (hq : 2 * q ≤ m) (s : Fin (m - 2 * q)) : Fin m := ⟨2 * q + s.val, by omega⟩

/-- Block index `q + s` of spare block `s : Fin (m - 2 * q)`. -/
@[expose] def spareBlk (hq : 2 * q ≤ m) (s : Fin (m - 2 * q)) : Fin (m - q) := ⟨q + s.val, by omega⟩

theorem blockOf_pairU (hq : 2 * q ≤ m) (k : Fin q) : blockOf hq (pairU hq k) = pairBlk hq k := by
  unfold blockOf pairU pairBlk
  have h : 2 * k.val < 2 * q := by omega
  rw [dite_eq_left h]; exact Fin.ext (by dsimp; omega)

theorem blockOf_pairV (hq : 2 * q ≤ m) (k : Fin q) : blockOf hq (pairV hq k) = pairBlk hq k := by
  unfold blockOf pairV pairBlk
  have h : 2 * k.val + 1 < 2 * q := by omega
  rw [dite_eq_left h]; exact Fin.ext (by dsimp; omega)

theorem blockOf_spareIdx (hq : 2 * q ≤ m) (s : Fin (m - 2 * q)) :
    blockOf hq (spareIdx hq s) = spareBlk hq s := by
  unfold blockOf spareIdx spareBlk
  have h : ¬ (2 * q + s.val < 2 * q) := by omega
  rw [dite_eq_right h]; exact Fin.ext (by dsimp; omega)

theorem pairU_ne_pairV (hq : 2 * q ≤ m) (k : Fin q) : pairU hq k ≠ pairV hq k := fun h => by
  have := congrArg Fin.val h; dsimp [pairU, pairV] at this; omega

theorem eq_pairU_or_pairV_of_blockOf_eq (hq : 2 * q ≤ m) {r : Fin m} {k : Fin q}
    (h : blockOf hq r = pairBlk hq k) : r = pairU hq k ∨ r = pairV hq k := by
  unfold blockOf pairBlk at h
  by_cases hr : r.val < 2 * q
  · rw [dite_eq_left hr] at h
    have hv : r.val / 2 = k.val := congrArg Fin.val h
    by_cases hmod : r.val % 2 = 0
    · exact Or.inl (Fin.ext (by dsimp [pairU]; omega))
    · exact Or.inr (Fin.ext (by dsimp [pairV]; omega))
  · rw [dite_eq_right hr] at h
    have hv : r.val - q = k.val := congrArg Fin.val h
    omega

theorem eq_spareIdx_of_blockOf_eq (hq : 2 * q ≤ m) {r : Fin m} {s : Fin (m - 2 * q)}
    (h : blockOf hq r = spareBlk hq s) : r = spareIdx hq s := by
  unfold blockOf spareBlk at h
  by_cases hr : r.val < 2 * q
  · rw [dite_eq_left hr] at h
    have hv : r.val / 2 = q + s.val := congrArg Fin.val h
    omega
  · rw [dite_eq_right hr] at h
    have hv : r.val - q = q + s.val := congrArg Fin.val h
    exact Fin.ext (by dsimp [spareIdx]; omega)

/-- Total cubic evaluation `∑_{r, l, s} c r l s • T(w r, w l, w s)` in `ZMod (p ^ t)`. -/
@[expose] def cubicEval (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (c : Fin m → Fin m → Fin m → ℤ) (w : Fin m → V) : ZMod (p ^ t) :=
  ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m, (c r l s : ZMod (p ^ t)) * tAdd T (w r) (w l) (w s)

/-- Matrix pullback of cubic coefficients: `cubicEval T (transCoeff M c) v` equals
`cubicEval T c (matActV M v)`. -/
@[expose] def transCoeff (M : Matrix (Fin m) (Fin m) ℤ) (c : Fin m → Fin m → Fin m → ℤ)
    (i j k : Fin m) : ℤ :=
  ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m, c r l s * M r i * M l j * M s k

private theorem sum_comm_3_3 {R : Type*} [AddCommMonoid R] {m : ℕ}
    (f : Fin m → Fin m → Fin m → Fin m → Fin m → Fin m → R) :
    (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
      f r l s i j k) =
    ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m, ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
      f r l s i j k := by
  have h1 : ∀ (g : Fin m → Fin m → Fin m → Fin m → R),
      (∑ a : Fin m, ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m, g r l s a) =
      ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m, ∑ a : Fin m, g r l s a := fun g => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
  calc (∑ i, ∑ j, ∑ k, ∑ r, ∑ l, ∑ s, f r l s i j k)
      = ∑ i, ∑ j, ∑ r, ∑ l, ∑ s, ∑ k, f r l s i j k :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          h1 fun r l s k => f r l s i j k
    _ = ∑ i, ∑ r, ∑ l, ∑ s, ∑ j, ∑ k, f r l s i j k :=
        Finset.sum_congr rfl fun i _ => h1 fun r l s j => ∑ k, f r l s i j k
    _ = ∑ r, ∑ l, ∑ s, ∑ i, ∑ j, ∑ k, f r l s i j k :=
        h1 fun r l s i => ∑ j, ∑ k, f r l s i j k

theorem cubicEval_transCoeff (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (M : Matrix (Fin m) (Fin m) ℤ) (c : Fin m → Fin m → Fin m → ℤ) (v : Fin m → V) :
    cubicEval T (transCoeff M c) v = cubicEval T c (matActV M v) := by
  have ht_prod1 : ∀ (f : Fin m → V) (y z : V),
      tAdd T (∏ i : Fin m, f i) y z = ∑ i : Fin m, tAdd T (f i) y z := fun f y z => by
    simp [tAdd, map_prod]
  have ht_prod2 : ∀ (x : V) (f : Fin m → V) (z : V),
      tAdd T x (∏ j : Fin m, f j) z = ∑ j : Fin m, tAdd T x (f j) z := fun x f z => by
    simp [tAdd, map_prod]
  have ht_prod3 : ∀ (x y : V) (f : Fin m → V),
      tAdd T x y (∏ k : Fin m, f k) = ∑ k : Fin m, tAdd T x y (f k) := fun x y f => by
    simp [tAdd, map_prod]
  have hexp : ∀ r l s : Fin m,
      (c r l s : ZMod (p ^ t)) * tAdd T (matActV M v r) (matActV M v l) (matActV M v s) =
      ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
        ((c r l s * M r i * M l j * M s k : ℤ) : ZMod (p ^ t)) * tAdd T (v i) (v j) (v k) := by
    intro r l s
    change (c r l s : ZMod (p ^ t)) *
        tAdd T (∏ i, v i ^ M r i) (∏ j, v j ^ M l j) (∏ k, v k ^ M s k) = _
    rw [ht_prod1]
    simp_rw [ht_prod2, ht_prod3, tAdd_zpow_left, tAdd_zpow_mid, tAdd_zpow_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    push_cast; ring
  unfold cubicEval
  simp_rw [hexp]
  trans ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
      ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
        ((c r l s * M r i * M l j * M s k : ℤ) : ZMod (p ^ t)) * tAdd T (v i) (v j) (v k)
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    unfold transCoeff
    push_cast
    simp only [Finset.sum_mul]
  · exact sum_comm_3_3 fun r l s i j k =>
      ((c r l s * M r i * M l j * M s k : ℤ) : ZMod (p ^ t)) * tAdd T (v i) (v j) (v k)

theorem transCoeff_mul (M₁ M₂ : Matrix (Fin m) (Fin m) ℤ) (c : Fin m → Fin m → Fin m → ℤ) :
    transCoeff (M₁ * M₂) c = transCoeff M₂ (transCoeff M₁ c) := by
  funext i j k
  unfold transCoeff
  have h1 : ∀ r l s : Fin m,
      c r l s * (M₁ * M₂) r i * (M₁ * M₂) l j * (M₁ * M₂) s k =
      ∑ a : Fin m, ∑ b : Fin m, ∑ d : Fin m,
        (c r l s * M₁ r a * M₁ l b * M₁ s d) * M₂ a i * M₂ b j * M₂ d k := fun r l s => by
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun d _ => by ring
  simp_rw [h1]
  have h2 : ∀ a b d : Fin m,
      (∑ r, ∑ l, ∑ s, c r l s * M₁ r a * M₁ l b * M₁ s d) * M₂ a i * M₂ b j * M₂ d k =
      ∑ r, ∑ l, ∑ s, (c r l s * M₁ r a * M₁ l b * M₁ s d) * M₂ a i * M₂ b j * M₂ d k := by
    intro a b d
    simp only [Finset.sum_mul]
  simp_rw [h2]
  exact (sum_comm_3_3 fun r l s a b d =>
    (c r l s * M₁ r a * M₁ l b * M₁ s d) * M₂ a i * M₂ b j * M₂ d k).symm

/-- Skew-combined 2-block coefficient `d₂(r, l, s) = c r l s - c l r s`. -/
@[expose] def d2Coeff (c : Fin m → Fin m → Fin m → ℤ) (r l s : Fin m) : ℤ :=
  c r l s - c l r s

/-- Combined mixed 2-block coefficient `(μ + ν)` for letter `r` and paired block `j`. -/
@[expose] def d2Mix (hq : 2 * q ≤ m) (c : Fin m → Fin m → Fin m → ℤ) (r : Fin m) (j : Fin q) : ℤ :=
  d2Coeff c r (pairU hq j) (pairV hq j) + d2Coeff c r (pairV hq j) (pairU hq j)

/-- Combined `B₀` coefficient for pair `k` and third letter `r`. -/
@[expose] def b0Coeff (p t : ℕ) (hq : 2 * q ≤ m) (c : Fin m → Fin m → Fin m → ℤ)
    (k : Fin q) (r : Fin m) : ℤ :=
  (c (pairU hq k) (pairV hq k) r - c (pairV hq k) (pairU hq k) r) +
  if blockOf hq r ≠ pairBlk hq k then
    if p = 2 then d2Coeff c r (pairV hq k) (pairU hq k)
    else inv2Int p t * (d2Coeff c r (pairV hq k) (pairU hq k) -
      d2Coeff c r (pairU hq k) (pairV hq k))
  else 0

/-- Canonical 3-block first coefficient `e₁(x, y, z)`. -/
@[expose] def e1Coeff (c : Fin m → Fin m → Fin m → ℤ) (x y z : Fin m) : ℤ :=
  c x y z - c y x z - c z x y + c x z y

/-- Canonical 3-block second coefficient `e₂(x, y, z)`. -/
@[expose] def e2Coeff (c : Fin m → Fin m → Fin m → ℤ) (x y z : Fin m) : ℤ :=
  c y z x - c z y x - c z x y + c x z y

/-- The `B₀` part of `cubicEval`, a sum of `T(u_k, v_k, w r)` terms. -/
@[expose] def b0Eval (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (hq : 2 * q ≤ m)
    (c : Fin m → Fin m → Fin m → ℤ) (w : Fin m → V) : ZMod (p ^ t) :=
  ∑ k : Fin q, ∑ r : Fin m,
    (b0Coeff p t hq c k r : ZMod (p ^ t)) * tAdd T (w (pairU hq k)) (w (pairV hq k)) (w r)

/-- The 2-block `R` part of `C_rem`. -/
@[expose] def crem2R (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (hq : 2 * q ≤ m)
    (c : Fin m → Fin m → Fin m → ℤ) (w : Fin m → V) : ZMod (p ^ t) :=
  ∑ r : Fin m, ∑ s : Fin m,
    if blockOf hq r ≠ blockOf hq s then
      (d2Coeff c r s s : ZMod (p ^ t)) * rMap T (w r) (w s)
    else 0

/-- The 2-block mixed part of `C_rem` (`Q₂ = T` at `p = 2`, `inv2 * P` at odd `p`). -/
@[expose] def crem2Mix (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (hq : 2 * q ≤ m)
    (c : Fin m → Fin m → Fin m → ℤ) (w : Fin m → V) : ZMod (p ^ t) :=
  ∑ r : Fin m, ∑ j : Fin q,
    if blockOf hq r ≠ pairBlk hq j then
      if p = 2 then
        (d2Mix hq c r j : ZMod (p ^ t)) * tAdd T (w r) (w (pairU hq j)) (w (pairV hq j))
      else
        ((inv2Int p t * d2Mix hq c r j : ℤ) : ZMod (p ^ t)) *
          pMap T (w r) (w (pairU hq j)) (w (pairV hq j))
    else 0

/-- The 3-block part of `C_rem`. -/
@[expose] def crem3 (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (hq : 2 * q ≤ m)
    (c : Fin m → Fin m → Fin m → ℤ) (w : Fin m → V) : ZMod (p ^ t) :=
  ∑ x : Fin m, ∑ y : Fin m, ∑ z : Fin m,
    if blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z then
      (e1Coeff c x y z : ZMod (p ^ t)) * tAdd T (w x) (w y) (w z) +
      (e2Coeff c x y z : ZMod (p ^ t)) * tAdd T (w y) (w z) (w x)
    else 0

/-- The full `C_rem` remainder outside `B₀`. -/
@[expose] def cremEval (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (hq : 2 * q ≤ m)
    (c : Fin m → Fin m → Fin m → ℤ) (w : Fin m → V) : ZMod (p ^ t) :=
  crem2R T hq c w + crem2Mix T hq c w + crem3 T hq c w

/-- Exact canonical decomposition `cubicEval = b0Eval + cremEval` for every `w : Fin m → V`. -/
theorem cubicEval_eq_b0Eval_add_cremEval [Fact p.Prime]
    (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hq : 2 * q ≤ m) (c : Fin m → Fin m → Fin m → ℤ) (w : Fin m → V) :
    cubicEval T c w = b0Eval T hq c w + cremEval T hq c w := by
  classical
  let f : Fin m → Fin m → Fin m → ZMod (p ^ t) := fun r l s =>
    (c r l s : ZMod (p ^ t)) * tAdd T (w r) (w l) (w s)
  have hsplit_pt : ∀ r l s : Fin m,
      f r l s =
      (if blockOf hq r = blockOf hq l then f r l s else 0) +
      (if blockOf hq r ≠ blockOf hq l ∧ blockOf hq l = blockOf hq s then f r l s else 0) +
      (if blockOf hq r ≠ blockOf hq l ∧ blockOf hq r = blockOf hq s then f r l s else 0) +
      (if blockOf hq r ≠ blockOf hq l ∧ blockOf hq r ≠ blockOf hq s ∧
          blockOf hq l ≠ blockOf hq s then f r l s else 0) := fun r l s => by
    by_cases hrl : blockOf hq r = blockOf hq l
    · simp [hrl]
    · by_cases hls : blockOf hq l = blockOf hq s
      · have hrs : blockOf hq r ≠ blockOf hq s := fun h => hrl (h.trans hls.symm)
        simp [hls, hrs]
      · by_cases hrs : blockOf hq r = blockOf hq s
        · simp [hls, Ne.symm hls, hrs]
        · simp [hrl, hls, hrs]
  have hS1 : (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
        if blockOf hq r = blockOf hq l then f r l s else 0) =
      ∑ k : Fin q, ∑ s : Fin m,
        ((c (pairU hq k) (pairV hq k) s - c (pairV hq k) (pairU hq k) s : ℤ) : ZMod (p ^ t)) *
          tAdd T (w (pairU hq k)) (w (pairV hq k)) (w s) := by
    have hswap_sum : (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
          if blockOf hq r = blockOf hq l then f r l s else 0) =
        ∑ s : Fin m, ∑ r : Fin m, ∑ l : Fin m,
          if blockOf hq r = blockOf hq l then f r l s else 0 := by
      trans ∑ r : Fin m, ∑ s : Fin m, ∑ l : Fin m,
          if blockOf hq r = blockOf hq l then f r l s else 0
      · exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [hswap_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hr_sum : ∀ r : Fin m, (∑ l : Fin m, if blockOf hq r = blockOf hq l then f r l s else 0) =
        if hr : r.val < 2 * q then
          let k : Fin q := ⟨r.val / 2, by omega⟩
          if r.val % 2 = 0 then f (pairU hq k) (pairV hq k) s
          else f (pairV hq k) (pairU hq k) s
        else 0 := fun r => by
      by_cases hr : r.val < 2 * q
      · rw [dite_eq_left hr]
        let k : Fin q := ⟨r.val / 2, by omega⟩
        have hblk : blockOf hq r = pairBlk hq k := by
          unfold blockOf pairBlk; rw [dite_eq_left hr]
        have hpair : ∀ l : Fin m, blockOf hq r = blockOf hq l ↔ l = pairU hq k ∨ l = pairV hq k :=
          fun l => ⟨fun h => eq_pairU_or_pairV_of_blockOf_eq hq (h.symm.trans hblk),
            fun h => by
              rcases h with rfl | rfl
              · rw [hblk, blockOf_pairU]
              · rw [hblk, blockOf_pairV]⟩
        rw [Finset.sum_eq_add (pairU hq k) (pairV hq k) (pairU_ne_pairV hq k)]
        · rw [ite_eq_left ((hpair _).mpr (Or.inl rfl)), ite_eq_left ((hpair _).mpr (Or.inr rfl))]
          change f r (pairU hq k) s + f r (pairV hq k) s =
            if r.val % 2 = 0 then f (pairU hq k) (pairV hq k) s
            else f (pairV hq k) (pairU hq k) s
          by_cases hmod : r.val % 2 = 0
          · have hru : r = pairU hq k := Fin.ext (by dsimp [pairU, k]; omega)
            rw [ite_eq_left hmod, hru]
            simp [f, tAdd_self T hself]
          · have hrv : r = pairV hq k := Fin.ext (by dsimp [pairV, k]; omega)
            rw [ite_eq_right hmod, hrv]
            simp [f, tAdd_self T hself]
        · intro l _ hl
          exact ite_eq_right fun h => by
            rcases (hpair l).mp h with rfl | rfl
            · exact hl.1 rfl
            · exact hl.2 rfl
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dite_eq_right hr]
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases hrl : blockOf hq r = blockOf hq l
        · have heq : r = l := by
            let sp : Fin (m - 2 * q) := ⟨r.val - 2 * q, by omega⟩
            have h1 : blockOf hq r = spareBlk hq sp := by
              unfold blockOf spareBlk; rw [dite_eq_right hr]; exact Fin.ext (by dsimp [sp]; omega)
            have h2 := eq_spareIdx_of_blockOf_eq hq (hrl.symm.trans h1)
            have h3 := eq_spareIdx_of_blockOf_eq hq h1
            rw [h2, h3]
          subst heq
          rw [ite_eq_left rfl]; simp [f, tAdd_self T hself]
        · rw [ite_eq_right hrl]
    simp_rw [hr_sum]
    let S_ev : Finset (Fin m) := Finset.univ.image (pairU hq)
    let S_od : Finset (Fin m) := Finset.univ.image (pairV hq)
    have hdisj : Disjoint S_ev S_od := Finset.disjoint_left.mpr fun r h1 h2 => by
      obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨k₂, _, h⟩ := Finset.mem_image.mp h2
      have := congrArg Fin.val h; dsimp [pairU, pairV] at this; omega
    rw [← Finset.sum_subset (Finset.subset_univ (S_ev ∪ S_od))]
    · rw [Finset.sum_union hdisj,
        Finset.sum_image (fun k₁ _ k₂ _ h => Fin.ext (by
          have := congrArg Fin.val h; dsimp [pairU] at this; omega)),
        Finset.sum_image (fun k₁ _ k₂ _ h => Fin.ext (by
          have := congrArg Fin.val h; dsimp [pairV] at this; omega)),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hu1 : (pairU hq k).val < 2 * q := by dsimp [pairU]; omega
      have hu2 : (pairU hq k).val % 2 = 0 := by dsimp [pairU]; omega
      have hv1 : (pairV hq k).val < 2 * q := by dsimp [pairV]; omega
      have hv2 : ¬ (pairV hq k).val % 2 = 0 := by dsimp [pairV]; omega
      rw [dite_eq_left hu1, dite_eq_left hv1]
      have hk1 : (⟨(pairU hq k).val / 2, by omega⟩ : Fin q) = k := Fin.ext (by dsimp [pairU]; omega)
      have hk2 : (⟨(pairV hq k).val / 2, by omega⟩ : Fin q) = k := Fin.ext (by dsimp [pairV]; omega)
      rw [hk1, hk2, ite_eq_left hu2, ite_eq_right hv2]
      dsimp only [f]
      rw [tAdd_swap T hself (w (pairU hq k)) (w (pairV hq k)) (w s)]
      push_cast; ring
    · intro r _ hnot
      by_cases hr : r.val < 2 * q
      · exfalso
        let k : Fin q := ⟨r.val / 2, by omega⟩
        by_cases hmod : r.val % 2 = 0
        · exact hnot (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _,
            Fin.ext (by dsimp [pairU, k]; omega)⟩))
        · exact hnot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _,
            Fin.ext (by dsimp [pairV, k]; omega)⟩))
      · exact dite_eq_right hr
  have hS2 : (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
        if blockOf hq r ≠ blockOf hq l ∧ blockOf hq l = blockOf hq s then f r l s else 0) +
      (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
        if blockOf hq r ≠ blockOf hq l ∧ blockOf hq r = blockOf hq s then f r l s else 0) =
      crem2R T hq c w + crem2Mix T hq c w +
      ∑ k : Fin q, ∑ r : Fin m,
        (if blockOf hq r ≠ pairBlk hq k then
          if p = 2 then (d2Coeff c r (pairV hq k) (pairU hq k) : ZMod (p ^ t))
          else ((inv2Int p t * (d2Coeff c r (pairV hq k) (pairU hq k) -
            d2Coeff c r (pairU hq k) (pairV hq k)) : ℤ) : ZMod (p ^ t))
        else 0) * tAdd T (w (pairU hq k)) (w (pairV hq k)) (w r) := by
    have hS2b : (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
          if blockOf hq r ≠ blockOf hq l ∧ blockOf hq r = blockOf hq s then f r l s else 0) =
        ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
          if blockOf hq r ≠ blockOf hq l ∧ blockOf hq l = blockOf hq s then
            -(c l r s : ZMod (p ^ t)) * tAdd T (w r) (w l) (w s)
          else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun s _ => ?_
      by_cases h1 : blockOf hq l ≠ blockOf hq r ∧ blockOf hq l = blockOf hq s
      · have h2 : blockOf hq r ≠ blockOf hq l ∧ blockOf hq l = blockOf hq s :=
          ⟨h1.1.symm, h1.2⟩
        rw [ite_eq_left h1, ite_eq_left h2]
        dsimp only [f]
        rw [tAdd_swap T hself (w r) (w l) (w s)]; ring
      · have h2 : ¬ (blockOf hq r ≠ blockOf hq l ∧ blockOf hq l = blockOf hq s) :=
          fun h => h1 ⟨h.1.symm, h.2⟩
        rw [ite_eq_right h1, ite_eq_right h2]
    rw [hS2b]
    have hcomb : (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
          if blockOf hq r ≠ blockOf hq l ∧ blockOf hq l = blockOf hq s then f r l s else 0) +
        (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
          if blockOf hq r ≠ blockOf hq l ∧ blockOf hq l = blockOf hq s then
            -(c l r s : ZMod (p ^ t)) * tAdd T (w r) (w l) (w s) else 0) =
        ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
          if blockOf hq r ≠ blockOf hq l ∧ blockOf hq l = blockOf hq s then
            (d2Coeff c r l s : ZMod (p ^ t)) * tAdd T (w r) (w l) (w s) else 0 := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun s _ => ?_
      by_cases h : blockOf hq r ≠ blockOf hq l ∧ blockOf hq l = blockOf hq s
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]; dsimp only [f, d2Coeff]; push_cast; ring
      · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, add_zero]
    rw [hcomb]
    -- Split `l = s` (goes to `crem2R`) vs `l ≠ s` (paired block `j`, splits via Jacobi into
    -- `crem2Mix` + `B₀`).
    have hsplit_ls : ∀ r l s : Fin m,
        (if blockOf hq r ≠ blockOf hq l ∧ blockOf hq l = blockOf hq s then
          (d2Coeff c r l s : ZMod (p ^ t)) * tAdd T (w r) (w l) (w s) else 0) =
        (if blockOf hq r ≠ blockOf hq s ∧ l = s then
          (d2Coeff c r s s : ZMod (p ^ t)) * rMap T (w r) (w s) else 0) +
        (if blockOf hq r ≠ blockOf hq l ∧ blockOf hq l = blockOf hq s ∧ l ≠ s then
          (d2Coeff c r l s : ZMod (p ^ t)) * tAdd T (w r) (w l) (w s) else 0) := fun r l s => by
      by_cases hls : l = s
      · subst hls; by_cases h : blockOf hq r ≠ blockOf hq l <;> simp [h, rMap]
      · by_cases h : blockOf hq r ≠ blockOf hq l ∧ blockOf hq l = blockOf hq s <;>
          simp [h, hls]
    simp_rw [hsplit_ls, Finset.sum_add_distrib]
    have hdiag : (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
          if blockOf hq r ≠ blockOf hq s ∧ l = s then
            (d2Coeff c r s s : ZMod (p ^ t)) * rMap T (w r) (w s) else 0) = crem2R T hq c w := by
      unfold crem2R
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single s]
      · simp
      · intro l _ hl; simp [hl]
      · intro h; exact absurd (Finset.mem_univ s) h
    rw [hdiag, add_assoc]
    congr 1
    -- Now handle the `l ≠ s, blockOf l = blockOf s` sum for each `r`.
    have hB0_swap : (∑ k : Fin q, ∑ r : Fin m,
          (if blockOf hq r ≠ pairBlk hq k then
            if p = 2 then (d2Coeff c r (pairV hq k) (pairU hq k) : ZMod (p ^ t))
            else ((inv2Int p t * (d2Coeff c r (pairV hq k) (pairU hq k) -
              d2Coeff c r (pairU hq k) (pairV hq k)) : ℤ) : ZMod (p ^ t))
          else 0) * tAdd T (w (pairU hq k)) (w (pairV hq k)) (w r)) =
        ∑ r : Fin m, ∑ j : Fin q,
          if blockOf hq r ≠ pairBlk hq j then
            (if p = 2 then (d2Coeff c r (pairV hq j) (pairU hq j) : ZMod (p ^ t))
            else ((inv2Int p t * (d2Coeff c r (pairV hq j) (pairU hq j) -
              d2Coeff c r (pairU hq j) (pairV hq j)) : ℤ) : ZMod (p ^ t))) *
              tAdd T (w (pairU hq j)) (w (pairV hq j)) (w r)
          else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [hB0_swap]
    unfold crem2Mix
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_add_distrib]
    -- For fixed `r`, the `(l, s)` sum with `blockOf l = blockOf s ∧ l ≠ s` splits over `j : Fin q`.
    have hinner : ∀ l : Fin m, (∑ s : Fin m,
          if blockOf hq r ≠ blockOf hq l ∧ blockOf hq l = blockOf hq s ∧ l ≠ s then
            (d2Coeff c r l s : ZMod (p ^ t)) * tAdd T (w r) (w l) (w s) else 0) =
        if hl : l.val < 2 * q then
          let j : Fin q := ⟨l.val / 2, by omega⟩
          if blockOf hq r ≠ pairBlk hq j then
            if l.val % 2 = 0 then
              (d2Coeff c r (pairU hq j) (pairV hq j) : ZMod (p ^ t)) *
                tAdd T (w r) (w (pairU hq j)) (w (pairV hq j))
            else
              (d2Coeff c r (pairV hq j) (pairU hq j) : ZMod (p ^ t)) *
                tAdd T (w r) (w (pairV hq j)) (w (pairU hq j))
          else 0
        else 0 := fun l => by
      by_cases hl : l.val < 2 * q
      · rw [dite_eq_left hl]
        let j : Fin q := ⟨l.val / 2, by omega⟩
        have hbl : blockOf hq l = pairBlk hq j := by unfold blockOf pairBlk; rw [dite_eq_left hl]
        by_cases hmod : l.val % 2 = 0
        · have hlu : l = pairU hq j := Fin.ext (by dsimp [pairU, j]; omega)
          rw [Finset.sum_eq_single (pairV hq j)]
          · conv_lhs => rw [hbl, hlu]
            dsimp only
            by_cases hrj : blockOf hq r ≠ pairBlk hq j
            · simp [hrj, hmod, blockOf_pairV, pairU_ne_pairV, j]
            · simp [hrj, j]
          · intro s _ hsv
            refine ite_eq_right fun h => hsv ?_
            have h1 := eq_pairU_or_pairV_of_blockOf_eq hq (h.2.1.symm.trans hbl)
            rcases h1 with rfl | rfl
            · exact absurd hlu h.2.2
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hlv : l = pairV hq j := Fin.ext (by dsimp [pairV, j]; omega)
          rw [Finset.sum_eq_single (pairU hq j)]
          · conv_lhs => rw [hbl, hlv]
            dsimp only
            by_cases hrj : blockOf hq r ≠ pairBlk hq j
            · simp [hrj, hmod, blockOf_pairU, (pairU_ne_pairV hq j).symm, j]
            · simp [hrj, j]
          · intro s _ hsu
            refine ite_eq_right fun h => hsu ?_
            have h1 := eq_pairU_or_pairV_of_blockOf_eq hq (h.2.1.symm.trans hbl)
            rcases h1 with rfl | rfl
            · rfl
            · exact absurd hlv h.2.2
          · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dite_eq_right hl]
        refine Finset.sum_eq_zero fun s _ => ite_eq_right fun h => h.2.2 ?_
        let sp : Fin (m - 2 * q) := ⟨l.val - 2 * q, by omega⟩
        have h1 : blockOf hq l = spareBlk hq sp := by
          unfold blockOf spareBlk; rw [dite_eq_right hl]; exact Fin.ext (by dsimp [sp]; omega)
        rw [eq_spareIdx_of_blockOf_eq hq h1, eq_spareIdx_of_blockOf_eq hq (h.2.1.symm.trans h1)]
    simp_rw [hinner]
    let S_ev : Finset (Fin m) := Finset.univ.image (pairU hq)
    let S_od : Finset (Fin m) := Finset.univ.image (pairV hq)
    have hdisj : Disjoint S_ev S_od := Finset.disjoint_left.mpr fun r h1 h2 => by
      obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨k₂, _, h⟩ := Finset.mem_image.mp h2
      have := congrArg Fin.val h; dsimp [pairU, pairV] at this; omega
    rw [← Finset.sum_subset (Finset.subset_univ (S_ev ∪ S_od))]
    · rw [Finset.sum_union hdisj,
        Finset.sum_image (fun k₁ _ k₂ _ h => Fin.ext (by
          have := congrArg Fin.val h; dsimp [pairU] at this; omega)),
        Finset.sum_image (fun k₁ _ k₂ _ h => Fin.ext (by
          have := congrArg Fin.val h; dsimp [pairV] at this; omega)),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hu1 : (pairU hq j).val < 2 * q := by dsimp [pairU]; omega
      have hu2 : (pairU hq j).val % 2 = 0 := by dsimp [pairU]; omega
      have hv1 : (pairV hq j).val < 2 * q := by dsimp [pairV]; omega
      have hv2 : ¬ (pairV hq j).val % 2 = 0 := by dsimp [pairV]; omega
      rw [dite_eq_left hu1, dite_eq_left hv1]
      have hj1 : (⟨(pairU hq j).val / 2, by omega⟩ : Fin q) = j := Fin.ext (by dsimp [pairU]; omega)
      have hj2 : (⟨(pairV hq j).val / 2, by omega⟩ : Fin q) = j := Fin.ext (by dsimp [pairV]; omega)
      rw [hj1, hj2, ite_eq_left hu2, ite_eq_right hv2]
      by_cases hrj : blockOf hq r ≠ pairBlk hq j
      · rw [ite_eq_left hrj, ite_eq_left hrj, ite_eq_left hrj, ite_eq_left hrj]
        by_cases hp2 : p = 2
        · rw [ite_eq_left hp2, ite_eq_left hp2]
          unfold d2Mix
          exact two_block_split_two T hself hjac _ _ (w r) (w (pairU hq j)) (w (pairV hq j))
        · rw [ite_eq_right hp2, ite_eq_right hp2]
          unfold d2Mix
          exact two_block_split_odd hp2 T hself hjac _ _ (w r) (w (pairU hq j)) (w (pairV hq j))
      · simp [hrj]
    · intro l _ hnot
      by_cases hl : l.val < 2 * q
      · exfalso
        let j : Fin q := ⟨l.val / 2, by omega⟩
        by_cases hmod : l.val % 2 = 0
        · exact hnot (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _,
            Fin.ext (by dsimp [pairU, j]; omega)⟩))
        · exact hnot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _,
            Fin.ext (by dsimp [pairV, j]; omega)⟩))
      · exact dite_eq_right hl
  have hS3 : (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
        if blockOf hq r ≠ blockOf hq l ∧ blockOf hq r ≠ blockOf hq s ∧
            blockOf hq l ≠ blockOf hq s then f r l s else 0) = crem3 T hq c w := by
    -- Partition distinct triples `(r, l, s)` by the 6 linear orderings of their blocks.
    have h6 : ∀ r l s : Fin m,
        (if blockOf hq r ≠ blockOf hq l ∧ blockOf hq r ≠ blockOf hq s ∧
            blockOf hq l ≠ blockOf hq s then f r l s else 0) =
        (if blockOf hq r < blockOf hq l ∧ blockOf hq l < blockOf hq s then f r l s else 0) +
        (if blockOf hq l < blockOf hq r ∧ blockOf hq r < blockOf hq s then f r l s else 0) +
        (if blockOf hq s < blockOf hq r ∧ blockOf hq r < blockOf hq l then f r l s else 0) +
        (if blockOf hq s < blockOf hq l ∧ blockOf hq l < blockOf hq r then f r l s else 0) +
        (if blockOf hq l < blockOf hq s ∧ blockOf hq s < blockOf hq r then f r l s else 0) +
        (if blockOf hq r < blockOf hq s ∧ blockOf hq s < blockOf hq l then f r l s else 0) := by
      intro r l s
      simp only [ne_eq, Fin.lt_def, Fin.ext_iff]
      set a := (blockOf hq r).val
      set b := (blockOf hq l).val
      set d := (blockOf hq s).val
      have hne_lt : ∀ x y : ℕ, ¬ (x < y ∧ y < x) := fun _ _ h => lt_asymm h.1 h.2
      by_cases hab : a = b
      · rw [hab]; simp [hne_lt]
      · by_cases had : a = d
        · rw [had]; simp [hne_lt]
        · by_cases hbd : b = d
          · rw [hbd]; simp [hne_lt]
          · rcases lt_or_gt_of_ne hab with h1 | h1 <;>
            rcases lt_or_gt_of_ne had with h2 | h2 <;>
            rcases lt_or_gt_of_ne hbd with h3 | h3
            all_goals
              first
              | omega
              | simp [hab, had, hbd, h1, h2, h3, lt_asymm h1, lt_asymm h2, lt_asymm h3]
    simp_rw [h6, Finset.sum_add_distrib]
    have hperm : ∀ (σ : (Fin m × Fin m × Fin m) ≃ (Fin m × Fin m × Fin m))
        (g : Fin m → Fin m → Fin m → ZMod (p ^ t)),
        (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m, g r l s) =
        ∑ x : Fin m, ∑ y : Fin m, ∑ z : Fin m,
          g (σ (x, y, z)).1 (σ (x, y, z)).2.1 (σ (x, y, z)).2.2 := by
      intro σ g
      have hL : (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m, g r l s) =
          ∑ t : Fin m × Fin m × Fin m, g t.1 t.2.1 t.2.2 := by
        simp_rw [← Finset.sum_product']; rfl
      have hR : (∑ x : Fin m, ∑ y : Fin m, ∑ z : Fin m,
            g (σ (x, y, z)).1 (σ (x, y, z)).2.1 (σ (x, y, z)).2.2) =
          ∑ t : Fin m × Fin m × Fin m, g (σ t).1 (σ t).2.1 (σ t).2.2 := by
        simp_rw [← Finset.sum_product']; rfl
      rw [hL, hR]
      exact (Equiv.sum_comp σ (fun t => g t.1 t.2.1 t.2.2)).symm
    let σ₂ : (Fin m × Fin m × Fin m) ≃ (Fin m × Fin m × Fin m) :=
      { toFun := fun t => (t.2.1, t.1, t.2.2)
        invFun := fun t => (t.2.1, t.1, t.2.2)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    let σ₃ : (Fin m × Fin m × Fin m) ≃ (Fin m × Fin m × Fin m) :=
      { toFun := fun t => (t.2.1, t.2.2, t.1)
        invFun := fun t => (t.2.2, t.1, t.2.1)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    let σ₄ : (Fin m × Fin m × Fin m) ≃ (Fin m × Fin m × Fin m) :=
      { toFun := fun t => (t.2.2, t.2.1, t.1)
        invFun := fun t => (t.2.2, t.2.1, t.1)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    let σ₅ : (Fin m × Fin m × Fin m) ≃ (Fin m × Fin m × Fin m) :=
      { toFun := fun t => (t.2.2, t.1, t.2.1)
        invFun := fun t => (t.2.1, t.2.2, t.1)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    let σ₆ : (Fin m × Fin m × Fin m) ≃ (Fin m × Fin m × Fin m) :=
      { toFun := fun t => (t.1, t.2.2, t.2.1)
        invFun := fun t => (t.1, t.2.2, t.2.1)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [hperm σ₂ (fun r l s =>
          if blockOf hq l < blockOf hq r ∧ blockOf hq r < blockOf hq s then f r l s else 0),
        hperm σ₃ (fun r l s =>
          if blockOf hq s < blockOf hq r ∧ blockOf hq r < blockOf hq l then f r l s else 0),
        hperm σ₄ (fun r l s =>
          if blockOf hq s < blockOf hq l ∧ blockOf hq l < blockOf hq r then f r l s else 0),
        hperm σ₅ (fun r l s =>
          if blockOf hq l < blockOf hq s ∧ blockOf hq s < blockOf hq r then f r l s else 0),
        hperm σ₆ (fun r l s =>
          if blockOf hq r < blockOf hq s ∧ blockOf hq s < blockOf hq l then f r l s else 0)]
    dsimp only [σ₂, σ₃, σ₄, σ₅, σ₆, Equiv.coe_fn_mk]
    simp_rw [← Finset.sum_add_distrib]
    unfold crem3
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun z _ => ?_
    by_cases h : blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h,
        ite_eq_left h, ite_eq_left h, ite_eq_left h]
      dsimp only [f, e1Coeff, e2Coeff]
      have h1 := tAdd_swap T hself (w x) (w y) (w z)
      have h2 := tAdd_swap T hself (w y) (w z) (w x)
      have h3 := tAdd_jac T hjac (w x) (w y) (w z)
      have h4 := tAdd_swap T hself (w z) (w x) (w y)
      have hzxy : tAdd T (w z) (w x) (w y) =
          -tAdd T (w x) (w y) (w z) - tAdd T (w y) (w z) (w x) := by linear_combination h3
      have hxzy : tAdd T (w x) (w z) (w y) =
          tAdd T (w x) (w y) (w z) + tAdd T (w y) (w z) (w x) := by rw [h4, hzxy]; ring
      rw [h1, h2, hzxy, hxzy]
      push_cast; ring
    · simp [h]
  have hcubic : cubicEval T c w =
      (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
        if blockOf hq r = blockOf hq l then f r l s else 0) +
      ((∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
        if blockOf hq r ≠ blockOf hq l ∧ blockOf hq l = blockOf hq s then f r l s else 0) +
       (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
        if blockOf hq r ≠ blockOf hq l ∧ blockOf hq r = blockOf hq s then f r l s else 0)) +
      (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
        if blockOf hq r ≠ blockOf hq l ∧ blockOf hq r ≠ blockOf hq s ∧
            blockOf hq l ≠ blockOf hq s then f r l s else 0) := by
    have h0 : cubicEval T c w = ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
        ((((if blockOf hq r = blockOf hq l then f r l s else 0) +
          (if blockOf hq r ≠ blockOf hq l ∧ blockOf hq l = blockOf hq s then f r l s else 0)) +
         (if blockOf hq r ≠ blockOf hq l ∧ blockOf hq r = blockOf hq s then f r l s else 0)) +
        (if blockOf hq r ≠ blockOf hq l ∧ blockOf hq r ≠ blockOf hq s ∧
            blockOf hq l ≠ blockOf hq s then f r l s else 0)) :=
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun s _ => hsplit_pt r l s
    rw [h0]
    simp_rw [Finset.sum_add_distrib]
    ring
  rw [hcubic, hS1, hS2, hS3]
  unfold b0Eval cremEval b0Coeff
  have hb0 : (∑ k : Fin q, ∑ r : Fin m,
        ((c (pairU hq k) (pairV hq k) r - c (pairV hq k) (pairU hq k) r : ℤ) : ZMod (p ^ t)) *
          tAdd T (w (pairU hq k)) (w (pairV hq k)) (w r)) +
      (∑ k : Fin q, ∑ r : Fin m,
        (if blockOf hq r ≠ pairBlk hq k then
          if p = 2 then (d2Coeff c r (pairV hq k) (pairU hq k) : ZMod (p ^ t))
          else ((inv2Int p t * (d2Coeff c r (pairV hq k) (pairU hq k) -
            d2Coeff c r (pairU hq k) (pairV hq k)) : ℤ) : ZMod (p ^ t))
        else 0) * tAdd T (w (pairU hq k)) (w (pairV hq k)) (w r)) =
      ∑ k : Fin q, ∑ r : Fin m,
        (((c (pairU hq k) (pairV hq k) r - c (pairV hq k) (pairU hq k) r +
          if blockOf hq r ≠ pairBlk hq k then
            if p = 2 then d2Coeff c r (pairV hq k) (pairU hq k)
            else inv2Int p t * (d2Coeff c r (pairV hq k) (pairU hq k) -
              d2Coeff c r (pairU hq k) (pairV hq k))
          else 0 : ℤ) : ZMod (p ^ t))) * tAdd T (w (pairU hq k)) (w (pairV hq k)) (w r) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => ?_
    by_cases h : blockOf hq r ≠ pairBlk hq k
    · by_cases hp2 : p = 2 <;> simp [h, hp2] <;> ring
    · simp [h]
  linear_combination hb0

/-! ### 4. Proportional valuation `propVal` and proportional substitution -/

/-- All canonical `C_rem` components of `c` are divisible by `p ^ a` on all `V`-evaluations. -/
@[expose] def PropDivisible (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (hq : 2 * q ≤ m)
    (c : Fin m → Fin m → Fin m → ℤ) (a : ℕ) : Prop :=
  (∀ r s : Fin m, blockOf hq r ≠ blockOf hq s →
    ∀ x y : V, p ^ a ∣ ((d2Coeff c r s s : ZMod (p ^ t)) * rMap T x y).val) ∧
  (∀ (r : Fin m) (j : Fin q), blockOf hq r ≠ pairBlk hq j →
    ∀ x y : V, p ^ a ∣ ((d2Mix hq c r j : ZMod (p ^ t)) * rMap T x y).val) ∧
  (∀ x y z : Fin m, blockOf hq x < blockOf hq y → blockOf hq y < blockOf hq z →
    ∀ X Y Z : V, p ^ a ∣ ((e1Coeff c x y z : ZMod (p ^ t)) * tAdd T X Y Z +
      (e2Coeff c x y z : ZMod (p ^ t)) * tAdd T Y Z X).val)

theorem propDivisible_zero (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (hq : 2 * q ≤ m)
    (c : Fin m → Fin m → Fin m → ℤ) : PropDivisible T hq c 0 :=
  ⟨fun _ _ _ _ _ => by simp, fun _ _ _ _ _ => by simp, fun _ _ _ _ _ _ _ _ => by simp⟩

theorem propDivisible_mono {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))} {hq : 2 * q ≤ m}
    {c : Fin m → Fin m → Fin m → ℤ} {a₁ a₂ : ℕ} (hle : a₁ ≤ a₂)
    (h : PropDivisible T hq c a₂) : PropDivisible T hq c a₁ :=
  ⟨fun r s hrs x y => dvd_trans (pow_dvd_pow p hle) (h.1 r s hrs x y),
   fun r j hrj x y => dvd_trans (pow_dvd_pow p hle) (h.2.1 r j hrj x y),
   fun x y z h1 h2 X Y Z => dvd_trans (pow_dvd_pow p hle) (h.2.2 x y z h1 h2 X Y Z)⟩

/-- The proportional valuation `a ∈ {0, ..., t}`: the largest `a ≤ t` with `PropDivisible`. -/
@[expose]
noncomputable def propVal (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (hq : 2 * q ≤ m)
    (c : Fin m → Fin m → Fin m → ℤ) : ℕ := by
  classical
  exact ((Finset.range (t + 1)).filter (PropDivisible T hq c)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos t), propDivisible_zero T hq c⟩⟩

theorem propVal_le (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (hq : 2 * q ≤ m)
    (c : Fin m → Fin m → Fin m → ℤ) : propVal T hq c ≤ t := by
  classical
  have hm := Finset.max'_mem ((Finset.range (t + 1)).filter (PropDivisible T hq c))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos t), propDivisible_zero T hq c⟩⟩
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)

theorem propDivisible_propVal (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (hq : 2 * q ≤ m)
    (c : Fin m → Fin m → Fin m → ℤ) : PropDivisible T hq c (propVal T hq c) := by
  classical
  have hm := Finset.max'_mem ((Finset.range (t + 1)).filter (PropDivisible T hq c))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos t), propDivisible_zero T hq c⟩⟩
  exact (Finset.mem_filter.mp hm).2

theorem le_propVal_of_propDivisible {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    {hq : 2 * q ≤ m} {c : Fin m → Fin m → Fin m → ℤ} {a : ℕ} (hat : a ≤ t)
    (h : PropDivisible T hq c a) : a ≤ propVal T hq c := by
  classical
  exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩)

theorem not_propDivisible_succ_propVal (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hq : 2 * q ≤ m) (c : Fin m → Fin m → Fin m → ℤ) (hlt : propVal T hq c < t) :
    ¬ PropDivisible T hq c (propVal T hq c + 1) := fun h => by
  have := le_propVal_of_propDivisible (by omega) h
  omega

/-- Divisibility of a `d • R(x, y)` term implies divisibility of `d` by `p ^ (a - contentR)`
when `contentR ≤ a ≤ t`. -/
theorem pow_sub_contentR_dvd_of_mul_rMap [Fact p.Prime]
    {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    {a : ℕ} (ha : a ≤ t) (hc : contentR T < t) (hca : contentR T ≤ a) {d : ℤ}
    (hd : ∀ x y : V, p ^ a ∣ ((d : ZMod (p ^ t)) * rMap T x y).val) :
    ((p ^ (a - contentR T) : ℕ) : ℤ) ∣ d := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  obtain ⟨x₀, y₀, hne⟩ := exists_not_dvd_rMap_of_contentR_lt T hc
  have hdvd_c := pow_contentR_dvd_rMap T x₀ y₀
  set u : ℕ := (rMap T x₀ y₀).val / p ^ contentR T
  have hu_ndvd : ¬ p ∣ u := fun ⟨k, hk⟩ => hne ⟨k, by
    calc (rMap T x₀ y₀).val = p ^ contentR T * u := (Nat.mul_div_cancel' hdvd_c).symm
      _ = p ^ contentR T * (p * k) := by rw [hk]
      _ = p ^ (contentR T + 1) * k := by rw [pow_succ, mul_assoc]⟩
  have hcop : IsCoprime ((p ^ (a - contentR T) : ℕ) : ℤ) (u : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((hp.coprime_iff_not_dvd.mpr hu_ndvd).pow_left _)
  have hmul : ((p ^ a : ℕ) : ℤ) ∣ d * ((rMap T x₀ y₀).val : ℤ) := by
    have h1 : ((d : ZMod (p ^ t)) * rMap T x₀ y₀ : ZMod (p ^ t)) =
        ((d * ((rMap T x₀ y₀).val : ℤ) : ℤ) : ZMod (p ^ t)) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    have h2 := congrArg (ZMod.castHom (pow_dvd_pow p ha) (ZMod (p ^ a))) h1
    rw [map_intCast] at h2
    have h3 : ((d * ((rMap T x₀ y₀).val : ℤ) : ℤ) : ZMod (p ^ a)) = 0 := by
      rw [← h2, ← ZMod.natCast_zmod_val ((d : ZMod (p ^ t)) * rMap T x₀ y₀), map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (hd x₀ y₀)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ a)).mp h3
  have hr_eq : ((rMap T x₀ y₀).val : ℤ) = ((p ^ contentR T : ℕ) : ℤ) * (u : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdvd_c).symm
  have hpa_nat : p ^ a = p ^ contentR T * p ^ (a - contentR T) := by
    rw [← pow_add, Nat.add_sub_of_le hca]
  rw [hr_eq, show ((p ^ a : ℕ) : ℤ) =
    ((p ^ contentR T : ℕ) : ℤ) * ((p ^ (a - contentR T) : ℕ) : ℤ) by exact_mod_cast hpa_nat] at hmul
  have hcancel : ((p ^ (a - contentR T) : ℕ) : ℤ) ∣ d * (u : ℤ) := by
    have hpos : ((p ^ contentR T : ℕ) : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero _ hp.ne_zero
    rw [mul_left_comm] at hmul
    exact (mul_dvd_mul_iff_left hpos).mp hmul
  exact hcop.dvd_of_dvd_mul_right hcancel

/-- At `p = 2` (so `contentR = 0`), `2 ^ a ∣ d * R` implies `2 ^ a ∣ d * T(x, u, v)`. -/
theorem pow_dvd_mul_tAdd_of_two [Fact p.Prime] (hp2 : p = 2) (ht : 1 ≤ t)
    {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0) {a : ℕ} (ha : a ≤ t) {d : ℤ}
    (hd : ∀ x y : V, p ^ a ∣ ((d : ZMod (p ^ t)) * rMap T x y).val) (x u v : V) :
    p ^ a ∣ ((d : ZMod (p ^ t)) * tAdd T x u v).val := by
  have hc0 := contentR_eq_zero_of_two hp2 ht T hself hjac hnontriv
  have hd_div := pow_sub_contentR_dvd_of_mul_rMap ha (by omega) (by omega) hd
  rw [hc0, Nat.sub_zero] at hd_div
  obtain ⟨d', rfl⟩ := hd_div
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  have h1 : p ^ a ∣ ((p ^ a : ℕ) : ZMod (p ^ t)).val := by
    rw [ZMod.val_natCast]
    exact (Nat.dvd_mod_iff (pow_dvd_pow p ha)).mpr (dvd_refl _)
  rw [Int.cast_mul, Int.cast_natCast, mul_assoc, mul_comm ((p ^ a : ℕ) : ZMod (p ^ t))]
  set z := (d' : ZMod (p ^ t)) * tAdd T x u v
  have h2 : p ^ a ∣ (z * ((p ^ a : ℕ) : ZMod (p ^ t))).val := by
    rw [← ZMod.natCast_zmod_val z]
    simpa [mul_comm] using pow_dvd_nat_mul_val ha z.val h1
  simpa [z, mul_assoc, mul_comm, mul_left_comm] using h2

/-- At odd `p`, `p ^ a ∣ d * R` implies `p ^ a ∣ (inv2 * d) * P(x, u, v)`. -/
theorem pow_dvd_mul_pMap_of_rMap [Fact p.Prime] {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    {a : ℕ} (ha : a ≤ t) {d : ℤ}
    (hd : ∀ x y : V, p ^ a ∣ ((d : ZMod (p ^ t)) * rMap T x y).val) (x u v : V) :
    p ^ a ∣ (((inv2Int p t * d : ℤ) : ZMod (p ^ t)) * pMap T x u v).val := by
  have hP : ((d : ZMod (p ^ t)) * pMap T x u v) =
      (d : ZMod (p ^ t)) * rMap T x (u * v) - (d : ZMod (p ^ t)) * rMap T x u -
        (d : ZMod (p ^ t)) * rMap T x v := by
    rw [pMap_eq_polar]; ring
  have hdP : p ^ a ∣ ((d : ZMod (p ^ t)) * pMap T x u v).val := by
    rw [hP, sub_eq_add_neg, sub_eq_add_neg]
    exact pow_dvd_add_val ha
      (pow_dvd_add_val ha (hd x (u * v)) (pow_dvd_neg_val ha (hd x u)))
      (pow_dvd_neg_val ha (hd x v))
  rw [Int.cast_mul, mul_assoc]
  exact pow_dvd_int_mul_val ha (inv2Int p t) hdP

/-- Under `PropDivisible T hq c a`, `p ^ a` divides `(cremEval T hq c w).val` for every `w`. -/
theorem pow_dvd_cremEval [Fact p.Prime] (ht : 1 ≤ t)
    {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0) {hq : 2 * q ≤ m}
    {c : Fin m → Fin m → Fin m → ℤ} {a : ℕ} (ha : a ≤ t) (hdiv : PropDivisible T hq c a)
    (w : Fin m → V) : p ^ a ∣ (cremEval T hq c w).val := by
  have hsum : ∀ {ι : Type} (s : Finset ι) (g : ι → ZMod (p ^ t)),
      (∀ i ∈ s, p ^ a ∣ (g i).val) → p ^ a ∣ (∑ i ∈ s, g i).val := by
    classical
    intro ι s g hg
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact pow_dvd_add_val ha (hg i (Finset.mem_insert_self i s))
        (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))
  unfold cremEval crem2R crem2Mix crem3
  refine pow_dvd_add_val ha (pow_dvd_add_val ha ?_ ?_) ?_
  · refine hsum _ _ fun r _ => hsum _ _ fun s _ => ?_
    by_cases h : blockOf hq r ≠ blockOf hq s
    · rw [ite_eq_left h]; exact hdiv.1 r s h (w r) (w s)
    · rw [ite_eq_right h]; simp
  · refine hsum _ _ fun r _ => hsum _ _ fun j _ => ?_
    by_cases h : blockOf hq r ≠ pairBlk hq j
    · rw [ite_eq_left h]
      by_cases hp2 : p = 2
      · rw [ite_eq_left hp2]
        exact pow_dvd_mul_tAdd_of_two hp2 ht hself hjac hnontriv ha (hdiv.2.1 r j h)
          (w r) (w (pairU hq j)) (w (pairV hq j))
      · rw [ite_eq_right hp2]
        exact pow_dvd_mul_pMap_of_rMap ha (hdiv.2.1 r j h)
          (w r) (w (pairU hq j)) (w (pairV hq j))
    · rw [ite_eq_right h]; simp
  · refine hsum _ _ fun x _ => hsum _ _ fun y _ => hsum _ _ fun z _ => ?_
    by_cases h : blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z
    · rw [ite_eq_left h]; exact hdiv.2.2 x y z h.1 h.2 (w x) (w y) (w z)
    · rw [ite_eq_right h]; simp

/-- When `propVal = t`, `cremEval` vanishes identically, so `cubicEval = b0Eval`. -/
theorem cremEval_eq_zero_of_propVal_eq [Fact p.Prime] (ht : 1 ≤ t)
    {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0) {hq : 2 * q ≤ m}
    {c : Fin m → Fin m → Fin m → ℤ} (hval : propVal T hq c = t) (w : Fin m → V) :
    cremEval T hq c w = 0 := by
  have hdiv := propDivisible_propVal T hq c
  rw [hval] at hdiv
  exact eq_zero_of_pow_t_dvd (pow_dvd_cremEval ht hself hjac hnontriv le_rfl hdiv w)

/-- Normalized 2-block scalar coefficient `d / p ^ (a - contentR) mod p` (0 if `a < contentR`). -/
@[expose]
noncomputable def norm2Coeff (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (a : ℕ) (d : ℤ) :
    ZMod p :=
  if contentR T ≤ a then ((d / ((p ^ (a - contentR T) : ℕ) : ℤ) : ℤ) : ZMod p) else 0

theorem divP_mul_rMap_eq_norm2Coeff [Fact p.Prime]
    {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    {a : ℕ} (ha : a < t) {d : ℤ}
    (hd : ∀ x y : V, p ^ a ∣ ((d : ZMod (p ^ t)) * rMap T x y).val) (x y : V) :
    divP p a ((d : ZMod (p ^ t)) * rMap T x y) = norm2Coeff T a d * r0Map T x y := by
  unfold norm2Coeff
  by_cases hca : contentR T ≤ a
  · rw [ite_eq_left hca]
    have hc_lt : contentR T < t := by omega
    have hd_div := pow_sub_contentR_dvd_of_mul_rMap ha.le hc_lt hca hd
    set d' : ℤ := d / ((p ^ (a - contentR T) : ℕ) : ℤ)
    have hd_eq : d = ((p ^ (a - contentR T) : ℕ) : ℤ) * d' :=
      (Int.mul_ediv_cancel' hd_div).symm
    have hr_c := pow_contentR_dvd_rMap T x y
    set qR : ℕ := (rMap T x y).val / p ^ contentR T
    have hr_eq : rMap T x y = (p : ZMod (p ^ t)) ^ contentR T * (qR : ZMod (p ^ t)) :=
      (pow_mul_div_eq hr_c).symm
    have hprod : (d : ZMod (p ^ t)) * rMap T x y =
        (p : ZMod (p ^ t)) ^ a * ((d' * (qR : ℤ) : ℤ) : ZMod (p ^ t)) := by
      rw [hd_eq, hr_eq]
      have hcast1 : ((((p ^ (a - contentR T) : ℕ) : ℤ) * d' : ℤ) : ZMod (p ^ t)) =
          (p : ZMod (p ^ t)) ^ (a - contentR T) * (d' : ZMod (p ^ t)) := by push_cast; rfl
      have hcast2 : ((d' * (qR : ℤ) : ℤ) : ZMod (p ^ t)) =
          (d' : ZMod (p ^ t)) * (qR : ZMod (p ^ t)) := by push_cast; rfl
      have hpa : (p : ZMod (p ^ t)) ^ (a - contentR T) * (p : ZMod (p ^ t)) ^ contentR T =
          (p : ZMod (p ^ t)) ^ a := by rw [← pow_add, Nat.sub_add_cancel hca]
      rw [hcast1, hcast2]
      calc (p : ZMod (p ^ t)) ^ (a - contentR T) * (d' : ZMod (p ^ t)) *
            ((p : ZMod (p ^ t)) ^ contentR T * (qR : ZMod (p ^ t)))
          = ((p : ZMod (p ^ t)) ^ (a - contentR T) * (p : ZMod (p ^ t)) ^ contentR T) *
              ((d' : ZMod (p ^ t)) * (qR : ZMod (p ^ t))) := by ring
        _ = (p : ZMod (p ^ t)) ^ a * ((d' : ZMod (p ^ t)) * (qR : ZMod (p ^ t))) := by rw [hpa]
    rw [hprod, divP_pow_mul_int ha, Int.cast_mul, Int.cast_natCast]
    rfl
  · rw [ite_eq_right hca, zero_mul]
    have h1 : p ^ (a + 1) ∣ (rMap T x y).val :=
      dvd_trans (pow_dvd_pow p (by omega)) (pow_contentR_dvd_rMap T x y)
    exact (divP_eq_zero_iff (hd x y)).mpr (pow_dvd_int_mul_val (by omega) d h1)

theorem norm2Coeff_eq_zero_iff [Fact p.Prime]
    {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    {a : ℕ} (ha : a < t) {d : ℤ}
    (hd : ∀ x y : V, p ^ a ∣ ((d : ZMod (p ^ t)) * rMap T x y).val) :
    norm2Coeff T a d = 0 ↔ ∀ x y : V, p ^ (a + 1) ∣ ((d : ZMod (p ^ t)) * rMap T x y).val := by
  constructor
  · intro h0 x y
    rw [← divP_eq_zero_iff (hd x y), divP_mul_rMap_eq_norm2Coeff ha hd, h0, zero_mul]
  · intro hall
    unfold norm2Coeff
    by_cases hca : contentR T ≤ a
    · rw [ite_eq_left hca]
      obtain ⟨x₀, y₀, hx₀⟩ := exists_r0Map_ne_zero T (by omega)
      have h1 := (divP_eq_zero_iff (hd x₀ y₀)).mpr (hall x₀ y₀)
      rw [divP_mul_rMap_eq_norm2Coeff ha hd] at h1
      unfold norm2Coeff at h1
      rw [ite_eq_left hca] at h1
      exact (mul_eq_zero.mp h1).resolve_right hx₀
    · rw [ite_eq_right hca]

/-- Normalized `C₀ = divP a ∘ cremEval` on arbitrary `w : Fin m → V`. -/
@[expose] def c0Eval (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (hq : 2 * q ≤ m)
    (c : Fin m → Fin m → Fin m → ℤ) (a : ℕ) (w : Fin m → V) : ZMod p :=
  divP p a (cremEval T hq c w)

/-- Proportional vector: paired block `k` gets `(X k ^ l₁, X k ^ l₂)`, spare `s` gets `z s`. -/
@[expose] def propVec (hq : 2 * q ≤ m) (X : Fin q → V) (l₁ l₂ : Fin q → ℤ)
    (z : Fin (m - 2 * q) → V) : Fin m → V := fun r =>
  if hr : r.val < 2 * q then
    let k : Fin q := ⟨r.val / 2, by omega⟩
    if r.val % 2 = 0 then X k ^ l₁ k else X k ^ l₂ k
  else z ⟨r.val - 2 * q, by omega⟩

theorem propVec_pairU (hq : 2 * q ≤ m) (X : Fin q → V) (l₁ l₂ : Fin q → ℤ)
    (z : Fin (m - 2 * q) → V) (k : Fin q) : propVec hq X l₁ l₂ z (pairU hq k) = X k ^ l₁ k := by
  unfold propVec pairU
  dsimp only
  rw [dite_eq_left (by omega), ite_eq_left (by omega)]
  have hk : (⟨2 * k.val / 2, by omega⟩ : Fin q) = k := Fin.ext (by dsimp; omega)
  rw [hk]

theorem propVec_pairV (hq : 2 * q ≤ m) (X : Fin q → V) (l₁ l₂ : Fin q → ℤ)
    (z : Fin (m - 2 * q) → V) (k : Fin q) : propVec hq X l₁ l₂ z (pairV hq k) = X k ^ l₂ k := by
  unfold propVec pairV
  dsimp only
  rw [dite_eq_left (by omega), ite_eq_right (by omega)]
  have hk : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin q) = k := Fin.ext (by dsimp; omega)
  rw [hk]

theorem propVec_spareIdx (hq : 2 * q ≤ m) (X : Fin q → V) (l₁ l₂ : Fin q → ℤ)
    (z : Fin (m - 2 * q) → V) (s : Fin (m - 2 * q)) :
    propVec hq X l₁ l₂ z (spareIdx hq s) = z s := by
  unfold propVec spareIdx
  dsimp only
  rw [dite_eq_right (by omega)]
  exact congrArg z (Fin.ext (by dsimp; omega))

/-- `B₀` vanishes identically on every proportional vector. -/
theorem b0Eval_propVec (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hself : ∀ x z, T x x z = 1) (hq : 2 * q ≤ m) (c : Fin m → Fin m → Fin m → ℤ)
    (X : Fin q → V) (l₁ l₂ : Fin q → ℤ) (z : Fin (m - 2 * q) → V) :
    b0Eval T hq c (propVec hq X l₁ l₂ z) = 0 := by
  unfold b0Eval
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun r _ => ?_
  rw [propVec_pairU, propVec_pairV, tAdd_zpow_left, tAdd_zpow_mid, tAdd_self T hself,
    mul_zero, mul_zero, mul_zero]

/-- On proportional inputs, `cubicEval` equals `cremEval` identically in `ZMod (p ^ t)`. -/
theorem cubicEval_propVec [Fact p.Prime] (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hq : 2 * q ≤ m) (c : Fin m → Fin m → Fin m → ℤ)
    (X : Fin q → V) (l₁ l₂ : Fin q → ℤ) (z : Fin (m - 2 * q) → V) :
    cubicEval T c (propVec hq X l₁ l₂ z) = cremEval T hq c (propVec hq X l₁ l₂ z) := by
  rw [cubicEval_eq_b0Eval_add_cremEval T hself hjac, b0Eval_propVec T hself, zero_add]

/-- Normalized 2-block polynomial coefficient `A_{r, j}(l_j) : ZMod p` for single letter `r`
and double paired block `j` (`blockOf r ≠ pairBlk j`). -/
@[expose]
noncomputable def quadBlk (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (hq : 2 * q ≤ m)
    (c : Fin m → Fin m → Fin m → ℤ) (a : ℕ) (r : Fin m) (j : Fin q) (u v : ZMod p) : ZMod p :=
  norm2Coeff T a (d2Coeff c r (pairU hq j) (pairU hq j)) * u ^ 2 +
  norm2Coeff T a (d2Mix hq c r j) * (u * v) +
  norm2Coeff T a (d2Coeff c r (pairV hq j) (pairV hq j)) * v ^ 2

/-- Normalized paired-paired 2-block form `A_{i, j}(l_i, l_j)` of bidegree `(1, 2)`. -/
@[expose]
noncomputable def pairFormA (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (hq : 2 * q ≤ m)
    (c : Fin m → Fin m → Fin m → ℤ) (a : ℕ) (i j : Fin q)
    (u₁ u₂ v₁ v₂ : ZMod p) : ZMod p :=
  u₁ * quadBlk T hq c a (pairU hq i) j v₁ v₂ + u₂ * quadBlk T hq c a (pairV hq i) j v₁ v₂

/-- Normalized 3-block trilinear map `G_{x, y, z} : V → V → V → ZMod p`. -/
@[expose] def norm3Map (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (c : Fin m → Fin m → Fin m → ℤ) (a : ℕ) (x y z : Fin m) (X Y Z : V) : ZMod p :=
  divP p a ((e1Coeff c x y z : ZMod (p ^ t)) * tAdd T X Y Z +
    (e2Coeff c x y z : ZMod (p ^ t)) * tAdd T Y Z X)

/-- Evaluation of `divP a` on a 2-block mixed term with proportional pair `(Y ^ l₁, Y ^ l₂)`. -/
theorem divP_crem2Mix_term_prop [Fact p.Prime] {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    {a : ℕ} (ha : a < t) {d : ℤ}
    (hd : ∀ x y : V, p ^ a ∣ ((d : ZMod (p ^ t)) * rMap T x y).val) (x Y : V) (l₁ l₂ : ℤ) :
    divP p a (if p = 2 then (d : ZMod (p ^ t)) * tAdd T x (Y ^ l₁) (Y ^ l₂)
      else ((inv2Int p t * d : ℤ) : ZMod (p ^ t)) * pMap T x (Y ^ l₁) (Y ^ l₂)) =
      norm2Coeff T a d * ((l₁ : ZMod p) * (l₂ : ZMod p)) * r0Map T x Y := by
  by_cases hp2 : p = 2
  · rw [ite_eq_left hp2, tAdd_zpow_mid, tAdd_zpow_right]
    have h : (d : ZMod (p ^ t)) * ((l₁ : ZMod (p ^ t)) * ((l₂ : ZMod (p ^ t)) * tAdd T x Y Y)) =
        ((l₁ * l₂ : ℤ) : ZMod (p ^ t)) * ((d : ZMod (p ^ t)) * rMap T x Y) := by
      unfold rMap; push_cast; ring
    rw [h, divP_int_mul ha (l₁ * l₂) (hd x Y), divP_mul_rMap_eq_norm2Coeff ha hd]
    push_cast; ring
  · rw [ite_eq_right hp2]
    have hP : pMap T x (Y ^ l₁) (Y ^ l₂) =
        2 * ((l₁ * l₂ : ℤ) : ZMod (p ^ t)) * rMap T x Y := by
      unfold pMap rMap
      rw [tAdd_zpow_mid, tAdd_zpow_right, tAdd_zpow_mid, tAdd_zpow_right]
      push_cast; ring
    rw [hP]
    have hinv := two_mul_inv2Int_zmod (t := t) hp2
    have h : ((inv2Int p t * d : ℤ) : ZMod (p ^ t)) *
          (2 * ((l₁ * l₂ : ℤ) : ZMod (p ^ t)) * rMap T x Y) =
        ((l₁ * l₂ : ℤ) : ZMod (p ^ t)) * ((d : ZMod (p ^ t)) * rMap T x Y) := by
      push_cast
      calc (inv2Int p t : ZMod (p ^ t)) * (d : ZMod (p ^ t)) *
            (2 * ((l₁ : ZMod (p ^ t)) * (l₂ : ZMod (p ^ t))) * rMap T x Y)
          = (2 * (inv2Int p t : ZMod (p ^ t))) *
            (((l₁ : ZMod (p ^ t)) * (l₂ : ZMod (p ^ t))) *
              ((d : ZMod (p ^ t)) * rMap T x Y)) := by ring
        _ = ((l₁ : ZMod (p ^ t)) * (l₂ : ZMod (p ^ t))) *
              ((d : ZMod (p ^ t)) * rMap T x Y) := by rw [hinv, one_mul]
    rw [h, divP_int_mul ha (l₁ * l₂) (hd x Y), divP_mul_rMap_eq_norm2Coeff ha hd]
    push_cast; ring

/-- Explicit block expansion of `c0Eval` on any proportional vector `(X, l₁, l₂, z)`. -/
theorem c0Eval_propVec [Fact p.Prime] (ht : 1 ≤ t)
    {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0) {hq : 2 * q ≤ m}
    {c : Fin m → Fin m → Fin m → ℤ} {a : ℕ} (ha : a < t) (hdiv : PropDivisible T hq c a)
    (X : Fin q → V) (l₁ l₂ : Fin q → ℤ) (z : Fin (m - 2 * q) → V) :
    let w := propVec hq X l₁ l₂ z
    c0Eval T hq c a w =
      (∑ i : Fin q, ∑ j : Fin q, if i ≠ j then
        pairFormA T hq c a i j (l₁ i : ZMod p) (l₂ i : ZMod p)
          (l₁ j : ZMod p) (l₂ j : ZMod p) * r0Map T (X i) (X j) else 0) +
      (∑ i : Fin q, ∑ s : Fin (m - 2 * q),
        ((l₁ i : ZMod p) *
            norm2Coeff T a (d2Coeff c (pairU hq i) (spareIdx hq s) (spareIdx hq s)) +
         (l₂ i : ZMod p) *
            norm2Coeff T a (d2Coeff c (pairV hq i) (spareIdx hq s) (spareIdx hq s))) *
          r0Map T (X i) (z s)) +
      (∑ s : Fin (m - 2 * q), ∑ j : Fin q,
        quadBlk T hq c a (spareIdx hq s) j (l₁ j : ZMod p) (l₂ j : ZMod p) *
          r0Map T (z s) (X j)) +
      (∑ r : Fin (m - 2 * q), ∑ s : Fin (m - 2 * q), if r ≠ s then
        norm2Coeff T a (d2Coeff c (spareIdx hq r) (spareIdx hq s) (spareIdx hq s)) *
          r0Map T (z r) (z s) else 0) +
      (∑ x : Fin m, ∑ y : Fin m, ∑ z' : Fin m,
        if blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z' then
          norm3Map T c a x y z' (w x) (w y) (w z') else 0) := by
  intro w
  -- Helper: split a sum over `Fin m` into `pairU`, `pairV`, and `spareIdx`.
  have hsum_m : ∀ (F : Fin m → ZMod p),
      (∑ r : Fin m, F r) =
        (∑ k : Fin q, (F (pairU hq k) + F (pairV hq k))) +
        (∑ s : Fin (m - 2 * q), F (spareIdx hq s)) := by
    intro F
    let S_u : Finset (Fin m) := Finset.univ.image (pairU hq)
    let S_v : Finset (Fin m) := Finset.univ.image (pairV hq)
    let S_s : Finset (Fin m) := Finset.univ.image (spareIdx hq)
    have hd1 : Disjoint S_u S_v := Finset.disjoint_left.mpr fun r h1 h2 => by
      obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨k₂, _, h⟩ := Finset.mem_image.mp h2
      have := congrArg Fin.val h; dsimp [pairU, pairV] at this; omega
    have hd2 : Disjoint (S_u ∪ S_v) S_s := Finset.disjoint_left.mpr fun r h1 h2 => by
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp h2
      rcases Finset.mem_union.mp h1 with h1 | h1 <;>
        (obtain ⟨k, _, h⟩ := Finset.mem_image.mp h1; have := congrArg Fin.val h;
          dsimp [pairU, pairV, spareIdx] at this; omega)
    have huniv : S_u ∪ S_v ∪ S_s = Finset.univ := by
      ext r; simp only [Finset.mem_univ, iff_true, Finset.mem_union]
      by_cases hr : r.val < 2 * q
      · left
        let k : Fin q := ⟨r.val / 2, by omega⟩
        by_cases hmod : r.val % 2 = 0
        · left
          exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, Fin.ext (by dsimp [pairU, k]; omega)⟩
        · right
          exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, Fin.ext (by dsimp [pairV, k]; omega)⟩
      · right
        exact Finset.mem_image.mpr ⟨⟨r.val - 2 * q, by omega⟩, Finset.mem_univ _,
          Fin.ext (by dsimp [spareIdx]; omega)⟩
    rw [← huniv, Finset.sum_union hd2, Finset.sum_union hd1,
      Finset.sum_image (fun k₁ _ k₂ _ h => Fin.ext (by
        have := congrArg Fin.val h; dsimp [pairU] at this; omega)),
      Finset.sum_image (fun k₁ _ k₂ _ h => Fin.ext (by
        have := congrArg Fin.val h; dsimp [pairV] at this; omega)),
      Finset.sum_image (fun s₁ _ s₂ _ h => Fin.ext (by
        have := congrArg Fin.val h; dsimp [spareIdx] at this; omega)),
      Finset.sum_add_distrib]
  -- Distribute `divP p a` across `crem2R + crem2Mix + crem3`.
  have h2R_div : ∀ r : Fin m, p ^ a ∣ (∑ s : Fin m,
      if blockOf hq r ≠ blockOf hq s then
        (d2Coeff c r s s : ZMod (p ^ t)) * rMap T (w r) (w s) else 0).val ∧
      divP p a (∑ s : Fin m, if blockOf hq r ≠ blockOf hq s then
        (d2Coeff c r s s : ZMod (p ^ t)) * rMap T (w r) (w s) else 0) =
      ∑ s : Fin m, if blockOf hq r ≠ blockOf hq s then
        norm2Coeff T a (d2Coeff c r s s) * r0Map T (w r) (w s) else 0 := fun r => by
    have h := divP_sum Finset.univ ha (fun s => if blockOf hq r ≠ blockOf hq s then
        (d2Coeff c r s s : ZMod (p ^ t)) * rMap T (w r) (w s) else 0) fun s _ => by
      by_cases h1 : blockOf hq r ≠ blockOf hq s
      · rw [ite_eq_left h1]; exact hdiv.1 r s h1 (w r) (w s)
      · rw [ite_eq_right h1]; simp
    refine ⟨h.1, h.2.trans (Finset.sum_congr rfl fun s _ => ?_)⟩
    by_cases h1 : blockOf hq r ≠ blockOf hq s
    · rw [ite_eq_left h1, ite_eq_left h1, divP_mul_rMap_eq_norm2Coeff ha (hdiv.1 r s h1)]
    · rw [ite_eq_right h1, ite_eq_right h1, divP_zero]
  have h2R_all := divP_sum Finset.univ ha (fun r => ∑ s : Fin m,
    if blockOf hq r ≠ blockOf hq s then
      (d2Coeff c r s s : ZMod (p ^ t)) * rMap T (w r) (w s) else 0) fun r _ => (h2R_div r).1
  have h2M_div : ∀ r : Fin m, p ^ a ∣ (∑ j : Fin q,
      if blockOf hq r ≠ pairBlk hq j then
        if p = 2 then
          (d2Mix hq c r j : ZMod (p ^ t)) * tAdd T (w r) (w (pairU hq j)) (w (pairV hq j))
        else ((inv2Int p t * d2Mix hq c r j : ℤ) : ZMod (p ^ t)) *
          pMap T (w r) (w (pairU hq j)) (w (pairV hq j))
      else 0).val ∧
      divP p a (∑ j : Fin q, if blockOf hq r ≠ pairBlk hq j then
        if p = 2 then
          (d2Mix hq c r j : ZMod (p ^ t)) * tAdd T (w r) (w (pairU hq j)) (w (pairV hq j))
        else ((inv2Int p t * d2Mix hq c r j : ℤ) : ZMod (p ^ t)) *
          pMap T (w r) (w (pairU hq j)) (w (pairV hq j))
      else 0) =
      ∑ j : Fin q, if blockOf hq r ≠ pairBlk hq j then
        norm2Coeff T a (d2Mix hq c r j) * ((l₁ j : ZMod p) * (l₂ j : ZMod p)) *
          r0Map T (w r) (X j)
      else 0 := fun r => by
    have h := divP_sum Finset.univ ha (fun j => if blockOf hq r ≠ pairBlk hq j then
        if p = 2 then
          (d2Mix hq c r j : ZMod (p ^ t)) * tAdd T (w r) (w (pairU hq j)) (w (pairV hq j))
        else ((inv2Int p t * d2Mix hq c r j : ℤ) : ZMod (p ^ t)) *
          pMap T (w r) (w (pairU hq j)) (w (pairV hq j))
      else 0) fun j _ => by
      by_cases h1 : blockOf hq r ≠ pairBlk hq j
      · rw [ite_eq_left h1]
        by_cases hp2 : p = 2
        · rw [ite_eq_left hp2]
          exact pow_dvd_mul_tAdd_of_two hp2 ht hself hjac hnontriv ha.le (hdiv.2.1 r j h1) _ _ _
        · rw [ite_eq_right hp2]
          exact pow_dvd_mul_pMap_of_rMap ha.le (hdiv.2.1 r j h1) _ _ _
      · rw [ite_eq_right h1]; simp
    refine ⟨h.1, h.2.trans (Finset.sum_congr rfl fun j _ => ?_)⟩
    by_cases h1 : blockOf hq r ≠ pairBlk hq j
    · rw [ite_eq_left h1, ite_eq_left h1]
      dsimp only [w]
      rw [propVec_pairU, propVec_pairV]
      exact divP_crem2Mix_term_prop ha (hdiv.2.1 r j h1) _ _ _ _
    · rw [ite_eq_right h1, ite_eq_right h1, divP_zero]
  have h2M_all := divP_sum Finset.univ ha (fun r => ∑ j : Fin q,
    if blockOf hq r ≠ pairBlk hq j then
      if p = 2 then
        (d2Mix hq c r j : ZMod (p ^ t)) * tAdd T (w r) (w (pairU hq j)) (w (pairV hq j))
      else ((inv2Int p t * d2Mix hq c r j : ℤ) : ZMod (p ^ t)) *
        pMap T (w r) (w (pairU hq j)) (w (pairV hq j))
    else 0) fun r _ => (h2M_div r).1
  have h3_div : ∀ x y : Fin m, p ^ a ∣ (∑ z' : Fin m,
      if blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z' then
        (e1Coeff c x y z' : ZMod (p ^ t)) * tAdd T (w x) (w y) (w z') +
        (e2Coeff c x y z' : ZMod (p ^ t)) * tAdd T (w y) (w z') (w x) else 0).val ∧
      divP p a (∑ z' : Fin m,
        if blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z' then
          (e1Coeff c x y z' : ZMod (p ^ t)) * tAdd T (w x) (w y) (w z') +
          (e2Coeff c x y z' : ZMod (p ^ t)) * tAdd T (w y) (w z') (w x) else 0) =
      ∑ z' : Fin m, if blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z' then
        norm3Map T c a x y z' (w x) (w y) (w z') else 0 := fun x y => by
    have h := divP_sum Finset.univ ha (fun z' =>
      if blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z' then
        (e1Coeff c x y z' : ZMod (p ^ t)) * tAdd T (w x) (w y) (w z') +
        (e2Coeff c x y z' : ZMod (p ^ t)) * tAdd T (w y) (w z') (w x) else 0) fun z' _ => by
      by_cases h1 : blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z'
      · rw [ite_eq_left h1]; exact hdiv.2.2 x y z' h1.1 h1.2 (w x) (w y) (w z')
      · rw [ite_eq_right h1]; simp
    refine ⟨h.1, h.2.trans (Finset.sum_congr rfl fun z' _ => ?_)⟩
    by_cases h1 : blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z'
    · rw [ite_eq_left h1, ite_eq_left h1]; rfl
    · rw [ite_eq_right h1, ite_eq_right h1, divP_zero]
  have h3_y : ∀ x : Fin m, p ^ a ∣ (∑ y : Fin m, ∑ z' : Fin m,
      if blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z' then
        (e1Coeff c x y z' : ZMod (p ^ t)) * tAdd T (w x) (w y) (w z') +
        (e2Coeff c x y z' : ZMod (p ^ t)) * tAdd T (w y) (w z') (w x) else 0).val ∧
      divP p a (∑ y : Fin m, ∑ z' : Fin m,
        if blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z' then
          (e1Coeff c x y z' : ZMod (p ^ t)) * tAdd T (w x) (w y) (w z') +
          (e2Coeff c x y z' : ZMod (p ^ t)) * tAdd T (w y) (w z') (w x) else 0) =
      ∑ y : Fin m, ∑ z' : Fin m,
        if blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z' then
          norm3Map T c a x y z' (w x) (w y) (w z') else 0 := fun x => by
    have h := divP_sum Finset.univ ha _ fun y _ => (h3_div x y).1
    exact ⟨h.1, h.2.trans (Finset.sum_congr rfl fun y _ => (h3_div x y).2)⟩
  have h3_all := divP_sum Finset.univ ha _ fun x _ => (h3_y x).1
  have h2R_dvd : p ^ a ∣ (crem2R T hq c w).val := h2R_all.1
  have h2M_dvd : p ^ a ∣ (crem2Mix T hq c w).val := h2M_all.1
  have h3_dvd : p ^ a ∣ (crem3 T hq c w).val := h3_all.1
  unfold c0Eval cremEval
  rw [divP_add ha (pow_dvd_add_val ha.le h2R_dvd h2M_dvd) h3_dvd,
    divP_add ha h2R_dvd h2M_dvd]
  have h3_eq : divP p a (crem3 T hq c w) = ∑ x : Fin m, ∑ y : Fin m, ∑ z' : Fin m,
      if blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z' then
        norm3Map T c a x y z' (w x) (w y) (w z') else 0 :=
    h3_all.2.trans (Finset.sum_congr rfl fun x _ => (h3_y x).2)
  rw [h3_eq]
  congr 1
  -- Simplify `divP(crem2R) + divP(crem2Mix)`.
  have h2R_eq : divP p a (crem2R T hq c w) = ∑ r : Fin m, ∑ s : Fin m,
      if blockOf hq r ≠ blockOf hq s then
        norm2Coeff T a (d2Coeff c r s s) * r0Map T (w r) (w s) else 0 :=
    h2R_all.2.trans (Finset.sum_congr rfl fun r _ => (h2R_div r).2)
  have h2M_eq : divP p a (crem2Mix T hq c w) = ∑ r : Fin m, ∑ j : Fin q,
      if blockOf hq r ≠ pairBlk hq j then
        norm2Coeff T a (d2Mix hq c r j) * ((l₁ j : ZMod p) * (l₂ j : ZMod p)) *
          r0Map T (w r) (X j) else 0 :=
    h2M_all.2.trans (Finset.sum_congr rfl fun r _ => (h2M_div r).2)
  rw [h2R_eq, h2M_eq]
  -- Expand inner `s` sum in `h2R_eq` via `hsum_m` and combine with `h2M_eq`.
  have hrow : ∀ r : Fin m,
      (∑ s : Fin m, if blockOf hq r ≠ blockOf hq s then
        norm2Coeff T a (d2Coeff c r s s) * r0Map T (w r) (w s) else 0) +
      (∑ j : Fin q, if blockOf hq r ≠ pairBlk hq j then
        norm2Coeff T a (d2Mix hq c r j) * ((l₁ j : ZMod p) * (l₂ j : ZMod p)) *
          r0Map T (w r) (X j) else 0) =
      (∑ j : Fin q, if blockOf hq r ≠ pairBlk hq j then
        quadBlk T hq c a r j (l₁ j : ZMod p) (l₂ j : ZMod p) * r0Map T (w r) (X j) else 0) +
      (∑ s : Fin (m - 2 * q), if blockOf hq r ≠ spareBlk hq s then
        norm2Coeff T a (d2Coeff c r (spareIdx hq s) (spareIdx hq s)) *
          r0Map T (w r) (z s) else 0) := fun r => by
    rw [hsum_m]
    have hcomb_j : (∑ j : Fin q,
          ((if blockOf hq r ≠ blockOf hq (pairU hq j) then
              norm2Coeff T a (d2Coeff c r (pairU hq j) (pairU hq j)) *
                r0Map T (w r) (w (pairU hq j)) else 0) +
           (if blockOf hq r ≠ blockOf hq (pairV hq j) then
              norm2Coeff T a (d2Coeff c r (pairV hq j) (pairV hq j)) *
                r0Map T (w r) (w (pairV hq j)) else 0))) +
        (∑ j : Fin q, if blockOf hq r ≠ pairBlk hq j then
          norm2Coeff T a (d2Mix hq c r j) * ((l₁ j : ZMod p) * (l₂ j : ZMod p)) *
            r0Map T (w r) (X j) else 0) =
        ∑ j : Fin q, if blockOf hq r ≠ pairBlk hq j then
          quadBlk T hq c a r j (l₁ j : ZMod p) (l₂ j : ZMod p) * r0Map T (w r) (X j) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [blockOf_pairU, blockOf_pairV]
      by_cases hrj : blockOf hq r ≠ pairBlk hq j
      · rw [ite_eq_left hrj, ite_eq_left hrj, ite_eq_left hrj, ite_eq_left hrj]
        by_cases hca : contentR T ≤ a
        · have hc : contentR T < t := by omega
          dsimp only [w]
          rw [propVec_pairU, propVec_pairV, r0Map_zpow_right T hc, r0Map_zpow_right T hc]
          unfold quadBlk; ring
        · unfold quadBlk norm2Coeff; simp [hca]
      · simp [hrj]
    have hsp : (∑ s : Fin (m - 2 * q), if blockOf hq r ≠ blockOf hq (spareIdx hq s) then
          norm2Coeff T a (d2Coeff c r (spareIdx hq s) (spareIdx hq s)) *
            r0Map T (w r) (w (spareIdx hq s)) else 0) =
        ∑ s : Fin (m - 2 * q), if blockOf hq r ≠ spareBlk hq s then
          norm2Coeff T a (d2Coeff c r (spareIdx hq s) (spareIdx hq s)) *
            r0Map T (w r) (z s) else 0 :=
      Finset.sum_congr rfl fun s _ => by
        rw [blockOf_spareIdx]; dsimp only [w]; rw [propVec_spareIdx]
    rw [hsp]
    linear_combination hcomb_j
  rw [← Finset.sum_add_distrib]
  simp_rw [hrow, Finset.sum_add_distrib]
  -- Expand outer `r` sum in both terms via `hsum_m`.
  rw [hsum_m (fun r => ∑ j : Fin q, if blockOf hq r ≠ pairBlk hq j then
      quadBlk T hq c a r j (l₁ j : ZMod p) (l₂ j : ZMod p) * r0Map T (w r) (X j) else 0),
    hsum_m (fun r => ∑ s : Fin (m - 2 * q), if blockOf hq r ≠ spareBlk hq s then
      norm2Coeff T a (d2Coeff c r (spareIdx hq s) (spareIdx hq s)) *
        r0Map T (w r) (z s) else 0)]
  have hpp : (∑ i : Fin q,
        ((∑ j : Fin q, if blockOf hq (pairU hq i) ≠ pairBlk hq j then
            quadBlk T hq c a (pairU hq i) j (l₁ j : ZMod p) (l₂ j : ZMod p) *
              r0Map T (w (pairU hq i)) (X j) else 0) +
         (∑ j : Fin q, if blockOf hq (pairV hq i) ≠ pairBlk hq j then
            quadBlk T hq c a (pairV hq i) j (l₁ j : ZMod p) (l₂ j : ZMod p) *
              r0Map T (w (pairV hq i)) (X j) else 0))) =
      ∑ i : Fin q, ∑ j : Fin q, if i ≠ j then
        pairFormA T hq c a i j (l₁ i : ZMod p) (l₂ i : ZMod p)
          (l₁ j : ZMod p) (l₂ j : ZMod p) * r0Map T (X i) (X j) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [blockOf_pairU, blockOf_pairV]
    have hne_iff : pairBlk hq i ≠ pairBlk hq j ↔ i ≠ j :=
      ⟨fun h hij => h (congrArg _ hij), fun h hblk => h (Fin.ext (by
        have := congrArg Fin.val hblk; dsimp [pairBlk] at this; exact this))⟩
    by_cases hij : i ≠ j
    · rw [ite_eq_left (hne_iff.mpr hij), ite_eq_left (hne_iff.mpr hij), ite_eq_left hij]
      by_cases hca : contentR T ≤ a
      · have hc : contentR T < t := by omega
        dsimp only [w]
        rw [propVec_pairU, propVec_pairV, r0Map_zpow_left T hc, r0Map_zpow_left T hc]
        unfold pairFormA; ring
      · unfold pairFormA quadBlk norm2Coeff; simp [hca]
    · rw [ite_eq_right (mt hne_iff.mp hij), ite_eq_right (mt hne_iff.mp hij),
        ite_eq_right hij, add_zero]
  have hsp_p : (∑ s : Fin (m - 2 * q), ∑ j : Fin q,
        if blockOf hq (spareIdx hq s) ≠ pairBlk hq j then
          quadBlk T hq c a (spareIdx hq s) j (l₁ j : ZMod p) (l₂ j : ZMod p) *
            r0Map T (w (spareIdx hq s)) (X j) else 0) =
      ∑ s : Fin (m - 2 * q), ∑ j : Fin q,
        quadBlk T hq c a (spareIdx hq s) j (l₁ j : ZMod p) (l₂ j : ZMod p) *
          r0Map T (z s) (X j) := by
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => ?_
    rw [blockOf_spareIdx]
    have hne : spareBlk hq s ≠ pairBlk hq j := fun h => by
      have := congrArg Fin.val h; dsimp [spareBlk, pairBlk] at this; omega
    rw [ite_eq_left hne]; dsimp only [w]; rw [propVec_spareIdx]
  have hp_sp : (∑ i : Fin q,
        ((∑ s : Fin (m - 2 * q), if blockOf hq (pairU hq i) ≠ spareBlk hq s then
            norm2Coeff T a (d2Coeff c (pairU hq i) (spareIdx hq s) (spareIdx hq s)) *
              r0Map T (w (pairU hq i)) (z s) else 0) +
         (∑ s : Fin (m - 2 * q), if blockOf hq (pairV hq i) ≠ spareBlk hq s then
            norm2Coeff T a (d2Coeff c (pairV hq i) (spareIdx hq s) (spareIdx hq s)) *
              r0Map T (w (pairV hq i)) (z s) else 0))) =
      ∑ i : Fin q, ∑ s : Fin (m - 2 * q),
        ((l₁ i : ZMod p) *
            norm2Coeff T a (d2Coeff c (pairU hq i) (spareIdx hq s) (spareIdx hq s)) +
         (l₂ i : ZMod p) *
            norm2Coeff T a (d2Coeff c (pairV hq i) (spareIdx hq s) (spareIdx hq s))) *
          r0Map T (X i) (z s) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [blockOf_pairU, blockOf_pairV]
    have hne : pairBlk hq i ≠ spareBlk hq s := fun h => by
      have := congrArg Fin.val h; dsimp [pairBlk, spareBlk] at this; omega
    rw [ite_eq_left hne, ite_eq_left hne]
    by_cases hca : contentR T ≤ a
    · have hc : contentR T < t := by omega
      dsimp only [w]
      rw [propVec_pairU, propVec_pairV, r0Map_zpow_left T hc, r0Map_zpow_left T hc]
      ring
    · unfold norm2Coeff; simp [hca]
  have hss : (∑ r : Fin (m - 2 * q), ∑ s : Fin (m - 2 * q),
        if blockOf hq (spareIdx hq r) ≠ spareBlk hq s then
          norm2Coeff T a (d2Coeff c (spareIdx hq r) (spareIdx hq s) (spareIdx hq s)) *
            r0Map T (w (spareIdx hq r)) (z s) else 0) =
      ∑ r : Fin (m - 2 * q), ∑ s : Fin (m - 2 * q), if r ≠ s then
        norm2Coeff T a (d2Coeff c (spareIdx hq r) (spareIdx hq s) (spareIdx hq s)) *
          r0Map T (z r) (z s) else 0 := by
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [blockOf_spareIdx]
    have hne_iff : spareBlk hq r ≠ spareBlk hq s ↔ r ≠ s :=
      ⟨fun h hrs => h (congrArg _ hrs), fun h hblk => h (Fin.ext (by
        have := congrArg Fin.val hblk; dsimp [spareBlk] at this; omega))⟩
    by_cases hrs : r ≠ s
    · rw [ite_eq_left (hne_iff.mpr hrs), ite_eq_left hrs]; dsimp only [w]; rw [propVec_spareIdx]
    · rw [ite_eq_right (mt hne_iff.mp hrs), ite_eq_right hrs]
  rw [hpp, hsp_p, hp_sp, hss]
  ring

/-! ### 5. `IsPolyMap` lemmas for `R₀` and `norm3Map` -/

/-- `x ↦ R₀(x, y)` is a degree-1 polynomial map on `V`. -/
theorem isPolyMap_r0Map_left [Fact p.Prime] (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hc : contentR T < t) (y : V) : IsPolyMap p 1 (fun x : V => r0Map T x y) := by
  let φ : V →* Multiplicative (ZMod p) :=
    { toFun := fun x => ofAdd (r0Map T x y)
      map_one' := by rw [r0Map_one_left, ofAdd_zero]
      map_mul' := fun x₁ x₂ => by rw [r0Map_mul_left T hc, ofAdd_add] }
  exact IsPolyMap.hom φ

/-- `y ↦ R₀(x, y)` is a degree-2 polynomial map on `V`. -/
theorem isPolyMap_r0Map_right [Fact p.Prime] (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hc : contentR T < t) (x : V) : IsPolyMap p 2 (fun y : V => r0Map T x y) := by
  intro N n _ hpn φ
  classical
  let e : Fin N → V := fun i => φ (ofAdd (Pi.single i 1))
  let F : MvPolynomial (Fin N) ℤ :=
    (∑ i : Fin N, MvPolynomial.C ((r0Map T x (e i)).val : ℤ) * X i ^ 2) +
    (∑ i : Fin N, ∑ j : Fin N, if i < j then
      MvPolynomial.C ((p0Map T x (e i) (e j)).val : ℤ) * (X i * X j) else 0)
  refine ⟨F, ?_, fun z => ?_⟩
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_pow _ _).trans (by rw [totalDegree_X])
    · refine totalDegree_finsetSum_le fun i _ => totalDegree_finsetSum_le fun j _ => ?_
      by_cases hij : i < j
      · rw [ite_eq_left hij]
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add]
        exact (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])
      · rw [ite_eq_right hij, totalDegree_zero]; exact Nat.zero_le _
  · have hsplit : φ (ofAdd z) = ∏ i : Fin N, e i ^ (z i).val := by
      have h1 : z = ∑ i, (z i).val • (Pi.single i (1 : ZMod n) : Fin N → ZMod n) := by
        funext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · rw [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
        · intro i _ hij; rw [Pi.smul_apply, Pi.single_eq_of_ne hij.symm, smul_zero]
        · exact fun h => absurd (Finset.mem_univ j) h
      have h2 : ofAdd z =
          ∏ i, ofAdd (Pi.single i (1 : ZMod n) : Fin N → ZMod n) ^ (z i).val := by
        conv_lhs => rw [h1]; rw [ofAdd_sum]
        exact Finset.prod_congr rfl fun i _ => ofAdd_nsmul _ _
      rw [h2, map_prod]
      exact Finset.prod_congr rfl fun i _ => map_pow φ _ _
    have hprod_r0 : ∀ s : Finset (Fin N),
        r0Map T x (∏ i ∈ s, e i ^ (z i).val) =
          (∑ i ∈ s, ((z i).val : ZMod p) ^ 2 * r0Map T x (e i)) +
          (∑ i ∈ s, ∑ j ∈ s, if i < j then
            ((z i).val : ZMod p) * ((z j).val : ZMod p) * p0Map T x (e i) (e j) else 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [r0Map_one_right]
      | insert a s ha ih =>
        have hp_prod : ∀ s' : Finset (Fin N),
            p0Map T x (e a ^ (z a).val) (∏ j ∈ s', e j ^ (z j).val) =
            ∑ j ∈ s', ((z a).val : ZMod p) * ((z j).val : ZMod p) * p0Map T x (e a) (e j) := by
          intro s'
          induction s' using Finset.induction_on with
          | empty => simp [p0Map_one_right]
          | insert b s' hb iht =>
            rw [Finset.prod_insert hb, p0Map_mul_right T hc, iht, Finset.sum_insert hb]
            congr 1
            have hpow1 : ∀ (k : ℕ) (u v : V),
                p0Map T x (u ^ k) v = (k : ZMod p) * p0Map T x u v := fun k u v => by
              induction k with
              | zero => simp [p0Map_one_mid]
              | succ k ihk =>
                rw [pow_succ, p0Map_mul_mid T hc, ihk, Nat.cast_succ, add_mul, one_mul]
            have hpow2 : ∀ (k : ℕ) (u v : V),
                p0Map T x u (v ^ k) = (k : ZMod p) * p0Map T x u v := fun k u v => by
              induction k with
              | zero => simp [p0Map_one_right]
              | succ k ihk =>
                rw [pow_succ, p0Map_mul_right T hc, ihk, Nat.cast_succ, add_mul, one_mul]
            rw [hpow1, hpow2]; ring
        have hpsym : ∀ u v : V, p0Map T x u v = p0Map T x v u := fun u v => by
          unfold p0Map pMap; rw [add_comm]
        have hr0_pow : r0Map T x (e a ^ (z a).val) =
            ((z a).val : ZMod p) ^ 2 * r0Map T x (e a) := by
          rw [← zpow_natCast, r0Map_zpow_right T hc, Int.cast_natCast]
        rw [Finset.prod_insert ha, r0Map_mul_right T hc, ih, hp_prod, hr0_pow,
          Finset.sum_insert ha, Finset.sum_insert ha]
        have hsplit_s : (∑ j ∈ s, ((z a).val : ZMod p) * ((z j).val : ZMod p) *
              p0Map T x (e a) (e j)) =
            (∑ j ∈ insert a s, if a < j then
              ((z a).val : ZMod p) * ((z j).val : ZMod p) * p0Map T x (e a) (e j) else 0) +
            (∑ i ∈ s, if i < a then
              ((z i).val : ZMod p) * ((z a).val : ZMod p) * p0Map T x (e i) (e a) else 0) := by
          rw [Finset.sum_insert ha, ite_eq_right (lt_irrefl a), zero_add, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : a ≠ j := fun h => ha (h ▸ hj)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [ite_eq_left hlt, ite_eq_right (lt_asymm hlt), add_zero]
          · rw [ite_eq_right (lt_asymm hgt), ite_eq_left hgt, zero_add, hpsym (e j) (e a)]; ring
        have hins_inner : ∀ i ∈ s,
            (∑ j ∈ insert a s, if i < j then
              ((z i).val : ZMod p) * ((z j).val : ZMod p) * p0Map T x (e i) (e j) else 0) =
            (if i < a then ((z i).val : ZMod p) * ((z a).val : ZMod p) * p0Map T x (e i) (e a)
              else 0) +
            (∑ j ∈ s, if i < j then
              ((z i).val : ZMod p) * ((z j).val : ZMod p) * p0Map T x (e i) (e j) else 0) :=
          fun i _ => Finset.sum_insert ha
        rw [Finset.sum_congr rfl hins_inner, Finset.sum_add_distrib]
        linear_combination hsplit_s
    dsimp only
    rw [hsplit, hprod_r0 Finset.univ]
    have hcast : ∀ i : Fin N, ZMod.castHom hpn (ZMod p) (z i) = ((z i).val : ZMod p) := fun i => by
      rw [← map_natCast (ZMod.castHom hpn (ZMod p)), ZMod.natCast_zmod_val]
    simp only [F, evalMod_add, evalMod_sum, evalMod_mul, evalMod_C, evalMod_X, evalMod_pow,
      hcast, Int.cast_natCast, ZMod.natCast_zmod_val]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i < j
      · rw [ite_eq_left hij, ite_eq_left hij, evalMod_mul, evalMod_C, evalMod_mul,
          evalMod_X, evalMod_X, Int.cast_natCast, ZMod.natCast_zmod_val]
        ring
      · rw [ite_eq_right hij, ite_eq_right hij, evalMod_zero]

/-- `(x, y) ↦ R₀(x, y)` is a degree-3 polynomial map on `V × V`. -/
theorem isPolyMap_r0Map_prod [Fact p.Prime] (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hc : contentR T < t) : IsPolyMap p 3 (fun xy : V × V => r0Map T xy.1 xy.2) := by
  let B : (V × V) →* (V × V) → Multiplicative (ZMod p) :=
    { toFun := fun a b => ofAdd (r0Map T a.1 b.2)
      map_one' := funext fun b => by
        change ofAdd (r0Map T 1 b.2) = 1
        rw [r0Map_one_left, ofAdd_zero]
      map_mul' := fun a₁ a₂ => funext fun b => by
        change ofAdd (r0Map T (a₁.1 * a₂.1) b.2) =
          ofAdd (r0Map T a₁.1 b.2) * ofAdd (r0Map T a₂.1 b.2)
        rw [r0Map_mul_left T hc, ofAdd_add] }
  exact IsPolyMap.diag (k := 2) B fun a =>
    (isPolyMap_r0Map_right T hc a.1).comp (MonoidHom.snd V V)

/-- `norm3Map` is trilinear in `(X, Y, Z)` when `PropDivisible` holds at `a < t`. -/
theorem norm3Map_trilin [Fact p.Prime] {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    {hq : 2 * q ≤ m} {c : Fin m → Fin m → Fin m → ℤ} {a : ℕ} (ha : a < t)
    (hdiv : PropDivisible T hq c a) {x y z : Fin m}
    (hxy : blockOf hq x < blockOf hq y) (hyz : blockOf hq y < blockOf hq z) :
    ∃ G : V →* V →* V →* Multiplicative (ZMod p),
      ∀ X Y Z : V, toAdd (G X Y Z) = norm3Map T c a x y z X Y Z := by
  have h1 := hdiv.2.2 x y z hxy hyz
  let g : V → V → V → ZMod (p ^ t) := fun X Y Z =>
    (e1Coeff c x y z : ZMod (p ^ t)) * tAdd T X Y Z +
    (e2Coeff c x y z : ZMod (p ^ t)) * tAdd T Y Z X
  have hg1 : ∀ X₁ X₂ Y Z, g (X₁ * X₂) Y Z = g X₁ Y Z + g X₂ Y Z := fun X₁ X₂ Y Z => by
    dsimp only [g]; rw [tAdd_mul_left, tAdd_mul_right]; ring
  have hg2 : ∀ X Y₁ Y₂ Z, g X (Y₁ * Y₂) Z = g X Y₁ Z + g X Y₂ Z := fun X Y₁ Y₂ Z => by
    dsimp only [g]; rw [tAdd_mul_mid, tAdd_mul_left]; ring
  have hg3 : ∀ X Y Z₁ Z₂, g X Y (Z₁ * Z₂) = g X Y Z₁ + g X Y Z₂ := fun X Y Z₁ Z₂ => by
    dsimp only [g]; rw [tAdd_mul_right, tAdd_mul_mid]; ring
  refine ⟨
    { toFun := fun X =>
        { toFun := fun Y =>
            { toFun := fun Z => ofAdd (norm3Map T c a x y z X Y Z)
              map_one' := by
                change ofAdd (divP p a (g X Y 1)) = 1
                have : g X Y 1 = 0 := by dsimp [g]; rw [tAdd_one_right, tAdd_one_mid]; ring
                rw [this, divP_zero, ofAdd_zero]
              map_mul' := fun Z₁ Z₂ => by
                change ofAdd (divP p a (g X Y (Z₁ * Z₂))) =
                  ofAdd (divP p a (g X Y Z₁)) * ofAdd (divP p a (g X Y Z₂))
                rw [hg3, divP_add ha (h1 X Y Z₁) (h1 X Y Z₂), ofAdd_add] }
          map_one' := MonoidHom.ext fun Z => by
            change ofAdd (divP p a (g X 1 Z)) = 1
            have : g X 1 Z = 0 := by dsimp [g]; rw [tAdd_one_mid, tAdd_one_left]; ring
            rw [this, divP_zero, ofAdd_zero]
          map_mul' := fun Y₁ Y₂ => MonoidHom.ext fun Z => by
            change ofAdd (divP p a (g X (Y₁ * Y₂) Z)) =
              ofAdd (divP p a (g X Y₁ Z)) * ofAdd (divP p a (g X Y₂ Z))
            rw [hg2, divP_add ha (h1 X Y₁ Z) (h1 X Y₂ Z), ofAdd_add] }
      map_one' := MonoidHom.ext fun Y => MonoidHom.ext fun Z => by
        change ofAdd (divP p a (g 1 Y Z)) = 1
        have : g 1 Y Z = 0 := by dsimp [g]; rw [tAdd_one_left, tAdd_one_right]; ring
        rw [this, divP_zero, ofAdd_zero]
      map_mul' := fun X₁ X₂ => MonoidHom.ext fun Y => MonoidHom.ext fun Z => by
        change ofAdd (divP p a (g (X₁ * X₂) Y Z)) =
          ofAdd (divP p a (g X₁ Y Z)) * ofAdd (divP p a (g X₂ Y Z))
        rw [hg1, divP_add ha (h1 X₁ Y Z) (h1 X₂ Y Z), ofAdd_add] },
    fun _ _ _ => rfl⟩

/-! ### 6. Coordinate polynomial bridge for `QuadraticLift.card_zeros_proportional_loop_ge` -/

/-- Expand a trilinear map `F : V → V → V → ZMod (p ^ t)` (whose values are all divisible by
`p ^ a`) along an affine homomorphism `t ↦ (a₀ * ∏ t_i a_i, b₀ * ∏ t_i b_i, c₀ * ∏ t_i c_i)`
into an integral polynomial of degree at most `3` whose `p ^ a`-multiple matches `F` mod `p ^ t`
and whose reduction mod `p` matches `divP p a ∘ F`. -/
theorem poly_of_trilin_div [Fact p.Prime] {N : ℕ} {a : ℕ} (ha : a ≤ t)
    (F : V → V → V → ZMod (p ^ t))
    (hF1 : ∀ x₁ x₂ y z, F (x₁ * x₂) y z = F x₁ y z + F x₂ y z)
    (hF2 : ∀ x y₁ y₂ z, F x (y₁ * y₂) z = F x y₁ z + F x y₂ z)
    (hF3 : ∀ x y z₁ z₂, F x y (z₁ * z₂) = F x y z₁ + F x y z₂)
    (hF0_1 : ∀ y z, F 1 y z = 0) (hF0_2 : ∀ x z, F x 1 z = 0) (hF0_3 : ∀ x y, F x y 1 = 0)
    (hdiv : ∀ x y z : V, p ^ a ∣ (F x y z).val)
    (u₀ v₀ w₀ : V) (u v w : Fin N → V) :
    ∃ P : MvPolynomial (Fin N) ℤ, P.totalDegree ≤ 3 ∧
      (∀ (n : ℕ) [NeZero n] (htn : p ^ t ∣ n) (z : Fin N → ZMod n),
        (p : ZMod (p ^ t)) ^ a *
            evalMod (p ^ t) (fun i => ZMod.castHom htn (ZMod (p ^ t)) (z i)) P =
          F (u₀ * ∏ i, u i ^ (z i).val) (v₀ * ∏ i, v i ^ (z i).val)
            (w₀ * ∏ i, w i ^ (z i).val)) ∧
      (a < t → ∀ (z : Fin N → ZMod p),
        evalMod p z P =
          divP p a (F (u₀ * ∏ i, u i ^ (z i).val) (v₀ * ∏ i, v i ^ (z i).val)
            (w₀ * ∏ i, w i ^ (z i).val))) ∧
      (∀ (i₀ : Fin N),
        ((u i₀ = 1 ∧ v i₀ = 1) ∨ (u i₀ = 1 ∧ w i₀ = 1) ∨ (v i₀ = 1 ∧ w i₀ = 1)) →
        ∀ d : Fin N →₀ ℕ, (∀ j ∈ d.support, j = i₀) → d i₀ ≥ 2 → P.coeff d = 0) := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  let u' : Option (Fin N) → V := fun o => o.elim u₀ u
  let v' : Option (Fin N) → V := fun o => o.elim v₀ v
  let w' : Option (Fin N) → V := fun o => o.elim w₀ w
  let mon : Option (Fin N) → MvPolynomial (Fin N) ℤ := fun o => o.elim 1 X
  let P : MvPolynomial (Fin N) ℤ :=
    ∑ o₁ : Option (Fin N), ∑ o₂ : Option (Fin N), ∑ o₃ : Option (Fin N),
      MvPolynomial.C (((F (u' o₁) (v' o₂) (w' o₃)).val / p ^ a : ℕ) : ℤ) *
        (mon o₁ * mon o₂ * mon o₃)
  have hmon_deg : ∀ o : Option (Fin N), (mon o).totalDegree ≤ 1 := fun o => by
    cases o with
    | none => simp [mon]
    | some i => simp [mon, totalDegree_X]
  have hF_pow1 : ∀ (k : ℕ) (x y z : V), F (x ^ k) y z = (k : ZMod (p ^ t)) * F x y z := by
    intro k x y z; induction k with
    | zero => simp [hF0_1]
    | succ k ih => rw [pow_succ, hF1, ih, Nat.cast_succ, add_mul, one_mul]
  have hF_pow2 : ∀ (k : ℕ) (x y z : V), F x (y ^ k) z = (k : ZMod (p ^ t)) * F x y z := by
    intro k x y z; induction k with
    | zero => simp [hF0_2]
    | succ k ih => rw [pow_succ, hF2, ih, Nat.cast_succ, add_mul, one_mul]
  have hF_pow3 : ∀ (k : ℕ) (x y z : V), F x y (z ^ k) = (k : ZMod (p ^ t)) * F x y z := by
    intro k x y z; induction k with
    | zero => simp [hF0_3]
    | succ k ih => rw [pow_succ, hF3, ih, Nat.cast_succ, add_mul, one_mul]
  have hF_prod1 : ∀ (s : Finset (Option (Fin N))) (f : Option (Fin N) → V) (y z : V),
      F (∏ o ∈ s, f o) y z = ∑ o ∈ s, F (f o) y z := fun s f y z => by
    induction s using Finset.induction_on with
    | empty => simp [hF0_1]
    | insert a s ha ih => rw [Finset.prod_insert ha, hF1, ih, Finset.sum_insert ha]
  have hF_prod2 : ∀ (x : V) (s : Finset (Option (Fin N))) (f : Option (Fin N) → V) (z : V),
      F x (∏ o ∈ s, f o) z = ∑ o ∈ s, F x (f o) z := fun x s f z => by
    induction s using Finset.induction_on with
    | empty => simp [hF0_2]
    | insert a s ha ih => rw [Finset.prod_insert ha, hF2, ih, Finset.sum_insert ha]
  have hF_prod3 : ∀ (x y : V) (s : Finset (Option (Fin N))) (f : Option (Fin N) → V),
      F x y (∏ o ∈ s, f o) = ∑ o ∈ s, F x y (f o) := fun x y s f => by
    induction s using Finset.induction_on with
    | empty => simp [hF0_3]
    | insert a s ha ih => rw [Finset.prod_insert ha, hF3, ih, Finset.sum_insert ha]
  have hexp_F : ∀ (k : Fin N → ℕ),
      F (u₀ * ∏ i, u i ^ k i) (v₀ * ∏ i, v i ^ k i) (w₀ * ∏ i, w i ^ k i) =
      ∑ o₁ : Option (Fin N), ∑ o₂ : Option (Fin N), ∑ o₃ : Option (Fin N),
        ((o₁.elim 1 k : ℕ) : ZMod (p ^ t)) * ((o₂.elim 1 k : ℕ) : ZMod (p ^ t)) *
          ((o₃.elim 1 k : ℕ) : ZMod (p ^ t)) * F (u' o₁) (v' o₂) (w' o₃) := by
    intro k
    have hu : u₀ * ∏ i : Fin N, u i ^ k i = ∏ o : Option (Fin N), u' o ^ o.elim 1 k := by
      rw [Fintype.prod_option]; simp [u']
    have hv : v₀ * ∏ i : Fin N, v i ^ k i = ∏ o : Option (Fin N), v' o ^ o.elim 1 k := by
      rw [Fintype.prod_option]; simp [v']
    have hw : w₀ * ∏ i : Fin N, w i ^ k i = ∏ o : Option (Fin N), w' o ^ o.elim 1 k := by
      rw [Fintype.prod_option]; simp [w']
    rw [hu, hv, hw, hF_prod1]
    refine Finset.sum_congr rfl fun o₁ _ => ?_
    rw [hF_prod2]
    refine Finset.sum_congr rfl fun o₂ _ => ?_
    rw [hF_prod3]
    refine Finset.sum_congr rfl fun o₃ _ => ?_
    rw [hF_pow1, hF_pow2, hF_pow3]; ring
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · refine totalDegree_finsetSum_le fun o₁ _ => totalDegree_finsetSum_le fun o₂ _ =>
      totalDegree_finsetSum_le fun o₃ _ => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add
      ((totalDegree_mul _ _).trans (Nat.add_le_add (hmon_deg o₁) (hmon_deg o₂))) (hmon_deg o₃))
  · intro n _ htn z
    have hcast : ∀ i : Fin N,
        ZMod.castHom htn (ZMod (p ^ t)) (z i) = ((z i).val : ZMod (p ^ t)) := fun i => by
      rw [← map_natCast (ZMod.castHom htn (ZMod (p ^ t))), ZMod.natCast_zmod_val]
    have hmon_ev : ∀ o : Option (Fin N),
        evalMod (p ^ t) (fun i => ZMod.castHom htn (ZMod (p ^ t)) (z i)) (mon o) =
          ((o.elim 1 (fun i => (z i).val) : ℕ) : ZMod (p ^ t)) := fun o => by
      cases o with
      | none => simp [mon, evalMod_one]
      | some i => simp [mon, evalMod_X, hcast]
    rw [hexp_F (fun i => (z i).val)]
    simp only [P, evalMod_sum, evalMod_mul, evalMod_C, hmon_ev, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o₁ _ => Finset.sum_congr rfl fun o₂ _ =>
      Finset.sum_congr rfl fun o₃ _ => ?_
    have hdiv_eq := pow_mul_div_eq (hdiv (u' o₁) (v' o₂) (w' o₃))
    rw [Int.cast_natCast]
    calc (p : ZMod (p ^ t)) ^ a *
          ((((F (u' o₁) (v' o₂) (w' o₃)).val / p ^ a : ℕ) : ZMod (p ^ t)) *
            (((o₁.elim 1 (fun i => (z i).val) : ℕ) : ZMod (p ^ t)) *
             ((o₂.elim 1 (fun i => (z i).val) : ℕ) : ZMod (p ^ t)) *
             ((o₃.elim 1 (fun i => (z i).val) : ℕ) : ZMod (p ^ t))))
        = ((o₁.elim 1 (fun i => (z i).val) : ℕ) : ZMod (p ^ t)) *
          ((o₂.elim 1 (fun i => (z i).val) : ℕ) : ZMod (p ^ t)) *
          ((o₃.elim 1 (fun i => (z i).val) : ℕ) : ZMod (p ^ t)) *
          ((p : ZMod (p ^ t)) ^ a *
            (((F (u' o₁) (v' o₂) (w' o₃)).val / p ^ a : ℕ) : ZMod (p ^ t))) := by ring
      _ = _ := by rw [hdiv_eq]
  · intro hat z
    rw [hexp_F (fun i => (z i).val)]
    have hmon_ev : ∀ o : Option (Fin N),
        evalMod p z (mon o) = ((o.elim 1 (fun i => (z i).val) : ℕ) : ZMod p) := fun o => by
      cases o with
      | none => simp [mon, evalMod_one]
      | some i => simp [mon, evalMod_X]
    let g : Option (Fin N) → Option (Fin N) → Option (Fin N) → ZMod (p ^ t) := fun o₁ o₂ o₃ =>
      ((o₁.elim 1 (fun i => (z i).val) : ℕ) : ZMod (p ^ t)) *
      ((o₂.elim 1 (fun i => (z i).val) : ℕ) : ZMod (p ^ t)) *
      ((o₃.elim 1 (fun i => (z i).val) : ℕ) : ZMod (p ^ t)) * F (u' o₁) (v' o₂) (w' o₃)
    have hterm_div : ∀ o₁ o₂ o₃ : Option (Fin N), p ^ a ∣ (g o₁ o₂ o₃).val ∧
        divP p a (g o₁ o₂ o₃) =
          (((F (u' o₁) (v' o₂) (w' o₃)).val / p ^ a : ℕ) : ZMod p) *
            (((o₁.elim 1 (fun i => (z i).val) : ℕ) : ZMod p) *
             ((o₂.elim 1 (fun i => (z i).val) : ℕ) : ZMod p) *
             ((o₃.elim 1 (fun i => (z i).val) : ℕ) : ZMod p)) := by
      intro o₁ o₂ o₃
      set K : ℕ := o₁.elim 1 (fun i => (z i).val) * o₂.elim 1 (fun i => (z i).val) *
        o₃.elim 1 (fun i => (z i).val)
      have hK : g o₁ o₂ o₃ = (K : ZMod (p ^ t)) * F (u' o₁) (v' o₂) (w' o₃) := by
        simp [g, K]
      rw [hK]
      refine ⟨pow_dvd_nat_mul_val ha K (hdiv _ _ _), ?_⟩
      rw [divP_nat_mul hat K (hdiv _ _ _)]
      unfold divP
      simp only [K, Nat.cast_mul]; ring
    have h1 : ∀ o₁ o₂ : Option (Fin N),
        p ^ a ∣ (∑ o₃ : Option (Fin N), g o₁ o₂ o₃).val ∧
        divP p a (∑ o₃ : Option (Fin N), g o₁ o₂ o₃) =
          ∑ o₃ : Option (Fin N), divP p a (g o₁ o₂ o₃) := fun o₁ o₂ =>
      divP_sum Finset.univ hat (g o₁ o₂) fun o₃ _ => (hterm_div o₁ o₂ o₃).1
    have h2 : ∀ o₁ : Option (Fin N),
        p ^ a ∣ (∑ o₂ : Option (Fin N), ∑ o₃ : Option (Fin N), g o₁ o₂ o₃).val ∧
        divP p a (∑ o₂ : Option (Fin N), ∑ o₃ : Option (Fin N), g o₁ o₂ o₃) =
          ∑ o₂ : Option (Fin N), divP p a (∑ o₃ : Option (Fin N), g o₁ o₂ o₃) := fun o₁ =>
      divP_sum Finset.univ hat (fun o₂ => ∑ o₃, g o₁ o₂ o₃) fun o₂ _ => (h1 o₁ o₂).1
    have h3 := divP_sum Finset.univ hat (fun o₁ => ∑ o₂, ∑ o₃, g o₁ o₂ o₃) fun o₁ _ => (h2 o₁).1
    change evalMod p z P = divP p a (∑ o₁, ∑ o₂, ∑ o₃, g o₁ o₂ o₃)
    rw [h3.2]
    simp only [P, evalMod_sum, evalMod_mul, evalMod_C, hmon_ev, Int.cast_natCast]
    refine Finset.sum_congr rfl fun o₁ _ => ?_
    rw [(h2 o₁).2]
    refine Finset.sum_congr rfl fun o₂ _ => ?_
    rw [(h1 o₁ o₂).2]
    refine Finset.sum_congr rfl fun o₃ _ => ((hterm_div o₁ o₂ o₃).2).symm
  · intro i₀ hor d hd hdi2
    simp only [P, coeff_sum]
    refine Finset.sum_eq_zero fun o₁ _ => Finset.sum_eq_zero fun o₂ _ =>
      Finset.sum_eq_zero fun o₃ _ => ?_
    let e : Option (Fin N) → (Fin N →₀ ℕ) := fun o => o.elim 0 (fun i => Finsupp.single i 1)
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
    by_cases hhit : (o₁ = some i₀ ∧ u i₀ = 1) ∨ (o₂ = some i₀ ∧ v i₀ = 1) ∨
        (o₃ = some i₀ ∧ w i₀ = 1)
    · have h0 : F (u' o₁) (v' o₂) (w' o₃) = 0 := by
        rcases hhit with ⟨rfl, hu⟩ | ⟨rfl, hv⟩ | ⟨rfl, hw⟩
        · simp [u', hu, hF0_1]
        · simp [v', hv, hF0_2]
        · simp [w', hw, hF0_3]
      simp [h0]
    · rw [hmon_eq o₁, hmon_eq o₂, hmon_eq o₃, monomial_mul_monomial, monomial_mul_monomial,
        one_mul, one_mul, C_mul_monomial, mul_one, coeff_monomial]
      refine ite_eq_right fun h => ?_
      have hv := congrArg (fun f : Fin N →₀ ℕ => f i₀) h
      simp only [Finsupp.add_apply, hb] at hv
      by_cases h1 : o₁ = some i₀ <;> by_cases h2 : o₂ = some i₀ <;>
        by_cases h3 : o₃ = some i₀
      all_goals
        simp only [h1, h2, h3, ↓reduceIte] at hv
        first
        | omega
        | (rcases hor with ⟨hu, hv'⟩ | ⟨hu, hw⟩ | ⟨hv', hw⟩
           · first | exact hhit (Or.inl ⟨h1, hu⟩) | exact hhit (Or.inr (Or.inl ⟨h2, hv'⟩))
           · first | exact hhit (Or.inl ⟨h1, hu⟩) | exact hhit (Or.inr (Or.inr ⟨h3, hw⟩))
           · first | exact hhit (Or.inr (Or.inl ⟨h2, hv'⟩)) | exact hhit (Or.inr (Or.inr ⟨h3, hw⟩)))

/-- Expand a `2`-block `d • R(u, v)` term (whose values are divisible by `p ^ a`) into an
integral polynomial of degree at most `3` whose `p ^ a`-multiple matches `d • R` mod `p ^ t`,
whose reduction mod `p` matches `divP p a ∘ (d • R)`, and which has zero pure-`i₀` degree-3 term
whenever `u i₀ = 1 ∨ v i₀ = 1`. -/
theorem poly_of_rMap_div [Fact p.Prime] {N : ℕ} {a : ℕ} (ha : a ≤ t)
    (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (d : ℤ)
    (hdiv : ∀ x y : V, p ^ a ∣ ((d : ZMod (p ^ t)) * rMap T x y).val)
    (u₀ v₀ : V) (u v : Fin N → V) :
    ∃ P : MvPolynomial (Fin N) ℤ, P.totalDegree ≤ 3 ∧
      (∀ (n : ℕ) [NeZero n] (htn : p ^ t ∣ n) (z : Fin N → ZMod n),
        (p : ZMod (p ^ t)) ^ a *
            evalMod (p ^ t) (fun i => ZMod.castHom htn (ZMod (p ^ t)) (z i)) P =
          (d : ZMod (p ^ t)) *
            rMap T (u₀ * ∏ i, u i ^ (z i).val) (v₀ * ∏ i, v i ^ (z i).val)) ∧
      (a < t → ∀ (z : Fin N → ZMod p),
        evalMod p z P =
          divP p a ((d : ZMod (p ^ t)) *
            rMap T (u₀ * ∏ i, u i ^ (z i).val) (v₀ * ∏ i, v i ^ (z i).val))) ∧
      (∀ (i₀ : Fin N), (u i₀ = 1 ∨ v i₀ = 1) →
        ∀ m : Fin N →₀ ℕ, (∀ j ∈ m.support, j = i₀) → m i₀ ≥ 3 → P.coeff m = 0) ∧
      (∀ (i₀ : Fin N), v i₀ = 1 → P.coeff (Finsupp.single i₀ 2) = 0) ∧
      (∀ (i₀ : Fin N), u i₀ = 1 →
        (P.coeff (Finsupp.single i₀ 2) : ZMod p) =
          divP p a ((d : ZMod (p ^ t)) * rMap T u₀ (v i₀))) := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  let u' : Option (Fin N) → V := fun o => o.elim u₀ u
  let v' : Option (Fin N) → V := fun o => o.elim v₀ v
  let mon : Option (Fin N) → MvPolynomial (Fin N) ℤ := fun o => o.elim 1 X
  let e : Option (Fin N) → (Fin N →₀ ℕ) := fun o => o.elim 0 (fun i => Finsupp.single i 1)
  let idx : Option (Fin N) → ℕ := fun o => o.elim 0 (fun i => i.val + 1)
  have hidx_inj : Function.Injective idx := by
    intro a b hab
    cases a <;> cases b <;> simp [idx] at hab ⊢
    exact Fin.ext hab
  let dR : V → V → ZMod (p ^ t) := fun x y => (d : ZMod (p ^ t)) * rMap T x y
  let dP : V → V → V → ZMod (p ^ t) := fun x y₁ y₂ => (d : ZMod (p ^ t)) * pMap T x y₁ y₂
  have hdP_div : ∀ x y₁ y₂ : V, p ^ a ∣ (dP x y₁ y₂).val := fun x y₁ y₂ => by
    have h : dP x y₁ y₂ = dR x (y₁ * y₂) - dR x y₁ - dR x y₂ := by
      dsimp only [dP, dR]; rw [pMap_eq_polar]; ring
    rw [h, sub_eq_add_neg, sub_eq_add_neg]
    exact pow_dvd_add_val ha
      (pow_dvd_add_val ha (hdiv x (y₁ * y₂)) (pow_dvd_neg_val ha (hdiv x y₁)))
      (pow_dvd_neg_val ha (hdiv x y₂))
  let P : MvPolynomial (Fin N) ℤ :=
    (∑ o₁ : Option (Fin N), ∑ o₂ : Option (Fin N),
      MvPolynomial.C (((dR (u' o₁) (v' o₂)).val / p ^ a : ℕ) : ℤ) * (mon o₁ * mon o₂ ^ 2)) +
    (∑ o₁ : Option (Fin N), ∑ o₂ : Option (Fin N), ∑ o₃ : Option (Fin N),
      if idx o₂ < idx o₃ then
        MvPolynomial.C (((dP (u' o₁) (v' o₂) (v' o₃)).val / p ^ a : ℕ) : ℤ) *
          (mon o₁ * mon o₂ * mon o₃)
      else 0)
  have hmon_deg : ∀ o : Option (Fin N), (mon o).totalDegree ≤ 1 := fun o => by
    cases o with
    | none => simp [mon]
    | some i => simp [mon, totalDegree_X]
  -- Exact expansion of `dR(u₀ * ∏ u^k, v₀ * ∏ v^k)` in `ZMod (p ^ t)`.
  have hexp_dR : ∀ (k : Fin N → ℕ),
      dR (u₀ * ∏ i, u i ^ k i) (v₀ * ∏ i, v i ^ k i) =
      (∑ o₁ : Option (Fin N), ∑ o₂ : Option (Fin N),
        ((o₁.elim 1 k : ℕ) : ZMod (p ^ t)) * ((o₂.elim 1 k : ℕ) : ZMod (p ^ t)) ^ 2 *
          dR (u' o₁) (v' o₂)) +
      (∑ o₁ : Option (Fin N), ∑ o₂ : Option (Fin N), ∑ o₃ : Option (Fin N),
        if idx o₂ < idx o₃ then
          ((o₁.elim 1 k : ℕ) : ZMod (p ^ t)) * ((o₂.elim 1 k : ℕ) : ZMod (p ^ t)) *
            ((o₃.elim 1 k : ℕ) : ZMod (p ^ t)) * dP (u' o₁) (v' o₂) (v' o₃)
        else 0) := by
    intro k
    have hdR_mul1 : ∀ x₁ x₂ y, dR (x₁ * x₂) y = dR x₁ y + dR x₂ y := fun x₁ x₂ y => by
      dsimp only [dR]; rw [rMap_mul_left]; ring
    have hdR_one1 : ∀ y, dR 1 y = 0 := fun y => by
      dsimp only [dR, rMap]; rw [tAdd_one_left, mul_zero]
    have hdR_one2 : ∀ x, dR x 1 = 0 := fun x => by
      dsimp only [dR, rMap]; rw [tAdd_one_mid, mul_zero]
    have hdR_pow1 : ∀ (n : ℕ) (x y : V), dR (x ^ n) y = (n : ZMod (p ^ t)) * dR x y :=
      fun n x y => by
        dsimp only [dR]
        simpa [zpow_natCast, mul_left_comm] using congrArg ((d : ZMod (p ^ t)) * ·)
          (rMap_zpow_left T x y (n : ℤ))
    have hdR_pow2 : ∀ (n : ℕ) (x y : V), dR x (y ^ n) = (n : ZMod (p ^ t)) ^ 2 * dR x y :=
      fun n x y => by
        dsimp only [dR]
        simpa [zpow_natCast, mul_left_comm] using congrArg ((d : ZMod (p ^ t)) * ·)
          (rMap_zpow_right T x y (n : ℤ))
    have hdR_mul2 : ∀ x y₁ y₂, dR x (y₁ * y₂) = dR x y₁ + dR x y₂ + dP x y₁ y₂ :=
      fun x y₁ y₂ => by dsimp only [dR, dP]; rw [pMap_eq_polar]; ring
    have hdP_mul2 : ∀ x y₁ y₂ z, dP x (y₁ * y₂) z = dP x y₁ z + dP x y₂ z :=
      fun x y₁ y₂ z => by dsimp only [dP, pMap]; rw [tAdd_mul_mid, tAdd_mul_right]; ring
    have hdP_mul3 : ∀ x y z₁ z₂, dP x y (z₁ * z₂) = dP x y z₁ + dP x y z₂ :=
      fun x y z₁ z₂ => by dsimp only [dP, pMap]; rw [tAdd_mul_right, tAdd_mul_mid]; ring
    have hdP_one2 : ∀ x z, dP x 1 z = 0 := fun x z => by
      dsimp only [dP, pMap]; rw [tAdd_one_mid, tAdd_one_right, add_zero, mul_zero]
    have hdP_one3 : ∀ x y, dP x y 1 = 0 := fun x y => by
      dsimp only [dP, pMap]; rw [tAdd_one_right, tAdd_one_mid, add_zero, mul_zero]
    have hdP_sym : ∀ x y z, dP x y z = dP x z y := fun x y z => by
      dsimp only [dP, pMap]; rw [add_comm]
    have hdP_pow2 : ∀ (n : ℕ) (x y z : V), dP x (y ^ n) z = (n : ZMod (p ^ t)) * dP x y z := by
      intro n x y z; induction n with
      | zero => simp [hdP_one2]
      | succ n ih => rw [pow_succ, hdP_mul2, ih, Nat.cast_succ, add_mul, one_mul]
    have hdP_pow3 : ∀ (n : ℕ) (x y z : V), dP x y (z ^ n) = (n : ZMod (p ^ t)) * dP x y z := by
      intro n x y z; induction n with
      | zero => simp [hdP_one3]
      | succ n ih => rw [pow_succ, hdP_mul3, ih, Nat.cast_succ, add_mul, one_mul]
    have hdR_prod1 : ∀ (s : Finset (Fin N)) (f : Fin N → V) (y : V),
        dR (∏ i ∈ s, f i) y = ∑ i ∈ s, dR (f i) y := fun s f y => by
      induction s using Finset.induction_on with
      | empty => simp [hdR_one1]
      | insert a s ha ih => rw [Finset.prod_insert ha, hdR_mul1, ih, Finset.sum_insert ha]
    have hdR_prod2 : ∀ (x : V) (s : Finset (Option (Fin N))),
        dR x (∏ o ∈ s, v' o ^ (o.elim 1 k)) =
        (∑ o ∈ s, ((o.elim 1 k : ℕ) : ZMod (p ^ t)) ^ 2 * dR x (v' o)) +
        (∑ o₂ ∈ s, ∑ o₃ ∈ s, if idx o₂ < idx o₃ then
          ((o₂.elim 1 k : ℕ) : ZMod (p ^ t)) * ((o₃.elim 1 k : ℕ) : ZMod (p ^ t)) *
            dP x (v' o₂) (v' o₃) else 0) := by
      intro x s
      induction s using Finset.induction_on with
      | empty => simp [hdR_one2]
      | insert a s ha ih =>
        have hP_prod : ∀ s' : Finset (Option (Fin N)),
            dP x (v' a ^ (a.elim 1 k)) (∏ o ∈ s', v' o ^ (o.elim 1 k)) =
            ∑ o ∈ s', ((a.elim 1 k : ℕ) : ZMod (p ^ t)) * ((o.elim 1 k : ℕ) : ZMod (p ^ t)) *
              dP x (v' a) (v' o) := by
          intro s'; induction s' using Finset.induction_on with
          | empty => simp [hdP_one3]
          | insert b s' hb iht =>
            rw [Finset.prod_insert hb, hdP_mul3, iht, Finset.sum_insert hb, hdP_pow2, hdP_pow3]
            ring
        rw [Finset.prod_insert ha, hdR_mul2, ih, hP_prod, hdR_pow2, Finset.sum_insert ha,
          Finset.sum_insert ha]
        have hsplit : (∑ o ∈ s, ((a.elim 1 k : ℕ) : ZMod (p ^ t)) *
              ((o.elim 1 k : ℕ) : ZMod (p ^ t)) * dP x (v' a) (v' o)) =
            (∑ o₃ ∈ insert a s, if idx a < idx o₃ then
              ((a.elim 1 k : ℕ) : ZMod (p ^ t)) * ((o₃.elim 1 k : ℕ) : ZMod (p ^ t)) *
                dP x (v' a) (v' o₃) else 0) +
            (∑ o₂ ∈ s, if idx o₂ < idx a then
              ((o₂.elim 1 k : ℕ) : ZMod (p ^ t)) * ((a.elim 1 k : ℕ) : ZMod (p ^ t)) *
                dP x (v' o₂) (v' a) else 0) := by
          rw [Finset.sum_insert ha, ite_eq_right (lt_irrefl _), zero_add, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun o ho => ?_
          have hne : idx a ≠ idx o := fun h => ha (hidx_inj h ▸ ho)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [ite_eq_left hlt, ite_eq_right (lt_asymm hlt), add_zero]
          · rw [ite_eq_right (lt_asymm hgt), ite_eq_left hgt, zero_add, hdP_sym x (v' o) (v' a)]
            ring
        have hins : ∀ o₂ ∈ s,
            (∑ o₃ ∈ insert a s, if idx o₂ < idx o₃ then
              ((o₂.elim 1 k : ℕ) : ZMod (p ^ t)) * ((o₃.elim 1 k : ℕ) : ZMod (p ^ t)) *
                dP x (v' o₂) (v' o₃) else 0) =
            (if idx o₂ < idx a then
              ((o₂.elim 1 k : ℕ) : ZMod (p ^ t)) * ((a.elim 1 k : ℕ) : ZMod (p ^ t)) *
                dP x (v' o₂) (v' a) else 0) +
            (∑ o₃ ∈ s, if idx o₂ < idx o₃ then
              ((o₂.elim 1 k : ℕ) : ZMod (p ^ t)) * ((o₃.elim 1 k : ℕ) : ZMod (p ^ t)) *
                dP x (v' o₂) (v' o₃) else 0) := fun o₂ _ => Finset.sum_insert ha
        rw [Finset.sum_congr rfl hins, Finset.sum_add_distrib]
        linear_combination hsplit
    have hv_prod : v₀ * ∏ i : Fin N, v i ^ k i = ∏ o : Option (Fin N), v' o ^ (o.elim 1 k) := by
      rw [Fintype.prod_option]; simp [v']
    have hu_prod : ∀ y : V, dR (u₀ * ∏ i, u i ^ k i) y =
        ∑ o₁ : Option (Fin N), ((o₁.elim 1 k : ℕ) : ZMod (p ^ t)) * dR (u' o₁) y := fun y => by
      rw [hdR_mul1, hdR_prod1, Fintype.sum_option]
      simp [u', hdR_pow1]
    rw [hv_prod, hu_prod]
    simp_rw [hdR_prod2, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun o₁ _ => Finset.sum_congr rfl fun o₂ _ => by ring
    · refine Finset.sum_congr rfl fun o₁ _ => Finset.sum_congr rfl fun o₂ _ =>
        Finset.sum_congr rfl fun o₃ _ => ?_
      by_cases h : idx o₂ < idx o₃
      · rw [ite_eq_left h, ite_eq_left h]; ring
      · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine totalDegree_finsetSum_le fun o₁ _ => totalDegree_finsetSum_le fun o₂ _ =>
        (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      have h1 := hmon_deg o₁
      have h2 := (totalDegree_pow (mon o₂) 2).trans (Nat.mul_le_mul_left 2 (hmon_deg o₂))
      exact (totalDegree_mul _ _).trans (by omega)
    · refine totalDegree_finsetSum_le fun o₁ _ => totalDegree_finsetSum_le fun o₂ _ =>
        totalDegree_finsetSum_le fun o₃ _ => ?_
      by_cases h : idx o₂ < idx o₃
      · rw [ite_eq_left h]
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add]
        exact (totalDegree_mul _ _).trans (Nat.add_le_add
          ((totalDegree_mul _ _).trans (Nat.add_le_add (hmon_deg o₁) (hmon_deg o₂))) (hmon_deg o₃))
      · rw [ite_eq_right h, totalDegree_zero]; exact Nat.zero_le _
  · intro n _ htn z
    have hcast : ∀ i : Fin N,
        ZMod.castHom htn (ZMod (p ^ t)) (z i) = ((z i).val : ZMod (p ^ t)) := fun i => by
      rw [← map_natCast (ZMod.castHom htn (ZMod (p ^ t))), ZMod.natCast_zmod_val]
    have hmon_ev : ∀ o : Option (Fin N),
        evalMod (p ^ t) (fun i => ZMod.castHom htn (ZMod (p ^ t)) (z i)) (mon o) =
          ((o.elim 1 (fun i => (z i).val) : ℕ) : ZMod (p ^ t)) := fun o => by
      cases o with
      | none => simp [mon, evalMod_one]
      | some i => simp [mon, evalMod_X, hcast]
    change (p : ZMod (p ^ t)) ^ a * _ = dR _ _
    rw [hexp_dR (fun i => (z i).val)]
    simp only [P, evalMod_add, mul_add, evalMod_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun o₁ _ => Finset.sum_congr rfl fun o₂ _ => ?_
      rw [evalMod_mul, evalMod_C, evalMod_mul, evalMod_pow, hmon_ev, hmon_ev, Int.cast_natCast]
      have hdiv_eq := pow_mul_div_eq (hdiv (u' o₁) (v' o₂))
      calc (p : ZMod (p ^ t)) ^ a *
            ((((dR (u' o₁) (v' o₂)).val / p ^ a : ℕ) : ZMod (p ^ t)) *
              (((o₁.elim 1 (fun i => (z i).val) : ℕ) : ZMod (p ^ t)) *
               ((o₂.elim 1 (fun i => (z i).val) : ℕ) : ZMod (p ^ t)) ^ 2))
          = ((o₁.elim 1 (fun i => (z i).val) : ℕ) : ZMod (p ^ t)) *
            ((o₂.elim 1 (fun i => (z i).val) : ℕ) : ZMod (p ^ t)) ^ 2 *
            ((p : ZMod (p ^ t)) ^ a *
              (((dR (u' o₁) (v' o₂)).val / p ^ a : ℕ) : ZMod (p ^ t))) := by ring
        _ = _ := by rw [hdiv_eq]
    · refine Finset.sum_congr rfl fun o₁ _ => Finset.sum_congr rfl fun o₂ _ =>
        Finset.sum_congr rfl fun o₃ _ => ?_
      by_cases h : idx o₂ < idx o₃
      · rw [ite_eq_left h, ite_eq_left h, evalMod_mul, evalMod_C, evalMod_mul, evalMod_mul,
          hmon_ev, hmon_ev, hmon_ev, Int.cast_natCast]
        have hdiv_eq := pow_mul_div_eq (hdP_div (u' o₁) (v' o₂) (v' o₃))
        calc (p : ZMod (p ^ t)) ^ a *
              ((((dP (u' o₁) (v' o₂) (v' o₃)).val / p ^ a : ℕ) : ZMod (p ^ t)) *
                (((o₁.elim 1 (fun i => (z i).val) : ℕ) : ZMod (p ^ t)) *
                 ((o₂.elim 1 (fun i => (z i).val) : ℕ) : ZMod (p ^ t)) *
                 ((o₃.elim 1 (fun i => (z i).val) : ℕ) : ZMod (p ^ t))))
            = ((o₁.elim 1 (fun i => (z i).val) : ℕ) : ZMod (p ^ t)) *
              ((o₂.elim 1 (fun i => (z i).val) : ℕ) : ZMod (p ^ t)) *
              ((o₃.elim 1 (fun i => (z i).val) : ℕ) : ZMod (p ^ t)) *
              ((p : ZMod (p ^ t)) ^ a *
                (((dP (u' o₁) (v' o₂) (v' o₃)).val / p ^ a : ℕ) : ZMod (p ^ t))) := by ring
          _ = _ := by rw [hdiv_eq]
      · rw [ite_eq_right h, ite_eq_right h, evalMod_zero, mul_zero]
  · intro hat z
    change _ = divP p a (dR _ _)
    rw [hexp_dR (fun i => (z i).val)]
    have hmon_ev : ∀ o : Option (Fin N),
        evalMod p z (mon o) = ((o.elim 1 (fun i => (z i).val) : ℕ) : ZMod p) := fun o => by
      cases o with
      | none => simp [mon, evalMod_one]
      | some i => simp [mon, evalMod_X]
    let gA : Option (Fin N) → Option (Fin N) → ZMod (p ^ t) := fun o₁ o₂ =>
      ((o₁.elim 1 (fun i => (z i).val) : ℕ) : ZMod (p ^ t)) *
      ((o₂.elim 1 (fun i => (z i).val) : ℕ) : ZMod (p ^ t)) ^ 2 * dR (u' o₁) (v' o₂)
    let gB : Option (Fin N) → Option (Fin N) → Option (Fin N) → ZMod (p ^ t) := fun o₁ o₂ o₃ =>
      if idx o₂ < idx o₃ then
        ((o₁.elim 1 (fun i => (z i).val) : ℕ) : ZMod (p ^ t)) *
        ((o₂.elim 1 (fun i => (z i).val) : ℕ) : ZMod (p ^ t)) *
        ((o₃.elim 1 (fun i => (z i).val) : ℕ) : ZMod (p ^ t)) * dP (u' o₁) (v' o₂) (v' o₃)
      else 0
    have hA_term : ∀ o₁ o₂ : Option (Fin N), p ^ a ∣ (gA o₁ o₂).val ∧
        divP p a (gA o₁ o₂) =
          (((dR (u' o₁) (v' o₂)).val / p ^ a : ℕ) : ZMod p) *
            (((o₁.elim 1 (fun i => (z i).val) : ℕ) : ZMod p) *
             ((o₂.elim 1 (fun i => (z i).val) : ℕ) : ZMod p) ^ 2) := fun o₁ o₂ => by
      set K : ℕ := o₁.elim 1 (fun i => (z i).val) * (o₂.elim 1 (fun i => (z i).val)) ^ 2
      have hK : gA o₁ o₂ = (K : ZMod (p ^ t)) * dR (u' o₁) (v' o₂) := by simp [gA, K]
      rw [hK]
      refine ⟨pow_dvd_nat_mul_val ha K (hdiv _ _), ?_⟩
      rw [divP_nat_mul hat K (hdiv _ _)]
      unfold divP; simp only [K, Nat.cast_mul, Nat.cast_pow]; ring
    have hB_term : ∀ o₁ o₂ o₃ : Option (Fin N), p ^ a ∣ (gB o₁ o₂ o₃).val ∧
        divP p a (gB o₁ o₂ o₃) =
          if idx o₂ < idx o₃ then
            (((dP (u' o₁) (v' o₂) (v' o₃)).val / p ^ a : ℕ) : ZMod p) *
              (((o₁.elim 1 (fun i => (z i).val) : ℕ) : ZMod p) *
               ((o₂.elim 1 (fun i => (z i).val) : ℕ) : ZMod p) *
               ((o₃.elim 1 (fun i => (z i).val) : ℕ) : ZMod p))
          else 0 := fun o₁ o₂ o₃ => by
      dsimp only [gB]
      by_cases h : idx o₂ < idx o₃
      · rw [ite_eq_left h, ite_eq_left h]
        set K : ℕ := o₁.elim 1 (fun i => (z i).val) * o₂.elim 1 (fun i => (z i).val) *
          o₃.elim 1 (fun i => (z i).val)
        have hK : ((o₁.elim 1 (fun i => (z i).val) : ℕ) : ZMod (p ^ t)) *
            ((o₂.elim 1 (fun i => (z i).val) : ℕ) : ZMod (p ^ t)) *
            ((o₃.elim 1 (fun i => (z i).val) : ℕ) : ZMod (p ^ t)) = (K : ZMod (p ^ t)) := by
          simp [K]
        rw [hK]
        refine ⟨pow_dvd_nat_mul_val ha K (hdP_div _ _ _), ?_⟩
        rw [divP_nat_mul hat K (hdP_div _ _ _)]
        unfold divP; simp only [K, Nat.cast_mul]; ring
      · rw [ite_eq_right h, ite_eq_right h]; simp [divP_zero]
    have hA1 : ∀ o₁, p ^ a ∣ (∑ o₂, gA o₁ o₂).val ∧
        divP p a (∑ o₂, gA o₁ o₂) = ∑ o₂, divP p a (gA o₁ o₂) := fun o₁ =>
      divP_sum Finset.univ hat (gA o₁) fun o₂ _ => (hA_term o₁ o₂).1
    have hA2 := divP_sum Finset.univ hat (fun o₁ => ∑ o₂, gA o₁ o₂) fun o₁ _ => (hA1 o₁).1
    have hB1 : ∀ o₁ o₂, p ^ a ∣ (∑ o₃, gB o₁ o₂ o₃).val ∧
        divP p a (∑ o₃, gB o₁ o₂ o₃) = ∑ o₃, divP p a (gB o₁ o₂ o₃) := fun o₁ o₂ =>
      divP_sum Finset.univ hat (gB o₁ o₂) fun o₃ _ => (hB_term o₁ o₂ o₃).1
    have hB2 : ∀ o₁, p ^ a ∣ (∑ o₂, ∑ o₃, gB o₁ o₂ o₃).val ∧
        divP p a (∑ o₂, ∑ o₃, gB o₁ o₂ o₃) = ∑ o₂, divP p a (∑ o₃, gB o₁ o₂ o₃) := fun o₁ =>
      divP_sum Finset.univ hat (fun o₂ => ∑ o₃, gB o₁ o₂ o₃) fun o₂ _ => (hB1 o₁ o₂).1
    have hB3 := divP_sum Finset.univ hat (fun o₁ => ∑ o₂, ∑ o₃, gB o₁ o₂ o₃) fun o₁ _ => (hB2 o₁).1
    change evalMod p z P = divP p a ((∑ o₁, ∑ o₂, gA o₁ o₂) + ∑ o₁, ∑ o₂, ∑ o₃, gB o₁ o₂ o₃)
    rw [divP_add hat hA2.1 hB3.1, hA2.2, hB3.2]
    simp only [P, evalMod_add, evalMod_sum]
    congr 1
    · refine Finset.sum_congr rfl fun o₁ _ => ?_
      rw [(hA1 o₁).2]
      refine Finset.sum_congr rfl fun o₂ _ => ?_
      rw [(hA_term o₁ o₂).2, evalMod_mul, evalMod_C, evalMod_mul, evalMod_pow, hmon_ev, hmon_ev,
        Int.cast_natCast]
    · refine Finset.sum_congr rfl fun o₁ _ => ?_
      rw [(hB2 o₁).2]
      refine Finset.sum_congr rfl fun o₂ _ => ?_
      rw [(hB1 o₁ o₂).2]
      refine Finset.sum_congr rfl fun o₃ _ => ?_
      rw [(hB_term o₁ o₂ o₃).2]
      by_cases h : idx o₂ < idx o₃
      · rw [ite_eq_left h, ite_eq_left h, evalMod_mul, evalMod_C, evalMod_mul, evalMod_mul,
          hmon_ev, hmon_ev, hmon_ev, Int.cast_natCast]
      · rw [ite_eq_right h, ite_eq_right h, evalMod_zero]
  · intro i₀ hor d hd hdi3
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
    simp only [P, poly_coeff_add, coeff_sum]
    have h1 : (∑ o₁ : Option (Fin N), ∑ o₂ : Option (Fin N),
        (MvPolynomial.C (((dR (u' o₁) (v' o₂)).val / p ^ a : ℕ) : ℤ) *
          (mon o₁ * mon o₂ ^ 2)).coeff d) = 0 := by
      refine Finset.sum_eq_zero fun o₁ _ => Finset.sum_eq_zero fun o₂ _ => ?_
      by_cases hall : o₁ = some i₀ ∧ o₂ = some i₀
      · rcases hall with ⟨rfl, rfl⟩
        have h0 : dR (u' (some i₀)) (v' (some i₀)) = 0 := by
          rcases hor with hu | hv
          · simp [dR, rMap, u', hu, tAdd_one_left]
          · simp [dR, rMap, v', hv, tAdd_one_mid]
        simp [h0]
      · rw [hmon_eq o₁, hmon_eq o₂, sq, monomial_mul_monomial, monomial_mul_monomial, one_mul,
          one_mul, C_mul_monomial, mul_one, coeff_monomial]
        refine ite_eq_right fun h => ?_
        have hv := congrArg (fun f : Fin N →₀ ℕ => f i₀) h
        simp only [Finsupp.add_apply, hb] at hv
        by_cases h1 : o₁ = some i₀ <;> by_cases h2 : o₂ = some i₀
        · exact hall ⟨h1, h2⟩
        all_goals simp only [h1, h2, ↓reduceIte] at hv; omega
    have h2 : (∑ o₁ : Option (Fin N), ∑ o₂ : Option (Fin N), ∑ o₃ : Option (Fin N),
        (if idx o₂ < idx o₃ then
          MvPolynomial.C (((dP (u' o₁) (v' o₂) (v' o₃)).val / p ^ a : ℕ) : ℤ) *
            (mon o₁ * mon o₂ * mon o₃)
        else 0).coeff d) = 0 := by
      refine Finset.sum_eq_zero fun o₁ _ => Finset.sum_eq_zero fun o₂ _ =>
        Finset.sum_eq_zero fun o₃ _ => ?_
      by_cases hlt : idx o₂ < idx o₃
      · rw [ite_eq_left hlt, hmon_eq o₁, hmon_eq o₂, hmon_eq o₃, monomial_mul_monomial,
          monomial_mul_monomial, one_mul, one_mul, C_mul_monomial, mul_one, coeff_monomial]
        refine ite_eq_right fun h => ?_
        have hne23 : o₂ ≠ o₃ := fun heq => lt_irrefl (idx o₂) (heq ▸ hlt)
        have hv := congrArg (fun f : Fin N →₀ ℕ => f i₀) h
        simp only [Finsupp.add_apply, hb] at hv
        by_cases h1 : o₁ = some i₀ <;> by_cases h2 : o₂ = some i₀ <;>
          by_cases h3 : o₃ = some i₀
        · exact hne23 (h2.trans h3.symm)
        all_goals simp only [h1, h2, h3, ↓reduceIte] at hv; omega
      · rw [ite_eq_right hlt, poly_coeff_zero]
    rw [h1, h2, add_zero]
  · intro i₀ hv0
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
    simp only [P, poly_coeff_add, coeff_sum]
    have h1 : (∑ o₁ : Option (Fin N), ∑ o₂ : Option (Fin N),
        (MvPolynomial.C (((dR (u' o₁) (v' o₂)).val / p ^ a : ℕ) : ℤ) *
          (mon o₁ * mon o₂ ^ 2)).coeff (Finsupp.single i₀ 2)) = 0 := by
      refine Finset.sum_eq_zero fun o₁ _ => Finset.sum_eq_zero fun o₂ _ => ?_
      by_cases h2 : o₂ = some i₀
      · subst h2; simp [dR, rMap, v', hv0, tAdd_one_mid]
      · rw [hmon_eq o₁, hmon_eq o₂, sq, monomial_mul_monomial, monomial_mul_monomial, one_mul,
          one_mul, C_mul_monomial, mul_one, coeff_monomial]
        refine ite_eq_right fun h => ?_
        have hv := congrArg (fun f : Fin N →₀ ℕ => f i₀) h
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, hb, h2, ↓reduceIte] at hv
        by_cases h1 : o₁ = some i₀ <;> simp [h1] at hv
    have h2 : (∑ o₁ : Option (Fin N), ∑ o₂ : Option (Fin N), ∑ o₃ : Option (Fin N),
        (if idx o₂ < idx o₃ then
          MvPolynomial.C (((dP (u' o₁) (v' o₂) (v' o₃)).val / p ^ a : ℕ) : ℤ) *
            (mon o₁ * mon o₂ * mon o₃)
        else 0).coeff (Finsupp.single i₀ 2)) = 0 := by
      refine Finset.sum_eq_zero fun o₁ _ => Finset.sum_eq_zero fun o₂ _ =>
        Finset.sum_eq_zero fun o₃ _ => ?_
      by_cases hlt : idx o₂ < idx o₃
      · rw [ite_eq_left hlt]
        by_cases h23 : o₂ = some i₀ ∨ o₃ = some i₀
        · rcases h23 with rfl | rfl
          · simp [dP, pMap, v', hv0, tAdd_one_mid, tAdd_one_right]
          · simp [dP, pMap, v', hv0, tAdd_one_mid, tAdd_one_right]
        · push Not at h23
          rw [hmon_eq o₁, hmon_eq o₂, hmon_eq o₃, monomial_mul_monomial, monomial_mul_monomial,
            one_mul, one_mul, C_mul_monomial, mul_one, coeff_monomial]
          refine ite_eq_right fun h => ?_
          have hv := congrArg (fun f : Fin N →₀ ℕ => f i₀) h
          simp only [Finsupp.add_apply, Finsupp.single_eq_same, hb, h23.1, h23.2, ↓reduceIte] at hv
          by_cases h1 : o₁ = some i₀ <;> simp [h1] at hv
      · rw [ite_eq_right hlt, poly_coeff_zero]
    rw [h1, h2, add_zero]
  · intro i₀ hu0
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
    simp only [P, poly_coeff_add, coeff_sum]
    have h2 : (∑ o₁ : Option (Fin N), ∑ o₂ : Option (Fin N), ∑ o₃ : Option (Fin N),
        (if idx o₂ < idx o₃ then
          MvPolynomial.C (((dP (u' o₁) (v' o₂) (v' o₃)).val / p ^ a : ℕ) : ℤ) *
            (mon o₁ * mon o₂ * mon o₃)
        else 0).coeff (Finsupp.single i₀ 2)) = 0 := by
      refine Finset.sum_eq_zero fun o₁ _ => Finset.sum_eq_zero fun o₂ _ =>
        Finset.sum_eq_zero fun o₃ _ => ?_
      by_cases hlt : idx o₂ < idx o₃
      · rw [ite_eq_left hlt]
        by_cases h1 : o₁ = some i₀
        · subst h1; simp [dP, pMap, u', hu0, tAdd_one_left]
        · rw [hmon_eq o₁, hmon_eq o₂, hmon_eq o₃, monomial_mul_monomial, monomial_mul_monomial,
            one_mul, one_mul, C_mul_monomial, mul_one, coeff_monomial]
          refine ite_eq_right fun h => ?_
          have hne23 : o₂ ≠ o₃ := fun heq => lt_irrefl (idx o₂) (heq ▸ hlt)
          have hv := congrArg (fun f : Fin N →₀ ℕ => f i₀) h
          simp only [Finsupp.add_apply, Finsupp.single_eq_same, hb, h1, ↓reduceIte] at hv
          by_cases h2 : o₂ = some i₀ <;> by_cases h3 : o₃ = some i₀
          · exact hne23 (h2.trans h3.symm)
          all_goals simp [h2, h3] at hv
      · rw [ite_eq_right hlt, poly_coeff_zero]
    have h1 : (∑ o₁ : Option (Fin N), ∑ o₂ : Option (Fin N),
        (MvPolynomial.C (((dR (u' o₁) (v' o₂)).val / p ^ a : ℕ) : ℤ) *
          (mon o₁ * mon o₂ ^ 2)).coeff (Finsupp.single i₀ 2)) =
        (((dR u₀ (v i₀)).val / p ^ a : ℕ) : ℤ) := by
      rw [Finset.sum_eq_single (none : Option (Fin N))]
      · rw [Finset.sum_eq_single (some i₀)]
        · rw [hmon_eq none, hmon_eq (some i₀), sq, monomial_mul_monomial, monomial_mul_monomial,
            one_mul, one_mul, C_mul_monomial, mul_one, coeff_monomial]
          have heq : e none + (e (some i₀) + e (some i₀)) = Finsupp.single i₀ 2 := by
            ext j; by_cases hj : j = i₀
            · subst hj; simp [e]
            · simp [e, hj, Finsupp.single_eq_of_ne]
          rw [ite_eq_left heq]; rfl
        · intro o₂ _ ho₂
          rw [hmon_eq none, hmon_eq o₂, sq, monomial_mul_monomial, monomial_mul_monomial, one_mul,
            one_mul, C_mul_monomial, mul_one, coeff_monomial]
          refine ite_eq_right fun h => ?_
          have hv := congrArg (fun f : Fin N →₀ ℕ => f i₀) h
          simp only [Finsupp.add_apply, Finsupp.single_eq_same, hb, ho₂, ↓reduceIte] at hv
          norm_num at hv
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro o₁ _ ho₁
        refine Finset.sum_eq_zero fun o₂ _ => ?_
        by_cases h10 : o₁ = some i₀
        · subst h10; simp [dR, rMap, u', hu0, tAdd_one_left]
        · rw [hmon_eq o₁, hmon_eq o₂, sq, monomial_mul_monomial, monomial_mul_monomial, one_mul,
            one_mul, C_mul_monomial, mul_one, coeff_monomial]
          refine ite_eq_right fun h => ?_
          cases o₁ with
          | none => exact ho₁ rfl
          | some j =>
            have hji : j ≠ i₀ := fun heq => h10 (congrArg some heq)
            have hv := congrArg (fun f : Fin N →₀ ℕ => f j) h
            simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hji] at hv
            have h1j : e (some j) j = 1 := by simp [e]
            omega
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2, add_zero, Int.cast_natCast]; rfl

/-- **Coordinate polynomial bridge for `cremEval`:**
Given `PropDivisible T hq c a` (`a ≤ t`) and affine generator coordinates
`w_0 : Fin m → V`, `w_g : Fin N → Fin m → V` on `Fin N` coordinates, produces an integral
polynomial `C_poly : MvPolynomial (Fin N) ℤ` of degree at most `3` such that:
1. `(p ^ a) * C_poly(z) = cremEval T hq c (w_0 * ∏ w_g^z)` modulo `p ^ t`;
2. when `a < t`, `C_poly(z) mod p = c0Eval T hq c a (w_0 * ∏ w_g^z)`;
3. for any coordinate `i₀ : Fin N` such that `w_g i₀` is supported on a single coordinate `r₀`,
   `C_poly` has zero pure-`i₀` coefficient of degree `≥ 3` and explicit quadratic coefficient
   on axis `i₀` (so `C_poly(t₀ • e_{i₀}) mod p` has degree `≤ 2` and known `t₀^2` coefficient,
   even at `p = 2`!). -/
theorem exists_crem_poly_of_propVal [Fact p.Prime] (ht : 1 ≤ t)
    {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0) {hq : 2 * q ≤ m}
    {c : Fin m → Fin m → Fin m → ℤ} {a : ℕ} (ha : a ≤ t) (hdiv : PropDivisible T hq c a)
    {N : ℕ} (w₀ : Fin m → V) (wg : Fin N → Fin m → V) :
    ∃ C_poly : MvPolynomial (Fin N) ℤ, C_poly.totalDegree ≤ 3 ∧
      (∀ (n : ℕ) [NeZero n] (htn : p ^ t ∣ n) (z : Fin N → ZMod n),
        (p : ZMod (p ^ t)) ^ a *
            evalMod (p ^ t) (fun i => ZMod.castHom htn (ZMod (p ^ t)) (z i)) C_poly =
          cremEval T hq c (fun r => w₀ r * ∏ i, wg i r ^ (z i).val)) ∧
      (a < t → ∀ (z : Fin N → ZMod p),
        evalMod p z C_poly =
          c0Eval T hq c a (fun r => w₀ r * ∏ i, wg i r ^ (z i).val)) ∧
      (∀ (i₀ : Fin N) (r₀ : Fin m),
        (∀ r : Fin m, r ≠ r₀ → wg i₀ r = 1) →
        (∀ d : Fin N →₀ ℕ, (∀ j ∈ d.support, j = i₀) → d i₀ ≥ 3 → C_poly.coeff d = 0) ∧
        (C_poly.coeff (Finsupp.single i₀ 2) : ZMod p) =
          ∑ r : Fin m, if blockOf hq r ≠ blockOf hq r₀ then
            divP p a ((d2Coeff c r r₀ r₀ : ZMod (p ^ t)) * rMap T (w₀ r) (wg i₀ r₀)) else 0) := by
  classical
  -- Build a polynomial for each term of `crem2R`, `crem2Mix`, and `crem3`.
  have h2R : ∀ r s : Fin m, ∃ P : MvPolynomial (Fin N) ℤ, P.totalDegree ≤ 3 ∧
      (∀ (n : ℕ) [NeZero n] (htn : p ^ t ∣ n) (z : Fin N → ZMod n),
        (p : ZMod (p ^ t)) ^ a *
            evalMod (p ^ t) (fun i => ZMod.castHom htn (ZMod (p ^ t)) (z i)) P =
          if blockOf hq r ≠ blockOf hq s then
            (d2Coeff c r s s : ZMod (p ^ t)) *
              rMap T (w₀ r * ∏ i, wg i r ^ (z i).val) (w₀ s * ∏ i, wg i s ^ (z i).val)
          else 0) ∧
      (a < t → ∀ (z : Fin N → ZMod p),
        evalMod p z P = divP p a (if blockOf hq r ≠ blockOf hq s then
            (d2Coeff c r s s : ZMod (p ^ t)) *
              rMap T (w₀ r * ∏ i, wg i r ^ (z i).val) (w₀ s * ∏ i, wg i s ^ (z i).val)
          else 0)) ∧
      (∀ (i₀ : Fin N) (r₀ : Fin m),
        (∀ l : Fin m, l ≠ r₀ → wg i₀ l = 1) →
        (∀ d : Fin N →₀ ℕ, (∀ j ∈ d.support, j = i₀) → d i₀ ≥ 3 → P.coeff d = 0) ∧
        (P.coeff (Finsupp.single i₀ 2) : ZMod p) =
          if s = r₀ ∧ blockOf hq r ≠ blockOf hq r₀ then
            divP p a ((d2Coeff c r r₀ r₀ : ZMod (p ^ t)) * rMap T (w₀ r) (wg i₀ r₀)) else 0) := by
    intro r s
    by_cases hrs : blockOf hq r ≠ blockOf hq s
    · obtain ⟨P, hdeg, hmod, hred, haxis, hv0, hu0⟩ := poly_of_rMap_div ha T (d2Coeff c r s s)
        (hdiv.1 r s hrs) (w₀ r) (w₀ s) (fun i => wg i r) (fun i => wg i s)
      refine ⟨P, hdeg, fun n _ htn z => by rw [ite_eq_left hrs]; exact hmod n htn z,
        fun hat z => by rw [ite_eq_left hrs]; exact hred hat z, fun i₀ r₀ hr0 => ⟨?_, ?_⟩⟩
      · refine haxis i₀ ?_
        by_cases hrr0 : r = r₀
        · exact Or.inr (hr0 s fun h => hrs (by rw [hrr0, h]))
        · exact Or.inl (hr0 r hrr0)
      · by_cases hsr0 : s = r₀
        · subst hsr0
          rw [ite_eq_left ⟨rfl, hrs⟩]
          have hrr0 : r ≠ s := fun h => hrs (by rw [h])
          exact hu0 i₀ (hr0 r hrr0)
        · rw [ite_eq_right (fun h => hsr0 h.1), hv0 i₀ (hr0 s hsr0), Int.cast_zero]
    · refine ⟨0, by simp, fun n _ htn z => by simp [hrs, evalMod_zero],
        fun _ z => by simp [hrs, evalMod_zero, divP_zero],
        fun i₀ r₀ _ => ⟨fun _ _ _ => by simp, ?_⟩⟩
      by_cases hsr0 : s = r₀
      · subst hsr0; simp [hrs]
      · simp [hsr0]
  have h2M : ∀ (r : Fin m) (j : Fin q), ∃ P : MvPolynomial (Fin N) ℤ, P.totalDegree ≤ 3 ∧
      (∀ (n : ℕ) [NeZero n] (htn : p ^ t ∣ n) (z : Fin N → ZMod n),
        (p : ZMod (p ^ t)) ^ a *
            evalMod (p ^ t) (fun i => ZMod.castHom htn (ZMod (p ^ t)) (z i)) P =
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
          else 0) ∧
      (a < t → ∀ (z : Fin N → ZMod p),
        evalMod p z P = divP p a (if blockOf hq r ≠ pairBlk hq j then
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
          else 0)) ∧
      (∀ (i₀ : Fin N) (r₀ : Fin m),
        (∀ l : Fin m, l ≠ r₀ → wg i₀ l = 1) →
        ∀ d : Fin N →₀ ℕ, (∀ j' ∈ d.support, j' = i₀) → d i₀ ≥ 2 → P.coeff d = 0) := by
    intro r j
    by_cases hrj : blockOf hq r ≠ pairBlk hq j
    · let F : V → V → V → ZMod (p ^ t) := fun x u v =>
        if p = 2 then (d2Mix hq c r j : ZMod (p ^ t)) * tAdd T x u v
        else ((inv2Int p t * d2Mix hq c r j : ℤ) : ZMod (p ^ t)) * pMap T x u v
      have hF_div : ∀ x u v : V, p ^ a ∣ (F x u v).val := fun x u v => by
        dsimp only [F]
        by_cases hp2 : p = 2
        · rw [ite_eq_left hp2]
          exact pow_dvd_mul_tAdd_of_two hp2 ht hself hjac hnontriv ha (hdiv.2.1 r j hrj) x u v
        · rw [ite_eq_right hp2]
          exact pow_dvd_mul_pMap_of_rMap ha (hdiv.2.1 r j hrj) x u v
      obtain ⟨P, hdeg, hmod, hred, haxis⟩ := poly_of_trilin_div ha F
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
      refine ⟨P, hdeg, fun n _ htn z => by rw [ite_eq_left hrj]; exact hmod n htn z,
        fun hat z => by rw [ite_eq_left hrj]; exact hred hat z, fun i₀ r₀ hr0 d hd hdi2 => ?_⟩
      refine haxis i₀ ?_ d hd hdi2
      have hne1 : r ≠ pairU hq j := fun h => hrj (by rw [h, blockOf_pairU])
      have hne2 : r ≠ pairV hq j := fun h => hrj (by rw [h, blockOf_pairV])
      have hne3 : pairU hq j ≠ pairV hq j := pairU_ne_pairV hq j
      by_cases h1 : r = r₀
      · exact Or.inr (Or.inr ⟨hr0 _ (by rw [← h1]; exact hne1.symm),
          hr0 _ (by rw [← h1]; exact hne2.symm)⟩)
      · by_cases h2 : pairU hq j = r₀
        · exact Or.inr (Or.inl ⟨hr0 _ h1, hr0 _ (by rw [← h2]; exact hne3.symm)⟩)
        · exact Or.inl ⟨hr0 _ h1, hr0 _ h2⟩
    · refine ⟨0, by simp, fun n _ htn z => by simp [hrj, evalMod_zero],
        fun _ z => by simp [hrj, evalMod_zero, divP_zero], fun _ _ _ _ _ _ => by simp⟩
  have h3T : ∀ x y z' : Fin m, ∃ P : MvPolynomial (Fin N) ℤ, P.totalDegree ≤ 3 ∧
      (∀ (n : ℕ) [NeZero n] (htn : p ^ t ∣ n) (z : Fin N → ZMod n),
        (p : ZMod (p ^ t)) ^ a *
            evalMod (p ^ t) (fun i => ZMod.castHom htn (ZMod (p ^ t)) (z i)) P =
          if blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z' then
            (e1Coeff c x y z' : ZMod (p ^ t)) *
              tAdd T (w₀ x * ∏ i, wg i x ^ (z i).val) (w₀ y * ∏ i, wg i y ^ (z i).val)
                (w₀ z' * ∏ i, wg i z' ^ (z i).val) +
            (e2Coeff c x y z' : ZMod (p ^ t)) *
              tAdd T (w₀ y * ∏ i, wg i y ^ (z i).val) (w₀ z' * ∏ i, wg i z' ^ (z i).val)
                (w₀ x * ∏ i, wg i x ^ (z i).val)
          else 0) ∧
      (a < t → ∀ (z : Fin N → ZMod p),
        evalMod p z P = divP p a (
          if blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z' then
            (e1Coeff c x y z' : ZMod (p ^ t)) *
              tAdd T (w₀ x * ∏ i, wg i x ^ (z i).val) (w₀ y * ∏ i, wg i y ^ (z i).val)
                (w₀ z' * ∏ i, wg i z' ^ (z i).val) +
            (e2Coeff c x y z' : ZMod (p ^ t)) *
              tAdd T (w₀ y * ∏ i, wg i y ^ (z i).val) (w₀ z' * ∏ i, wg i z' ^ (z i).val)
                (w₀ x * ∏ i, wg i x ^ (z i).val)
          else 0)) ∧
      (∀ (i₀ : Fin N) (r₀ : Fin m),
        (∀ l : Fin m, l ≠ r₀ → wg i₀ l = 1) →
        ∀ d : Fin N →₀ ℕ, (∀ j' ∈ d.support, j' = i₀) → d i₀ ≥ 2 → P.coeff d = 0) := by
    intro x y z'
    by_cases hxyz : blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z'
    · let F : V → V → V → ZMod (p ^ t) := fun X Y Z =>
        (e1Coeff c x y z' : ZMod (p ^ t)) * tAdd T X Y Z +
        (e2Coeff c x y z' : ZMod (p ^ t)) * tAdd T Y Z X
      obtain ⟨P, hdeg, hmod, hred, haxis⟩ := poly_of_trilin_div ha F
        (fun X₁ X₂ Y Z => by dsimp only [F]; rw [tAdd_mul_left, tAdd_mul_right]; ring)
        (fun X Y₁ Y₂ Z => by dsimp only [F]; rw [tAdd_mul_mid, tAdd_mul_left]; ring)
        (fun X Y Z₁ Z₂ => by dsimp only [F]; rw [tAdd_mul_right, tAdd_mul_mid]; ring)
        (fun Y Z => by dsimp only [F]; rw [tAdd_one_left, tAdd_one_right]; ring)
        (fun X Z => by dsimp only [F]; rw [tAdd_one_mid, tAdd_one_left]; ring)
        (fun X Y => by dsimp only [F]; rw [tAdd_one_right, tAdd_one_mid]; ring)
        (hdiv.2.2 x y z' hxyz.1 hxyz.2) (w₀ x) (w₀ y) (w₀ z')
        (fun i => wg i x) (fun i => wg i y) (fun i => wg i z')
      refine ⟨P, hdeg, fun n _ htn z => by rw [ite_eq_left hxyz]; exact hmod n htn z,
        fun hat z => by rw [ite_eq_left hxyz]; exact hred hat z, fun i₀ r₀ hr0 d hd hdi2 => ?_⟩
      refine haxis i₀ ?_ d hd hdi2
      have hne1 : x ≠ y := fun h => ne_of_lt hxyz.1 (congrArg _ h)
      have hne2 : x ≠ z' := fun h => ne_of_lt (lt_trans hxyz.1 hxyz.2) (congrArg _ h)
      have hne3 : y ≠ z' := fun h => ne_of_lt hxyz.2 (congrArg _ h)
      by_cases h1 : x = r₀
      · exact Or.inr (Or.inr ⟨hr0 _ (by rw [← h1]; exact hne1.symm),
          hr0 _ (by rw [← h1]; exact hne2.symm)⟩)
      · by_cases h2 : y = r₀
        · exact Or.inr (Or.inl ⟨hr0 _ h1, hr0 _ (by rw [← h2]; exact hne3.symm)⟩)
        · exact Or.inl ⟨hr0 _ h1, hr0 _ h2⟩
    · refine ⟨0, by simp, fun n _ htn z => by simp [hxyz, evalMod_zero],
        fun _ z => by simp [hxyz, evalMod_zero, divP_zero], fun _ _ _ _ _ _ => by simp⟩
  choose P2R hP2R_deg hP2R_mod hP2R_red hP2R_ax using h2R
  choose P2M hP2M_deg hP2M_mod hP2M_red hP2M_ax using h2M
  choose P3T hP3T_deg hP3T_mod hP3T_red hP3T_ax using h3T
  let C_poly : MvPolynomial (Fin N) ℤ :=
    (∑ r : Fin m, ∑ s : Fin m, P2R r s) +
    (∑ r : Fin m, ∑ j : Fin q, P2M r j) +
    (∑ x : Fin m, ∑ y : Fin m, ∑ z' : Fin m, P3T x y z')
  refine ⟨C_poly, ?_, ?_, ?_, ?_⟩
  · refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
    · exact totalDegree_finsetSum_le fun r _ => totalDegree_finsetSum_le fun s _ => hP2R_deg r s
    · exact totalDegree_finsetSum_le fun r _ => totalDegree_finsetSum_le fun j _ => hP2M_deg r j
    · exact totalDegree_finsetSum_le fun x _ => totalDegree_finsetSum_le fun y _ =>
        totalDegree_finsetSum_le fun z' _ => hP3T_deg x y z'
  · intro n _ htn z
    unfold cremEval crem2R crem2Mix crem3
    simp only [C_poly, evalMod_add, mul_add, evalMod_sum, Finset.mul_sum]
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
          hP2R_mod r s n htn z
      · exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ =>
          hP2M_mod r j n htn z
    · exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun z' _ => hP3T_mod x y z' n htn z
  · intro hat z
    let w : Fin m → V := fun r => w₀ r * ∏ i, wg i r ^ (z i).val
    let t2R : Fin m → Fin m → ZMod (p ^ t) := fun r s =>
      if blockOf hq r ≠ blockOf hq s then
        (d2Coeff c r s s : ZMod (p ^ t)) * rMap T (w r) (w s) else 0
    let t2M : Fin m → Fin q → ZMod (p ^ t) := fun r j =>
      if blockOf hq r ≠ pairBlk hq j then
        if p = 2 then
          (d2Mix hq c r j : ZMod (p ^ t)) * tAdd T (w r) (w (pairU hq j)) (w (pairV hq j))
        else ((inv2Int p t * d2Mix hq c r j : ℤ) : ZMod (p ^ t)) *
          pMap T (w r) (w (pairU hq j)) (w (pairV hq j))
      else 0
    let t3T : Fin m → Fin m → Fin m → ZMod (p ^ t) := fun x y z' =>
      if blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z' then
        (e1Coeff c x y z' : ZMod (p ^ t)) * tAdd T (w x) (w y) (w z') +
        (e2Coeff c x y z' : ZMod (p ^ t)) * tAdd T (w y) (w z') (w x) else 0
    have h2R_s : ∀ r : Fin m, p ^ a ∣ (∑ s : Fin m, t2R r s).val ∧
        divP p a (∑ s : Fin m, t2R r s) = ∑ s : Fin m, evalMod p z (P2R r s) := fun r => by
      have h := divP_sum Finset.univ hat (t2R r) fun s _ => by
        dsimp only [t2R]
        by_cases hrs : blockOf hq r ≠ blockOf hq s
        · rw [ite_eq_left hrs]; exact hdiv.1 r s hrs (w r) (w s)
        · rw [ite_eq_right hrs]; simp
      exact ⟨h.1, h.2.trans (Finset.sum_congr rfl fun s _ => (hP2R_red r s hat z).symm)⟩
    have h2R_all := divP_sum Finset.univ hat (fun r => ∑ s, t2R r s) fun r _ => (h2R_s r).1
    have h2M_s : ∀ r : Fin m, p ^ a ∣ (∑ j : Fin q, t2M r j).val ∧
        divP p a (∑ j : Fin q, t2M r j) = ∑ j : Fin q, evalMod p z (P2M r j) := fun r => by
      have h := divP_sum Finset.univ hat (t2M r) fun j _ => by
        dsimp only [t2M]
        by_cases hrj : blockOf hq r ≠ pairBlk hq j
        · rw [ite_eq_left hrj]
          by_cases hp2 : p = 2
          · rw [ite_eq_left hp2]
            exact pow_dvd_mul_tAdd_of_two hp2 ht hself hjac hnontriv ha (hdiv.2.1 r j hrj) _ _ _
          · rw [ite_eq_right hp2]
            exact pow_dvd_mul_pMap_of_rMap ha (hdiv.2.1 r j hrj) _ _ _
        · rw [ite_eq_right hrj]; simp
      exact ⟨h.1, h.2.trans (Finset.sum_congr rfl fun j _ => (hP2M_red r j hat z).symm)⟩
    have h2M_all := divP_sum Finset.univ hat (fun r => ∑ j, t2M r j) fun r _ => (h2M_s r).1
    have h3T_z : ∀ x y : Fin m, p ^ a ∣ (∑ z' : Fin m, t3T x y z').val ∧
        divP p a (∑ z' : Fin m, t3T x y z') = ∑ z' : Fin m, evalMod p z (P3T x y z') :=
      fun x y => by
        have h := divP_sum Finset.univ hat (t3T x y) fun z' _ => by
          dsimp only [t3T]
          by_cases hxyz : blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z'
          · rw [ite_eq_left hxyz]; exact hdiv.2.2 x y z' hxyz.1 hxyz.2 (w x) (w y) (w z')
          · rw [ite_eq_right hxyz]; simp
        exact ⟨h.1, h.2.trans (Finset.sum_congr rfl fun z' _ => (hP3T_red x y z' hat z).symm)⟩
    have h3T_y : ∀ x : Fin m, p ^ a ∣ (∑ y : Fin m, ∑ z' : Fin m, t3T x y z').val ∧
        divP p a (∑ y : Fin m, ∑ z' : Fin m, t3T x y z') =
          ∑ y : Fin m, ∑ z' : Fin m, evalMod p z (P3T x y z') := fun x => by
      have h := divP_sum Finset.univ hat (fun y => ∑ z', t3T x y z') fun y _ => (h3T_z x y).1
      exact ⟨h.1, h.2.trans (Finset.sum_congr rfl fun y _ => (h3T_z x y).2)⟩
    have h3T_all :=
      divP_sum Finset.univ hat (fun x => ∑ y, ∑ z', t3T x y z') fun x _ => (h3T_y x).1
    have h2R_dvd : p ^ a ∣ (crem2R T hq c w).val := h2R_all.1
    have h2M_dvd : p ^ a ∣ (crem2Mix T hq c w).val := h2M_all.1
    have h3T_dvd : p ^ a ∣ (crem3 T hq c w).val := h3T_all.1
    unfold c0Eval cremEval
    change evalMod p z C_poly = divP p a (crem2R T hq c w + crem2Mix T hq c w + crem3 T hq c w)
    rw [divP_add hat (pow_dvd_add_val ha h2R_dvd h2M_dvd) h3T_dvd,
      divP_add hat h2R_dvd h2M_dvd]
    simp only [C_poly, evalMod_add, evalMod_sum]
    rw [show divP p a (crem2R T hq c w) = ∑ r, ∑ s, evalMod p z (P2R r s) from
      h2R_all.2.trans (Finset.sum_congr rfl fun r _ => (h2R_s r).2),
      show divP p a (crem2Mix T hq c w) = ∑ r, ∑ j, evalMod p z (P2M r j) from
      h2M_all.2.trans (Finset.sum_congr rfl fun r _ => (h2M_s r).2),
      show divP p a (crem3 T hq c w) = ∑ x, ∑ y, ∑ z', evalMod p z (P3T x y z') from
      h3T_all.2.trans (Finset.sum_congr rfl fun x _ => (h3T_y x).2)]
  · intro i₀ r₀ hr0
    constructor
    · intro d hd hdi3
      simp only [C_poly, poly_coeff_add, coeff_sum]
      have h1 : (∑ r : Fin m, ∑ s : Fin m, (P2R r s).coeff d) = 0 :=
        Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
          (hP2R_ax r s i₀ r₀ hr0).1 d hd hdi3
      have h2 : (∑ r : Fin m, ∑ j : Fin q, (P2M r j).coeff d) = 0 :=
        Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun j _ =>
          hP2M_ax r j i₀ r₀ hr0 d hd (by omega)
      have h3 : (∑ x : Fin m, ∑ y : Fin m, ∑ z' : Fin m, (P3T x y z').coeff d) = 0 :=
        Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
          Finset.sum_eq_zero fun z' _ => hP3T_ax x y z' i₀ r₀ hr0 d hd (by omega)
      rw [h1, h2, h3, add_zero, add_zero]
    · simp only [C_poly, poly_coeff_add, coeff_sum, Int.cast_add, Int.cast_sum]
      have hsup2 : ∀ j ∈ (Finsupp.single i₀ 2 : Fin N →₀ ℕ).support, j = i₀ := fun j hj => by
        simpa using Finsupp.support_single_subset hj
      have hge2 : (Finsupp.single i₀ 2 : Fin N →₀ ℕ) i₀ ≥ 2 := by simp
      have h2 :
          (∑ r : Fin m, ∑ j : Fin q, ((P2M r j).coeff (Finsupp.single i₀ 2) : ZMod p)) = 0 :=
        Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun j _ => by
          rw [hP2M_ax r j i₀ r₀ hr0 _ hsup2 hge2, Int.cast_zero]
      have h3 : (∑ x : Fin m, ∑ y : Fin m, ∑ z' : Fin m,
          ((P3T x y z').coeff (Finsupp.single i₀ 2) : ZMod p)) = 0 :=
        Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
          Finset.sum_eq_zero fun z' _ => by
            rw [hP3T_ax x y z' i₀ r₀ hr0 _ hsup2 hge2, Int.cast_zero]
      rw [h2, h3, add_zero, add_zero]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single r₀]
      · rw [(hP2R_ax r r₀ i₀ r₀ hr0).2]; simp
      · intro s _ hsr; rw [(hP2R_ax r s i₀ r₀ hr0).2, ite_eq_right (fun h => hsr h.1)]
      · intro h; exact absurd (Finset.mem_univ r₀) h

/-- **Coordinate derivative extraction on axis `0` (valid at all primes, including `p = 2`):**
If `C_poly : MvPolynomial (Fin N) ℤ` (`hN : 1 ≤ N`) has zero pure-axis-`0` coefficient of degree
`≥ 3`, quadratic coefficient `(C_poly.coeff (single 0 2) : ZMod p) = a₂`, and evaluates on
`s • e₀` (`s ∈ {0, 1}`) to `a₀` and `a₀ + a₁ + a₂`, then `evalMod p 0 C_poly = a₀` and
`evalMod p 0 (pderiv ⟨0, hN⟩ C_poly) = a₁`. -/
theorem eval_and_pderiv_axis0_of_quad {N : ℕ} (hN : 1 ≤ N)
    (C_poly : MvPolynomial (Fin N) ℤ)
    (hno3 : ∀ d : Fin N →₀ ℕ, (∀ j ∈ d.support, j = ⟨0, hN⟩) → d ⟨0, hN⟩ ≥ 3 → C_poly.coeff d = 0)
    (a₀ a₁ a₂ : ZMod p)
    (hc2 : (C_poly.coeff (Finsupp.single ⟨0, hN⟩ 2) : ZMod p) = a₂)
    (hquad : ∀ s : ZMod p,
      evalMod p (Pi.single ⟨0, hN⟩ s : Fin N → ZMod p) C_poly = a₀ + a₁ * s + a₂ * s ^ 2) :
    evalMod p (0 : Fin N → ZMod p) C_poly = a₀ ∧
      evalMod p (0 : Fin N → ZMod p) (pderiv ⟨0, hN⟩ C_poly) = a₁ := by
  classical
  let i₀ : Fin N := ⟨0, hN⟩
  have h0_eq : (0 : Fin N → ZMod p) = Pi.single i₀ 0 := by
    funext j; by_cases hj : j = i₀ <;> simp [hj]
  have hev0 : evalMod p (0 : Fin N → ZMod p) C_poly = a₀ := by
    rw [h0_eq, hquad 0]; ring
  let c₀ : ZMod p := (C_poly.coeff 0 : ZMod p)
  let c₁ : ZMod p := (C_poly.coeff (Finsupp.single i₀ 1) : ZMod p)
  let c₂ : ZMod p := (C_poly.coeff (Finsupp.single i₀ 2) : ZMod p)
  have hexp : ∀ s : ZMod p,
      evalMod p (Pi.single i₀ s : Fin N → ZMod p) C_poly = c₀ + c₁ * s + c₂ * s ^ 2 := by
    intro s
    unfold evalMod
    conv_lhs => rw [C_poly.as_sum, map_sum, map_sum]
    have hterm : ∀ d ∈ C_poly.support,
        eval (Pi.single i₀ s : Fin N → ZMod p)
          (MvPolynomial.map (Int.castRingHom (ZMod p)) (monomial d (C_poly.coeff d))) =
        if d = 0 then (C_poly.coeff 0 : ZMod p)
        else if d = Finsupp.single i₀ 1 then (C_poly.coeff (Finsupp.single i₀ 1) : ZMod p) * s
        else if d = Finsupp.single i₀ 2 then (C_poly.coeff (Finsupp.single i₀ 2) : ZMod p) * s ^ 2
        else 0 := by
      intro d hd
      rw [map_monomial, eval_monomial, Int.coe_castRingHom]
      by_cases hall : ∀ j ∈ d.support, j = i₀
      · have hd_le : d i₀ ≤ 2 := by
          by_contra hgt
          exact (mem_support_iff.mp hd) (hno3 d hall (by dsimp only [i₀] at hgt; omega))
        have hd_eq : d = Finsupp.single i₀ (d i₀) := by
          ext j
          by_cases hj : j = i₀
          · subst hj; simp
          · have hnot : j ∉ d.support := fun h => hj (hall j h)
            rw [Finsupp.notMem_support_iff.mp hnot, Finsupp.single_eq_of_ne hj]
        have hdi : d i₀ = 0 ∨ d i₀ = 1 ∨ d i₀ = 2 := by omega
        rcases hdi with h0 | h1 | h2
        · have hd0 : d = 0 := by rw [hd_eq, h0, Finsupp.single_zero]
          subst hd0; simp
        · have hd1 : d = Finsupp.single i₀ 1 := by rw [hd_eq, h1]
          have h10 : Finsupp.single i₀ 1 ≠ (0 : Fin N →₀ ℕ) := by
            intro h; have := congrArg (fun f : Fin N →₀ ℕ => f i₀) h; simp at this
          subst hd1; simp [h10, Finsupp.prod_single_index]
        · have hd2 : d = Finsupp.single i₀ 2 := by rw [hd_eq, h2]
          have h20 : Finsupp.single i₀ 2 ≠ (0 : Fin N →₀ ℕ) := by
            intro h; have := congrArg (fun f : Fin N →₀ ℕ => f i₀) h; simp at this
          have h21 : Finsupp.single i₀ 2 ≠ Finsupp.single i₀ 1 := by
            intro h; have := congrArg (fun f : Fin N →₀ ℕ => f i₀) h; simp at this
          subst hd2; simp [h20, h21, Finsupp.prod_single_index]
      · push Not at hall
        obtain ⟨j, hj, hji⟩ := hall
        have hprod0 : d.prod (fun l k => (Pi.single i₀ s : Fin N → ZMod p) l ^ k) = 0 := by
          unfold Finsupp.prod
          refine Finset.prod_eq_zero hj ?_
          dsimp only
          rw [Pi.single_eq_of_ne hji, zero_pow (Finsupp.mem_support_iff.mp hj)]
        have hd0 : d ≠ 0 := fun h => by rw [h] at hj; simp at hj
        have hd1 : d ≠ Finsupp.single i₀ 1 := fun h => hji (by
          rw [h] at hj; simpa using Finsupp.support_single_subset hj)
        have hd2 : d ≠ Finsupp.single i₀ 2 := fun h => hji (by
          rw [h] at hj; simpa using Finsupp.support_single_subset hj)
        rw [hprod0, mul_zero, ite_eq_right hd0, ite_eq_right hd1, ite_eq_right hd2]
    rw [Finset.sum_congr rfl hterm]
    have hsplit_ite : ∀ d : Fin N →₀ ℕ,
        (if d = 0 then (C_poly.coeff 0 : ZMod p)
        else if d = Finsupp.single i₀ 1 then (C_poly.coeff (Finsupp.single i₀ 1) : ZMod p) * s
        else if d = Finsupp.single i₀ 2 then (C_poly.coeff (Finsupp.single i₀ 2) : ZMod p) * s ^ 2
        else 0) =
        (if d = 0 then c₀ else 0) +
        (if d = Finsupp.single i₀ 1 then c₁ * s else 0) +
        (if d = Finsupp.single i₀ 2 then c₂ * s ^ 2 else 0) := fun d => by
      have h10 : Finsupp.single i₀ 1 ≠ (0 : Fin N →₀ ℕ) := by
        intro h; have := congrArg (fun f : Fin N →₀ ℕ => f i₀) h; simp at this
      have h20 : Finsupp.single i₀ 2 ≠ (0 : Fin N →₀ ℕ) := by
        intro h; have := congrArg (fun f : Fin N →₀ ℕ => f i₀) h; simp at this
      have h21 : Finsupp.single i₀ 2 ≠ Finsupp.single i₀ 1 := by
        intro h; have := congrArg (fun f : Fin N →₀ ℕ => f i₀) h; simp at this
      by_cases h0 : d = 0
      · subst h0; simp [c₀, h10.symm, h20.symm]
      · by_cases h1 : d = Finsupp.single i₀ 1
        · subst h1; simp [c₁, h10, h21.symm]
        · by_cases h2 : d = Finsupp.single i₀ 2
          · subst h2; simp [c₂, h20, h21]
          · simp [h0, h1, h2]
    simp_rw [hsplit_ite, Finset.sum_add_distrib]
    have hsum_pt : ∀ (m : Fin N →₀ ℕ) (v : ZMod p),
        (C_poly.coeff m = 0 → v = 0) →
        (∑ d ∈ C_poly.support, if d = m then v else 0) = v := fun m v hv => by
      by_cases hm : m ∈ C_poly.support
      · rw [Finset.sum_eq_single m]
        · simp
        · intro d _ hdm; simp [hdm]
        · intro h; exact absurd hm h
      · rw [Finset.sum_eq_zero fun d hd => ite_eq_right (fun h : d = m => hm (h ▸ hd))]
        exact (hv (notMem_support_iff.mp hm)).symm
    rw [hsum_pt 0 c₀ (fun h => by simp [c₀, h]),
      hsum_pt (Finsupp.single i₀ 1) (c₁ * s) (fun h => by simp [c₁, h]),
      hsum_pt (Finsupp.single i₀ 2) (c₂ * s ^ 2) (fun h => by simp [c₂, h])]
  have hder_eq : evalMod p (0 : Fin N → ZMod p) (pderiv i₀ C_poly) = c₁ := by
    unfold evalMod
    rw [eval_zero, constantCoeff_eq, coeff_map, coeff_pderiv]
    simp [c₁]
  refine ⟨hev0, ?_⟩
  rw [hder_eq]
  have heq0 : c₀ = a₀ := by
    have h := (hexp 0).symm.trans (hquad 0)
    linear_combination h
  have heq1 : c₀ + c₁ + c₂ = a₀ + a₁ + a₂ := by
    have h := (hexp 1).symm.trans (hquad 1)
    linear_combination h
  have heq2 : c₂ = a₂ := hc2
  linear_combination heq1 - heq0 - heq2

end BlockDecomp

end AmitClass3Rank2
