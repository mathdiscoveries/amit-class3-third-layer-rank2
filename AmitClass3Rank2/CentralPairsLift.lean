/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.AbelianSampling
public import AmitClass3Rank2.ScalarLift
public import AmitClass3Rank2.SupportBound

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-coordinate smooth lifting, prime-power factor removal, and affine-quadratic smooth zeros

Supporting polynomial and lifting machinery for Section 18 (`CentralPairs`):

1. `card_smooth_lifts_any_ge`, `card_zeros_of_smooth_density_ge`, `card_zeros_of_smooth_zero_ge`:
   Hensel lifting over any smooth mod-`p` zero (with coordinate chosen per point), giving zero
   density `p ^ (-(k + s - 1))` from smooth mod-`p` density `p ^ (-k)`, and `p ^ (-(s + 4))` from
   any single smooth mod-`p` zero of a degree-at-most-3 polynomial.
2. `divPolyPow`, `exists_max_pow_dvd`, `card_zeros_of_div_ge`: dividing out the highest common
   power `p ^ a` of the coefficients of an integral polynomial and pulling back zero density
   from `mod p ^ (d - a)` to `mod p ^ d`.
3. In Section 18.2, `card_smooth_of_affine_quad_ge` gives smooth-zero density at least `p ^ (-3)`
   for `F = ∑ y, L_y(s) * Y_y + Q(Y)` over `ZMod p`, with `deg L_y ≤ 2`, `deg Q ≤ 2`,
   `Q(0) = 0` and `∇Q(0) = 0`. It requires a smooth zero of `F` and, if `Q ≠ 0`, a coordinate
   vector that is a smooth zero of `Q`.
-/

public section

namespace AmitClass3Rank2

open MvPolynomial

/-! ### 1. Multi-coordinate smooth lifting -/

/-- Every smooth mod-`p` zero (with its nonzero partial derivative coordinate allowed to vary
with the point) lifts to at least `(p ^ (s - 1)) ^ (N - 1)` solutions modulo `p ^ s`. -/
theorem card_smooth_lifts_any_ge {N p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    (F : MvPolynomial (Fin N) ℤ) :
    (Finset.univ.filter fun z : Fin N → ZMod p =>
      evalMod p z F = 0 ∧ ∃ j : Fin N, evalMod p z (pderiv j F) ≠ 0).card *
        (p ^ (s - 1)) ^ (N - 1) ≤
      (Finset.univ.filter fun z : Fin N → ZMod (p ^ s) => evalMod (p ^ s) z F = 0).card := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  have hdvd : p ∣ p ^ s := dvd_pow_self p (by omega)
  set S := Finset.univ.filter fun z : Fin N → ZMod p =>
    evalMod p z F = 0 ∧ ∃ j : Fin N, evalMod p z (pderiv j F) ≠ 0
  let red : (Fin N → ZMod (p ^ s)) → (Fin N → ZMod p) :=
    fun x i => ZMod.castHom hdvd (ZMod p) (x i)
  let fib : (Fin N → ZMod p) → Finset (Fin N → ZMod (p ^ s)) :=
    fun z => Finset.univ.filter fun x => evalMod (p ^ s) x F = 0 ∧ red x = z
  have hfib_le : ∀ z ∈ S, (p ^ (s - 1)) ^ (N - 1) ≤ (fib z).card := by
    intro z hz
    obtain ⟨h0, j₀, hder⟩ := (Finset.mem_filter.mp hz).2
    let B : Finset ({j : Fin N // j ≠ j₀} → Fin (p ^ (s - 1))) := Finset.univ
    have hBcard : B.card = (p ^ (s - 1)) ^ (N - 1) := by
      simp only [B, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      congr 1
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    rw [← hBcard]
    let mkBase : ({j : Fin N // j ≠ j₀} → Fin (p ^ (s - 1))) → (Fin N → ℤ) :=
      fun b j => if h : j = j₀ then ((z j).val : ℤ)
        else ((z j).val : ℤ) + (p : ℤ) * ((b ⟨j, h⟩).val : ℤ)
    have hbaseMod : ∀ b j, (mkBase b j : ZMod p) = z j := fun b j => by
      dsimp only [mkBase]
      split_ifs <;> simp
    have hlift : ∀ b : {j : Fin N // j ≠ j₀} → Fin (p ^ (s - 1)), ∃ x : Fin N → ℤ,
        (p : ℤ) ^ s ∣ eval x F ∧ (∀ j, j ≠ j₀ → x j = mkBase b j) ∧
          x j₀ ≡ mkBase b j₀ [ZMOD (p : ℤ)] := fun b => by
      have h0' : (p : ℤ) ∣ eval (mkBase b) F := by
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_
        rw [← evalMod_intCast]
        have hf : (fun j => (mkBase b j : ZMod p)) = z := funext (hbaseMod b)
        rw [hf]
        exact h0
      have hder' : ¬ (p : ℤ) ∣ eval (mkBase b) (pderiv j₀ F) := fun hd => hder (by
        have hf : (fun j => (mkBase b j : ZMod p)) = z := funext (hbaseMod b)
        rw [← hf, evalMod_intCast]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd)
      exact exists_lift_pow F j₀ (mkBase b) h0' hder' s hs
    let liftFn : ({j : Fin N // j ≠ j₀} → Fin (p ^ (s - 1))) → (Fin N → ZMod (p ^ s)) :=
      fun b j => ((hlift b).choose j : ZMod (p ^ s))
    refine Finset.card_le_card_of_injOn liftFn ?_ ?_
    · intro b _
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩)
      · rw [show liftFn b = fun j => ((hlift b).choose j : ZMod (p ^ s)) from rfl, evalMod_intCast]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ s)).mpr (hlift b).choose_spec.1
      · funext j
        change ZMod.castHom hdvd (ZMod p) ((hlift b).choose j : ZMod (p ^ s)) = z j
        rw [map_intCast]
        by_cases hj : j = j₀
        · rw [hj, ← hbaseMod b j₀]
          exact (ZMod.intCast_eq_intCast_iff _ _ p).mpr (hlift b).choose_spec.2.2
        · rw [(hlift b).choose_spec.2.1 j hj, hbaseMod b j]
    · intro b₁ _ b₂ _ heq
      have hx₁ := (hlift b₁).choose_spec
      have hx₂ := (hlift b₂).choose_spec
      funext ⟨j, hj⟩
      have h1 : (hlift b₁).choose j = (((z j).val + p * (b₁ ⟨j, hj⟩).val : ℕ) : ℤ) := by
        rw [hx₁.2.1 j hj]; simp [mkBase, hj]
      have h2 : (hlift b₂).choose j = (((z j).val + p * (b₂ ⟨j, hj⟩).val : ℕ) : ℤ) := by
        rw [hx₂.2.1 j hj]; simp [mkBase, hj]
      have hlt : ∀ (a : ZMod p) (b : Fin (p ^ (s - 1))), a.val + p * b.val < p ^ s := fun a b => by
        have ha : a.val < p := a.val_lt
        have hb : b.val + 1 ≤ p ^ (s - 1) := b.isLt
        have hps : p * p ^ (s - 1) = p ^ s := by rw [← pow_succ', Nat.sub_add_cancel hs]
        nlinarith
      have hcast : ((hlift b₁).choose j : ZMod (p ^ s)) = ((hlift b₂).choose j : ZMod (p ^ s)) :=
        congrFun heq j
      rw [h1, h2, Int.cast_natCast, Int.cast_natCast] at hcast
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt (hlt _ _), ZMod.val_natCast_of_lt (hlt _ _)] at hval
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_left_cancel hval))
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin N → ZMod p)) fib := fun z₁ _ z₂ _ hne =>
    Finset.disjoint_left.mpr fun x hx₁ hx₂ =>
      hne ((Finset.mem_filter.mp hx₁).2.2.symm.trans (Finset.mem_filter.mp hx₂).2.2)
  have hsub : S.biUnion fib ⊆
      Finset.univ.filter fun z : Fin N → ZMod (p ^ s) => evalMod (p ^ s) z F = 0 := by
    intro x hx
    obtain ⟨z, _, hxz⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxz).2.1⟩
  calc S.card * (p ^ (s - 1)) ^ (N - 1)
      = ∑ _z ∈ S, (p ^ (s - 1)) ^ (N - 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ z ∈ S, (fib z).card := Finset.sum_le_sum hfib_le
    _ = (S.biUnion fib).card := (Finset.card_biUnion hdisj).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- Smooth mod-`p` zero density `p ^ (-k)` lifts to zero density `p ^ (-(k + s - 1))` modulo
`p ^ s`. -/
theorem card_zeros_of_smooth_density_ge {N p s k : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    (F : MvPolynomial (Fin N) ℤ)
    (hsm : p ^ N ≤ p ^ k * (Finset.univ.filter fun z : Fin N → ZMod p =>
      evalMod p z F = 0 ∧ ∃ j : Fin N, evalMod p z (pderiv j F) ≠ 0).card) :
    (p ^ s) ^ N ≤ p ^ (k + s - 1) *
      (Finset.univ.filter fun z : Fin N → ZMod (p ^ s) => evalMod (p ^ s) z F = 0).card := by
  have hp : p.Prime := Fact.out
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exfalso
    have hemp : (Finset.univ.filter fun z : Fin 0 → ZMod p =>
        evalMod p z F = 0 ∧ ∃ j : Fin 0, evalMod p z (pderiv j F) ≠ 0) = ∅ := by
      ext z; simp
    rw [hemp, Finset.card_empty, mul_zero, pow_zero] at hsm
    omega
  have hlift := card_smooth_lifts_any_ge (p := p) hs F
  have h1 : (p ^ s) ^ N = p ^ N * (p ^ (s - 1) * (p ^ (s - 1)) ^ (N - 1)) := by
    rw [← pow_succ', Nat.sub_add_cancel hN, ← mul_pow, ← pow_succ', Nat.sub_add_cancel hs]
  have h2 : p ^ k * p ^ (s - 1) = p ^ (k + s - 1) := by
    rw [← pow_add]; congr 1; omega
  calc (p ^ s) ^ N = p ^ N * (p ^ (s - 1) * (p ^ (s - 1)) ^ (N - 1)) := h1
    _ ≤ (p ^ k * (Finset.univ.filter fun z : Fin N → ZMod p =>
          evalMod p z F = 0 ∧ ∃ j : Fin N, evalMod p z (pderiv j F) ≠ 0).card) *
          (p ^ (s - 1) * (p ^ (s - 1)) ^ (N - 1)) := Nat.mul_le_mul_right _ hsm
    _ = (p ^ k * p ^ (s - 1)) * ((Finset.univ.filter fun z : Fin N → ZMod p =>
          evalMod p z F = 0 ∧ ∃ j : Fin N, evalMod p z (pderiv j F) ≠ 0).card *
            (p ^ (s - 1)) ^ (N - 1)) := by ring
    _ ≤ p ^ (k + s - 1) *
          (Finset.univ.filter fun z : Fin N → ZMod (p ^ s) => evalMod (p ^ s) z F = 0).card := by
        rw [h2]; exact Nat.mul_le_mul_left _ hlift

/-- Any single smooth mod-`p` zero of a polynomial of degree at most `3` gives zero density at
least `p ^ (-(s + 4))` modulo `p ^ s`. -/
theorem card_zeros_of_smooth_zero_ge {N p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    (F : MvPolynomial (Fin N) ℤ) (hdeg : F.totalDegree ≤ 3)
    {x₀ : Fin N → ZMod p} {j₀ : Fin N}
    (h0 : evalMod p x₀ F = 0) (hder : evalMod p x₀ (pderiv j₀ F) ≠ 0) :
    (p ^ s) ^ N ≤ p ^ (s + 4) *
      (Finset.univ.filter fun z : Fin N → ZMod (p ^ s) => evalMod (p ^ s) z F = 0).card := by
  classical
  have hp : p.Prime := Fact.out
  set Fbar : MvPolynomial (Fin N) (ZMod p) := map (Int.castRingHom (ZMod p)) F
  set Jbar : MvPolynomial (Fin N) (ZMod p) := pderiv j₀ Fbar
  set G : MvPolynomial (Fin N) (ZMod p) := (1 - Fbar ^ (p - 1)) * Jbar ^ (p - 1)
  have hFdeg : Fbar.totalDegree ≤ 3 := by
    refine (Finset.sup_le fun m hm => le_totalDegree (mem_support_iff.mpr fun h0 => ?_)).trans hdeg
    have h1 := mem_support_iff.mp hm
    rw [coeff_map, h0, map_zero] at h1
    exact h1 rfl
  have hJdeg : Jbar.totalDegree ≤ 2 := by
    have h : Jbar.totalDegree ≤ Fbar.totalDegree - 1 := totalDegree_pderiv_le j₀ Fbar
    omega
  have hGdeg : G.totalDegree ≤ 5 * (p - 1) := by
    refine (totalDegree_mul _ _).trans ?_
    have h1 : (1 - Fbar ^ (p - 1)).totalDegree ≤ 3 * (p - 1) := by
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · rw [show (1 : MvPolynomial (Fin N) (ZMod p)) = C 1 from (map_one C).symm, totalDegree_C]
        exact Nat.zero_le _
      · refine (totalDegree_pow _ _).trans ?_
        rw [mul_comm]; exact Nat.mul_le_mul_right _ hFdeg
    have h2 : (Jbar ^ (p - 1)).totalDegree ≤ 2 * (p - 1) := by
      refine (totalDegree_pow _ _).trans ?_
      rw [mul_comm]; exact Nat.mul_le_mul_right _ hJdeg
    linarith
  have hval : ∀ z : Fin N → ZMod p,
      eval z G ≠ 0 ↔ evalMod p z F = 0 ∧ evalMod p z (pderiv j₀ F) ≠ 0 := fun z => by
    have hJ : eval z Jbar = evalMod p z (pderiv j₀ F) := by
      dsimp only [Jbar, Fbar, evalMod]
      rw [pderiv_map]
    dsimp only [G]
    rw [map_mul, map_sub, map_one, map_pow, map_pow, hJ]
    change (1 - (evalMod p z F) ^ (p - 1)) * (evalMod p z (pderiv j₀ F)) ^ (p - 1) ≠ 0 ↔ _
    have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
    by_cases hFz : evalMod p z F = 0 <;> by_cases hJz : evalMod p z (pderiv j₀ F) = 0
    · simp [hFz, hJz, zero_pow hp1]
    · simp [hFz, hJz, zero_pow hp1, ZMod.pow_card_sub_one_eq_one hJz]
    · simp [hFz, hJz, ZMod.pow_card_sub_one_eq_one hFz]
    · simp [hFz, hJz, ZMod.pow_card_sub_one_eq_one hFz]
  have hsupp := card_le_mul_card_support G hGdeg ⟨x₀, (hval x₀).mpr ⟨h0, hder⟩⟩
  have hsub : (Finset.univ.filter fun z : Fin N → ZMod p => eval z G ≠ 0).card ≤
      (Finset.univ.filter fun z : Fin N → ZMod p =>
        evalMod p z F = 0 ∧ ∃ j : Fin N, evalMod p z (pderiv j F) ≠ 0).card := by
    refine Finset.card_le_card fun z hz => ?_
    obtain ⟨h1, h2⟩ := (hval z).mp (Finset.mem_filter.mp hz).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, j₀, h2⟩
  have hsm := hsupp.trans (Nat.mul_le_mul_left _ hsub)
  have hres := card_zeros_of_smooth_density_ge (k := 5) hs F hsm
  rwa [show 5 + s - 1 = s + 4 by omega] at hres

/-! ### 2. Dividing out a prime power from an integral polynomial -/

/-- Divide every coefficient of an integral polynomial by `p ^ a`. -/
@[expose] noncomputable def divPolyPow {σ : Type*} (p a : ℕ) (F : MvPolynomial σ ℤ) :
    MvPolynomial σ ℤ :=
  ∑ m ∈ F.support, monomial m (F.coeff m / (p : ℤ) ^ a)

theorem coeff_divPolyPow {σ : Type*} (p a : ℕ) (F : MvPolynomial σ ℤ) (m : σ →₀ ℕ) :
    (divPolyPow p a F).coeff m = F.coeff m / (p : ℤ) ^ a := by
  classical
  unfold divPolyPow
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases hm : m ∈ F.support
  · simp [hm]
  · simp [hm, notMem_support_iff.mp hm]

theorem C_mul_divPolyPow {σ : Type*} (p a : ℕ) {F : MvPolynomial σ ℤ}
    (hdvd : ∀ m, (p : ℤ) ^ a ∣ F.coeff m) :
    MvPolynomial.C ((p : ℤ) ^ a) * divPolyPow p a F = F := by
  ext m
  rw [coeff_C_mul, coeff_divPolyPow, Int.mul_ediv_cancel' (hdvd m)]

theorem totalDegree_divPolyPow_le {σ : Type*} (p a : ℕ) (F : MvPolynomial σ ℤ) :
    (divPolyPow p a F).totalDegree ≤ F.totalDegree := by
  classical
  refine Finset.sup_le fun m hm => ?_
  have hne : F.coeff m ≠ 0 := by
    intro h0
    have := mem_support_iff.mp hm
    rw [coeff_divPolyPow, h0, Int.zero_ediv] at this
    exact this rfl
  exact le_totalDegree (mem_support_iff.mpr hne)

/-- Either `(p : ℤ) ^ d` divides every coefficient of `F`, or there is a maximal `a < d` such that
`(p : ℤ) ^ a` divides every coefficient of `F` and `divPolyPow p a F` has a coefficient not
divisible by `p`. -/
theorem exists_max_pow_dvd {σ : Type*} (p : ℕ) [Fact p.Prime] (d : ℕ) (F : MvPolynomial σ ℤ) :
    (∀ m, (p : ℤ) ^ d ∣ F.coeff m) ∨
      ∃ a < d, (∀ m, (p : ℤ) ^ a ∣ F.coeff m) ∧
        ∃ m, ¬ (p : ℤ) ∣ (divPolyPow p a F).coeff m := by
  induction d with
  | zero =>
    left
    intro m
    rw [pow_zero]
    exact one_dvd _
  | succ d ih =>
    rcases ih with hd | ⟨a, ha, hdvd, m, hndvd⟩
    · by_cases hall : ∀ m, (p : ℤ) ∣ (divPolyPow p d F).coeff m
      · left
        intro m
        obtain ⟨k, hk⟩ := hall m
        rw [coeff_divPolyPow] at hk
        refine ⟨k, ?_⟩
        rw [pow_succ, mul_assoc, ← hk, Int.mul_ediv_cancel' (hd m)]
      · push Not at hall
        exact Or.inr ⟨d, Nat.lt_succ_self d, hd, hall⟩
    · exact Or.inr ⟨a, Nat.lt_succ_of_lt ha, hdvd, m, hndvd⟩

/-- Pulling back zero density along `F = p ^ a * divPolyPow p a F` from `mod p ^ (d - a)` to
`mod p ^ d`. -/
theorem card_zeros_of_div_ge {N p d a K : ℕ} [Fact p.Prime] (ha : a ≤ d)
    (F : MvPolynomial (Fin N) ℤ) (hdvd : ∀ m, (p : ℤ) ^ a ∣ F.coeff m)
    (h : (p ^ (d - a)) ^ N ≤ K * (Finset.univ.filter fun z : Fin N → ZMod (p ^ (d - a)) =>
      evalMod (p ^ (d - a)) z (divPolyPow p a F) = 0).card) :
    (p ^ d) ^ N ≤ K * (Finset.univ.filter fun z : Fin N → ZMod (p ^ d) =>
      evalMod (p ^ d) z F = 0).card := by
  classical
  have hp : p.Prime := Fact.out
  have hle : d - a ≤ d := Nat.sub_le d a
  have hcast := card_filter_castVec (N := N) (p := p) hle
    (fun u => evalMod (p ^ (d - a)) u (divPolyPow p a F) = 0)
  have hsub : (Finset.univ.filter fun z : Fin N → ZMod (p ^ d) =>
      evalMod (p ^ (d - a)) (fun i => ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ (d - a))) (z i))
        (divPolyPow p a F) = 0).card ≤
      (Finset.univ.filter fun z : Fin N → ZMod (p ^ d) => evalMod (p ^ d) z F = 0).card := by
    refine Finset.card_le_card fun z hz => ?_
    have hz' := (Finset.mem_filter.mp hz).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have : NeZero (p ^ (d - a)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have : NeZero (p ^ d) := ⟨pow_ne_zero _ hp.ne_zero⟩
    let x : Fin N → ℤ := fun i => ((z i).val : ℤ)
    have hzx : (fun i => (x i : ZMod (p ^ d))) = z := funext fun i => by simp [x]
    have hzu : (fun i => (x i : ZMod (p ^ (d - a)))) =
        fun i => ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ (d - a))) (z i) := funext fun i => by
      dsimp only [x]
      rw [Int.cast_natCast, ← map_natCast (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ (d - a)))),
        ZMod.natCast_zmod_val]
    rw [← hzu, evalMod_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hz'
    rw [← hzx, evalMod_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [← C_mul_divPolyPow p a hdvd, map_mul, eval_C]
    have hpow : ((p ^ d : ℕ) : ℤ) = (p : ℤ) ^ a * ((p ^ (d - a) : ℕ) : ℤ) := by
      push_cast
      rw [← pow_add, Nat.add_sub_of_le ha]
    rw [hpow]
    exact mul_dvd_mul_left _ hz'
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (pow_pos hp.pos (d - a)) N)
  calc (p ^ (d - a)) ^ N * (p ^ d) ^ N
      = (p ^ d) ^ N * (p ^ (d - a)) ^ N := mul_comm _ _
    _ ≤ (p ^ d) ^ N * (K * (Finset.univ.filter fun u : Fin N → ZMod (p ^ (d - a)) =>
          evalMod (p ^ (d - a)) u (divPolyPow p a F) = 0).card) := Nat.mul_le_mul_left _ h
    _ = K * ((p ^ d) ^ N * (Finset.univ.filter fun u : Fin N → ZMod (p ^ (d - a)) =>
          evalMod (p ^ (d - a)) u (divPolyPow p a F) = 0).card) := by ring
    _ = K * ((p ^ (d - a)) ^ N * (Finset.univ.filter fun z : Fin N → ZMod (p ^ d) =>
          evalMod (p ^ (d - a))
            (fun i => ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ (d - a))) (z i))
            (divPolyPow p a F) = 0).card) := by rw [← hcast]
    _ = (p ^ (d - a)) ^ N * (K * (Finset.univ.filter fun z : Fin N → ZMod (p ^ d) =>
          evalMod (p ^ (d - a))
            (fun i => ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ (d - a))) (z i))
            (divPolyPow p a F) = 0).card) := by ring
    _ ≤ (p ^ (d - a)) ^ N * (K * (Finset.univ.filter fun z : Fin N → ZMod (p ^ d) =>
          evalMod (p ^ d) z F = 0).card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsub)

/-! ### 3. Section 18.2: smooth-zero density for `∑ y, L_y(s) * Y_y + Q(Y)` -/

/-- Support bound transferred along an equivalence of variable types. -/
theorem card_le_mul_card_support_equiv {σ : Type*} [Fintype σ] [DecidableEq σ]
    {p r : ℕ} [Fact p.Prime]
    (P : MvPolynomial σ (ZMod p)) (hdeg : P.totalDegree ≤ r * (p - 1)) (hP : ∃ x, eval x P ≠ 0) :
    p ^ Fintype.card σ ≤ p ^ r * (Finset.univ.filter fun x : σ → ZMod p => eval x P ≠ 0).card := by
  classical
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let P' : MvPolynomial (Fin (Fintype.card σ)) (ZMod p) := rename e P
  have hdeg' : P'.totalDegree ≤ r * (p - 1) := (totalDegree_rename_le e P).trans hdeg
  obtain ⟨x₀, hx₀⟩ := hP
  have hP' : ∃ y, eval y P' ≠ 0 := ⟨x₀ ∘ e.symm, by
    change eval (x₀ ∘ e.symm) (rename e P) ≠ 0
    rw [eval_rename]
    have hcomp : (x₀ ∘ e.symm) ∘ e = x₀ := funext fun s => by simp
    rwa [hcomp]⟩
  have h := card_le_mul_card_support P' hdeg' hP'
  refine h.trans (Nat.mul_le_mul_left _ (le_of_eq ?_))
  refine Finset.card_bij (fun y _ => y ∘ e) (fun y hy => ?_) (fun y₁ _ y₂ _ heq => ?_)
    (fun x hx => ?_)
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h1 := (Finset.mem_filter.mp hy).2
    rwa [eval_rename] at h1
  · funext i
    have h1 := congrFun heq (e.symm i)
    simpa using h1
  · refine ⟨x ∘ e.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      funext fun s => by simp⟩
    change eval (x ∘ e.symm) (rename e P) ≠ 0
    rw [eval_rename]
    have hcomp : (x ∘ e.symm) ∘ e = x := funext fun s => by simp
    rw [hcomp]
    exact (Finset.mem_filter.mp hx).2

private theorem pderiv_rename_inl {α β R : Type*} [CommRing R] (b : β)
    (P : MvPolynomial α R) : pderiv (Sum.inr b) (rename (Sum.inl : α → α ⊕ β) P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, add_zero]
  | mul_X P a hP =>
    rw [map_mul, rename_X, pderiv_mul, hP, zero_mul, zero_add,
      pderiv_X_of_ne (Sum.inl_ne_inr), mul_zero]

/-- **Section 18.2 smooth-zero count.** Let `F(s, Y) = ∑ y, L_y(s) * Y_y + Q(Y)` over `ZMod p`,
where each `L_y` has degree at most `2` and `Q` has degree at most `2` with `Q(0) = 0` and
`∇Q(0) = 0`. Suppose that if `Q ≠ 0`, there exist `y₁, y₂` with `Q(e_{y₂}) = 0` and
`∂_{y₁} Q(e_{y₂}) ≠ 0`, and that `F` has at least one smooth zero somewhere. Then at least
`p ^ (-3)` of all `(s, Y)` are smooth zeros of `F`. -/
theorem card_smooth_of_affine_quad_ge {p N_s N_Y : ℕ} [Fact p.Prime]
    (L : Fin N_Y → MvPolynomial (Fin N_s) (ZMod p)) (hL : ∀ y, (L y).totalDegree ≤ 2)
    (Q : MvPolynomial (Fin N_Y) (ZMod p)) (hQdeg : Q.totalDegree ≤ 2)
    (hQ0 : eval (0 : Fin N_Y → ZMod p) Q = 0)
    (hQgrad : ∀ y, eval (0 : Fin N_Y → ZMod p) (pderiv y Q) = 0)
    (hQsm : Q ≠ 0 → ∃ y₁ y₂ : Fin N_Y,
      eval (Pi.single y₂ (1 : ZMod p)) Q = 0 ∧
        eval (Pi.single y₂ (1 : ZMod p)) (pderiv y₁ Q) ≠ 0)
    (F : MvPolynomial (Fin N_s ⊕ Fin N_Y) (ZMod p))
    (hF : F = (∑ y : Fin N_Y, rename Sum.inl (L y) * X (Sum.inr y)) + rename Sum.inr Q)
    (hsmooth_any : ∃ x₀ : Fin N_s ⊕ Fin N_Y → ZMod p, ∃ j₀,
      eval x₀ F = 0 ∧ eval x₀ (pderiv j₀ F) ≠ 0) :
    p ^ (N_s + N_Y) ≤ p ^ 3 * (Finset.univ.filter fun z : Fin N_s ⊕ Fin N_Y → ZMod p =>
      eval z F = 0 ∧ ∃ j : Fin N_s ⊕ Fin N_Y, eval z (pderiv j F) ≠ 0).card := by
  classical
  have hp : p.Prime := Fact.out
  have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
  have hevalF : ∀ (s : Fin N_s → ZMod p) (Y : Fin N_Y → ZMod p),
      eval (Sum.elim s Y) F = (∑ y : Fin N_Y, eval s (L y) * Y y) + eval Y Q := fun s Y => by
    rw [hF, map_add, map_sum, eval_rename]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_mul, eval_rename, eval_X]
    rfl
  have hpderiv_Y : ∀ (s : Fin N_s → ZMod p) (Y : Fin N_Y → ZMod p) (y₀ : Fin N_Y),
      eval (Sum.elim s Y) (pderiv (Sum.inr y₀) F) =
        eval s (L y₀) + eval Y (pderiv y₀ Q) := fun s Y y₀ => by
    rw [hF, map_add, map_sum, map_add, map_sum]
    have hsum : ∑ y : Fin N_Y, eval (Sum.elim s Y)
        (pderiv (Sum.inr y₀) (rename Sum.inl (L y) * X (Sum.inr y))) = eval s (L y₀) := by
      rw [Finset.sum_eq_single y₀]
      · rw [pderiv_mul, map_add, map_mul, map_mul, pderiv_X_self, map_one, mul_one, eval_rename,
          pderiv_rename_inl, map_zero, zero_mul, zero_add]
        rfl
      · intro y _ hy
        rw [pderiv_mul, map_add, map_mul, map_mul, pderiv_X_of_ne (by
          intro h; exact hy (Sum.inr.inj h)), map_zero, mul_zero, add_zero,
          pderiv_rename_inl, map_zero, zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [hsum]
    congr 1
    have hren : pderiv (Sum.inr y₀) (rename (Sum.inr : Fin N_Y → Fin N_s ⊕ Fin N_Y) Q) =
        rename Sum.inr (pderiv y₀ Q) := pderiv_rename Sum.inr_injective y₀ Q
    rw [hren, eval_rename]
    rfl
  by_cases hQ : Q ≠ 0
  · obtain ⟨y₁, y₂, hQy₂, hQp⟩ := hQsm hQ
    have hfib : ∀ s : Fin N_s → ZMod p, p ^ N_Y ≤ p ^ 3 *
        (Finset.univ.filter fun Y : Fin N_Y → ZMod p =>
          eval (Sum.elim s Y) F = 0 ∧
            ∃ j : Fin N_s ⊕ Fin N_Y, eval (Sum.elim s Y) (pderiv j F) ≠ 0).card := fun s => by
      let Fs : MvPolynomial (Fin N_Y) (ZMod p) :=
        (∑ y : Fin N_Y, MvPolynomial.C (eval s (L y)) * X y) + Q
      have hFs_eval : ∀ Y, eval Y Fs = eval (Sum.elim s Y) F := fun Y => by
        dsimp only [Fs]
        rw [hevalF, map_add, map_sum]
        congr 1
        exact Finset.sum_congr rfl fun y _ => by rw [map_mul, eval_C, eval_X]
      have hFs_pderiv : ∀ y₀ Y, eval Y (pderiv y₀ Fs) =
          eval (Sum.elim s Y) (pderiv (Sum.inr y₀) F) := fun y₀ Y => by
        dsimp only [Fs]
        rw [hpderiv_Y, map_add, map_sum, map_add, map_sum]
        congr 1
        rw [Finset.sum_eq_single y₀]
        · rw [pderiv_C_mul, pderiv_X_self, mul_one, eval_C]
        · intro y _ hy
          rw [pderiv_C_mul, pderiv_X_of_ne hy, mul_zero, map_zero]
        · exact fun h => absurd (Finset.mem_univ _) h
      have hFs_deg : Fs.totalDegree ≤ 2 := by
        refine (totalDegree_add _ _).trans (max_le ?_ hQdeg)
        refine totalDegree_finsetSum_le fun y _ => (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add]
        exact (isHomogeneous_X (ZMod p) y).totalDegree_le.trans (by omega)
      have hex : ∃ (Y₀ : Fin N_Y → ZMod p) (j₀ : Fin N_Y),
          eval Y₀ Fs = 0 ∧ eval Y₀ (pderiv j₀ Fs) ≠ 0 := by
        by_cases hL1 : eval s (L y₁) ≠ 0
        · refine ⟨0, y₁, ?_, ?_⟩
          · rw [hFs_eval, hevalF, hQ0, add_zero]
            exact Finset.sum_eq_zero fun y _ => by simp
          · rw [hFs_pderiv, hpderiv_Y, hQgrad, add_zero]
            exact hL1
        · push Not at hL1
          by_cases hL2 : eval s (L y₂) ≠ 0
          · refine ⟨0, y₂, ?_, ?_⟩
            · rw [hFs_eval, hevalF, hQ0, add_zero]
              exact Finset.sum_eq_zero fun y _ => by simp
            · rw [hFs_pderiv, hpderiv_Y, hQgrad, add_zero]
              exact hL2
          · push Not at hL2
            refine ⟨Pi.single y₂ 1, y₁, ?_, ?_⟩
            · rw [hFs_eval, hevalF, hQy₂, add_zero]
              refine Finset.sum_eq_zero fun y _ => ?_
              by_cases hy : y = y₂
              · subst hy; simp [hL2]
              · simp [Pi.single_eq_of_ne hy]
            · rw [hFs_pderiv, hpderiv_Y, hL1, zero_add]
              exact hQp
      obtain ⟨Y₀, j₀, hY₀, hj₀⟩ := hex
      set Gs : MvPolynomial (Fin N_Y) (ZMod p) :=
        (1 - Fs ^ (p - 1)) * (pderiv j₀ Fs) ^ (p - 1)
      have hGs_deg : Gs.totalDegree ≤ 3 * (p - 1) := by
        refine (totalDegree_mul _ _).trans ?_
        have h1 : (1 - Fs ^ (p - 1)).totalDegree ≤ 2 * (p - 1) := by
          refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
          · rw [show (1 : MvPolynomial (Fin N_Y) (ZMod p)) = C 1 from (map_one C).symm,
              totalDegree_C]
            exact Nat.zero_le _
          · refine (totalDegree_pow _ _).trans ?_
            rw [mul_comm]; exact Nat.mul_le_mul_right _ hFs_deg
        have h2 : ((pderiv j₀ Fs) ^ (p - 1)).totalDegree ≤ 1 * (p - 1) := by
          refine (totalDegree_pow _ _).trans ?_
          rw [mul_comm]
          have hd := totalDegree_pderiv_le j₀ Fs
          exact Nat.mul_le_mul_right _ (by omega)
        omega
      have hGs_val : ∀ Y, eval Y Gs ≠ 0 ↔ eval Y Fs = 0 ∧ eval Y (pderiv j₀ Fs) ≠ 0 := fun Y => by
        dsimp only [Gs]
        rw [map_mul, map_sub, map_one, map_pow, map_pow]
        by_cases h1 : eval Y Fs = 0 <;> by_cases h2 : eval Y (pderiv j₀ Fs) = 0
        · simp [h1, h2, zero_pow hp1]
        · simp [h1, h2, zero_pow hp1, ZMod.pow_card_sub_one_eq_one h2]
        · simp [h1, h2, ZMod.pow_card_sub_one_eq_one h1]
        · simp [h1, h2, ZMod.pow_card_sub_one_eq_one h1]
      have hsupp := card_le_mul_card_support Gs hGs_deg ⟨Y₀, (hGs_val Y₀).mpr ⟨hY₀, hj₀⟩⟩
      refine hsupp.trans (Nat.mul_le_mul_left _ (Finset.card_le_card fun Y hY => ?_))
      obtain ⟨h1, h2⟩ := (hGs_val Y).mp (Finset.mem_filter.mp hY).2
      rw [hFs_eval] at h1
      rw [hFs_pderiv] at h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, Sum.inr j₀, h2⟩
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N_s → ZMod p)))
      fun s _ => hfib s
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      smul_eq_mul, ← pow_add, ← Finset.mul_sum] at hsum
    refine hsum.trans (Nat.mul_le_mul_left _ (le_of_eq ?_))
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun q _ => Sum.elim q.1 q.2)
      (fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2⟩)
      (fun q₁ _ q₂ _ heq => Sigma.ext (funext fun i => congrFun heq (Sum.inl i))
        (heq_of_eq (funext fun j => congrFun heq (Sum.inr j))))
      (fun z hz => ⟨⟨z ∘ Sum.inl, z ∘ Sum.inr⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hz' := (Finset.mem_filter.mp hz).2
          have helim : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := funext fun x => by
            cases x <;> rfl
          rwa [helim]⟩⟩,
        funext fun x => by cases x <;> rfl⟩)
  · push Not at hQ
    subst hQ
    by_cases hLnz : ∃ (y₀ : Fin N_Y) (s₀ : Fin N_s → ZMod p), eval s₀ (L y₀) ≠ 0
    · obtain ⟨y₀, s₀, hs₀⟩ := hLnz
      have hN_Y : 1 ≤ N_Y := Nat.pos_of_ne_zero (Fin.pos y₀).ne'
      set GLp : MvPolynomial (Fin N_s) (ZMod p) := (L y₀) ^ (p - 1)
      have hGL_deg : GLp.totalDegree ≤ 2 * (p - 1) := by
        refine (totalDegree_pow _ _).trans ?_
        rw [mul_comm]; exact Nat.mul_le_mul_right _ (hL y₀)
      have hGL_val : ∀ s, eval s GLp ≠ 0 ↔ eval s (L y₀) ≠ 0 := fun s => by
        dsimp only [GLp]
        rw [map_pow]
        by_cases h : eval s (L y₀) = 0
        · simp [h, zero_pow hp1]
        · simp [h, ZMod.pow_card_sub_one_eq_one h]
      have hs_cnt := card_le_mul_card_support GLp hGL_deg ⟨s₀, (hGL_val s₀).mpr hs₀⟩
      rw [Finset.filter_congr fun s _ => hGL_val s] at hs_cnt
      set GoodS := Finset.univ.filter fun s : Fin N_s → ZMod p => eval s (L y₀) ≠ 0
      set RestY := (Finset.univ : Finset ({y : Fin N_Y // y ≠ y₀} → ZMod p))
      have hRestY : RestY.card = p ^ (N_Y - 1) := by
        simp only [RestY, Finset.card_univ, Fintype.card_fun, ZMod.card]
        congr 1
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      let mkY' : (Fin N_s → ZMod p) → ({y : Fin N_Y // y ≠ y₀} → ZMod p) → (Fin N_Y → ZMod p) :=
        fun s r y => if h : y = y₀ then
          -(eval s (L y₀))⁻¹ * (∑ y' : {y' : Fin N_Y // y' ≠ y₀}, eval s (L y'.1) * r y')
        else r ⟨y, h⟩
      have hinj : (GoodS ×ˢ RestY).card ≤
          (Finset.univ.filter fun z : Fin N_s ⊕ Fin N_Y → ZMod p =>
            eval z F = 0 ∧ ∃ j : Fin N_s ⊕ Fin N_Y, eval z (pderiv j F) ≠ 0).card := by
        refine Finset.card_le_card_of_injOn (fun q => Sum.elim q.1 (mkY' q.1 q.2)) ?_ ?_
        · rintro ⟨s, r⟩ hsr
          have hs : eval s (L y₀) ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hsr).1).2
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Sum.inr y₀, ?_⟩)
          · rw [hevalF, map_zero, add_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ y₀)]
            have h0 : mkY' s r y₀ = -(eval s (L y₀))⁻¹ *
                ∑ y' : {y' : Fin N_Y // y' ≠ y₀}, eval s (L y'.1) * r y' := by
              simp [mkY']
            have hsum_eq : ∑ y' ∈ Finset.univ.erase y₀, eval s (L y') * mkY' s r y' =
                ∑ y' : {y' : Fin N_Y // y' ≠ y₀}, eval s (L y'.1) * r y' := by
              refine Finset.sum_bij (fun y' hy' => ⟨y', (Finset.mem_erase.mp hy').1⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun a _ b _ h => congrArg Subtype.val h)
                (fun y' _ => ⟨y'.1, Finset.mem_erase.mpr ⟨y'.2, Finset.mem_univ _⟩, rfl⟩)
                (fun y' hy' => by
                  have hne := (Finset.mem_erase.mp hy').1
                  simp [mkY', hne])
            rw [h0, hsum_eq]
            have hmul : eval s (L y₀) * (-(eval s (L y₀))⁻¹ *
                ∑ y' : {y' : Fin N_Y // y' ≠ y₀}, eval s (L y'.1) * r y') =
                -(∑ y' : {y' : Fin N_Y // y' ≠ y₀}, eval s (L y'.1) * r y') := by
              rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
            rw [hmul, neg_add_cancel]
          · rw [hpderiv_Y, map_zero, map_zero, add_zero]
            exact hs
        · rintro ⟨s₁, r₁⟩ _ ⟨s₂, r₂⟩ _ heq
          have hs_eq : s₁ = s₂ := funext fun i => congrFun heq (Sum.inl i)
          have hr_eq : r₁ = r₂ := funext fun ⟨y, hy⟩ => by
            have h1 := congrFun heq (Sum.inr y)
            simpa [mkY', hy] using h1
          exact Prod.ext hs_eq hr_eq
      rw [Finset.card_product, hRestY] at hinj
      calc p ^ (N_s + N_Y) = p ^ N_s * (p * p ^ (N_Y - 1)) := by
            rw [pow_add, ← pow_succ', Nat.sub_add_cancel hN_Y]
        _ ≤ (p ^ 2 * GoodS.card) * (p * p ^ (N_Y - 1)) := Nat.mul_le_mul_right _ hs_cnt
        _ = p ^ 3 * (GoodS.card * p ^ (N_Y - 1)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hinj
    · push Not at hLnz
      have hFall : ∀ z : Fin N_s ⊕ Fin N_Y → ZMod p, eval z F = 0 := fun z => by
        have helim : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := funext fun x => by cases x <;> rfl
        rw [helim, hevalF, map_zero, add_zero]
        exact Finset.sum_eq_zero fun y _ => by rw [hLnz y, zero_mul]
      obtain ⟨x₀, j₀, -, hj₀⟩ := hsmooth_any
      have hFdeg : F.totalDegree ≤ 3 := by
        rw [hF, map_zero, add_zero]
        refine totalDegree_finsetSum_le fun y _ => (totalDegree_mul _ _).trans ?_
        have h1 : (rename (Sum.inl : Fin N_s → Fin N_s ⊕ Fin N_Y) (L y)).totalDegree ≤ 2 :=
          (totalDegree_rename_le _ _).trans (hL y)
        have h2 : (X (Sum.inr y) : MvPolynomial (Fin N_s ⊕ Fin N_Y) (ZMod p)).totalDegree ≤ 1 :=
          (isHomogeneous_X (ZMod p) (Sum.inr y)).totalDegree_le
        omega
      have hJdeg : (pderiv j₀ F).totalDegree ≤ 2 := by
        have h := totalDegree_pderiv_le j₀ F
        omega
      set GJ : MvPolynomial (Fin N_s ⊕ Fin N_Y) (ZMod p) := (pderiv j₀ F) ^ (p - 1)
      have hGJ_deg : GJ.totalDegree ≤ 2 * (p - 1) := by
        refine (totalDegree_pow _ _).trans ?_
        rw [mul_comm]; exact Nat.mul_le_mul_right _ hJdeg
      have hGJ_val : ∀ z, eval z GJ ≠ 0 ↔ eval z (pderiv j₀ F) ≠ 0 := fun z => by
        dsimp only [GJ]
        rw [map_pow]
        by_cases h : eval z (pderiv j₀ F) = 0
        · simp [h, zero_pow hp1]
        · simp [h, ZMod.pow_card_sub_one_eq_one h]
      have hsupp := card_le_mul_card_support_equiv GJ hGJ_deg ⟨x₀, (hGJ_val x₀).mpr hj₀⟩
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hsupp
      have hsub : (Finset.univ.filter fun z : Fin N_s ⊕ Fin N_Y → ZMod p => eval z GJ ≠ 0).card ≤
          (Finset.univ.filter fun z : Fin N_s ⊕ Fin N_Y → ZMod p =>
            eval z F = 0 ∧ ∃ j : Fin N_s ⊕ Fin N_Y, eval z (pderiv j F) ≠ 0).card := by
        refine Finset.card_le_card fun z hz => ?_
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hFall z, j₀, (hGJ_val z).mp (Finset.mem_filter.mp hz).2⟩
      calc p ^ (N_s + N_Y) ≤ p ^ 2 *
            (Finset.univ.filter fun z : Fin N_s ⊕ Fin N_Y → ZMod p => eval z GJ ≠ 0).card := hsupp
        _ ≤ p ^ 3 * (Finset.univ.filter fun z : Fin N_s ⊕ Fin N_Y → ZMod p =>
            eval z F = 0 ∧ ∃ j : Fin N_s ⊕ Fin N_Y, eval z (pderiv j F) ≠ 0).card :=
          Nat.mul_le_mul (Nat.pow_le_pow_right hp.pos (by omega)) hsub

end AmitClass3Rank2
