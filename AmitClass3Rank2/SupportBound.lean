/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The support of a polynomial function over a prime field

A polynomial of degree at most `r * (p - 1)` over `ZMod p` in `N` variables that is nonzero
somewhere is nonzero at `p ^ (N - r)` points or more. The proof is by induction on the number
of variables: exponents of the first variable are reduced below `p`, and the largest exponent
`b` whose coefficient is a nonzero function leaves at least `p - b` nonzero values.
-/

public section

namespace AmitClass3Rank2

open MvPolynomial

/-! ### An integer inequality -/

theorem succ_pow_le_mul_pow (m : ℕ) : ∀ j, j ≤ m → (m + 1) ^ j ≤ (j + 1) * m ^ j
  | 0, _ => by simp
  | j + 1, h => by
    have ih := succ_pow_le_mul_pow m j (by omega)
    calc (m + 1) ^ (j + 1) = (m + 1) ^ j * (m + 1) := pow_succ _ _
      _ ≤ (j + 1) * m ^ j * (m + 1) := Nat.mul_le_mul_right _ ih
      _ = (j + 1) * (m + 1) * m ^ j := by ring
      _ ≤ (j + 2) * m * m ^ j := Nat.mul_le_mul_right _ (by nlinarith)
      _ = (j + 1 + 1) * m ^ (j + 1) := by ring

theorem succ_pow_le_succ_pow {j n : ℕ} (h : j ≤ n) : (n + 1) ^ j ≤ (j + 1) ^ n := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    calc (n + 1 + 1) ^ j ≤ (j + 1) * (n + 1) ^ j := succ_pow_le_mul_pow (n + 1) j (by omega)
      _ ≤ (j + 1) * (j + 1) ^ n := Nat.mul_le_mul_left _ ih
      _ = (j + 1) ^ (n + 1) := (pow_succ' _ _).symm

theorem pow_pred_le {p b : ℕ} (hb : b < p) : p ^ (p - 1) ≤ p ^ b * (p - b) ^ (p - 1) := by
  have h := succ_pow_le_succ_pow (j := p - 1 - b) (n := p - 1) (by omega)
  rw [show p - 1 + 1 = p by omega, show p - 1 - b + 1 = p - b by omega] at h
  calc p ^ (p - 1) = p ^ b * p ^ (p - 1 - b) := by rw [← pow_add]; congr 1; omega
    _ ≤ p ^ b * (p - b) ^ (p - 1) := Nat.mul_le_mul_left _ h

/-! ### Reducing the exponents of the first variable -/

/-- The exponent below `p` that gives the same power function as `i` on `ZMod p`. -/
def reducedExp (p i : ℕ) : ℕ := if i = 0 then 0 else (i - 1) % (p - 1) + 1

theorem reducedExp_le (p i : ℕ) : reducedExp p i ≤ i := by
  unfold reducedExp
  split_ifs with h
  · omega
  · have := Nat.mod_le (i - 1) (p - 1)
    omega

variable {p : ℕ} [Fact p.Prime]

theorem reducedExp_lt (i : ℕ) : reducedExp p i < p := by
  have hp := (Fact.out : p.Prime).two_le
  unfold reducedExp
  split_ifs with h
  · omega
  · have := Nat.mod_lt (i - 1) (show 0 < p - 1 by omega)
    omega

theorem pow_reducedExp (a : ZMod p) (i : ℕ) : a ^ reducedExp p i = a ^ i := by
  unfold reducedExp
  split_ifs with h
  · rw [h]
  · by_cases ha : a = 0
    · rw [ha, zero_pow (Nat.succ_ne_zero _), zero_pow h]
    · have h1 : a ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha
      conv_rhs =>
        rw [show i = i - 1 + 1 by omega, ← Nat.div_add_mod (i - 1) (p - 1), add_assoc, pow_add,
          pow_mul, h1, one_pow, one_mul]

/-- A polynomial function is a polynomial in its first variable with exponents below `p`, and
the coefficient of the power `j` has degree at most the total degree less `j`. -/
theorem exists_reduced_slices {N : ℕ} (P : MvPolynomial (Fin (N + 1)) (ZMod p)) :
    ∃ Q : ℕ → MvPolynomial (Fin N) (ZMod p),
      (∀ j, Q j ≠ 0 → (Q j).totalDegree + j ≤ P.totalDegree) ∧
      ∀ (a : ZMod p) (x : Fin N → ZMod p),
        eval (Fin.cons a x : Fin (N + 1) → ZMod p) P =
          ∑ j ∈ Finset.range p, eval x (Q j) * a ^ j := by
  classical
  let f := finSuccEquiv (ZMod p) N P
  let s := Finset.range (f.natDegree + 1)
  refine ⟨fun j => ∑ i ∈ s with reducedExp p i = j, f.coeff i, fun j hj => ?_, fun a x => ?_⟩
  · obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    have hij := (Finset.mem_filter.mp hi).2
    have hi' := totalDegree_coeff_finSuccEquiv_add_le P i hne
    have hle := reducedExp_le p i
    have hdeg : (∑ i ∈ s with reducedExp p i = j, f.coeff i).totalDegree ≤
        P.totalDegree - j := by
      refine totalDegree_finsetSum_le fun l hl => ?_
      by_cases h0 : f.coeff l = 0
      · rw [h0, totalDegree_zero]
        exact Nat.zero_le _
      · have hl' := totalDegree_coeff_finSuccEquiv_add_le P l h0
        have hlj := (Finset.mem_filter.mp hl).2
        have hle' := reducedExp_le p l
        change (f.coeff l).totalDegree + l ≤ P.totalDegree at hl'
        omega
    change (f.coeff i).totalDegree + i ≤ P.totalDegree at hi'
    change (∑ i ∈ s with reducedExp p i = j, f.coeff i).totalDegree + j ≤ P.totalDegree
    omega
  · rw [eval_eq_eval_mv_eval', Polynomial.eval_eq_sum_range'
      (Nat.lt_succ_of_le (Polynomial.natDegree_map_le (p := f) (f := eval x)))]
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range p) (g := reducedExp p)
      (fun i _ => Finset.mem_range.mpr (reducedExp_lt i))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Polynomial.coeff_map, ← (Finset.mem_filter.mp hi).2, pow_reducedExp]

/-! ### The support bound -/

/-- A nonzero polynomial of degree `b` over `ZMod p` has at least `p - b` nonzero evaluations. -/
theorem sub_le_card_ne_zero (c : ℕ → ZMod p) (b : ℕ) (hc : c b ≠ 0) :
    p - b ≤ (Finset.univ.filter fun a : ZMod p =>
      ∑ j ∈ Finset.range (b + 1), c j * a ^ j ≠ 0).card := by
  classical
  let q : Polynomial (ZMod p) :=
    ∑ j ∈ Finset.range (b + 1), Polynomial.C (c j) * Polynomial.X ^ j
  have hcoeff : q.coeff b = c b := by
    simp [q, Polynomial.finsetSum_coeff]
  have hq : q ≠ 0 := fun h => hc (by rw [← hcoeff, h, Polynomial.coeff_zero])
  have hdeg : q.natDegree ≤ b :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have heval : ∀ a, q.eval a = ∑ j ∈ Finset.range (b + 1), c j * a ^ j := fun a => by
    simp [q, Polynomial.eval_finsetSum]
  have hzero : (Finset.univ.filter fun a : ZMod p =>
      ¬ ∑ j ∈ Finset.range (b + 1), c j * a ^ j ≠ 0).card ≤ b := by
    refine le_trans (Finset.card_le_card fun a ha => ?_)
      ((Multiset.toFinset_card_le q.roots).trans ((Polynomial.card_roots' q).trans hdeg))
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq, Polynomial.IsRoot.def, heval]
    exact not_not.mp (Finset.mem_filter.mp ha).2
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p)))
    (fun a : ZMod p => ∑ j ∈ Finset.range (b + 1), c j * a ^ j ≠ 0)
  rw [Finset.card_univ, ZMod.card] at hsum
  omega

/-- The support bound, before the extraction of the root of order `p - 1`. -/
theorem pow_le_mul_card_support_pow : ∀ {N : ℕ} (P : MvPolynomial (Fin N) (ZMod p)),
    (∃ x, eval x P ≠ 0) →
      (p ^ N) ^ (p - 1) ≤ p ^ P.totalDegree *
        (Finset.univ.filter fun x : Fin N → ZMod p => eval x P ≠ 0).card ^ (p - 1)
  | 0, P, ⟨x, hx⟩ => by
    have hp := (Fact.out : p.Prime).pos
    have hcard : 0 < (Finset.univ.filter fun x : Fin 0 → ZMod p => eval x P ≠ 0).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    rw [pow_zero, one_pow]
    exact Nat.mul_pos (Nat.pow_pos hp) (Nat.pow_pos hcard)
  | N + 1, P, ⟨x₀, hx₀⟩ => by
    classical
    obtain ⟨Q, hdeg, hev⟩ := exists_reduced_slices P
    let B := (Finset.range p).filter fun j => ∃ x, eval x (Q j) ≠ 0
    have hB : B.Nonempty := by
      rw [← Fin.cons_self_tail x₀, hev] at hx₀
      obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx₀
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, _, left_ne_zero_of_mul hne⟩⟩
    obtain ⟨hbp, hb⟩ := Finset.mem_filter.mp (B.max'_mem hB)
    have hmax : ∀ j ∈ Finset.range p, B.max' hB < j → ∀ x, eval x (Q j) = 0 := by
      intro j hj hlt x
      by_contra hne
      exact absurd (B.le_max' j (Finset.mem_filter.mpr ⟨hj, x, hne⟩)) (not_le.mpr hlt)
    generalize B.max' hB = b at hbp hb hmax
    rw [Finset.mem_range] at hbp
    let S := Finset.univ.filter fun x : Fin N → ZMod p => eval x (Q b) ≠ 0
    let T := Finset.univ.filter fun x : Fin (N + 1) → ZMod p => eval x P ≠ 0
    have hev' : ∀ (a : ZMod p) (x : Fin N → ZMod p),
        eval (Fin.cons a x : Fin (N + 1) → ZMod p) P =
          ∑ j ∈ Finset.range (b + 1), eval x (Q j) * a ^ j := by
      intro a x
      rw [hev]
      refine (Finset.sum_subset (Finset.range_subset_range.mpr hbp) fun j hj hj' => ?_).symm
      rw [hmax j hj (by rw [Finset.mem_range] at hj'; omega), zero_mul]
    have hcount : S.card * (p - b) ≤ T.card := by
      have h1 : S.card * (p - b) ≤ ∑ x ∈ S, (Finset.univ.filter fun a : ZMod p =>
          ∑ j ∈ Finset.range (b + 1), eval x (Q j) * a ^ j ≠ 0).card := by
        rw [← smul_eq_mul]
        exact Finset.card_nsmul_le_sum _ _ _ fun x hx =>
          sub_le_card_ne_zero (fun j => eval x (Q j)) b (Finset.mem_filter.mp hx).2
      rw [← Finset.card_sigma] at h1
      refine h1.trans (Finset.card_le_card_of_injOn
        (fun q => (Fin.cons q.2 q.1 : Fin (N + 1) → ZMod p)) ?_ ?_)
      · rintro ⟨x, a⟩ hxa
        have h2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_coe.mp hxa)).2).2
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        rw [hev']
        exact h2
      · rintro ⟨x, a⟩ _ ⟨x', a'⟩ _ h
        obtain ⟨h1, h2⟩ := Fin.cons_inj.mp h
        dsimp only at h1 h2
        rw [h1, h2]
    have ih := pow_le_mul_card_support_pow (Q b) hb
    have hQ : Q b ≠ 0 := fun h => by
      obtain ⟨x, hx⟩ := hb
      exact hx (by rw [h, map_zero])
    have hd := hdeg b hQ
    change (p ^ N) ^ (p - 1) ≤ p ^ (Q b).totalDegree * S.card ^ (p - 1) at ih
    change (p ^ (N + 1)) ^ (p - 1) ≤ p ^ P.totalDegree * T.card ^ (p - 1)
    calc (p ^ (N + 1)) ^ (p - 1) = (p ^ N) ^ (p - 1) * p ^ (p - 1) := by rw [pow_succ, mul_pow]
      _ ≤ p ^ (Q b).totalDegree * S.card ^ (p - 1) * (p ^ b * (p - b) ^ (p - 1)) :=
          Nat.mul_le_mul ih (pow_pred_le hbp)
      _ = p ^ ((Q b).totalDegree + b) * (S.card * (p - b)) ^ (p - 1) := by
          rw [pow_add, mul_pow]; ring
      _ ≤ p ^ P.totalDegree * T.card ^ (p - 1) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hd)
            (Nat.pow_le_pow_left hcount _)

/-- A polynomial of degree at most `r * (p - 1)` that is nonzero somewhere is nonzero on at
least the fraction `1 / p ^ r` of all points. -/
theorem card_le_mul_card_support {N r : ℕ} (P : MvPolynomial (Fin N) (ZMod p))
    (hdeg : P.totalDegree ≤ r * (p - 1)) (hP : ∃ x, eval x P ≠ 0) :
    p ^ N ≤ p ^ r * (Finset.univ.filter fun x : Fin N → ZMod p => eval x P ≠ 0).card := by
  have hp := (Fact.out : p.Prime).two_le
  refine (Nat.pow_le_pow_iff_left (show p - 1 ≠ 0 by omega)).mp ?_
  refine (pow_le_mul_card_support_pow P hP).trans ?_
  rw [mul_pow, ← pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hdeg)

/-- A polynomial of total degree at most `r` that vanishes somewhere vanishes on at least the
fraction `1 / p ^ r` of all points. Applied to the indicator `1 - P ^ (p - 1)` of the zero set,
whose degree is at most `r * (p - 1)`. -/
theorem card_le_mul_card_zeros {N r : ℕ} (P : MvPolynomial (Fin N) (ZMod p))
    (hdeg : P.totalDegree ≤ r) {x₀ : Fin N → ZMod p} (hx₀ : eval x₀ P = 0) :
    p ^ N ≤ p ^ r * (Finset.univ.filter fun x : Fin N → ZMod p => eval x P = 0).card := by
  classical
  have hp := (Fact.out : p.Prime).two_le
  set G : MvPolynomial (Fin N) (ZMod p) := 1 - P ^ (p - 1) with hG
  have hval : ∀ x, eval x G ≠ 0 ↔ eval x P = 0 := by
    intro x
    rw [hG, map_sub, map_one, map_pow]
    by_cases h : eval x P = 0
    · simp [h, zero_pow (show p - 1 ≠ 0 by omega)]
    · rw [ZMod.pow_card_sub_one_eq_one h]
      simp [h]
  have hdeg' : G.totalDegree ≤ r * (p - 1) := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [show (1 : MvPolynomial (Fin N) (ZMod p)) = C 1 from (map_one C).symm, totalDegree_C]
      exact Nat.zero_le _
    · refine (totalDegree_pow _ _).trans ?_
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ hdeg
  refine (card_le_mul_card_support G hdeg' ⟨x₀, (hval x₀).mpr hx₀⟩).trans_eq ?_
  rw [Finset.filter_congr fun x _ => hval x]

end AmitClass3Rank2
