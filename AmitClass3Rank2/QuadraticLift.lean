/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.ScalarLift
public import AmitClass3Rank2.SupportBound

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic congruences, divisible cubics, and the proportional division loop

Three scalar density bounds modulo `p ^ s` built on one shared singular-quadratic engine:
1. `card_zeros_quadratic_ge` (Section 8): any integral polynomial of degree at most `2` with
   `F(0) ≡ 0 mod p ^ s` has at least `(p ^ s) ^ N / p ^ (2 * s)` zeros modulo `p ^ s`.
2. `card_zeros_cubic_div_one_ge` (Section 19.1, `h = 1`): `B + p ^ (s - 1) * C` (`deg B ≤ 2`,
   `deg C ≤ 3`, zero constant mod `p ^ s`) has at least `(p ^ s) ^ N / p ^ (2 * s + 1)` zeros.
3. `card_zeros_proportional_loop_ge` (Sections 21.3 and 22.4): `B + p ^ a * C` (`a < t`,
   `deg B ≤ 2` vanishing coefficientwise on axis `0` mod `p ^ t`, `deg C ≤ 3` with
   `C(0) ≡ 0 mod p` and `∂_0 C(0) ≢ 0 mod p`) has at least `(p ^ t) ^ N / p ^ (t + a + 4)` zeros
   modulo `p ^ t`.

All three work uniformly at all primes, including `p = 2` and `p = 3`, with no division by `2`.
-/

public section

namespace AmitClass3Rank2

open MvPolynomial

/-! ### Polarization and singular zero subspace of a quadratic (no division by 2) -/

private theorem monomial_eq_pair {N : ℕ} {R : Type*} [CommRing R] {d : Fin N →₀ ℕ}
    (hd : d.degree = 2) (c : R) :
    ∃ i j : Fin N, (monomial d c : MvPolynomial (Fin N) R) = MvPolynomial.C c * (X i * X j) := by
  classical
  have hcard : Multiset.card (Finsupp.toMultiset d) = 2 := by
    rw [Finsupp.card_toMultiset]
    simpa [Finsupp.degree_apply, Finsupp.sum] using hd
  obtain ⟨i, j, hij⟩ := Multiset.card_eq_two.mp hcard
  refine ⟨i, j, ?_⟩
  have hsplit : ({i, j} : Multiset (Fin N)) = {i} + {j} := rfl
  have hd' : d = Finsupp.single i 1 + Finsupp.single j 1 := by
    have h := congrArg Multiset.toFinsupp hij
    rwa [Finsupp.toMultiset_toFinsupp, hsplit, Multiset.toFinsupp_add,
      Multiset.toFinsupp_singleton, Multiset.toFinsupp_singleton] at h
  have hX : ∀ m : Fin N, (X m : MvPolynomial (Fin N) R) = monomial (Finsupp.single m 1) 1 := by
    intro m
    rw [← pow_one (X m : MvPolynomial (Fin N) R), X_pow_eq_monomial]
  subst hd'
  rw [hX i, hX j]
  simp only [monomial_mul_monomial, C_mul_monomial, mul_one]

/-- Polarization of a homogeneous quadratic over any commutative ring, with no division by `2`. -/
theorem eval_add_of_isHomogeneous_two {N : ℕ} {R : Type*} [CommRing R]
    {F : MvPolynomial (Fin N) R} (hF : F.IsHomogeneous 2) (u v : Fin N → R) :
    eval (u + v) F = eval u F + eval v F + ∑ i : Fin N, v i * eval u (pderiv i F) := by
  classical
  rw [F.as_sum]
  refine Finset.sum_induction (fun d => (monomial d (F.coeff d) : MvPolynomial (Fin N) R))
    (fun G => eval (u + v) G = eval u G + eval v G + ∑ i : Fin N, v i * eval u (pderiv i G))
    ?_ ?_ ?_
  · intro G H hG hH
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    linear_combination hG + hH
  · simp
  · intro d hd
    have hdeg : d.degree = 2 := by
      by_contra h
      exact (mem_support_iff.mp hd) (hF.coeff_eq_zero h)
    obtain ⟨i, j, hmono⟩ := monomial_eq_pair hdeg (F.coeff d)
    rw [hmono]
    have hgrad : ∑ m : Fin N, v m * eval u (pderiv m (MvPolynomial.C (F.coeff d) * (X i * X j))) =
        F.coeff d * (v i * u j + v j * u i) := by
      have hterm : ∀ m : Fin N,
          v m * eval u (pderiv m (MvPolynomial.C (F.coeff d) * (X i * X j))) =
            (if m = i then F.coeff d * (v i * u j) else 0) +
              (if m = j then F.coeff d * (v j * u i) else 0) := by
        intro m
        rw [pderiv_C_mul, pderiv_mul, map_mul, eval_C, map_add, map_mul, map_mul, eval_X, eval_X,
          eval_pderiv_X, eval_pderiv_X]
        by_cases h1 : m = i <;> by_cases h2 : m = j <;> simp_all <;> ring
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, reduceIte]
      ring
    rw [hgrad]
    simp only [map_mul, eval_C, eval_X, Pi.add_apply]
    ring

/-- A degree-at-most-2 polynomial that vanishes at `0` with zero gradient at `0` is homogeneous
of degree `2`. -/
theorem isHomogeneous_two_of_totalDegree_le_two {N : ℕ} {R : Type*} [CommRing R]
    {F : MvPolynomial (Fin N) R} (hdeg : F.totalDegree ≤ 2)
    (h0 : eval (0 : Fin N → R) F = 0) (hgrad : ∀ i : Fin N, eval (0 : Fin N → R) (pderiv i F) = 0) :
    F.IsHomogeneous 2 := by
  classical
  intro d hd
  have hle : d.degree ≤ 2 := by
    have h1 : (d.sum fun _ => id) ≤ F.totalDegree := le_totalDegree (mem_support_iff.mpr hd)
    have h2 : d.degree = d.sum fun _ => id := rfl
    omega
  by_cases h0d : d.degree = 0
  · have hd0 : d = 0 := by
      ext i
      have hi : d i ≤ d.degree := by
        rw [Finsupp.degree_apply]
        by_cases hm : i ∈ d.support
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm
        · rw [Finsupp.notMem_support_iff.mp hm]; exact Nat.zero_le _
      have h0i : (0 : Fin N →₀ ℕ) i = 0 := rfl
      omega
    subst hd0
    have hc : F.coeff 0 = eval (0 : Fin N → R) F := by
      rw [eval_zero, ← constantCoeff_eq]
    exact absurd (hc.trans h0) hd
  · by_cases h1d : d.degree = 1
    · have hcard : Multiset.card (Finsupp.toMultiset d) = 1 := by
        rw [Finsupp.card_toMultiset]
        simpa [Finsupp.degree_apply, Finsupp.sum] using h1d
      obtain ⟨i, hi⟩ := Multiset.card_eq_one.mp hcard
      have hd' : d = Finsupp.single i 1 := by
        have h := congrArg Multiset.toFinsupp hi
        rwa [Finsupp.toMultiset_toFinsupp, Multiset.toFinsupp_singleton] at h
      subst hd'
      have hc : F.coeff (Finsupp.single i 1) = eval (0 : Fin N → R) (pderiv i F) := by
        rw [eval_zero, constantCoeff_eq, coeff_pderiv]
        simp
      exact absurd (hc.trans (hgrad i)) hd
    · change (Finsupp.weight (fun _ => (1 : ℕ))) d = 2
      rw [← Finsupp.degree_eq_weight_one]
      omega

/-- The zero set of a degree-≤-2 polynomial over `ZMod p` whose zeros are all singular,
as a `ZMod p` subspace. -/
def quadZeroSubspace {N p : ℕ} [Fact p.Prime] (F : MvPolynomial (Fin N) (ZMod p))
    (hdeg : F.totalDegree ≤ 2) (h0 : eval (0 : Fin N → ZMod p) F = 0)
    (hsing : ∀ x : Fin N → ZMod p, eval x F = 0 → ∀ i, eval x (pderiv i F) = 0) :
    Submodule (ZMod p) (Fin N → ZMod p) :=
  have hhom : F.IsHomogeneous 2 := isHomogeneous_two_of_totalDegree_le_two hdeg h0 (hsing 0 h0)
  AddSubgroup.toZModSubmodule p
    { carrier := {x | eval x F = 0}
      zero_mem' := h0
      add_mem' := fun {u v} hu hv => by
        change eval (u + v) F = 0
        rw [eval_add_of_isHomogeneous_two hhom u v, hu, hv]
        simp [hsing u hu]
      neg_mem' := fun {x} hx => by
        have hx' : eval x F = 0 := hx
        have hnsmul : ∀ n : ℕ, eval (n • x) F = 0 := by
          intro n
          induction n with
          | zero => simpa using h0
          | succ n ih =>
            rw [succ_nsmul, eval_add_of_isHomogeneous_two hhom, ih, hx']
            simp only [hsing _ ih, mul_zero, Finset.sum_const_zero, add_zero]
        have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
        have hpx : (p : ℕ) • x = (0 : Fin N → ZMod p) := by
          funext i; simp [nsmul_eq_mul]
        have hsum : (p - 1) • x + x = 0 := by
          have h1 : (p - 1) • x + 1 • x = (p : ℕ) • x := by
            rw [← add_nsmul, Nat.sub_add_cancel hp1]
          simpa [hpx] using h1
        have hneg : -x = (p - 1) • x := (add_eq_zero_iff_eq_neg.mp hsum).symm
        change eval (-x) F = 0
        rw [hneg]
        exact hnsmul _ }

theorem mem_quadZeroSubspace {N p : ℕ} [Fact p.Prime] {F : MvPolynomial (Fin N) (ZMod p)}
    {hdeg : F.totalDegree ≤ 2} {h0 : eval (0 : Fin N → ZMod p) F = 0}
    {hsing : ∀ x : Fin N → ZMod p, eval x F = 0 → ∀ i, eval x (pderiv i F) = 0}
    {x : Fin N → ZMod p} : x ∈ quadZeroSubspace F hdeg h0 hsing ↔ eval x F = 0 := Iff.rfl

/-- Codimension of `quadZeroSubspace` is at most `2` (directly from `card_le_mul_card_zeros`). -/
theorem le_finrank_quadZeroSubspace_add_two {N p : ℕ} [Fact p.Prime]
    (F : MvPolynomial (Fin N) (ZMod p)) (hdeg : F.totalDegree ≤ 2)
    (h0 : eval (0 : Fin N → ZMod p) F = 0)
    (hsing : ∀ x : Fin N → ZMod p, eval x F = 0 → ∀ i, eval x (pderiv i F) = 0) :
    N ≤ Module.finrank (ZMod p) (quadZeroSubspace F hdeg h0 hsing) + 2 := by
  classical
  have hp : p.Prime := Fact.out
  set Z := quadZeroSubspace F hdeg h0 hsing
  have hbound := card_le_mul_card_zeros F hdeg h0
  have hcardZ : (Finset.univ.filter fun x : Fin N → ZMod p => eval x F = 0).card =
      p ^ Module.finrank (ZMod p) Z := by
    have h1 : (Finset.univ.filter fun x : Fin N → ZMod p => eval x F = 0).card =
        Fintype.card Z := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)
    rw [h1]
    have h2 : Fintype.card Z = Fintype.card (Fin (Module.finrank (ZMod p) Z) → ZMod p) :=
      Fintype.card_congr (Module.finBasis (ZMod p) Z).equivFun.toEquiv
    rw [h2, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [hcardZ, ← pow_add, add_comm] at hbound
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hbound

/-! ### Formal vanishing of a homogeneous quadratic on a coordinate subspace -/

private theorem eval_single_of_isHomogeneous_two {N : ℕ} {R : Type*} [CommRing R]
    {G : MvPolynomial (Fin N) R} (hG : G.IsHomogeneous 2) (i : Fin N) :
    eval (Pi.single i (1 : R) : Fin N → R) G = G.coeff (Finsupp.single i 2) := by
  classical
  conv_lhs => rw [G.as_sum, map_sum]
  have hterm : ∀ m ∈ G.support,
      eval (Pi.single i (1 : R) : Fin N → R) (monomial m (G.coeff m)) =
        if m = Finsupp.single i 2 then G.coeff m else 0 := by
    intro m hm
    have hdeg : m.degree = 2 := by
      by_contra h; exact (mem_support_iff.mp hm) (hG.coeff_eq_zero h)
    rw [eval_monomial]
    by_cases hsupp : ∀ l ∈ m.support, l = i
    · have hm_eq : m = Finsupp.single i 2 := by
        ext l
        by_cases hl : l = i
        · rw [hl]
          have hsum : m.degree = m i := by
            rw [Finsupp.degree_apply]
            by_cases hi : i ∈ m.support
            · rw [Finset.sum_eq_single i]
              · intro b hb hbi; exact absurd (hsupp b hb) hbi
              · intro h; exact absurd hi h
            · rw [Finset.sum_eq_zero]
              · exact (Finsupp.notMem_support_iff.mp hi).symm
              · intro b hb; rw [hsupp b hb] at hb; exact absurd hb hi
          rw [Finsupp.single_eq_same, ← hsum, hdeg]
        · have hnot : l ∉ m.support := fun h => hl (hsupp l h)
          rw [Finsupp.notMem_support_iff.mp hnot, Finsupp.single_eq_of_ne hl]
      subst hm_eq
      simp [Finsupp.prod_single_index, Pi.single_eq_same]
    · push Not at hsupp
      obtain ⟨l, hl, hli⟩ := hsupp
      have hne : m ≠ Finsupp.single i 2 := fun h => by
        rw [h] at hl; exact hli (Finset.mem_singleton.mp (Finsupp.support_single_subset hl))
      have h0 : m.prod (fun j e => ((Pi.single i (1 : R) : Fin N → R) j) ^ e) = 0 := by
        rw [Finsupp.prod]
        refine Finset.prod_eq_zero hl ?_
        simp only [Pi.single_apply, hli, ↓reduceIte, zero_pow (Finsupp.mem_support_iff.mp hl)]
      simp [hne, h0]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hmem : Finsupp.single i 2 ∈ G.support
  · simp [hmem]
  · simp [hmem, notMem_support_iff.mp hmem]

private theorem eval_pair_of_isHomogeneous_two {N : ℕ} {R : Type*} [CommRing R]
    {G : MvPolynomial (Fin N) R} (hG : G.IsHomogeneous 2) {i j : Fin N} (hij : i ≠ j) :
    eval ((Pi.single i (1 : R) : Fin N → R) + (Pi.single j (1 : R) : Fin N → R)) G -
        eval (Pi.single i (1 : R) : Fin N → R) G - eval (Pi.single j (1 : R) : Fin N → R) G =
      G.coeff (Finsupp.single i 1 + Finsupp.single j 1) := by
  classical
  conv_lhs => rw [G.as_sum, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  set target : Fin N →₀ ℕ := Finsupp.single i 1 + Finsupp.single j 1
  have hterm : ∀ m ∈ G.support,
      eval ((Pi.single i (1 : R) : Fin N → R) + (Pi.single j (1 : R) : Fin N → R))
          (monomial m (G.coeff m)) -
          eval (Pi.single i (1 : R) : Fin N → R) (monomial m (G.coeff m)) -
          eval (Pi.single j (1 : R) : Fin N → R) (monomial m (G.coeff m)) =
        if m = target then G.coeff m else 0 := by
    intro m hm
    have hdeg : m.degree = 2 := by
      by_contra h; exact (mem_support_iff.mp hm) (hG.coeff_eq_zero h)
    rw [eval_monomial, eval_monomial, eval_monomial]
    by_cases hsupp : ∀ l ∈ m.support, l = i ∨ l = j
    · have hsub : m.support ⊆ {i, j} := by
        intro l hl; rcases hsupp l hl with rfl | rfl <;> simp
      have hsum : m.degree = m i + m j := by
        rw [Finsupp.degree_apply,
          Finset.sum_subset hsub (fun x _ hx => Finsupp.notMem_support_iff.mp hx),
          Finset.sum_pair hij]
      have hm_eq : m = Finsupp.single i (m i) + Finsupp.single j (m j) := by
        ext l
        rw [Finsupp.add_apply]
        by_cases hli : l = i
        · subst hli; simp [hij.symm]
        · by_cases hlj : l = j
          · subst hlj; simp [hij]
          · have hnot : l ∉ m.support := fun h => by
              rcases hsupp l h with rfl | rfl <;> contradiction
            simp [Finsupp.notMem_support_iff.mp hnot, Ne.symm hli, Ne.symm hlj]
      have hprod : ∀ v : Fin N → R, m.prod (fun l e => v l ^ e) = v i ^ m i * v j ^ m j := by
        intro v
        conv_lhs => rw [hm_eq]
        rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
          Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
      rw [hprod, hprod, hprod]
      have hv1 : ((Pi.single i (1 : R) : Fin N → R) + (Pi.single j (1 : R) : Fin N → R)) i = 1 := by
        simp [hij]
      have hv2 : ((Pi.single i (1 : R) : Fin N → R) + (Pi.single j (1 : R) : Fin N → R)) j = 1 := by
        simp [Ne.symm hij]
      have hi_j : (Pi.single i (1 : R) : Fin N → R) j = 0 := by simp [Ne.symm hij]
      have hj_i : (Pi.single j (1 : R) : Fin N → R) i = 0 := by simp [hij]
      rw [hv1, hv2, one_pow, one_pow, mul_one, Pi.single_eq_same, hi_j, hj_i, Pi.single_eq_same,
        one_pow, one_pow, one_mul, mul_one]
      have hcases : (m i = 1 ∧ m j = 1) ∨ (m i = 2 ∧ m j = 0) ∨ (m i = 0 ∧ m j = 2) := by omega
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have ht : m = target := by rw [hm_eq, h1, h2]
        rw [h1, h2, ht]; simp
      · have hne : m ≠ target := fun h => by
          have := congrArg (fun f : Fin N →₀ ℕ => f i) h
          simp [target, hij.symm, h1] at this
        simp [hne, h1, h2]
      · have hne : m ≠ target := fun h => by
          have := congrArg (fun f : Fin N →₀ ℕ => f j) h
          simp [target, hij, h2] at this
        simp [hne, h1, h2]
    · push Not at hsupp
      obtain ⟨l, hl, hli, hlj⟩ := hsupp
      have hne : m ≠ target := fun h => by
        have := congrArg (fun f : Fin N →₀ ℕ => f l) h
        have h0 : target l = 0 := by
          simp [target, Ne.symm hli, Ne.symm hlj]
        rw [h0] at this
        exact Finsupp.mem_support_iff.mp hl this
      have hzero : ∀ v : Fin N → R, v l = 0 → m.prod (fun q e => v q ^ e) = 0 := fun v hv => by
        rw [Finsupp.prod]
        refine Finset.prod_eq_zero hl ?_
        rw [hv, zero_pow (Finsupp.mem_support_iff.mp hl)]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne),
        hzero _ (by simp [hli, hlj]),
        hzero _ (by simp [hli]),
        hzero _ (by simp [hlj])]
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hmem : target ∈ G.support
  · simp [hmem]
  · simp [hmem, notMem_support_iff.mp hmem]

/-- If `B` has degree `≤ 2`, reduces mod `p` to a homogeneous quadratic, and vanishes mod `p` on
all points supported on `{j | j.val < d}`, then every monomial of `B` supported on `{j | j.val < d}`
has coefficient divisible by `p`. -/
theorem coeff_dvd_of_quad_subspace {N p d : ℕ} [Fact p.Prime]
    {B : MvPolynomial (Fin N) ℤ} (hBhom : (map (Int.castRingHom (ZMod p)) B).IsHomogeneous 2)
    (hzero : ∀ y : Fin N → ZMod p, (∀ j : Fin N, d ≤ j.val → y j = 0) → evalMod p y B = 0)
    {m : Fin N →₀ ℕ} (hm : ∀ j ∈ m.support, j.val < d) : (p : ℤ) ∣ B.coeff m := by
  classical
  set Bbar := map (Int.castRingHom (ZMod p)) B with hBbar
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd (B.coeff m) p).mp ?_
  change Bbar.coeff m = 0
  by_cases hdeg : m.degree = 2
  · have hcard : Multiset.card (Finsupp.toMultiset m) = 2 := by
      rw [Finsupp.card_toMultiset]
      simpa [Finsupp.degree_apply, Finsupp.sum] using hdeg
    obtain ⟨i, j, hij⟩ := Multiset.card_eq_two.mp hcard
    have hm_eq : m = Finsupp.single i 1 + Finsupp.single j 1 := by
      have h := congrArg Multiset.toFinsupp hij
      have hsplit : ({i, j} : Multiset (Fin N)) = {i} + {j} := rfl
      rwa [Finsupp.toMultiset_toFinsupp, hsplit, Multiset.toFinsupp_add,
        Multiset.toFinsupp_singleton, Multiset.toFinsupp_singleton] at h
    have hi_lt : i.val < d := hm i (by rw [hm_eq, Finsupp.mem_support_iff]; simp)
    have hj_lt : j.val < d := hm j (by rw [hm_eq, Finsupp.mem_support_iff]; simp)
    have hsupp1 : ∀ (q : Fin N), q.val < d → ∀ l : Fin N, d ≤ l.val →
        (Pi.single q (1 : ZMod p) : Fin N → ZMod p) l = 0 := fun q hq l hl => by
      simp only [Pi.single_apply, show l ≠ q from fun h => by subst h; omega, ↓reduceIte]
    subst hm_eq
    by_cases h : i = j
    · subst h
      have h2 : Finsupp.single i 1 + Finsupp.single i 1 = Finsupp.single i 2 := by
        ext l; simp [Finsupp.single_apply]; split_ifs <;> omega
      rw [h2, ← eval_single_of_isHomogeneous_two hBhom i]
      exact hzero _ (hsupp1 i hi_lt)
    · rw [← eval_pair_of_isHomogeneous_two hBhom h]
      have h12 : ∀ l : Fin N, d ≤ l.val →
          ((Pi.single i (1 : ZMod p) : Fin N → ZMod p) +
            (Pi.single j (1 : ZMod p) : Fin N → ZMod p)) l = 0 := fun l hl => by
        rw [Pi.add_apply, hsupp1 i hi_lt l hl, hsupp1 j hj_lt l hl, add_zero]
      rw [show eval ((Pi.single i (1 : ZMod p) : Fin N → ZMod p) +
            (Pi.single j (1 : ZMod p) : Fin N → ZMod p)) Bbar = 0 from hzero _ h12,
        show eval (Pi.single i (1 : ZMod p) : Fin N → ZMod p) Bbar = 0 from hzero _ (hsupp1 i hi_lt),
        show eval (Pi.single j (1 : ZMod p) : Fin N → ZMod p) Bbar = 0 from hzero _ (hsupp1 j hj_lt)]
      ring
  · exact hBhom.coeff_eq_zero hdeg

/-! ### Adapted matrix preserving the first coordinate axis `e₀` -/

/-- When `e₀ = Pi.single ⟨0, hN⟩ 1 ∈ Z`, build an integer matrix `A` with `¬ p ∣ A.det` whose
first `finrank Z` columns span `Z` modulo `p` AND whose `0`-th column is `e₀` in `ℤ`. -/
theorem exists_adapted_matrix_axis0 {N p : ℕ} [Fact p.Prime] (hN : 1 ≤ N)
    (Z : Submodule (ZMod p) (Fin N → ZMod p))
    (he0 : (Pi.single ⟨0, hN⟩ (1 : ZMod p) : Fin N → ZMod p) ∈ Z) :
    ∃ A : Matrix (Fin N) (Fin N) ℤ,
      ¬ (p : ℤ) ∣ A.det ∧
      (∀ i : Fin N, A i ⟨0, hN⟩ = if i = ⟨0, hN⟩ then 1 else 0) ∧
      ∀ y : Fin N → ZMod p, (∀ j : Fin N, Module.finrank (ZMod p) Z ≤ j.val → y j = 0) →
        (A.map (Int.castRingHom (ZMod p))).mulVec y ∈ Z := by
  classical
  let e0 : Fin N → ZMod p := Pi.single ⟨0, hN⟩ 1
  have he0_ne : e0 ≠ 0 := fun h => by
    have := congrFun h ⟨0, hN⟩
    simp [e0] at this
  let L0 : Submodule (ZMod p) Z := Submodule.span (ZMod p) {⟨e0, he0⟩}
  obtain ⟨Z', hZ'⟩ := exists_isCompl L0
  obtain ⟨W, hW⟩ := exists_isCompl Z
  set d := Module.finrank (ZMod p) Z
  set d' := Module.finrank (ZMod p) Z'
  set r := Module.finrank (ZMod p) W
  have hL0_rank : Module.finrank (ZMod p) L0 = 1 :=
    finrank_span_singleton (show (⟨e0, he0⟩ : Z) ≠ 0 from fun h => he0_ne (congrArg Subtype.val h))
  have hd_eq : 1 + d' = d := by
    have := Submodule.finrank_add_eq_of_isCompl hZ'
    omega
  have hrank : d + r = N := by
    rw [Submodule.finrank_add_eq_of_isCompl hW, Module.finrank_fin_fun]
  have : Module.Free (ZMod p) Z' := Module.Free.of_divisionRing (ZMod p) Z'
  let bZ' := Module.finBasis (ZMod p) Z'
  let bW := Module.finBasis (ZMod p) W
  let fZ : (Fin d → ZMod p) ≃ₗ[ZMod p] Z :=
    let splitZ : (Fin d → ZMod p) ≃ₗ[ZMod p] ZMod p × (Fin d' → ZMod p) :=
      { toFun := fun u => (u ⟨0, by omega⟩, fun j => u ⟨j.1 + 1, by omega⟩)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun q k => if h : k.1 = 0 then q.1 else q.2 ⟨k.1 - 1, by omega⟩
        left_inv := fun u => by
          funext k
          by_cases h : k.1 = 0
          · simp only [h, ↓reduceDIte]
            congr 1; ext; exact h.symm
          · simp only [h, ↓reduceDIte]
            congr 1; ext; dsimp; omega
        right_inv := fun ⟨a, v⟩ => by
          ext
          · simp
          · simp }
    let eL0 : ZMod p ≃ₗ[ZMod p] L0 :=
      LinearEquiv.ofBijective
        ({ toFun := fun c => ⟨c • ⟨e0, he0⟩, Submodule.smul_mem _ c (Submodule.subset_span rfl)⟩
           map_add' := fun a b => by ext; simp [add_smul]
           map_smul' := fun a b => Subtype.ext (by
             change (a * b) • (⟨e0, he0⟩ : Z) = a • (b • (⟨e0, he0⟩ : Z))
             rw [mul_smul]) } : ZMod p →ₗ[ZMod p] L0)
        ⟨fun a b hab => by
          have h1 : (a - b) • e0 = 0 := by
            have := congrArg (fun x : L0 => (x.1 : Fin N → ZMod p)) hab
            dsimp at this
            rw [sub_smul, sub_eq_zero]
            exact this
          rcases smul_eq_zero.mp h1 with h0 | h0
          · exact sub_eq_zero.mp h0
          · exact absurd h0 he0_ne,
         fun ⟨x, hx⟩ => by
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
          exact ⟨c, Subtype.ext hc⟩⟩
    splitZ.trans ((eL0.prodCongr bZ'.equivFun.symm).trans (L0.prodEquivOfIsCompl Z' hZ'))
  let split : (Fin N → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p) × (Fin r → ZMod p) :=
    { toFun := fun y => (fun i => y ⟨i.1, by omega⟩, fun j => y ⟨d + j.1, by omega⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun q k => if h : k.1 < d then q.1 ⟨k.1, h⟩ else q.2 ⟨k.1 - d, by omega⟩
      left_inv := fun y => by
        funext k
        by_cases h : k.1 < d
        · simp [h]
        · simp only [h, ↓reduceDIte]
          congr 1; ext; dsimp; omega
      right_inv := fun ⟨u, v⟩ => by
        ext i
        · simp [i.2]
        · simp [show ¬ d + i.1 < d by omega] }
  let e : (Fin N → ZMod p) ≃ₗ[ZMod p] (Fin N → ZMod p) :=
    split.trans ((fZ.prodCongr bW.equivFun.symm).trans (Z.prodEquivOfIsCompl W hW))
  let Abar : Matrix (Fin N) (Fin N) (ZMod p) := LinearMap.toMatrix' e.toLinearMap
  let Bbar : Matrix (Fin N) (Fin N) (ZMod p) := LinearMap.toMatrix' e.symm.toLinearMap
  have hmul : Abar * Bbar = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by ext y; simp
    rw [hcomp, LinearMap.toMatrix'_id]
  have hdet_ne : Abar.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hcol0 : ∀ i : Fin N, Abar i ⟨0, hN⟩ = if i = ⟨0, hN⟩ then 1 else 0 := by
    intro i
    have he0_eval : e e0 = e0 := by
      have hd_pos : 0 < d := by omega
      have h1 : (split e0).1 = Pi.single ⟨0, hd_pos⟩ (1 : ZMod p) := by
        funext k
        change e0 ⟨k.1, by omega⟩ = (Pi.single ⟨0, hd_pos⟩ (1 : ZMod p) : Fin d → ZMod p) k
        dsimp only [e0]
        by_cases hk : k.1 = 0
        · have hk1 : (⟨k.1, by omega⟩ : Fin N) = ⟨0, hN⟩ := Fin.ext hk
          have hk2 : k = ⟨0, hd_pos⟩ := Fin.ext hk
          rw [hk1, hk2, Pi.single_eq_same, Pi.single_eq_same]
        · have hne1 : (⟨k.1, by omega⟩ : Fin N) ≠ ⟨0, hN⟩ := fun h => hk (congrArg Fin.val h)
          have hne2 : k ≠ ⟨0, hd_pos⟩ := fun h => hk (congrArg Fin.val h)
          simp only [Pi.single_apply, hne1, hne2, ↓reduceIte]
      have h2 : (split e0).2 = 0 := by
        funext j
        change e0 ⟨d + j.1, by omega⟩ = 0
        dsimp only [e0]
        have hne : (⟨d + j.1, by omega⟩ : Fin N) ≠ ⟨0, hN⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        simp only [Pi.single_apply, hne, ↓reduceIte]
      have hfZ : fZ (Pi.single ⟨0, hd_pos⟩ (1 : ZMod p)) = ⟨e0, he0⟩ := by
        have htail : (fun j : Fin d' =>
            (Pi.single ⟨0, hd_pos⟩ (1 : ZMod p) : Fin d → ZMod p) ⟨j.1 + 1, by omega⟩) = 0 := by
          funext j
          have hne : (⟨j.1 + 1, by omega⟩ : Fin d) ≠ ⟨0, hd_pos⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [hne]
        have h0val : (Pi.single ⟨0, hd_pos⟩ (1 : ZMod p) : Fin d → ZMod p) ⟨0, hd_pos⟩ = 1 :=
          Pi.single_eq_same _ _
        change (L0.prodEquivOfIsCompl Z' hZ')
          (⟨((Pi.single ⟨0, hd_pos⟩ (1 : ZMod p) : Fin d → ZMod p) ⟨0, hd_pos⟩) • ⟨e0, he0⟩, _⟩,
           bZ'.equivFun.symm (fun j : Fin d' =>
             (Pi.single ⟨0, hd_pos⟩ (1 : ZMod p) : Fin d → ZMod p) ⟨j.1 + 1, by omega⟩)) = ⟨e0, he0⟩
        rw [Submodule.coe_prodEquivOfIsCompl', htail, map_zero, ZeroMemClass.coe_zero, add_zero]
        dsimp only
        rw [h0val, one_smul]
      change (Z.prodEquivOfIsCompl W hW) (fZ (split e0).1, bW.equivFun.symm (split e0).2) = e0
      rw [h1, h2, hfZ, map_zero, Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, add_zero]
    have hA : Abar.mulVec e0 = e e0 := by
      change Matrix.toLin' Abar e0 = e e0
      rw [Matrix.toLin'_toMatrix']; rfl
    have hi := congrFun (hA.trans he0_eval) i
    simpa [Matrix.mulVec, dotProduct, e0, Pi.single_apply] using hi
  let A : Matrix (Fin N) (Fin N) ℤ := fun i j =>
    if j = ⟨0, hN⟩ then (if i = ⟨0, hN⟩ then 1 else 0) else ((Abar i j).val : ℤ)
  have hmap : A.map (Int.castRingHom (ZMod p)) = Abar := by
    ext i j
    change ((A i j : ℤ) : ZMod p) = Abar i j
    dsimp only [A]
    by_cases hj : j = ⟨0, hN⟩
    · subst hj
      simp only [↓reduceIte, hcol0 i]
      split_ifs <;> simp
    · simp [hj]
  refine ⟨A, ?_, ?_, ?_⟩
  · intro hd
    apply hdet_ne
    have h1 := (Int.castRingHom (ZMod p)).map_det A
    change (A.det : ZMod p) = (A.map (Int.castRingHom (ZMod p))).det at h1
    rw [hmap] at h1
    rw [← h1]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd A.det p).mpr hd
  · intro i
    simp [A]
  · intro y hy
    rw [hmap]
    have hlin : Abar.mulVec y = e y := by
      change Matrix.toLin' Abar y = e y
      rw [Matrix.toLin'_toMatrix']; rfl
    rw [hlin]
    have hy2 : (split y).2 = 0 := by
      funext j
      exact hy ⟨d + j.1, by omega⟩ (by simp)
    change (Z.prodEquivOfIsCompl W hW) (fZ (split y).1, bW.equivFun.symm (split y).2) ∈ Z
    rw [hy2, map_zero, Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, add_zero]
    exact (fZ (split y).1).2

/-! ### Degree bounds under linear substitution and division, plus general singular lift -/

private theorem totalDegree_map_le {N : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (F : MvPolynomial (Fin N) R) :
    (map f F).totalDegree ≤ F.totalDegree := by
  classical
  rw [totalDegree]
  refine Finset.sup_le fun d hd => ?_
  have hd' : d ∈ F.support := by
    rw [mem_support_iff] at hd ⊢
    intro h0
    rw [coeff_map, h0, map_zero] at hd
    exact hd rfl
  exact le_totalDegree hd'

private theorem totalDegree_bind₁_linear_le {N M : ℕ} {R : Type*} [CommRing R]
    (S : Fin N → MvPolynomial (Fin M) R) (hS : ∀ i, (S i).totalDegree ≤ 1)
    (F : MvPolynomial (Fin N) R) : (bind₁ S F).totalDegree ≤ F.totalDegree := by
  classical
  conv_lhs => rw [F.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun d hd => ?_
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  have hprod : (d.prod fun i e => S i ^ e).totalDegree ≤ d.sum fun _ => id := by
    rw [Finsupp.prod, Finsupp.sum]
    refine (totalDegree_finsetProd _ _).trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    refine (totalDegree_pow _ _).trans ?_
    have hi := hS i
    dsimp only [id_eq]
    nlinarith
  exact hprod.trans (le_totalDegree hd)

private theorem totalDegree_divPoly_le {N : ℕ} (p : ℕ) (F : MvPolynomial (Fin N) ℤ) :
    (divPoly p F).totalDegree ≤ F.totalDegree := by
  classical
  unfold divPoly
  refine totalDegree_finsetSum_le fun d hd => ?_
  exact (totalDegree_monomial_le _ _).trans (le_totalDegree hd)

/-- General singular-subspace lifting step (with `M = 0`): if every `y` supported on `< d` has
`pderiv k F` vanishing mod `p`, and `F'' = divPoly p (bind₁ (scaleSub p d) F)` satisfies
`C p * F'' = bind₁ (scaleSub p d) F`, then each zero of `F''` mod `p ^ (s - 1)` lifts to `p ^ d`
distinct zeros of `F` mod `p ^ s`. -/
private theorem card_singular_lifts_plain_ge {N p s d : ℕ} [Fact p.Prime] (hs : 2 ≤ s) (hd : d ≤ N)
    (F : MvPolynomial (Fin N) ℤ)
    (hFdiv : ∀ m : Fin N →₀ ℕ, (p : ℤ) ∣ (bind₁ (scaleSub p d) F).coeff m)
    (hsing : ∀ y : Fin N → ZMod p, (∀ j : Fin N, d ≤ j.val → y j = 0) →
      ∀ k : Fin N, evalMod p y (pderiv k F) = 0) :
    p ^ d * (Finset.univ.filter fun u : Fin N → ZMod (p ^ (s - 1)) =>
        evalMod (p ^ (s - 1)) u (divPoly p (bind₁ (scaleSub p d) F)) = 0).card ≤
      (Finset.univ.filter fun y : Fin N → ZMod (p ^ s) => evalMod (p ^ s) y F = 0).card := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  have : NeZero (p ^ (s - 1)) := ⟨pow_ne_zero (s - 1) hp.ne_zero⟩
  set F'' := divPoly p (bind₁ (scaleSub p d) F)
  have hFmul : MvPolynomial.C (p : ℤ) * F'' = bind₁ (scaleSub p d) F := C_mul_divPoly p hFdiv
  set SolPrev := Finset.univ.filter fun u : Fin N → ZMod (p ^ (s - 1)) =>
    evalMod (p ^ (s - 1)) u F'' = 0
  set Digits := (Finset.univ : Finset ({j : Fin N // j.val < d} → Fin p))
  have hcardSub : Fintype.card {j : Fin N // j.val < d} = d :=
    (Fintype.card_congr
      { toFun := fun j => ⟨j.1.val, j.2⟩
        invFun := fun k => ⟨⟨k.1, lt_of_lt_of_le k.2 hd⟩, k.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }).trans (Fintype.card_fin d)
  have hDigits : Digits.card = p ^ d := by
    simp only [Digits, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcardSub]
  rw [← hDigits, mul_comm, ← Finset.card_product]
  let lift : (Fin N → ZMod (p ^ (s - 1))) × ({j : Fin N // j.val < d} → Fin p) →
      (Fin N → ZMod (p ^ s)) :=
    fun ⟨u, c⟩ j => if h : j.val < d
      then (((u j).val + p ^ (s - 1) * (c ⟨j, h⟩).val : ℕ) : ZMod (p ^ s))
      else ((p * (u j).val : ℕ) : ZMod (p ^ s))
  have hps : p ^ (s - 1) * p = p ^ s := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hps' : p * p ^ (s - 1) = p ^ s := by rw [mul_comm, hps]
  have hlt1 : ∀ (u : ZMod (p ^ (s - 1))) (c : Fin p), u.val + p ^ (s - 1) * c.val < p ^ s := by
    intro u c; have hu := u.val_lt; have hc : c.val + 1 ≤ p := c.isLt; nlinarith
  have hlt2 : ∀ (u : ZMod (p ^ (s - 1))), p * u.val < p ^ s := by
    intro u; have hu := u.val_lt; have hppos := hp.pos; nlinarith
  refine Finset.card_le_card_of_injOn lift ?_ ?_
  · rintro ⟨u, c⟩ hmem
    have hsol : evalMod (p ^ (s - 1)) u F'' = 0 :=
      (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_coe.mp hmem)).1).2
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    let uInt : Fin N → ℤ := fun j => ((u j).val : ℤ)
    let y0Int : Fin N → ℤ := fun j => if j.val < d then uInt j else (p : ℤ) * uInt j
    let δ : Fin N → ℤ := fun j => if h : j.val < d then ((c ⟨j, h⟩).val : ℤ) else 0
    let yInt : Fin N → ℤ := y0Int + ((p : ℤ) ^ (s - 1)) • δ
    have hy_cast : lift (u, c) = fun j => (yInt j : ZMod (p ^ s)) := by
      funext j
      dsimp only [lift, yInt, y0Int, δ, uInt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases h : j.val < d <;> simp [h]
    rw [hy_cast, evalMod_intCast]
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ s)).mpr ?_
    have hprev_dvd : (p : ℤ) ^ (s - 1) ∣ eval uInt F'' :=
      (evalMod_eq_zero_iff_dvd (p ^ (s - 1)) u F'').mp hsol
    have hscale_eval : eval uInt (bind₁ (scaleSub p d) F) = eval y0Int F := by
      rw [eval_bind₁_eq]
      refine congrArg (fun f => eval f F) ?_
      funext j; unfold scaleSub; dsimp only [y0Int]; split_ifs <;> simp
    have hbase_dvd : (p : ℤ) ^ s ∣ eval y0Int F := by
      have heq : (p : ℤ) * eval uInt F'' = eval y0Int F := by
        rw [← eval_C (a := (p : ℤ)) (f := uInt), ← map_mul, hFmul, hscale_eval]
      rw [← heq, show (p : ℤ) ^ s = (p : ℤ) * (p : ℤ) ^ (s - 1) by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
      exact mul_dvd_mul_left (p : ℤ) hprev_dvd
    have h1 := eval_add_smul_modEq y0Int δ ((p : ℤ) ^ (s - 1)) F
    have hdvd2 : (p : ℤ) ^ s ∣ ((p : ℤ) ^ (s - 1)) ^ 2 := by
      rw [← pow_mul]; exact pow_dvd_pow (p : ℤ) (by omega)
    have h2 := Int.ModEq.of_dvd hdvd2 h1
    have hgrad : (p : ℤ) ∣ ∑ j : Fin N, δ j * eval y0Int (pderiv j F) := by
      refine Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right ?_ _
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_
      rw [← evalMod_intCast]
      refine hsing _ (fun q hq => ?_) j
      dsimp only [y0Int]
      rw [ite_eq_right_iff.mpr (fun h => by omega)]
      simp
    have hterm0 : (p : ℤ) ^ (s - 1) * ∑ j : Fin N, δ j * eval y0Int (pderiv j F) ≡
        0 [ZMOD (p : ℤ) ^ s] :=
      Int.modEq_zero_iff_dvd.mpr (by
        rw [show (p : ℤ) ^ s = (p : ℤ) ^ (s - 1) * (p : ℤ) by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
        exact mul_dvd_mul_left _ hgrad)
    exact Int.modEq_zero_iff_dvd.mp
      ((h2.trans (by simpa using Int.ModEq.add_left (eval y0Int F) hterm0)).trans
        (Int.modEq_zero_iff_dvd.mpr hbase_dvd))
  · rintro ⟨u₁, c₁⟩ _ ⟨u₂, c₂⟩ _ heq
    have hps_pos : 0 < p ^ (s - 1) := pow_pos hp.pos _
    have hu_eq : u₁ = u₂ := by
      funext j
      have hj := congrFun heq j
      dsimp only [lift] at hj
      by_cases h : j.val < d
      · simp only [h, ↓reduceDIte] at hj
        have hval := congrArg ZMod.val hj
        rw [ZMod.val_natCast_of_lt (hlt1 _ _), ZMod.val_natCast_of_lt (hlt1 _ _)] at hval
        have hmod := congrArg (· % p ^ (s - 1)) hval
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (u₁ j).val_lt, Nat.mod_eq_of_lt (u₂ j).val_lt] at hmod
        exact ZMod.val_injective _ hmod
      · simp only [h, ↓reduceDIte] at hj
        have hval := congrArg ZMod.val hj
        rw [ZMod.val_natCast_of_lt (hlt2 _), ZMod.val_natCast_of_lt (hlt2 _)] at hval
        exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hp.pos hval)
    have hc_eq : c₁ = c₂ := by
      funext ⟨j, hj⟩
      have h1 := congrFun heq j
      dsimp only [lift] at h1
      simp only [hj, ↓reduceDIte] at h1
      have hval := congrArg ZMod.val h1
      rw [ZMod.val_natCast_of_lt (hlt1 _ _), ZMod.val_natCast_of_lt (hlt1 _ _), hu_eq] at hval
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hps_pos (Nat.add_left_cancel hval))
    rw [hu_eq, hc_eq]

/-- Smooth mod-`p` zero lifting bound for a polynomial of mod-`p` degree `≤ D`:
gives density at least `p ^ (-(2 * D - 1) - (s - 1)) = p ^ (-(s + 2 * D - 2))`. -/
private theorem card_zeros_of_smooth_deg {N p s D : ℕ} [Fact p.Prime] (hs : 1 ≤ s) (hD : 1 ≤ D)
    (F : MvPolynomial (Fin N) ℤ) (hdeg : (map (Int.castRingHom (ZMod p)) F).totalDegree ≤ D)
    {z₀ : Fin N → ZMod p} {j₀ : Fin N}
    (hz₀ : evalMod p z₀ F = 0) (hder₀ : evalMod p z₀ (pderiv j₀ F) ≠ 0) :
    (p ^ s) ^ N ≤ p ^ (s + 2 * D - 2) *
      (Finset.univ.filter fun z : Fin N → ZMod (p ^ s) => evalMod (p ^ s) z F = 0).card := by
  classical
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  set Fbar := map (Int.castRingHom (ZMod p)) F
  set H : MvPolynomial (Fin N) (ZMod p) := (1 - Fbar ^ (p - 1)) * (pderiv j₀ Fbar) ^ (p - 1)
  have hHdeg : H.totalDegree ≤ (2 * D - 1) * (p - 1) := by
    refine (totalDegree_mul _ _).trans ?_
    have h1 : (1 - Fbar ^ (p - 1)).totalDegree ≤ D * (p - 1) := by
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · rw [show (1 : MvPolynomial (Fin N) (ZMod p)) = MvPolynomial.C 1 from (map_one _).symm,
          totalDegree_C]
        exact Nat.zero_le _
      · refine (totalDegree_pow _ _).trans ?_
        rw [mul_comm]; exact Nat.mul_le_mul_right _ hdeg
    have h2 : ((pderiv j₀ Fbar) ^ (p - 1)).totalDegree ≤ (D - 1) * (p - 1) := by
      refine (totalDegree_pow _ _).trans ?_
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ ((totalDegree_pderiv_le j₀ Fbar).trans (Nat.sub_le_sub_right hdeg 1))
    have hsum : D * (p - 1) + (D - 1) * (p - 1) = (2 * D - 1) * (p - 1) := by
      rw [← add_mul]; congr 1; omega
    omega
  have hHval : ∀ z : Fin N → ZMod p,
      eval z H ≠ 0 ↔ evalMod p z F = 0 ∧ evalMod p z (pderiv j₀ F) ≠ 0 := by
    intro z
    have hpd : eval z (pderiv j₀ Fbar) = evalMod p z (pderiv j₀ F) := by
      simp [Fbar, evalMod, pderiv_map]
    simp only [H, map_mul, map_sub, map_one, map_pow, hpd]
    change (1 - evalMod p z F ^ (p - 1)) * evalMod p z (pderiv j₀ F) ^ (p - 1) ≠ 0 ↔ _
    constructor
    · intro hne
      have h1 := left_ne_zero_of_mul hne
      have h2 := right_ne_zero_of_mul hne
      refine ⟨?_, fun h0 => h2 (by rw [h0, zero_pow (by omega)])⟩
      by_contra hne0
      rw [ZMod.pow_card_sub_one_eq_one hne0, sub_self] at h1
      exact h1 rfl
    · rintro ⟨h1, h2⟩
      rw [h1, zero_pow (by omega), sub_zero, ZMod.pow_card_sub_one_eq_one h2, mul_one]
      exact one_ne_zero
  have hsupp := card_le_mul_card_support H hHdeg ⟨z₀, (hHval z₀).mpr ⟨hz₀, hder₀⟩⟩
  set S := Finset.univ.filter fun z : Fin N → ZMod p =>
    evalMod p z F = 0 ∧ evalMod p z (pderiv j₀ F) ≠ 0
  have hS_ge : p ^ N ≤ p ^ (2 * D - 1) * S.card := by
    simpa [S, Finset.filter_congr fun z _ => hHval z] using hsupp
  have hlift := card_smooth_lifts_ge (p := p) hs F j₀
  have hNpos : 1 ≤ N := Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 j₀
  have hps : p * p ^ (s - 1) = p ^ s := by rw [← pow_succ', Nat.sub_add_cancel hs]
  have hNsplit : p ^ (s - 1) * (p ^ (s - 1)) ^ (N - 1) = (p ^ (s - 1)) ^ N := by
    rw [← pow_succ', Nat.sub_add_cancel hNpos]
  calc (p ^ s) ^ N = p ^ N * (p ^ (s - 1)) ^ N := by rw [← hps, mul_pow]
    _ ≤ (p ^ (2 * D - 1) * S.card) * (p ^ (s - 1)) ^ N := Nat.mul_le_mul_right _ hS_ge
    _ = p ^ (2 * D - 1) * p ^ (s - 1) * (S.card * (p ^ (s - 1)) ^ (N - 1)) := by
        rw [← hNsplit]; ring
    _ = p ^ (s + 2 * D - 2) * (S.card * (p ^ (s - 1)) ^ (N - 1)) := by
        rw [← pow_add, show 2 * D - 1 + (s - 1) = s + 2 * D - 2 by omega]
    _ ≤ p ^ (s + 2 * D - 2) * _ := Nat.mul_le_mul_left _ hlift

/-! ### 1. Section 8 Quadratic Congruence Lemma -/

/-- **Section 8 quadratic congruence bound.** Any integral polynomial `F` of total degree at most
`2` with `p ^ s ∣ F(0)` has at least `(p ^ s) ^ N / p ^ (2 * s)` zeros modulo `p ^ s`. -/
theorem card_zeros_quadratic_ge (p : ℕ) [Fact p.Prime] {N : ℕ} :
    ∀ (s : ℕ) (F : MvPolynomial (Fin N) ℤ),
      F.totalDegree ≤ 2 → (p : ℤ) ^ s ∣ eval 0 F →
      (p ^ s) ^ N ≤ p ^ (2 * s) *
        (Finset.univ.filter fun z : Fin N → ZMod (p ^ s) => evalMod (p ^ s) z F = 0).card := by
  classical
  have hp : p.Prime := Fact.out
  intro s
  induction s with
  | zero =>
    intro F _ _
    have hsub : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    have hall : (Finset.univ.filter fun z : Fin N → ZMod (p ^ 0) => evalMod (p ^ 0) z F = 0) =
        Finset.univ := Finset.filter_true_of_mem fun _ _ => Subsingleton.elim _ _
    rw [hall, Finset.card_univ]
    simp
  | succ k ih =>
    intro F hdeg h0
    set s := k + 1 with hs_def
    have hs1 : 1 ≤ s := by omega
    have h0p : evalMod p (0 : Fin N → ZMod p) F = 0 := by
      have hz : (0 : Fin N → ZMod p) = fun i => ((0 : Fin N → ℤ) i : ZMod p) := by funext i; simp
      rw [hz, evalMod_intCast]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
        (dvd_trans (dvd_pow_self (p : ℤ) (by omega)) h0)
    have hFbar_deg : (map (Int.castRingHom (ZMod p)) F).totalDegree ≤ 2 :=
      (totalDegree_map_le _ _).trans hdeg
    by_cases hk0 : k = 0
    · subst hk0
      have hcard1 : ∀ (m : ℕ) [NeZero m], m = p →
          (Finset.univ.filter fun z : Fin N → ZMod m => evalMod m z F = 0).card =
          (Finset.univ.filter fun z : Fin N → ZMod p =>
            eval z (map (Int.castRingHom (ZMod p)) F) = 0).card := by
        rintro _ _ rfl; exact congrArg Finset.card (Finset.filter_congr fun z _ => Iff.rfl)
      rw [hcard1 (p ^ s) (by rw [hs_def, Nat.zero_add, pow_one]),
        show s = 1 by omega, pow_one, mul_one]
      exact card_le_mul_card_zeros (map (Int.castRingHom (ZMod p)) F) hFbar_deg h0p
    · have hs2 : 2 ≤ s := by omega
      by_cases hsmooth : ∃ (z₀ : Fin N → ZMod p) (j₀ : Fin N),
          evalMod p z₀ F = 0 ∧ evalMod p z₀ (pderiv j₀ F) ≠ 0
      · obtain ⟨z₀, j₀, hz₀, hder₀⟩ := hsmooth
        have hstep := card_zeros_of_smooth_deg (p := p) hs1 (D := 2) (by omega) F hFbar_deg hz₀ hder₀
        refine hstep.trans (Nat.mul_le_mul_right _ ?_)
        exact Nat.pow_le_pow_right hp.pos (by omega)
      · push Not at hsmooth
        set Fbar := map (Int.castRingHom (ZMod p)) F
        have hsingF : ∀ z : Fin N → ZMod p, eval z Fbar = 0 →
            ∀ j : Fin N, eval z (pderiv j Fbar) = 0 := fun z hz j => by
          rw [pderiv_map]; exact hsmooth z j hz
        set Z := quadZeroSubspace Fbar hFbar_deg h0p hsingF
        set d := Module.finrank (ZMod p) Z
        have hcodim : N ≤ d + 2 := le_finrank_quadZeroSubspace_add_two Fbar hFbar_deg h0p hsingF
        have hd_le : d ≤ N := by
          have := Submodule.finrank_le Z; simpa [Module.finrank_fin_fun] using this
        obtain ⟨A, hdet, hAZ⟩ := exists_adapted_matrix Z
        let linSub : Fin N → MvPolynomial (Fin N) ℤ := fun i =>
          ∑ j : Fin N, MvPolynomial.C (A i j) * X j
        have hlin_deg : ∀ i, (linSub i).totalDegree ≤ 1 := fun i =>
          totalDegree_finsetSum_le fun j _ =>
            (totalDegree_mul _ _).trans (by
              rw [totalDegree_C, zero_add]; exact (isHomogeneous_X ℤ j).totalDegree_le)
        set F' := bind₁ linSub F
        have hF'_deg : F'.totalDegree ≤ 2 := (totalDegree_bind₁_linear_le linSub hlin_deg F).trans hdeg
        have hF'_zero : ∀ y : Fin N → ZMod p, (∀ j : Fin N, d ≤ j.val → y j = 0) →
            evalMod p y F' = 0 := by
          intro y hy
          rw [evalMod_bind₁]
          have h1 : (fun i => evalMod p y (linSub i)) =
              (A.map (Int.castRingHom (ZMod p))).mulVec y := by
            funext i; simp [linSub, evalMod, Matrix.mulVec, dotProduct]
          rw [h1]
          exact mem_quadZeroSubspace.mp (hAZ y hy)
        have hF'_sing : ∀ y : Fin N → ZMod p, (∀ j : Fin N, d ≤ j.val → y j = 0) →
            ∀ l : Fin N, evalMod p y (pderiv l F') = 0 := by
          intro y hy l
          unfold evalMod
          rw [← pderiv_map, map_bind₁]
          have hlin_map : (fun i => map (Int.castRingHom (ZMod p)) (linSub i)) =
              fun i => ∑ j : Fin N, MvPolynomial.C ((A.map (Int.castRingHom (ZMod p))) i j) * X j := by
            funext i; simp [linSub]
          rw [hlin_map, eval_pderiv_bind₁_linear]
          refine Finset.sum_eq_zero fun m _ => ?_
          rw [hsingF _ (mem_quadZeroSubspace.mp (hAZ y hy)) m, zero_mul]
        have hF'_hom : (map (Int.castRingHom (ZMod p)) F').IsHomogeneous 2 := by
          refine isHomogeneous_two_of_totalDegree_le_two ((totalDegree_map_le _ _).trans hF'_deg) ?_ ?_
          · exact hF'_zero 0 (fun _ _ => rfl)
          · intro l; rw [pderiv_map]; exact hF'_sing 0 (fun _ _ => rfl) l
        have hF'_sub : ∀ m : Fin N →₀ ℕ, (∀ j ∈ m.support, j.val < d) → (p : ℤ) ∣ F'.coeff m :=
          fun m hm => coeff_dvd_of_quad_subspace hF'_hom hF'_zero hm
        have hF'_scale_div : ∀ m : Fin N →₀ ℕ, (p : ℤ) ∣ (bind₁ (scaleSub p d) F').coeff m :=
          coeff_dvd_bind₁_scaleSub hF'_sub
        have hcount_eq :
            (Finset.univ.filter fun y : Fin N → ZMod (p ^ s) => evalMod (p ^ s) y F' = 0).card =
            (Finset.univ.filter fun z : Fin N → ZMod (p ^ s) => evalMod (p ^ s) z F = 0).card := by
          let eA := mulVecEquivZModPow (p := p) hs1 A hdet
          have hev : ∀ y, evalMod (p ^ s) y F' = evalMod (p ^ s) (eA y) F := fun y => by
            rw [evalMod_bind₁]; congr 1; funext i
            simp [linSub, eA, mulVecEquivZModPow_apply, evalMod, Matrix.mulVec, dotProduct]
          refine Finset.card_bij (fun y _ => eA y)
            (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [← hev]; exact (Finset.mem_filter.mp hy).2⟩)
            (fun _ _ _ _ h => eA.injective h)
            (fun z hz => ⟨eA.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [hev, eA.apply_symm_apply]; exact (Finset.mem_filter.mp hz).2⟩, eA.apply_symm_apply z⟩)
        set F'' := divPoly p (bind₁ (scaleSub p d) F')
        have hF''_deg : F''.totalDegree ≤ 2 :=
          (totalDegree_divPoly_le p _).trans
            ((totalDegree_bind₁_linear_le _ (fun j => (isHomogeneous_scaleSub p d j).totalDegree_le) _).trans hF'_deg)
        have hF''_0 : (p : ℤ) ^ k ∣ eval 0 F'' := by
          have hmul : (p : ℤ) * eval 0 F'' = eval 0 F := by
            rw [← eval_C (a := (p : ℤ)) (f := (0 : Fin N → ℤ)), ← map_mul,
              C_mul_divPoly p hF'_scale_div, eval_bind₁_eq, eval_bind₁_eq]
            have hz1 : (fun j : Fin N => eval (0 : Fin N → ℤ) (scaleSub p d j)) = 0 := by
              funext j; unfold scaleSub; split_ifs <;> simp
            have hz2 : (fun i : Fin N => eval (0 : Fin N → ℤ) (linSub i)) = 0 := by
              funext i; simp [linSub]
            rw [hz1, hz2]
          have hpsZ : (p : ℤ) ^ s = (p : ℤ) * (p : ℤ) ^ k := by rw [hs_def, pow_succ']
          rw [← hmul, hpsZ] at h0
          exact (mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)).mp h0
        have hih := ih F'' hF''_deg hF''_0
        have hlift := card_singular_lifts_plain_ge (p := p) hs2 hd_le F' hF'_scale_div hF'_sing
        rw [show s - 1 = k by omega] at hlift
        rw [← hcount_eq]
        have hps : p * p ^ k = p ^ s := by rw [← pow_succ', hs_def]
        calc (p ^ s) ^ N = p ^ N * (p ^ k) ^ N := by rw [← hps, mul_pow]
          _ ≤ p ^ (d + 2) * (p ^ k) ^ N :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos hcodim)
          _ ≤ p ^ (d + 2) * (p ^ (2 * k) *
              (Finset.univ.filter fun u : Fin N → ZMod (p ^ k) => evalMod (p ^ k) u F'' = 0).card) :=
              Nat.mul_le_mul_left _ hih
          _ = p ^ (2 * s) * (p ^ d *
              (Finset.univ.filter fun u : Fin N → ZMod (p ^ k) => evalMod (p ^ k) u F'' = 0).card) := by
              have hexp : d + 2 + 2 * k = 2 * s + d := by omega
              calc p ^ (d + 2) * (p ^ (2 * k) * _)
                  = p ^ (d + 2 + 2 * k) * _ := by rw [← mul_assoc, ← pow_add]
                _ = p ^ (2 * s + d) * _ := by rw [hexp]
                _ = p ^ (2 * s) * (p ^ d * _) := by rw [pow_add, mul_assoc]
          _ ≤ p ^ (2 * s) * _ := Nat.mul_le_mul_left _ hlift

/-! ### 2. Section 19.1 at `h = 1`: `B + p ^ (s - 1) * C` -/

/-- **Section 19.1 (`h = 1`).** For `s ≥ 1`, `deg B ≤ 2`, `deg C ≤ 3`, and `p ^ s ∣ (B + p ^ (s - 1) * C)(0)`,
the zero set modulo `p ^ s` has density at least `p ^ (-2 * s - 1)`. -/
theorem card_zeros_cubic_div_one_ge (p : ℕ) [Fact p.Prime] {N : ℕ} :
    ∀ (s : ℕ), 1 ≤ s → ∀ (B C : MvPolynomial (Fin N) ℤ),
      B.totalDegree ≤ 2 → C.totalDegree ≤ 3 →
      (p : ℤ) ^ s ∣ eval 0 (B + MvPolynomial.C ((p : ℤ) ^ (s - 1)) * C) →
      (p ^ s) ^ N ≤ p ^ (2 * s + 1) *
        (Finset.univ.filter fun z : Fin N → ZMod (p ^ s) =>
          evalMod (p ^ s) z (B + MvPolynomial.C ((p : ℤ) ^ (s - 1)) * C) = 0).card := by
  classical
  have hp : p.Prime := Fact.out
  intro s hs
  induction s, hs using Nat.le_induction with
  | base =>
    intro B C hB hC h0
    have hcard1 : ∀ (m : ℕ) [NeZero m], m = p →
        (Finset.univ.filter fun z : Fin N → ZMod m =>
          evalMod m z (B + MvPolynomial.C ((p : ℤ) ^ (1 - 1)) * C) = 0).card =
        (Finset.univ.filter fun z : Fin N → ZMod p =>
          eval z (map (Int.castRingHom (ZMod p)) (B + C)) = 0).card := by
      rintro _ _ rfl
      convert rfl using 2
      ext z
      simp [evalMod]
    rw [hcard1 (p ^ 1) (pow_one p), pow_one, mul_one, show 2 + 1 = 3 by norm_num]
    simp only [Nat.sub_self, pow_zero, map_one, one_mul, pow_one] at h0
    have hdeg : (map (Int.castRingHom (ZMod p)) (B + C)).totalDegree ≤ 3 :=
      (totalDegree_map_le _ _).trans ((totalDegree_add _ _).trans (max_le (by omega) hC))
    have h0p : eval (0 : Fin N → ZMod p) (map (Int.castRingHom (ZMod p)) (B + C)) = 0 := by
      have hz : (0 : Fin N → ZMod p) = fun i => ((0 : Fin N → ℤ) i : ZMod p) := by funext i; simp
      change evalMod p (0 : Fin N → ZMod p) (B + C) = 0
      rw [hz, evalMod_intCast]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h0
    exact card_le_mul_card_zeros (map (Int.castRingHom (ZMod p)) (B + C)) hdeg h0p
  | succ k hk ih =>
    intro B C hB hC h0
    set s := k + 1 with hs_def
    have hs2 : 2 ≤ s := by omega
    have hs1 : 1 ≤ s := by omega
    set F := B + MvPolynomial.C ((p : ℤ) ^ k) * C with hF_def
    rw [show k + 1 - 1 = k by omega] at h0 ⊢
    have hFmap : map (Int.castRingHom (ZMod p)) F = map (Int.castRingHom (ZMod p)) B := by
      simp only [F, map_add, map_mul, map_C]
      have hp0 : (Int.castRingHom (ZMod p)) ((p : ℤ) ^ k) = 0 := by
        simp [zero_pow (by omega : k ≠ 0)]
      rw [hp0, map_zero, zero_mul, add_zero]
    have hFbar_deg : (map (Int.castRingHom (ZMod p)) F).totalDegree ≤ 2 := by
      rw [hFmap]; exact (totalDegree_map_le _ _).trans hB
    have h0p : evalMod p (0 : Fin N → ZMod p) F = 0 := by
      have hz : (0 : Fin N → ZMod p) = fun i => ((0 : Fin N → ℤ) i : ZMod p) := by funext i; simp
      rw [hz, evalMod_intCast]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
        (dvd_trans (dvd_pow_self (p : ℤ) (by omega)) h0)
    by_cases hsmooth : ∃ (z₀ : Fin N → ZMod p) (j₀ : Fin N),
        evalMod p z₀ F = 0 ∧ evalMod p z₀ (pderiv j₀ F) ≠ 0
    · obtain ⟨z₀, j₀, hz₀, hder₀⟩ := hsmooth
      have hstep := card_zeros_of_smooth_deg (p := p) hs1 (D := 2) (by omega) F hFbar_deg hz₀ hder₀
      refine hstep.trans (Nat.mul_le_mul_right _ ?_)
      exact Nat.pow_le_pow_right hp.pos (by omega)
    · push Not at hsmooth
      set Bbar := map (Int.castRingHom (ZMod p)) B
      have hBbar_deg : Bbar.totalDegree ≤ 2 := (totalDegree_map_le _ _).trans hB
      have h0B : eval (0 : Fin N → ZMod p) Bbar = 0 := by
        simpa [Bbar, evalMod, hFmap] using h0p
      have hsingB : ∀ z : Fin N → ZMod p, eval z Bbar = 0 →
          ∀ j : Fin N, eval z (pderiv j Bbar) = 0 := fun z hz j => by
        have hzF : evalMod p z F = 0 := by unfold evalMod; rw [hFmap]; exact hz
        have hdF := hsmooth z j hzF
        unfold evalMod at hdF
        rw [← pderiv_map, hFmap] at hdF
        exact hdF
      set Z := quadZeroSubspace Bbar hBbar_deg h0B hsingB
      set d := Module.finrank (ZMod p) Z
      have hcodim : N ≤ d + 2 := le_finrank_quadZeroSubspace_add_two Bbar hBbar_deg h0B hsingB
      have hd_le : d ≤ N := by
        have := Submodule.finrank_le Z; simpa [Module.finrank_fin_fun] using this
      obtain ⟨A, hdet, hAZ⟩ := exists_adapted_matrix Z
      let linSub : Fin N → MvPolynomial (Fin N) ℤ := fun i =>
        ∑ j : Fin N, MvPolynomial.C (A i j) * X j
      have hlin_deg : ∀ i, (linSub i).totalDegree ≤ 1 := fun i =>
        totalDegree_finsetSum_le fun j _ =>
          (totalDegree_mul _ _).trans (by
            rw [totalDegree_C, zero_add]; exact (isHomogeneous_X ℤ j).totalDegree_le)
      set B' := bind₁ linSub B
      set C' := bind₁ linSub C
      set F' := bind₁ linSub F
      have hF'_eq : F' = B' + MvPolynomial.C ((p : ℤ) ^ k) * C' := by
        simp [F', F, B', C']
      have hB'_deg : B'.totalDegree ≤ 2 := (totalDegree_bind₁_linear_le linSub hlin_deg B).trans hB
      have hC'_deg : C'.totalDegree ≤ 3 := (totalDegree_bind₁_linear_le linSub hlin_deg C).trans hC
      have hF'_map : map (Int.castRingHom (ZMod p)) F' = map (Int.castRingHom (ZMod p)) B' := by
        simp only [hF'_eq, map_add, map_mul, map_C]
        have hp0 : (Int.castRingHom (ZMod p)) ((p : ℤ) ^ k) = 0 := by
          simp [zero_pow (by omega : k ≠ 0)]
        rw [hp0, map_zero, zero_mul, add_zero]
      have hB'_zero : ∀ y : Fin N → ZMod p, (∀ j : Fin N, d ≤ j.val → y j = 0) →
          evalMod p y B' = 0 := by
        intro y hy
        rw [evalMod_bind₁]
        have h1 : (fun i => evalMod p y (linSub i)) =
            (A.map (Int.castRingHom (ZMod p))).mulVec y := by
          funext i; simp [linSub, evalMod, Matrix.mulVec, dotProduct]
        rw [h1]
        exact mem_quadZeroSubspace.mp (hAZ y hy)
      have hB'_sing : ∀ y : Fin N → ZMod p, (∀ j : Fin N, d ≤ j.val → y j = 0) →
          ∀ l : Fin N, evalMod p y (pderiv l B') = 0 := by
        intro y hy l
        unfold evalMod
        rw [← pderiv_map, map_bind₁]
        have hlin_map : (fun i => map (Int.castRingHom (ZMod p)) (linSub i)) =
            fun i => ∑ j : Fin N, MvPolynomial.C ((A.map (Int.castRingHom (ZMod p))) i j) * X j := by
          funext i; simp [linSub]
        rw [hlin_map, eval_pderiv_bind₁_linear]
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [hsingB _ (mem_quadZeroSubspace.mp (hAZ y hy)) m, zero_mul]
      have hF'_sing : ∀ y : Fin N → ZMod p, (∀ j : Fin N, d ≤ j.val → y j = 0) →
          ∀ l : Fin N, evalMod p y (pderiv l F') = 0 := fun y hy l => by
        unfold evalMod; rw [← pderiv_map, hF'_map, pderiv_map]; exact hB'_sing y hy l
      have hB'_hom : (map (Int.castRingHom (ZMod p)) B').IsHomogeneous 2 :=
        isHomogeneous_two_of_totalDegree_le_two ((totalDegree_map_le _ _).trans hB'_deg)
          (hB'_zero 0 fun _ _ => rfl) (fun l => by rw [pderiv_map]; exact hB'_sing 0 (fun _ _ => rfl) l)
      have hB'_sub : ∀ m : Fin N →₀ ℕ, (∀ j ∈ m.support, j.val < d) → (p : ℤ) ∣ B'.coeff m :=
        fun m hm => coeff_dvd_of_quad_subspace hB'_hom hB'_zero hm
      have hB'_scale_div : ∀ m : Fin N →₀ ℕ, (p : ℤ) ∣ (bind₁ (scaleSub p d) B').coeff m :=
        coeff_dvd_bind₁_scaleSub hB'_sub
      set B'' := divPoly p (bind₁ (scaleSub p d) B')
      set C'' := bind₁ (scaleSub p d) C'
      have hF'_scale_eq : bind₁ (scaleSub p d) F' =
          MvPolynomial.C (p : ℤ) * (B'' + MvPolynomial.C ((p : ℤ) ^ (k - 1)) * C'') := by
        rw [hF'_eq, map_add, map_mul, bind₁_C_right, mul_add, C_mul_divPoly p hB'_scale_div,
          ← mul_assoc, ← map_mul, ← pow_succ', Nat.sub_add_cancel hk]
      have hF'_scale_div : ∀ m : Fin N →₀ ℕ, (p : ℤ) ∣ (bind₁ (scaleSub p d) F').coeff m := by
        intro m
        rw [hF'_scale_eq, coeff_C_mul]
        exact dvd_mul_right _ _
      have hdiv_eq : divPoly p (bind₁ (scaleSub p d) F') =
          B'' + MvPolynomial.C ((p : ℤ) ^ (k - 1)) * C'' := by
        ext m
        rw [coeff_divPoly, hF'_scale_eq, coeff_C_mul,
          Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.ne_zero)]
      have hcount_eq :
          (Finset.univ.filter fun y : Fin N → ZMod (p ^ s) => evalMod (p ^ s) y F' = 0).card =
          (Finset.univ.filter fun z : Fin N → ZMod (p ^ s) => evalMod (p ^ s) z F = 0).card := by
        let eA := mulVecEquivZModPow (p := p) hs1 A hdet
        have hev : ∀ y, evalMod (p ^ s) y F' = evalMod (p ^ s) (eA y) F := fun y => by
          rw [evalMod_bind₁]; congr 1; funext i
          simp [linSub, eA, mulVecEquivZModPow_apply, evalMod, Matrix.mulVec, dotProduct]
        refine Finset.card_bij (fun y _ => eA y)
          (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [← hev]; exact (Finset.mem_filter.mp hy).2⟩)
          (fun _ _ _ _ h => eA.injective h)
          (fun z hz => ⟨eA.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [hev, eA.apply_symm_apply]; exact (Finset.mem_filter.mp hz).2⟩, eA.apply_symm_apply z⟩)
      have hB''_deg : B''.totalDegree ≤ 2 :=
        (totalDegree_divPoly_le p _).trans
          ((totalDegree_bind₁_linear_le _ (fun j => (isHomogeneous_scaleSub p d j).totalDegree_le) _).trans hB'_deg)
      have hC''_deg : C''.totalDegree ≤ 3 :=
        (totalDegree_bind₁_linear_le _ (fun j => (isHomogeneous_scaleSub p d j).totalDegree_le) _).trans hC'_deg
      have h0_prev : (p : ℤ) ^ k ∣ eval 0 (B'' + MvPolynomial.C ((p : ℤ) ^ (k - 1)) * C'') := by
        have hmul : (p : ℤ) * eval 0 (B'' + MvPolynomial.C ((p : ℤ) ^ (k - 1)) * C'') = eval 0 F := by
          have h1 : (p : ℤ) * eval (0 : Fin N → ℤ) (B'' + MvPolynomial.C ((p : ℤ) ^ (k - 1)) * C'') =
              eval (0 : Fin N → ℤ) (MvPolynomial.C (p : ℤ) * (B'' + MvPolynomial.C ((p : ℤ) ^ (k - 1)) * C'')) := by
            simp
          rw [h1, ← hF'_scale_eq, eval_bind₁_eq, eval_bind₁_eq]
          have hz1 : (fun j : Fin N => eval (0 : Fin N → ℤ) (scaleSub p d j)) = 0 := by
            funext j; unfold scaleSub; split_ifs <;> simp
          have hz2 : (fun i : Fin N => eval (0 : Fin N → ℤ) (linSub i)) = 0 := by
            funext i; simp [linSub]
          rw [hz1, hz2]
        have hpsZ : (p : ℤ) ^ s = (p : ℤ) * (p : ℤ) ^ k := by rw [hs_def, pow_succ']
        rw [← hmul, hpsZ] at h0
        exact (mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)).mp h0
      have hih := ih B'' C'' hB''_deg hC''_deg h0_prev
      have hlift := card_singular_lifts_plain_ge (p := p) hs2 hd_le F' hF'_scale_div hF'_sing
      rw [show s - 1 = k by omega, hdiv_eq] at hlift
      rw [← hcount_eq]
      have hps : p * p ^ k = p ^ s := by rw [← pow_succ', hs_def]
      calc (p ^ s) ^ N = p ^ N * (p ^ k) ^ N := by rw [← hps, mul_pow]
        _ ≤ p ^ (d + 2) * (p ^ k) ^ N :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos hcodim)
        _ ≤ p ^ (d + 2) * (p ^ (2 * k + 1) *
            (Finset.univ.filter fun u : Fin N → ZMod (p ^ k) =>
              evalMod (p ^ k) u (B'' + MvPolynomial.C ((p : ℤ) ^ (k - 1)) * C'') = 0).card) :=
            Nat.mul_le_mul_left _ hih
        _ = p ^ (2 * s + 1) * (p ^ d *
            (Finset.univ.filter fun u : Fin N → ZMod (p ^ k) =>
              evalMod (p ^ k) u (B'' + MvPolynomial.C ((p : ℤ) ^ (k - 1)) * C'') = 0).card) := by
            have hexp : d + 2 + (2 * k + 1) = 2 * s + 1 + d := by omega
            calc p ^ (d + 2) * (p ^ (2 * k + 1) * _)
                = p ^ (d + 2 + (2 * k + 1)) * _ := by rw [← mul_assoc, ← pow_add]
              _ = p ^ (2 * s + 1 + d) * _ := by rw [hexp]
              _ = p ^ (2 * s + 1) * (p ^ d * _) := by rw [pow_add, mul_assoc]
        _ ≤ p ^ (2 * s + 1) * _ := Nat.mul_le_mul_left _ hlift

/-! ### 3. Sections 21.3 / 22.4 `a`-step singular quadratic division loop -/

/-- Monomials supported solely on axis `0` have coefficients divisible by `m` under a linear
change of coordinates whose `0`-th column is `e₀`. -/
private theorem coeff_axis0_bind₁_linear {N : ℕ} (hN : 1 ≤ N) (m : ℤ)
    (A : Matrix (Fin N) (Fin N) ℤ)
    (hcol0 : ∀ i : Fin N, A i ⟨0, hN⟩ = if i = ⟨0, hN⟩ then 1 else 0)
    (B : MvPolynomial (Fin N) ℤ)
    (haxis : ∀ d : Fin N →₀ ℕ, (∀ j ∈ d.support, j = ⟨0, hN⟩) → m ∣ B.coeff d)
    (d : Fin N →₀ ℕ) (hd : ∀ j ∈ d.support, j = ⟨0, hN⟩) :
    m ∣ (bind₁ (fun i => ∑ j : Fin N, MvPolynomial.C (A i j) * X j) B).coeff d := by
  classical
  let linSub : Fin N → MvPolynomial (Fin N) ℤ := fun i =>
    ∑ j : Fin N, MvPolynomial.C (A i j) * X j
  change m ∣ (bind₁ linSub B).coeff d
  -- Reduce to checking coefficient of d in bind₁ linSub (monomial n (B.coeff n))
  rw [B.as_sum, map_sum, coeff_sum]
  refine Finset.dvd_sum fun n _ => ?_
  by_cases hn : ∀ j ∈ n.support, j = ⟨0, hN⟩
  · rw [bind₁_monomial, coeff_C_mul]
    exact dvd_mul_of_dvd_left (haxis n hn) _
  · push Not at hn
    obtain ⟨j₀, hj₀, hj₀_ne⟩ := hn
    -- Any monomial in (bind₁ linSub (monomial n c)) has at least one variable ≠ 0 since A j₀ 0 = 0
    have hcoeff0 : (bind₁ linSub (monomial n (B.coeff n))).coeff d = 0 := by
      -- Specialize all variables j ≠ 0 to 0: preserves coeff d, kills linSub j₀
      let proj : Fin N → MvPolynomial (Fin N) ℤ := fun j =>
        if j = ⟨0, hN⟩ then X ⟨0, hN⟩ else 0
      have hproj_eq : ∀ P : MvPolynomial (Fin N) ℤ, (bind₁ proj P).coeff d = P.coeff d := by
        intro P
        rw [P.as_sum, map_sum, coeff_sum]
        have hterm : ∀ q ∈ P.support,
            (bind₁ proj (monomial q (P.coeff q))).coeff d = if q = d then P.coeff q else 0 := by
          intro q _
          rw [bind₁_monomial]
          by_cases hq : ∀ j ∈ q.support, j = ⟨0, hN⟩
          · have hprod : (∏ i ∈ q.support, proj i ^ q i) = monomial q (1 : ℤ) := by
              rw [monomial_eq, map_one, one_mul, Finsupp.prod]
              refine Finset.prod_congr rfl fun j hj => ?_
              rw [hq j hj]; simp [proj]
            rw [hprod, C_mul_monomial, mul_one, coeff_monomial]
          · push Not at hq
            obtain ⟨l, hl, hlne⟩ := hq
            have hne : q ≠ d := fun h => by rw [h] at hl; exact hlne (hd l hl)
            have hprod0 : (∏ i ∈ q.support, proj i ^ q i) = 0 := by
              refine Finset.prod_eq_zero hl ?_
              simp [proj, hlne, zero_pow (Finsupp.mem_support_iff.mp hl)]
            rw [hprod0, mul_zero]
            simp [hne]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        by_cases hm : d ∈ P.support
        · simp [hm]
        · simp [hm, notMem_support_iff.mp hm]
      rw [← hproj_eq]
      have hcomp : bind₁ proj (bind₁ linSub (monomial n (B.coeff n))) = 0 := by
        rw [bind₁_monomial, map_mul, bind₁_C_right, map_prod]
        have hprod0 : (∏ i ∈ n.support, bind₁ proj (linSub i ^ n i)) = 0 := by
          refine Finset.prod_eq_zero hj₀ ?_
          rw [map_pow]
          have hlin0 : bind₁ proj (linSub j₀) = 0 := by
            simp only [linSub, map_sum, map_mul, bind₁_C_right, bind₁_X_right]
            refine Finset.sum_eq_zero fun l _ => ?_
            by_cases hl : l = ⟨0, hN⟩
            · subst hl; simp [hcol0 j₀, hj₀_ne]
            · simp [proj, hl]
          rw [hlin0, zero_pow (Finsupp.mem_support_iff.mp hj₀)]
        rw [hprod0, mul_zero]
      rw [hcomp]
      simp
    rw [hcoeff0]
    exact dvd_zero _

/-- **Sections 21.3 / 22.4 proportional division loop.**
For `a < t`, `deg B ≤ 2` vanishing coefficientwise on axis `0` modulo `p ^ t`, and `deg C ≤ 3`
with `C(0) ≡ 0 mod p` and `∂_0 C(0) ≢ 0 mod p`, the zero set of `B + p ^ a * C` modulo `p ^ t`
has density at least `p ^ (-t - a - 4)`. -/
theorem card_zeros_proportional_loop_ge (p : ℕ) [Fact p.Prime] {N : ℕ} (hN : 1 ≤ N) :
    ∀ (a t : ℕ), a < t → ∀ (B C : MvPolynomial (Fin N) ℤ),
      B.totalDegree ≤ 2 → C.totalDegree ≤ 3 →
      (∀ d : Fin N →₀ ℕ, (∀ j ∈ d.support, j = ⟨0, hN⟩) → (p : ℤ) ^ t ∣ B.coeff d) →
      evalMod p 0 C = 0 → evalMod p 0 (pderiv ⟨0, hN⟩ C) ≠ 0 →
      (p ^ t) ^ N ≤ p ^ (t + a + 4) *
        (Finset.univ.filter fun z : Fin N → ZMod (p ^ t) =>
          evalMod (p ^ t) z (B + MvPolynomial.C ((p : ℤ) ^ a) * C) = 0).card := by
  classical
  have hp : p.Prime := Fact.out
  intro a
  induction a with
  | zero =>
    intro t ht B C hB hC haxis hC0 hCder
    simp only [pow_zero, map_one, one_mul, Nat.add_zero]
    set F := B + C
    have hFdeg : (map (Int.castRingHom (ZMod p)) F).totalDegree ≤ 3 :=
      (totalDegree_map_le _ _).trans ((totalDegree_add _ _).trans (max_le (by omega) hC))
    have hB0 : evalMod p (0 : Fin N → ZMod p) B = 0 := by
      unfold evalMod
      rw [eval_zero, constantCoeff_eq, coeff_map]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
        (dvd_trans (dvd_pow_self (p : ℤ) (by omega)) (haxis 0 (by simp)))
    have hBder0 : evalMod p (0 : Fin N → ZMod p) (pderiv ⟨0, hN⟩ B) = 0 := by
      unfold evalMod
      rw [eval_zero, constantCoeff_eq, coeff_map, coeff_pderiv]
      simp only [zero_add, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_one,
        Int.coe_castRingHom]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
        (dvd_trans (dvd_pow_self (p : ℤ) (show t ≠ 0 by omega))
          (haxis (Finsupp.single ⟨0, hN⟩ 1) (fun j hj => by
            simpa using Finsupp.support_single_subset hj)))
    have hF0 : evalMod p (0 : Fin N → ZMod p) F = 0 := by
      rw [evalMod_add, hB0, hC0, add_zero]
    have hFder0 : evalMod p (0 : Fin N → ZMod p) (pderiv ⟨0, hN⟩ F) ≠ 0 := by
      rw [map_add, evalMod_add, hBder0, zero_add]
      exact hCder
    have hstep := card_zeros_of_smooth_deg (p := p) (s := t) (by omega) (D := 3) (by omega)
      F hFdeg hF0 hFder0
    simpa [show t + 2 * 3 - 2 = t + 4 by omega] using hstep
  | succ k ih =>
    intro t ht B C hB hC haxis hC0 hCder
    have ht2 : 2 ≤ t := by omega
    have ht1 : 1 ≤ t := by omega
    set F := B + MvPolynomial.C ((p : ℤ) ^ (k + 1)) * C
    have hFmap : map (Int.castRingHom (ZMod p)) F = map (Int.castRingHom (ZMod p)) B := by
      simp only [F, map_add, map_mul, map_C]
      have hp0 : (Int.castRingHom (ZMod p)) ((p : ℤ) ^ (k + 1)) = 0 := by simp
      rw [hp0, map_zero, zero_mul, add_zero]
    have hFbar_deg : (map (Int.castRingHom (ZMod p)) F).totalDegree ≤ 2 := by
      rw [hFmap]; exact (totalDegree_map_le _ _).trans hB
    have h0B : eval (0 : Fin N → ZMod p) (map (Int.castRingHom (ZMod p)) B) = 0 := by
      rw [eval_zero, constantCoeff_eq, coeff_map]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
        (dvd_trans (dvd_pow_self (p : ℤ) (by omega)) (haxis 0 (by simp)))
    by_cases hsmooth : ∃ (z₀ : Fin N → ZMod p) (j₀ : Fin N),
        evalMod p z₀ F = 0 ∧ evalMod p z₀ (pderiv j₀ F) ≠ 0
    · obtain ⟨z₀, j₀, hz₀, hder₀⟩ := hsmooth
      have hstep := card_zeros_of_smooth_deg (p := p) ht1 (D := 2) (by omega) F hFbar_deg hz₀ hder₀
      refine hstep.trans (Nat.mul_le_mul_right _ ?_)
      exact Nat.pow_le_pow_right hp.pos (by omega)
    · push Not at hsmooth
      set Bbar := map (Int.castRingHom (ZMod p)) B
      have hBbar_deg : Bbar.totalDegree ≤ 2 := (totalDegree_map_le _ _).trans hB
      have hsingB : ∀ z : Fin N → ZMod p, eval z Bbar = 0 →
          ∀ j : Fin N, eval z (pderiv j Bbar) = 0 := fun z hz j => by
        have hzF : evalMod p z F = 0 := by unfold evalMod; rw [hFmap]; exact hz
        have hdF := hsmooth z j hzF
        unfold evalMod at hdF; rw [← pderiv_map, hFmap] at hdF; exact hdF
      have hBhom : Bbar.IsHomogeneous 2 :=
        isHomogeneous_two_of_totalDegree_le_two hBbar_deg h0B (hsingB 0 h0B)
      set Z := quadZeroSubspace Bbar hBbar_deg h0B hsingB
      set d := Module.finrank (ZMod p) Z
      have hcodim : N ≤ d + 2 := le_finrank_quadZeroSubspace_add_two Bbar hBbar_deg h0B hsingB
      have hd_le : d ≤ N := by
        have := Submodule.finrank_le Z; simpa [Module.finrank_fin_fun] using this
      have he0_mem : (Pi.single ⟨0, hN⟩ (1 : ZMod p) : Fin N → ZMod p) ∈ Z := by
        rw [mem_quadZeroSubspace, eval_single_of_isHomogeneous_two hBhom ⟨0, hN⟩]
        simp only [Bbar, coeff_map, Int.coe_castRingHom]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
          (dvd_trans (dvd_pow_self (p : ℤ) (by omega))
            (haxis (Finsupp.single ⟨0, hN⟩ 2) (fun j hj => by
              simpa using Finsupp.support_single_subset hj)))
      have hd_pos : 1 ≤ d := by
        by_contra hd0
        have hbot : Z = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
        have h0' : (Pi.single ⟨0, hN⟩ (1 : ZMod p) : Fin N → ZMod p) = 0 := by
          rwa [hbot, Submodule.mem_bot] at he0_mem
        have := congrFun h0' ⟨0, hN⟩
        simp at this
      obtain ⟨A, hdet, hcol0, hAZ⟩ := exists_adapted_matrix_axis0 hN Z he0_mem
      let linSub : Fin N → MvPolynomial (Fin N) ℤ := fun i =>
        ∑ j : Fin N, MvPolynomial.C (A i j) * X j
      have hlin_deg : ∀ i, (linSub i).totalDegree ≤ 1 := fun i =>
        totalDegree_finsetSum_le fun j _ =>
          (totalDegree_mul _ _).trans (by
            rw [totalDegree_C, zero_add]; exact (isHomogeneous_X ℤ j).totalDegree_le)
      set B' := bind₁ linSub B
      set C' := bind₁ linSub C
      set F' := bind₁ linSub F
      have hF'_eq : F' = B' + MvPolynomial.C ((p : ℤ) ^ (k + 1)) * C' := by simp [F', F, B', C']
      have hB'_deg : B'.totalDegree ≤ 2 := (totalDegree_bind₁_linear_le linSub hlin_deg B).trans hB
      have hC'_deg : C'.totalDegree ≤ 3 := (totalDegree_bind₁_linear_le linSub hlin_deg C).trans hC
      have hF'_map : map (Int.castRingHom (ZMod p)) F' = map (Int.castRingHom (ZMod p)) B' := by
        simp only [hF'_eq, map_add, map_mul, map_C]
        have hp0 : (Int.castRingHom (ZMod p)) ((p : ℤ) ^ (k + 1)) = 0 := by simp
        rw [hp0, map_zero, zero_mul, add_zero]
      have hB'_zero : ∀ y : Fin N → ZMod p, (∀ j : Fin N, d ≤ j.val → y j = 0) →
          evalMod p y B' = 0 := by
        intro y hy
        rw [evalMod_bind₁]
        have h1 : (fun i => evalMod p y (linSub i)) =
            (A.map (Int.castRingHom (ZMod p))).mulVec y := by
          funext i; simp [linSub, evalMod, Matrix.mulVec, dotProduct]
        rw [h1]; exact mem_quadZeroSubspace.mp (hAZ y hy)
      have hB'_sing : ∀ y : Fin N → ZMod p, (∀ j : Fin N, d ≤ j.val → y j = 0) →
          ∀ l : Fin N, evalMod p y (pderiv l B') = 0 := by
        intro y hy l
        unfold evalMod
        rw [← pderiv_map, map_bind₁]
        have hlin_map : (fun i => map (Int.castRingHom (ZMod p)) (linSub i)) =
            fun i => ∑ j : Fin N, MvPolynomial.C ((A.map (Int.castRingHom (ZMod p))) i j) * X j := by
          funext i; simp [linSub]
        rw [hlin_map, eval_pderiv_bind₁_linear]
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [hsingB _ (mem_quadZeroSubspace.mp (hAZ y hy)) m, zero_mul]
      have hF'_sing : ∀ y : Fin N → ZMod p, (∀ j : Fin N, d ≤ j.val → y j = 0) →
          ∀ l : Fin N, evalMod p y (pderiv l F') = 0 := fun y hy l => by
        unfold evalMod; rw [← pderiv_map, hF'_map, pderiv_map]; exact hB'_sing y hy l
      have hB'_hom : (map (Int.castRingHom (ZMod p)) B').IsHomogeneous 2 :=
        isHomogeneous_two_of_totalDegree_le_two ((totalDegree_map_le _ _).trans hB'_deg)
          (hB'_zero 0 fun _ _ => rfl) (fun l => by rw [pderiv_map]; exact hB'_sing 0 (fun _ _ => rfl) l)
      have hB'_sub : ∀ m : Fin N →₀ ℕ, (∀ j ∈ m.support, j.val < d) → (p : ℤ) ∣ B'.coeff m :=
        fun m hm => coeff_dvd_of_quad_subspace hB'_hom hB'_zero hm
      have hB'_scale_div : ∀ m : Fin N →₀ ℕ, (p : ℤ) ∣ (bind₁ (scaleSub p d) B').coeff m :=
        coeff_dvd_bind₁_scaleSub hB'_sub
      set B'' := divPoly p (bind₁ (scaleSub p d) B')
      set C'' := bind₁ (scaleSub p d) C'
      have hF'_scale_eq : bind₁ (scaleSub p d) F' =
          MvPolynomial.C (p : ℤ) * (B'' + MvPolynomial.C ((p : ℤ) ^ k) * C'') := by
        rw [hF'_eq, map_add, map_mul, bind₁_C_right, mul_add, C_mul_divPoly p hB'_scale_div,
          ← mul_assoc, ← map_mul, ← pow_succ']
      have hF'_scale_div : ∀ m : Fin N →₀ ℕ, (p : ℤ) ∣ (bind₁ (scaleSub p d) F').coeff m := by
        intro m; rw [hF'_scale_eq, coeff_C_mul]; exact dvd_mul_right _ _
      have hdiv_eq : divPoly p (bind₁ (scaleSub p d) F') = B'' + MvPolynomial.C ((p : ℤ) ^ k) * C'' := by
        ext m
        rw [coeff_divPoly, hF'_scale_eq, coeff_C_mul,
          Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.ne_zero)]
      have hcount_eq :
          (Finset.univ.filter fun y : Fin N → ZMod (p ^ t) => evalMod (p ^ t) y F' = 0).card =
          (Finset.univ.filter fun z : Fin N → ZMod (p ^ t) => evalMod (p ^ t) z F = 0).card := by
        let eA := mulVecEquivZModPow (p := p) ht1 A hdet
        have hev : ∀ y, evalMod (p ^ t) y F' = evalMod (p ^ t) (eA y) F := fun y => by
          rw [evalMod_bind₁]; congr 1; funext i
          simp [linSub, eA, mulVecEquivZModPow_apply, evalMod, Matrix.mulVec, dotProduct]
        refine Finset.card_bij (fun y _ => eA y)
          (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [← hev]; exact (Finset.mem_filter.mp hy).2⟩)
          (fun _ _ _ _ h => eA.injective h)
          (fun z hz => ⟨eA.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [hev, eA.apply_symm_apply]; exact (Finset.mem_filter.mp hz).2⟩, eA.apply_symm_apply z⟩)
      -- Check IH hypotheses on B'', C'' at precision t - 1
      have hB''_deg : B''.totalDegree ≤ 2 :=
        (totalDegree_divPoly_le p _).trans
          ((totalDegree_bind₁_linear_le _ (fun j => (isHomogeneous_scaleSub p d j).totalDegree_le) _).trans hB'_deg)
      have hC''_deg : C''.totalDegree ≤ 3 :=
        (totalDegree_bind₁_linear_le _ (fun j => (isHomogeneous_scaleSub p d j).totalDegree_le) _).trans hC'_deg
      have hB'_axis : ∀ m : Fin N →₀ ℕ, (∀ j ∈ m.support, j = ⟨0, hN⟩) → (p : ℤ) ^ t ∣ B'.coeff m :=
        coeff_axis0_bind₁_linear hN ((p : ℤ) ^ t) A hcol0 B haxis
      have hB''_axis : ∀ m : Fin N →₀ ℕ, (∀ j ∈ m.support, j = ⟨0, hN⟩) →
          (p : ℤ) ^ (t - 1) ∣ B''.coeff m := by
        intro m hm
        have hd0 : (0 : ℕ) < d := by omega
        let D : Matrix (Fin N) (Fin N) ℤ := Matrix.diagonal fun i => if i.val < d then 1 else (p : ℤ)
        have hDcol0 : ∀ i : Fin N, D i ⟨0, hN⟩ = if i = ⟨0, hN⟩ then 1 else 0 := fun i => by
          simp only [D, Matrix.diagonal_apply]
          by_cases h : i = ⟨0, hN⟩
          · subst h; simp [hd0]
          · simp [h]
        have hscale_eq : scaleSub p d = fun i => ∑ j : Fin N, MvPolynomial.C (D i j) * X j := by
          funext i
          unfold scaleSub
          simp only [D, Matrix.diagonal_apply]
          rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte]; split_ifs <;> simp
          · intro j _ hji; simp [Ne.symm hji]
          · intro h; exact absurd (Finset.mem_univ i) h
        have hdvd_raw : (p : ℤ) ^ t ∣ (bind₁ (scaleSub p d) B').coeff m := by
          rw [hscale_eq]
          exact coeff_axis0_bind₁_linear hN ((p : ℤ) ^ t) D hDcol0 B' hB'_axis m hm
        have hmul : (p : ℤ) * B''.coeff m = (bind₁ (scaleSub p d) B').coeff m := by
          rw [← coeff_C_mul, C_mul_divPoly p hB'_scale_div]
        rw [← hmul, show (p : ℤ) ^ t = (p : ℤ) * (p : ℤ) ^ (t - 1) by
          rw [← pow_succ', Nat.sub_add_cancel ht1]] at hdvd_raw
        exact (mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)).mp hdvd_raw
      have hC''0 : evalMod p 0 C'' = 0 := by
        rw [evalMod_bind₁, evalMod_bind₁]
        have hz1 : (fun j : Fin N => evalMod p (0 : Fin N → ZMod p) (scaleSub p d j)) = 0 := by
          funext j; unfold scaleSub; split_ifs <;> simp [evalMod]
        have hz2 : (fun i : Fin N => evalMod p (0 : Fin N → ZMod p) (linSub i)) = 0 := by
          funext i; simp [linSub, evalMod]
        rw [hz1, hz2]; exact hC0
      have hC''der : evalMod p 0 (pderiv ⟨0, hN⟩ C'') ≠ 0 := by
        have hd0 : (0 : ℕ) < d := by omega
        have hder_step : evalMod p 0 (pderiv ⟨0, hN⟩ C'') = evalMod p 0 (pderiv ⟨0, hN⟩ C') := by
          unfold evalMod
          rw [← pderiv_map, map_bind₁]
          let Dbar : Matrix (Fin N) (Fin N) (ZMod p) :=
            Matrix.diagonal fun i => if i.val < d then 1 else 0
          have hS : (fun j : Fin N => map (Int.castRingHom (ZMod p)) (scaleSub p d j)) =
              fun i => ∑ j : Fin N, MvPolynomial.C (Dbar i j) * X j := by
            funext i; unfold scaleSub; simp only [Dbar, Matrix.diagonal_apply]
            rw [Finset.sum_eq_single i]
            · simp only [↓reduceIte]; split_ifs <;> simp
            · intro j _ hji; simp [Ne.symm hji]
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [hS, eval_pderiv_bind₁_linear, Matrix.mulVec_zero]
          rw [Finset.sum_eq_single ⟨0, hN⟩]
          · simp [Dbar, hd0, pderiv_map]
          · intro m _ hm; simp [Dbar, hm]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hder_lin : evalMod p 0 (pderiv ⟨0, hN⟩ C') = evalMod p 0 (pderiv ⟨0, hN⟩ C) := by
          unfold evalMod
          rw [← pderiv_map, map_bind₁]
          have hlin_map : (fun i => map (Int.castRingHom (ZMod p)) (linSub i)) =
              fun i => ∑ j : Fin N, MvPolynomial.C ((A.map (Int.castRingHom (ZMod p))) i j) * X j := by
            funext i; simp [linSub]
          rw [hlin_map, eval_pderiv_bind₁_linear, Matrix.mulVec_zero]
          rw [Finset.sum_eq_single ⟨0, hN⟩]
          · simp [hcol0 ⟨0, hN⟩, pderiv_map]
          · intro m _ hm; simp [hcol0 m, hm]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hder_step, hder_lin]; exact hCder
      have hih := ih (t - 1) (by omega) B'' C'' hB''_deg hC''_deg hB''_axis hC''0 hC''der
      have hlift := card_singular_lifts_plain_ge (p := p) ht2 hd_le F' hF'_scale_div hF'_sing
      rw [hdiv_eq] at hlift
      rw [← hcount_eq]
      have hpt : p * p ^ (t - 1) = p ^ t := by rw [← pow_succ', Nat.sub_add_cancel ht1]
      calc (p ^ t) ^ N = p ^ N * (p ^ (t - 1)) ^ N := by rw [← hpt, mul_pow]
        _ ≤ p ^ (d + 2) * (p ^ (t - 1)) ^ N :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos hcodim)
        _ ≤ p ^ (d + 2) * (p ^ (t - 1 + k + 4) *
            (Finset.univ.filter fun u : Fin N → ZMod (p ^ (t - 1)) =>
              evalMod (p ^ (t - 1)) u (B'' + MvPolynomial.C ((p : ℤ) ^ k) * C'') = 0).card) :=
            Nat.mul_le_mul_left _ hih
        _ = p ^ (t + (k + 1) + 4) * (p ^ d *
            (Finset.univ.filter fun u : Fin N → ZMod (p ^ (t - 1)) =>
              evalMod (p ^ (t - 1)) u (B'' + MvPolynomial.C ((p : ℤ) ^ k) * C'') = 0).card) := by
            have hexp : d + 2 + (t - 1 + k + 4) = t + (k + 1) + 4 + d := by omega
            calc p ^ (d + 2) * (p ^ (t - 1 + k + 4) * _)
                = p ^ (d + 2 + (t - 1 + k + 4)) * _ := by rw [← mul_assoc, ← pow_add]
              _ = p ^ (t + (k + 1) + 4 + d) * _ := by rw [hexp]
              _ = p ^ (t + (k + 1) + 4) * (p ^ d * _) := by rw [pow_add, mul_assoc]
        _ ≤ p ^ (t + (k + 1) + 4) * _ := Nat.mul_le_mul_left _ hlift

end AmitClass3Rank2
