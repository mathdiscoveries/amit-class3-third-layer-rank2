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
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 11.1 scalar density: homogeneous cubics with affine-linear variables

For independent uniform vectors `z : Fin N → ZMod (p ^ s)` and `X : Fin M → ZMod (p ^ s)`, let

  `F(z, X) = C(z) + ∑ i, X i * (a i + L i (z))`,

where `C` is an integral homogeneous cubic and each `L i` is homogeneous linear. The zero set
modulo `p ^ s` has density at least `p ^ (-3 * s)`, stated with cleared denominators as

  `(p ^ s) ^ (N + M) ≤ p ^ (3 * s) * #{(z, X) | F(z, X) = 0 mod p ^ s}`.

The induction on `s` has four steps:
1. `s = 0` is trivial; `s = 1` applies `SupportBound.card_le_mul_card_zeros` to the combined
   degree-three polynomial.
2. If some affine factor `a i + L i (z)` is nonzero at some mod-`p` point, `card_le_mul_card_support`
   gives at least `1 / p` of `z` where it is a unit modulo `p ^ s`, and solving for `X i` gives
   density at least `p ^ (-s - 1) ≥ p ^ (-3 * s)`.
3. If every affine factor vanishes modulo `p` and `C` has a smooth mod-`p` zero,
   `card_le_mul_card_support` on `(1 - C ^ (p - 1)) * (∂_j C) ^ (p - 1)` plus `card_smooth_lifts_ge`
   gives density at least `p ^ (-s - 4) ≥ p ^ (-3 * s)` for `s ≥ 2`.
4. Otherwise every mod-`p` zero of `C` is singular. By `Singular.le_finrank_zeroSubspace_add_three`
   they form a subspace `Z` of codimension at most `3`. Lifting an adapted basis (`ScalarLift`),
   all monomials supported on `Z` have coefficients divisible by `p` (tested with no division by
   `2` or `3`), scaling the complementary coordinates by `p` makes the whole polynomial divisible
   by `p`, and each solution modulo `p ^ (s - 1)` lifts to `p ^ (d + M)` solutions modulo `p ^ s`.
-/

public section

namespace AmitClass3Rank2

open MvPolynomial

/-! ### The cubic-plus-linear evaluation and combined polynomial -/

/-- Evaluate `C(z) + ∑ i, X i * (a i + L i (z))` modulo `m`. -/
@[expose] noncomputable def evalCubicLinear (m : ℕ) {N M : ℕ}
    (C : MvPolynomial (Fin N) ℤ) (a : Fin M → ℤ) (L : Fin M → MvPolynomial (Fin N) ℤ)
    (z : Fin N → ZMod m) (X : Fin M → ZMod m) : ZMod m :=
  evalMod m z C + ∑ i : Fin M, X i * ((a i : ZMod m) + evalMod m z (L i))

/-- Combine `C(z) + ∑ i, X i * (a i + L i (z))` into one polynomial in `N + M` variables. -/
@[expose] noncomputable def combineCubicLinear {N M : ℕ} {R : Type*} [CommRing R]
    (C : MvPolynomial (Fin N) R) (a : Fin M → R) (L : Fin M → MvPolynomial (Fin N) R) :
    MvPolynomial (Fin (N + M)) R :=
  rename (Fin.castAdd M) C +
    ∑ i : Fin M, X (Fin.natAdd N i) * (MvPolynomial.C (a i) + rename (Fin.castAdd M) (L i))

theorem eval_combineCubicLinear {N M : ℕ} {R : Type*} [CommRing R]
    (C : MvPolynomial (Fin N) R) (a : Fin M → R) (L : Fin M → MvPolynomial (Fin N) R)
    (z : Fin N → R) (x : Fin M → R) :
    eval (Fin.append z x) (combineCubicLinear C a L) =
      eval z C + ∑ i : Fin M, x i * (a i + eval z (L i)) := by
  unfold combineCubicLinear
  rw [map_add, eval_rename, map_sum]
  have hcomp : Fin.append z x ∘ Fin.castAdd M = z := by
    funext i; exact Fin.append_left z x i
  rw [hcomp]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, eval_X, Fin.append_right, map_add, eval_C, eval_rename, hcomp]

theorem totalDegree_combineCubicLinear_le {N M : ℕ} {R : Type*} [CommRing R]
    {C : MvPolynomial (Fin N) R} (hC : C.IsHomogeneous 3)
    (a : Fin M → R) {L : Fin M → MvPolynomial (Fin N) R} (hL : ∀ i, (L i).IsHomogeneous 1) :
    (combineCubicLinear C a L).totalDegree ≤ 3 := by
  unfold combineCubicLinear
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_rename_le _ _).trans hC.totalDegree_le
  · refine totalDegree_finsetSum_le fun i _ => ?_
    refine (totalDegree_mul _ _).trans ?_
    have hX : (X (Fin.natAdd N i) : MvPolynomial (Fin (N + M)) R).totalDegree ≤ 1 :=
      (isHomogeneous_X R (Fin.natAdd N i)).totalDegree_le
    have hA : (MvPolynomial.C (a i) + rename (Fin.castAdd M) (L i)).totalDegree ≤ 1 := by
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · rw [totalDegree_C]; exact Nat.zero_le _
      · exact (totalDegree_rename_le _ _).trans (hL i).totalDegree_le
    omega

/-! ### Formal coefficient extraction on a homogeneous cubic without dividing by 2 or 3 -/

private theorem eval_single_of_isHomogeneous_three {N : ℕ} {R : Type*} [CommRing R]
    {G : MvPolynomial (Fin N) R} (hG : G.IsHomogeneous 3) (i : Fin N) :
    eval (Pi.single i (1 : R)) G = G.coeff (Finsupp.single i 3) := by
  classical
  conv_lhs => rw [G.as_sum, map_sum]
  have hterm : ∀ m ∈ G.support,
      eval (Pi.single i (1 : R)) (monomial m (G.coeff m)) =
        if m = Finsupp.single i 3 then G.coeff m else 0 := by
    intro m hm
    have hdeg : m.degree = 3 := by
      by_contra h
      exact (mem_support_iff.mp hm) (hG.coeff_eq_zero h)
    rw [eval_monomial]
    by_cases hsupp : ∀ l ∈ m.support, l = i
    · have hm_eq : m = Finsupp.single i 3 := by
        ext l
        by_cases hl : l = i
        · subst hl
          have hsum : m.degree = m l := by
            rw [Finsupp.degree_apply]
            by_cases hi : l ∈ m.support
            · rw [Finset.sum_eq_single l]
              · intro b hb hbi; exact absurd (hsupp b hb) hbi
              · intro h; exact absurd hi h
            · rw [Finset.sum_eq_zero]
              · exact (Finsupp.notMem_support_iff.mp hi).symm
              · intro b hb; rw [hsupp b hb] at hb; exact absurd hb hi
          rw [Finsupp.single_eq_same, ← hsum, hdeg]
        · have hnot : l ∉ m.support := fun h => hl (hsupp l h)
          rw [Finsupp.notMem_support_iff.mp hnot, Finsupp.single_eq_of_ne hl]
      subst hm_eq
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), Finsupp.prod_single_index (by simp),
        Pi.single_eq_same, one_pow, mul_one]
    · push Not at hsupp
      obtain ⟨l, hl, hli⟩ := hsupp
      have hne : m ≠ Finsupp.single i 3 := fun h => by
        rw [h] at hl
        exact hli (Finset.mem_singleton.mp (Finsupp.support_single_subset hl))
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
      have h0 : m.prod (fun j e => (Pi.single i (1 : R) : Fin N → R) j ^ e) = 0 := by
        rw [Finsupp.prod]
        refine Finset.prod_eq_zero hl ?_
        simp only [Pi.single_apply, hli, ↓reduceIte, zero_pow (Finsupp.mem_support_iff.mp hl)]
      rw [h0, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hmem : Finsupp.single i 3 ∈ G.support
  · simp [hmem]
  · simp [hmem, notMem_support_iff.mp hmem]

private theorem eval_single_pderiv_of_isHomogeneous_three {N : ℕ} {R : Type*} [CommRing R]
    {G : MvPolynomial (Fin N) R} (hG : G.IsHomogeneous 3) {i k : Fin N} (hik : i ≠ k) :
    eval (Pi.single i (1 : R)) (pderiv k G) =
      G.coeff (Finsupp.single i 2 + Finsupp.single k 1) := by
  classical
  conv_lhs => rw [G.as_sum, map_sum, map_sum]
  have hterm : ∀ m ∈ G.support,
      eval (Pi.single i (1 : R)) (pderiv k (monomial m (G.coeff m))) =
        if m = Finsupp.single i 2 + Finsupp.single k 1 then G.coeff m else 0 := by
    intro m hm
    have hdeg : m.degree = 3 := by
      by_contra h
      exact (mem_support_iff.mp hm) (hG.coeff_eq_zero h)
    rw [pderiv_monomial, eval_monomial]
    by_cases hmk : m k = 1 ∧ ∀ l ∈ m.support, l = i ∨ l = k
    · obtain ⟨hk1, hsupp⟩ := hmk
      have hmi : m i = 2 := by
        have hsub : m.support ⊆ {i, k} := by
          intro l hl
          rcases hsupp l hl with rfl | rfl <;> simp
        have hsum : m.degree = m i + m k := by
          rw [Finsupp.degree_apply,
            Finset.sum_subset hsub (fun x _ hx => Finsupp.notMem_support_iff.mp hx),
            Finset.sum_pair hik]
        omega
      have hm_eq : m = Finsupp.single i 2 + Finsupp.single k 1 := by
        ext l
        rw [Finsupp.add_apply]
        by_cases hli : l = i
        · subst hli; rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hik, add_zero, hmi]
        · by_cases hlk : l = k
          · subst hlk
            rw [Finsupp.single_eq_of_ne (Ne.symm hik), Finsupp.single_eq_same, zero_add, hk1]
          · have hnot : l ∉ m.support := fun h => by
              rcases hsupp l h with rfl | rfl <;> contradiction
            rw [Finsupp.notMem_support_iff.mp hnot, Finsupp.single_eq_of_ne hli,
              Finsupp.single_eq_of_ne hlk, add_zero]
      subst hm_eq
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      have hk' : ((Finsupp.single i 2 + Finsupp.single k 1 : Fin N →₀ ℕ) k) = 1 := by
        simp [hik]
      have hsub' : Finsupp.single i 2 + Finsupp.single k 1 - Finsupp.single k 1 =
          Finsupp.single i 2 := add_tsub_cancel_right _ _
      rw [hk', hsub', Nat.cast_one, mul_one, Finsupp.prod_single_index (by simp),
        Pi.single_eq_same, one_pow, mul_one]
    · have hne : m ≠ Finsupp.single i 2 + Finsupp.single k 1 := by
        intro h
        apply hmk
        subst h
        refine ⟨by simp [hik], fun l hl => ?_⟩
        by_contra hnot
        push Not at hnot
        exact Finsupp.mem_support_iff.mp hl (by simp [hnot.1, hnot.2])
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
      by_cases hk0 : m k = 0
      · simp [hk0]
      · by_cases hk2 : 2 ≤ m k
        · have hkmem : k ∈ (m - Finsupp.single k 1).support := by
            rw [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_eq_same]
            omega
          have h0 : (m - Finsupp.single k 1).prod (fun j e =>
              (Pi.single i (1 : R) : Fin N → R) j ^ e) = 0 := by
            rw [Finsupp.prod]
            refine Finset.prod_eq_zero hkmem ?_
            simp only [Pi.single_apply, Ne.symm hik, ↓reduceIte,
              zero_pow (Finsupp.mem_support_iff.mp hkmem)]
          rw [h0, mul_zero]
        · have hk1 : m k = 1 := by omega
          have hex : ∃ l ∈ m.support, l ≠ i ∧ l ≠ k := by
            by_contra hall
            push Not at hall
            exact hmk ⟨hk1, fun l hl => by_cases (fun h : l = i => Or.inl h) (fun h => Or.inr (hall l hl h))⟩
          obtain ⟨l, hl, hli, hlk⟩ := hex
          have hlmem : l ∈ (m - Finsupp.single k 1).support := by
            rw [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hlk,
              Nat.sub_zero]
            exact Finsupp.mem_support_iff.mp hl
          have h0 : (m - Finsupp.single k 1).prod (fun j e =>
              (Pi.single i (1 : R) : Fin N → R) j ^ e) = 0 := by
            rw [Finsupp.prod]
            refine Finset.prod_eq_zero hlmem ?_
            simp only [Pi.single_apply, hli, ↓reduceIte,
              zero_pow (Finsupp.mem_support_iff.mp hlmem)]
          rw [h0, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hmem : Finsupp.single i 2 + Finsupp.single k 1 ∈ G.support
  · simp [hmem]
  · simp [hmem, notMem_support_iff.mp hmem]

private theorem eval_pair_pderiv_of_isHomogeneous_three {N : ℕ} {R : Type*} [CommRing R]
    {G : MvPolynomial (Fin N) R} (hG : G.IsHomogeneous 3) {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    eval (Pi.single i (1 : R) + Pi.single j (1 : R)) (pderiv k G) -
        eval (Pi.single i (1 : R)) (pderiv k G) - eval (Pi.single j (1 : R)) (pderiv k G) =
      G.coeff (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1) := by
  classical
  conv_lhs => rw [G.as_sum, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  set target : Fin N →₀ ℕ := Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1
  have hterm : ∀ m ∈ G.support,
      eval (Pi.single i (1 : R) + Pi.single j (1 : R)) (pderiv k (monomial m (G.coeff m))) -
          eval (Pi.single i (1 : R)) (pderiv k (monomial m (G.coeff m))) -
          eval (Pi.single j (1 : R)) (pderiv k (monomial m (G.coeff m))) =
        if m = target then G.coeff m else 0 := by
    intro m hm
    have hdeg : m.degree = 3 := by
      by_contra h
      exact (mem_support_iff.mp hm) (hG.coeff_eq_zero h)
    rw [pderiv_monomial, eval_monomial, eval_monomial, eval_monomial]
    by_cases hk0 : m k = 0
    · have hne : m ≠ target := fun h => by
        have := congrArg (fun f : Fin N →₀ ℕ => f k) h
        simp [target, hik, hjk, hk0] at this
      simp [hk0, hne]
    · by_cases hk2 : 2 ≤ m k
      · have hne : m ≠ target := fun h => by
          have := congrArg (fun f : Fin N →₀ ℕ => f k) h
          simp [target, hik, hjk] at this
          omega
        have hkmem : k ∈ (m - Finsupp.single k 1).support := by
          rw [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        have hzero : ∀ v : Fin N → R, v k = 0 →
            (m - Finsupp.single k 1).prod (fun l e => v l ^ e) = 0 := fun v hv => by
          rw [Finsupp.prod]
          refine Finset.prod_eq_zero hkmem ?_
          rw [hv, zero_pow (Finsupp.mem_support_iff.mp hkmem)]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne),
          hzero ((Pi.single i (1 : R) : Fin N → R) + (Pi.single j (1 : R) : Fin N → R))
            (by simp [Ne.symm hik, Ne.symm hjk]),
          hzero (Pi.single i (1 : R) : Fin N → R) (by simp [Ne.symm hik]),
          hzero (Pi.single j (1 : R) : Fin N → R) (by simp [Ne.symm hjk])]
        ring
      · have hk1 : m k = 1 := by omega
        by_cases hsupp : ∀ l ∈ m.support, l = i ∨ l = j ∨ l = k
        · have hsub : m.support ⊆ {i, j, k} := by
            intro l hl
            rcases hsupp l hl with rfl | rfl | rfl <;> simp
          have hsum : m.degree = m i + m j + m k := by
            rw [Finsupp.degree_apply,
              Finset.sum_subset hsub (fun x _ hx => Finsupp.notMem_support_iff.mp hx),
              Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk]
            ring
          have hij_sum : m i + m j = 2 := by omega
          have hsub_eq : m - Finsupp.single k 1 =
              Finsupp.single i (m i) + Finsupp.single j (m j) := by
            ext l
            rw [Finsupp.tsub_apply, Finsupp.add_apply]
            by_cases hli : l = i
            · subst hli
              simp [hik.symm, hij.symm]
            · by_cases hlj : l = j
              · subst hlj
                simp [hjk.symm, hij]
              · by_cases hlk : l = k
                · subst hlk
                  simp [hik, hjk, hk1]
                · have hnot : l ∉ m.support := fun h => by
                    rcases hsupp l h with rfl | rfl | rfl <;> contradiction
                  simp [Finsupp.notMem_support_iff.mp hnot, hli, hlj, hlk]
          have hprod : ∀ v : Fin N → R,
              (m - Finsupp.single k 1).prod (fun l e => v l ^ e) = v i ^ m i * v j ^ m j := by
            intro v
            rw [hsub_eq, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
              Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
          rw [hk1, Nat.cast_one, mul_one, hprod, hprod, hprod]
          have hv1 : ((Pi.single i (1 : R) + Pi.single j (1 : R) : Fin N → R) i) = 1 := by
            simp [Pi.single_eq_same, Pi.single_eq_of_ne hij]
          have hv2 : ((Pi.single i (1 : R) + Pi.single j (1 : R) : Fin N → R) j) = 1 := by
            simp [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hij)]
          rw [hv1, hv2, one_pow, one_pow, mul_one, Pi.single_eq_same,
            Pi.single_eq_of_ne (Ne.symm hij), Pi.single_eq_of_ne hij, Pi.single_eq_same,
            one_pow, one_pow, one_mul, mul_one]
          have hcases : (m i = 1 ∧ m j = 1) ∨ (m i = 2 ∧ m j = 0) ∨ (m i = 0 ∧ m j = 2) := by
            omega
          rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hm_eq : m = target := by
              ext l
              have := congrArg (fun f : Fin N →₀ ℕ => f l) hsub_eq
              by_cases hlk : l = k
              · subst hlk; simp [target, hik, hjk, hk1]
              · simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hlk,
                  Nat.sub_zero] at this
                rw [this, h1, h2]
                simp [target, hlk]
            rw [h1, h2, hm_eq]
            simp
          · have hne : m ≠ target := fun h => by
              have := congrArg (fun f : Fin N →₀ ℕ => f i) h
              simp [target, hij, hik, h1] at this
            simp [hne, h1, h2]
          · have hne : m ≠ target := fun h => by
              have := congrArg (fun f : Fin N →₀ ℕ => f j) h
              simp [target, hij.symm, hjk, h2] at this
            simp [hne, h1, h2]
        · push Not at hsupp
          obtain ⟨l, hl, hli, hlj, hlk⟩ := hsupp
          have hne : m ≠ target := fun h => by
            have := congrArg (fun f : Fin N →₀ ℕ => f l) h
            have h0 : target l = 0 := by simp [target, hli, hlj, hlk]
            rw [h0] at this
            exact Finsupp.mem_support_iff.mp hl this
          have hlmem : l ∈ (m - Finsupp.single k 1).support := by
            rw [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hlk,
              Nat.sub_zero]
            exact Finsupp.mem_support_iff.mp hl
          have hzero : ∀ v : Fin N → R, v l = 0 →
              (m - Finsupp.single k 1).prod (fun q e => v q ^ e) = 0 := fun v hv => by
            rw [Finsupp.prod]
            refine Finset.prod_eq_zero hlmem ?_
            rw [hv, zero_pow (Finsupp.mem_support_iff.mp hlmem)]
          rw [ite_eq_right_iff.mpr (fun h => absurd h hne),
            hzero ((Pi.single i (1 : R) : Fin N → R) + (Pi.single j (1 : R) : Fin N → R))
              (by simp [hli, hlj]),
            hzero (Pi.single i (1 : R) : Fin N → R) (by simp [hli]),
            hzero (Pi.single j (1 : R) : Fin N → R) (by simp [hlj])]
          ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hmem : target ∈ G.support
  · simp [hmem]
  · simp [hmem, notMem_support_iff.mp hmem]

/-- If every point supported on coordinates `< d` is a singular mod-`p` zero of a homogeneous
cubic `C`, then every monomial of `C` supported on `{j | j.val < d}` has coefficient divisible
by `p`. Works at all primes, including `2` and `3`. -/
theorem coeff_dvd_of_singular_subspace {N p d : ℕ} [Fact p.Prime]
    {C : MvPolynomial (Fin N) ℤ} (hC : C.IsHomogeneous 3)
    (hzero : ∀ y : Fin N → ZMod p, (∀ j : Fin N, d ≤ j.val → y j = 0) → evalMod p y C = 0)
    (hsing : ∀ y : Fin N → ZMod p, (∀ j : Fin N, d ≤ j.val → y j = 0) →
      ∀ k : Fin N, evalMod p y (pderiv k C) = 0)
    {m : Fin N →₀ ℕ} (hm : ∀ j ∈ m.support, j.val < d) : (p : ℤ) ∣ C.coeff m := by
  classical
  set Cbar := map (Int.castRingHom (ZMod p)) C with hCbar
  have hCbar_hom : Cbar.IsHomogeneous 3 := isHomogeneous_map _ hC
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd (C.coeff m) p).mp ?_
  change Cbar.coeff m = 0
  by_cases hdeg : m.degree = 3
  · have hcard : Multiset.card (Finsupp.toMultiset m) = 3 := by
      rw [Finsupp.card_toMultiset]
      simpa [Finsupp.degree_apply, Finsupp.sum] using hdeg
    obtain ⟨i, j, k, hijk⟩ := Multiset.card_eq_three.mp hcard
    have hm_eq : m = Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1 := by
      have h := congrArg Multiset.toFinsupp hijk
      have hsplit : ({i, j, k} : Multiset (Fin N)) = ({i} + {j}) + {k} := by
        show i ::ₘ j ::ₘ k ::ₘ 0 = (i ::ₘ 0) + (j ::ₘ 0) + (k ::ₘ 0)
        simp [Multiset.cons_add]
      rwa [Finsupp.toMultiset_toFinsupp, hsplit, Multiset.toFinsupp_add, Multiset.toFinsupp_add,
        Multiset.toFinsupp_singleton, Multiset.toFinsupp_singleton,
        Multiset.toFinsupp_singleton] at h
    have hi_lt : i.val < d := hm i (by rw [hm_eq, Finsupp.mem_support_iff]; simp)
    have hj_lt : j.val < d := hm j (by rw [hm_eq, Finsupp.mem_support_iff]; simp)
    have hk_lt : k.val < d := hm k (by rw [hm_eq, Finsupp.mem_support_iff]; simp)
    have hsupp1 : ∀ (q : Fin N), q.val < d → ∀ l : Fin N, d ≤ l.val →
        (Pi.single q (1 : ZMod p) : Fin N → ZMod p) l = 0 := fun q hq l hl => by
      simp only [Pi.single_apply, show l ≠ q from fun h => by subst h; omega, ↓reduceIte]
    have hpderiv_eq : ∀ (y : Fin N → ZMod p) (l : Fin N),
        (∀ q : Fin N, d ≤ q.val → y q = 0) → eval y (pderiv l Cbar) = 0 := by
      intro y l hy
      rw [hCbar, pderiv_map]
      exact hsing y hy l
    subst hm_eq
    by_cases hij : i = j
    · subst hij
      by_cases hik : i = k
      · subst hik
        have h3 : Finsupp.single i 1 + Finsupp.single i 1 + Finsupp.single i 1 =
            Finsupp.single i 3 := by
          ext l; simp [Finsupp.single_apply]; split_ifs <;> omega
        rw [h3, ← eval_single_of_isHomogeneous_three hCbar_hom i]
        exact hzero _ (hsupp1 i hi_lt)
      · have h21 : Finsupp.single i 1 + Finsupp.single i 1 + Finsupp.single k 1 =
            Finsupp.single i 2 + Finsupp.single k 1 := by
          ext l; simp [Finsupp.single_apply]; split_ifs <;> omega
        rw [h21, ← eval_single_pderiv_of_isHomogeneous_three hCbar_hom hik]
        exact hpderiv_eq _ k (hsupp1 i hi_lt)
    · by_cases hik : i = k
      · subst hik
        have h21 : Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single i 1 =
            Finsupp.single i 2 + Finsupp.single j 1 := by
          ext l; simp [Finsupp.single_apply]; split_ifs <;> omega
        rw [h21, ← eval_single_pderiv_of_isHomogeneous_three hCbar_hom hij]
        exact hpderiv_eq _ j (hsupp1 i hi_lt)
      · by_cases hjk : j = k
        · subst hjk
          have h21 : Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single j 1 =
              Finsupp.single j 2 + Finsupp.single i 1 := by
            ext l; simp [Finsupp.single_apply]; split_ifs <;> omega
          rw [h21, ← eval_single_pderiv_of_isHomogeneous_three hCbar_hom (Ne.symm hij)]
          exact hpderiv_eq _ i (hsupp1 j hj_lt)
        · rw [← eval_pair_pderiv_of_isHomogeneous_three hCbar_hom hij hik hjk]
          have h12 : ∀ l : Fin N, d ≤ l.val →
              ((Pi.single i (1 : ZMod p) + Pi.single j (1 : ZMod p) : Fin N → ZMod p) l) = 0 := by
            intro l hl
            rw [Pi.add_apply, hsupp1 i hi_lt l hl, hsupp1 j hj_lt l hl, add_zero]
          rw [hpderiv_eq _ k h12, hpderiv_eq _ k (hsupp1 i hi_lt),
            hpderiv_eq _ k (hsupp1 j hj_lt)]
          ring
  · exact hCbar_hom.coeff_eq_zero hdeg

/-! ### Case (c) lifting step from `p ^ (s - 1)` to `p ^ s` -/

private theorem card_singular_lifts_ge {N M p s d : ℕ} [Fact p.Prime] (hs : 2 ≤ s) (hd : d ≤ N)
    {C : MvPolynomial (Fin N) ℤ} (_hC : C.IsHomogeneous 3)
    (a : Fin M → ℤ) {L : Fin M → MvPolynomial (Fin N) ℤ}
    (ha : ∀ i, (p : ℤ) ∣ a i)
    (hLdiv : ∀ i m, (p : ℤ) ∣ (L i).coeff m)
    (hCsub : ∀ m : Fin N →₀ ℕ, (∀ j ∈ m.support, j.val < d) → (p : ℤ) ∣ C.coeff m)
    (hsing : ∀ y : Fin N → ZMod p, (∀ j : Fin N, d ≤ j.val → y j = 0) →
      ∀ k : Fin N, evalMod p y (pderiv k C) = 0) :
    p ^ (d + M) *
        (Finset.univ.filter fun uY : (Fin N → ZMod (p ^ (s - 1))) × (Fin M → ZMod (p ^ (s - 1))) =>
          evalCubicLinear (p ^ (s - 1))
            (divPoly p (bind₁ (scaleSub p d) C))
            (fun i => a i / (p : ℤ))
            (fun i => divPoly p (bind₁ (scaleSub p d) (L i)))
            uY.1 uY.2 = 0).card ≤
      (Finset.univ.filter fun yX : (Fin N → ZMod (p ^ s)) × (Fin M → ZMod (p ^ s)) =>
        evalCubicLinear (p ^ s) C a L yX.1 yX.2 = 0).card := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  have : NeZero (p ^ (s - 1)) := ⟨pow_ne_zero (s - 1) hp.ne_zero⟩
  set C'' := divPoly p (bind₁ (scaleSub p d) C)
  set a'' : Fin M → ℤ := fun i => a i / (p : ℤ)
  set L'' : Fin M → MvPolynomial (Fin N) ℤ := fun i => divPoly p (bind₁ (scaleSub p d) (L i))
  have hCmul : MvPolynomial.C (p : ℤ) * C'' = bind₁ (scaleSub p d) C :=
    C_mul_divPoly p (coeff_dvd_bind₁_scaleSub hCsub)
  have hLmul : ∀ i, MvPolynomial.C (p : ℤ) * L'' i = bind₁ (scaleSub p d) (L i) := fun i =>
    C_mul_divPoly p (coeff_dvd_bind₁_scaleSub fun m _ => hLdiv i m)
  have hL_raw_div : ∀ i, MvPolynomial.C (p : ℤ) * divPoly p (L i) = L i := fun i =>
    C_mul_divPoly p (hLdiv i)
  set SolPrev := Finset.univ.filter
    fun uY : (Fin N → ZMod (p ^ (s - 1))) × (Fin M → ZMod (p ^ (s - 1))) =>
      evalCubicLinear (p ^ (s - 1)) C'' a'' L'' uY.1 uY.2 = 0
  set Digits := (Finset.univ : Finset (({j : Fin N // j.val < d} → Fin p) × (Fin M → Fin p)))
  have hcardSub : Fintype.card {j : Fin N // j.val < d} = d := by
    refine Fintype.card_congr
      { toFun := fun j => ⟨j.1.val, j.2⟩
        invFun := fun k => ⟨⟨k.1, lt_of_lt_of_le k.2 hd⟩, k.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } |>.trans (Fintype.card_fin d)
  have hDigits : Digits.card = p ^ (d + M) := by
    simp only [Digits, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      hcardSub, pow_add]
  rw [← hDigits, mul_comm, ← Finset.card_product]
  let lift : ((Fin N → ZMod (p ^ (s - 1))) × (Fin M → ZMod (p ^ (s - 1)))) ×
      (({j : Fin N // j.val < d} → Fin p) × (Fin M → Fin p)) →
      (Fin N → ZMod (p ^ s)) × (Fin M → ZMod (p ^ s)) :=
    fun ⟨⟨u, Y⟩, ⟨c, b⟩⟩ =>
      (fun j => if h : j.val < d
          then (((u j).val + p ^ (s - 1) * (c ⟨j, h⟩).val : ℕ) : ZMod (p ^ s))
          else ((p * (u j).val : ℕ) : ZMod (p ^ s)),
        fun i => (((Y i).val + p ^ (s - 1) * (b i).val : ℕ) : ZMod (p ^ s)))
  have hps : p ^ (s - 1) * p = p ^ s := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hps' : p * p ^ (s - 1) = p ^ s := by rw [mul_comm, hps]
  have hlt1 : ∀ (u : ZMod (p ^ (s - 1))) (c : Fin p), u.val + p ^ (s - 1) * c.val < p ^ s := by
    intro u c
    have hu : u.val < p ^ (s - 1) := u.val_lt
    have hc : c.val + 1 ≤ p := c.isLt
    nlinarith
  have hlt2 : ∀ (u : ZMod (p ^ (s - 1))), p * u.val < p ^ s := by
    intro u
    have hu : u.val < p ^ (s - 1) := u.val_lt
    have hppos : 0 < p := hp.pos
    nlinarith
  refine Finset.card_le_card_of_injOn lift ?_ ?_
  · rintro ⟨⟨u, Y⟩, ⟨c, b⟩⟩ hmem
    have hsol : evalCubicLinear (p ^ (s - 1)) C'' a'' L'' u Y = 0 :=
      (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_coe.mp hmem)).1).2
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    let uInt : Fin N → ℤ := fun j => ((u j).val : ℤ)
    let YInt : Fin M → ℤ := fun i => ((Y i).val : ℤ)
    let y0Int : Fin N → ℤ := fun j => if j.val < d then uInt j else (p : ℤ) * uInt j
    let δ : Fin N → ℤ := fun j => if h : j.val < d then ((c ⟨j, h⟩).val : ℤ) else 0
    let yInt : Fin N → ℤ := y0Int + ((p : ℤ) ^ (s - 1)) • δ
    let XInt : Fin M → ℤ := fun i => YInt i + (p : ℤ) ^ (s - 1) * ((b i).val : ℤ)
    have hy_cast : (lift ((u, Y), (c, b))).1 = fun j => (yInt j : ZMod (p ^ s)) := by
      funext j
      dsimp only [lift, yInt, y0Int, δ, uInt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases h : j.val < d
      · simp [h]
      · simp [h]
    have hX_cast : (lift ((u, Y), (c, b))).2 = fun i => (XInt i : ZMod (p ^ s)) := by
      funext i
      dsimp only [lift, XInt, YInt]
      simp
    rw [hy_cast, hX_cast]
    unfold evalCubicLinear
    simp only [evalMod_intCast]
    have hcast_sum : (eval yInt C : ZMod (p ^ s)) +
        ∑ i : Fin M, (XInt i : ZMod (p ^ s)) * ((a i : ZMod (p ^ s)) + (eval yInt (L i) : ZMod (p ^ s))) =
        ((eval yInt C + ∑ i : Fin M, XInt i * (a i + eval yInt (L i)) : ℤ) : ZMod (p ^ s)) := by
      push_cast; rfl
    rw [hcast_sum]
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ s)).mpr ?_
    -- Step 1: (p : ℤ) ^ (s - 1) divides the divided polynomial at (uInt, YInt)
    have hprev_dvd : (p : ℤ) ^ (s - 1) ∣
        eval uInt C'' + ∑ i : Fin M, YInt i * (a'' i + eval uInt (L'' i)) := by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ (s - 1))).mp ?_
      have hu' : (fun j => (uInt j : ZMod (p ^ (s - 1)))) = u := by funext j; simp [uInt]
      have hY' : ∀ i, (YInt i : ZMod (p ^ (s - 1))) = Y i := fun i => by simp [YInt]
      push_cast
      simp only [← evalMod_intCast, hu', hY']
      exact hsol
    have hscale_eval : ∀ F : MvPolynomial (Fin N) ℤ,
        eval uInt (bind₁ (scaleSub p d) F) = eval y0Int F := by
      intro F
      rw [eval_bind₁_eq]
      refine congrArg (fun f => eval f F) ?_
      funext j
      unfold scaleSub
      dsimp only [y0Int]
      split_ifs <;> simp
    have hbase_dvd : (p : ℤ) ^ s ∣
        eval y0Int C + ∑ i : Fin M, YInt i * (a i + eval y0Int (L i)) := by
      have heq : (p : ℤ) * (eval uInt C'' + ∑ i : Fin M, YInt i * (a'' i + eval uInt (L'' i))) =
          eval y0Int C + ∑ i : Fin M, YInt i * (a i + eval y0Int (L i)) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        · rw [← eval_C (a := (p : ℤ)) (f := uInt), ← map_mul, hCmul, hscale_eval]
        · refine Finset.sum_congr rfl fun i _ => ?_
          have hLi : (p : ℤ) * eval uInt (L'' i) = eval y0Int (L i) := by
            rw [← eval_C (a := (p : ℤ)) (f := uInt), ← map_mul, hLmul i, hscale_eval]
          have hai : (p : ℤ) * a'' i = a i := Int.mul_ediv_cancel' (ha i)
          calc (p : ℤ) * (YInt i * (a'' i + eval uInt (L'' i)))
              = YInt i * ((p : ℤ) * a'' i + (p : ℤ) * eval uInt (L'' i)) := by ring
            _ = YInt i * (a i + eval y0Int (L i)) := by rw [hai, hLi]
      rw [← heq]
      have hpsZ : (p : ℤ) ^ s = (p : ℤ) * (p : ℤ) ^ (s - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [hpsZ]
      exact mul_dvd_mul_left (p : ℤ) hprev_dvd
    -- Step 2: eval yInt C ≡ eval y0Int C [ZMOD p ^ s]
    have hC_mod : eval yInt C ≡ eval y0Int C [ZMOD (p : ℤ) ^ s] := by
      have h1 := eval_add_smul_modEq y0Int δ ((p : ℤ) ^ (s - 1)) C
      have hdvd2 : (p : ℤ) ^ s ∣ ((p : ℤ) ^ (s - 1)) ^ 2 := by
        rw [← pow_mul]
        exact pow_dvd_pow (p : ℤ) (by omega)
      have h2 := Int.ModEq.of_dvd hdvd2 h1
      have hgrad : (p : ℤ) ∣ ∑ j : Fin N, δ j * eval y0Int (pderiv j C) := by
        refine Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right ?_ _
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_
        rw [← evalMod_intCast]
        refine hsing _ (fun q hq => ?_) j
        dsimp only [y0Int]
        rw [ite_eq_right_iff.mpr (fun h => by omega)]
        simp
      have hpsZ : (p : ℤ) ^ s = (p : ℤ) ^ (s - 1) * (p : ℤ) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have hterm0 : (p : ℤ) ^ (s - 1) * ∑ j : Fin N, δ j * eval y0Int (pderiv j C) ≡
          0 [ZMOD (p : ℤ) ^ s] :=
        Int.modEq_zero_iff_dvd.mpr (by rw [hpsZ]; exact mul_dvd_mul_left _ hgrad)
      exact h2.trans (by simpa using Int.ModEq.add_left (eval y0Int C) hterm0)
    -- Step 3: each linear term is preserved modulo p ^ s
    have hL_mod : ∀ i : Fin M,
        XInt i * (a i + eval yInt (L i)) ≡ YInt i * (a i + eval y0Int (L i)) [ZMOD (p : ℤ) ^ s] := by
      intro i
      have hy_mod : ∀ j : Fin N, yInt j ≡ y0Int j [ZMOD (p : ℤ) ^ (s - 1)] := fun j => by
        dsimp only [yInt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact Int.modEq_iff_dvd.mpr ⟨-(δ j), by ring⟩
      have hLdiv_mod : eval yInt (divPoly p (L i)) ≡ eval y0Int (divPoly p (L i))
          [ZMOD (p : ℤ) ^ (s - 1)] := eval_modEq yInt y0Int _ hy_mod (divPoly p (L i))
      have hLi_mod : eval yInt (L i) ≡ eval y0Int (L i) [ZMOD (p : ℤ) ^ s] := by
        have hpsZ : (p : ℤ) ^ s = (p : ℤ) * (p : ℤ) ^ (s - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        have hmul_eq : ∀ v : Fin N → ℤ, (p : ℤ) * eval v (divPoly p (L i)) = eval v (L i) := by
          intro v
          rw [← eval_C (a := (p : ℤ)) (f := v), ← map_mul, hL_raw_div i]
        rw [← hmul_eq yInt, ← hmul_eq y0Int, hpsZ]
        exact hLdiv_mod.mul_left'
      have hcoeff_dvd : (p : ℤ) ∣ a i + eval y0Int (L i) := by
        refine dvd_add (ha i) ?_
        rw [← (by rw [← eval_C (a := (p : ℤ)) (f := y0Int), ← map_mul, hL_raw_div i] :
          (p : ℤ) * eval y0Int (divPoly p (L i)) = eval y0Int (L i))]
        exact dvd_mul_right _ _
      have h1 : XInt i * (a i + eval yInt (L i)) ≡
          XInt i * (a i + eval y0Int (L i)) [ZMOD (p : ℤ) ^ s] :=
        Int.ModEq.mul_left (XInt i) (Int.ModEq.add_left (a i) hLi_mod)
      have h2 : XInt i * (a i + eval y0Int (L i)) ≡
          YInt i * (a i + eval y0Int (L i)) [ZMOD (p : ℤ) ^ s] := by
        refine Int.modEq_iff_dvd.mpr ?_
        have hdiff : YInt i * (a i + eval y0Int (L i)) - XInt i * (a i + eval y0Int (L i)) =
            -((p : ℤ) ^ (s - 1) * ((b i).val : ℤ)) * (a i + eval y0Int (L i)) := by
          dsimp only [XInt]; ring
        rw [hdiff]
        obtain ⟨q, hq⟩ := hcoeff_dvd
        refine ⟨-(((b i).val : ℤ) * q), ?_⟩
        have hpsZ : (p : ℤ) ^ s = (p : ℤ) ^ (s - 1) * (p : ℤ) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [hq, hpsZ]
        ring
      exact h1.trans h2
    have hsum_mod : (∑ i : Fin M, XInt i * (a i + eval yInt (L i))) ≡
        ∑ i : Fin M, YInt i * (a i + eval y0Int (L i)) [ZMOD (p : ℤ) ^ s] := by
      refine Finset.induction_on Finset.univ (Int.ModEq.refl 0) ?_
      intro i s' hi ihs
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (hL_mod i).add ihs
    exact Int.modEq_zero_iff_dvd.mp
      ((hC_mod.add hsum_mod).trans (Int.modEq_zero_iff_dvd.mpr hbase_dvd))
  · rintro ⟨⟨u₁, Y₁⟩, ⟨c₁, b₁⟩⟩ _ ⟨⟨u₂, Y₂⟩, ⟨c₂, b₂⟩⟩ _ heq
    have hy := congrArg Prod.fst heq
    have hX := congrArg Prod.snd heq
    have hps_pos : 0 < p ^ (s - 1) := pow_pos hp.pos _
    have hu_eq : u₁ = u₂ := by
      funext j
      have hj := congrFun hy j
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
      have h1 := congrFun hy j
      dsimp only [lift] at h1
      simp only [hj, ↓reduceDIte] at h1
      have hval := congrArg ZMod.val h1
      rw [ZMod.val_natCast_of_lt (hlt1 _ _), ZMod.val_natCast_of_lt (hlt1 _ _), hu_eq] at hval
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hps_pos (Nat.add_left_cancel hval))
    have hY_eq : Y₁ = Y₂ := by
      funext i
      have hi := congrFun hX i
      dsimp only [lift] at hi
      have hval := congrArg ZMod.val hi
      rw [ZMod.val_natCast_of_lt (hlt1 _ _), ZMod.val_natCast_of_lt (hlt1 _ _)] at hval
      have hmod := congrArg (· % p ^ (s - 1)) hval
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (Y₁ i).val_lt, Nat.mod_eq_of_lt (Y₂ i).val_lt] at hmod
      exact ZMod.val_injective _ hmod
    have hb_eq : b₁ = b₂ := by
      funext i
      have hi := congrFun hX i
      dsimp only [lift] at hi
      have hval := congrArg ZMod.val hi
      rw [ZMod.val_natCast_of_lt (hlt1 _ _), ZMod.val_natCast_of_lt (hlt1 _ _), hY_eq] at hval
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hps_pos (Nat.add_left_cancel hval))
    rw [hu_eq, hY_eq, hc_eq, hb_eq]

/-! ### Case (a) and Case (b) helpers -/

/-- Case (a): if some affine factor `a i₀ + L i₀ (z)` is nonzero at some mod-`p` point,
then solving for `X i₀` yields density at least `p ^ (-s - 1)`. -/
theorem card_zeros_of_affine_nonzero {N M p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    (C : MvPolynomial (Fin N) ℤ) (a : Fin M → ℤ)
    {L : Fin M → MvPolynomial (Fin N) ℤ} (hL : ∀ i, (L i).IsHomogeneous 1)
    (i₀ : Fin M) {z₀ : Fin N → ZMod p} (hz₀ : (a i₀ : ZMod p) + evalMod p z₀ (L i₀) ≠ 0) :
    (p ^ s) ^ (N + M) ≤ p ^ (s + 1) *
      (Finset.univ.filter fun zx : (Fin N → ZMod (p ^ s)) × (Fin M → ZMod (p ^ s)) =>
        evalCubicLinear (p ^ s) C a L zx.1 zx.2 = 0).card := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  set P : MvPolynomial (Fin N) (ZMod p) :=
    MvPolynomial.C (a i₀ : ZMod p) + map (Int.castRingHom (ZMod p)) (L i₀)
  have hPdeg : P.totalDegree ≤ 1 * (p - 1) := by
    have h1 : P.totalDegree ≤ 1 := by
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · rw [totalDegree_C]; exact Nat.zero_le _
      · exact (isHomogeneous_map _ (hL i₀)).totalDegree_le
    have hp2 : 2 ≤ p := hp.two_le
    omega
  have hPne : ∃ z, eval z P ≠ 0 := ⟨z₀, by simpa [P, evalMod] using hz₀⟩
  have hsupp := card_le_mul_card_support P hPdeg hPne
  set S := Finset.univ.filter fun z : Fin N → ZMod p => eval z P ≠ 0
  set B := (Finset.univ : Finset (Fin N → Fin (p ^ (s - 1))))
  set Xrest := (Finset.univ : Finset ({i : Fin M // i ≠ i₀} → ZMod (p ^ s)))
  have hBcard : B.card = (p ^ (s - 1)) ^ N := by
    simp [B]
  have hXcard : Xrest.card = (p ^ s) ^ (M - 1) := by
    simp only [Xrest, Finset.card_univ, Fintype.card_fun, ZMod.card]
    congr 1
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hMpos : 1 ≤ M := Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 i₀
  have hps : p * p ^ (s - 1) = p ^ s := by
    rw [← pow_succ', Nat.sub_add_cancel hs]
  -- Each (zbar ∈ S, b ∈ B, x_rest ∈ Xrest) produces a unique solution (z, X)
  let mkZ : (Fin N → ZMod p) → (Fin N → Fin (p ^ (s - 1))) → (Fin N → ZMod (p ^ s)) :=
    fun zbar b j => (((zbar j).val + p * (b j).val : ℕ) : ZMod (p ^ s))
  have hlt : ∀ (a : ZMod p) (b : Fin (p ^ (s - 1))), a.val + p * b.val < p ^ s := by
    intro a b
    have ha : a.val < p := a.val_lt
    have hb : b.val + 1 ≤ p ^ (s - 1) := b.isLt
    nlinarith
  have hunit : ∀ zbar ∈ S, ∀ b : Fin N → Fin (p ^ (s - 1)),
      IsUnit ((a i₀ : ZMod (p ^ s)) + evalMod (p ^ s) (mkZ zbar b) (L i₀)) := by
    intro zbar hzbar b
    set u := (a i₀ : ZMod (p ^ s)) + evalMod (p ^ s) (mkZ zbar b) (L i₀)
    have hcast_u : u = ((u.val : ℤ) : ZMod (p ^ s)) := by simp
    rw [hcast_u]
    refine isUnit_intCast_zmod_pow hs fun hdvd => ?_
    have hproj : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) u = eval zbar P := by
      have hmk : ∀ j, ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (mkZ zbar b j) = zbar j := by
        intro j
        dsimp only [mkZ]
        rw [map_natCast]
        simp
      have heval_cast : ∀ (F : MvPolynomial (Fin N) ℤ),
          ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (evalMod (p ^ s) (mkZ zbar b) F) =
            evalMod p zbar F := by
        intro F
        induction F using MvPolynomial.induction_on with
        | C c => simp [evalMod]
        | add P1 Q1 hP1 hQ1 =>
          rw [evalMod_add, evalMod_add, map_add, hP1, hQ1]
        | mul_X P1 j hP1 =>
          rw [evalMod_mul, evalMod_mul, evalMod_X, evalMod_X, map_mul, hP1, hmk j]
      dsimp only [u, P]
      rw [map_add, map_intCast, heval_cast, map_add, eval_C]
      rfl
    have hu0 : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) u = 0 := by
      rw [hcast_u, map_intCast]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    rw [hproj] at hu0
    exact (Finset.mem_filter.mp hzbar).2 hu0
  have hcard_le : (S ×ˢ B ×ˢ Xrest).card ≤
      (Finset.univ.filter fun zx : (Fin N → ZMod (p ^ s)) × (Fin M → ZMod (p ^ s)) =>
        evalCubicLinear (p ^ s) C a L zx.1 zx.2 = 0).card := by
    let mkSol' : (Fin N → ZMod p) × ((Fin N → Fin (p ^ (s - 1))) ×
        ({i : Fin M // i ≠ i₀} → ZMod (p ^ s))) →
        (Fin N → ZMod (p ^ s)) × (Fin M → ZMod (p ^ s)) :=
      fun ⟨zbar, b, xr⟩ =>
        if h : zbar ∈ S then
          let z := mkZ zbar b
          let u := (hunit zbar h b).unit
          let rest := evalMod (p ^ s) z C + ∑ j : Fin M, if hj : j = i₀ then 0 else
            xr ⟨j, hj⟩ * ((a j : ZMod (p ^ s)) + evalMod (p ^ s) z (L j))
          (z, fun i => if hi : i = i₀ then -((u⁻¹ : (ZMod (p ^ s))ˣ) : ZMod (p ^ s)) * rest
            else xr ⟨i, hi⟩)
        else (0, 0)
    refine Finset.card_le_card_of_injOn mkSol' ?_ ?_
    · rintro ⟨zbar, b, xr⟩ hmem
      have hzbar : zbar ∈ S := (Finset.mem_product.mp (Finset.mem_coe.mp hmem)).1
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      simp only [mkSol', hzbar, ↓reduceDIte]
      unfold evalCubicLinear
      set z := mkZ zbar b
      set u := (hunit zbar hzbar b).unit
      set rest := evalMod (p ^ s) z C + ∑ j : Fin M, if hj : j = i₀ then 0 else
        xr ⟨j, hj⟩ * ((a j : ZMod (p ^ s)) + evalMod (p ^ s) z (L j))
      have hsplit : ∑ i : Fin M, (if hi : i = i₀ then -((u⁻¹ : (ZMod (p ^ s))ˣ) : ZMod (p ^ s)) * rest
            else xr ⟨i, hi⟩) * ((a i : ZMod (p ^ s)) + evalMod (p ^ s) z (L i)) =
          (-((u⁻¹ : (ZMod (p ^ s))ˣ) : ZMod (p ^ s)) * rest) *
            ((a i₀ : ZMod (p ^ s)) + evalMod (p ^ s) z (L i₀)) +
          ∑ j : Fin M, if hj : j = i₀ then 0 else
            xr ⟨j, hj⟩ * ((a j : ZMod (p ^ s)) + evalMod (p ^ s) z (L j)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        congr 1
        · simp
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          simp only [↓reduceDIte, zero_add]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' : j ≠ i₀ := (Finset.mem_erase.mp hj).1
          simp [hj']
      rw [hsplit]
      have hu_eq : (a i₀ : ZMod (p ^ s)) + evalMod (p ^ s) z (L i₀) = (u : ZMod (p ^ s)) :=
        (hunit zbar hzbar b).unit_spec.symm
      have hinv : ((u⁻¹ : (ZMod (p ^ s))ˣ) : ZMod (p ^ s)) * (u : ZMod (p ^ s)) = 1 := by
        exact_mod_cast Units.inv_mul u
      rw [hu_eq]
      dsimp only [rest]
      linear_combination -rest * hinv
    · rintro ⟨z₁, b₁, xr₁⟩ h1 ⟨z₂, b₂, xr₂⟩ h2 heq
      have hz₁ : z₁ ∈ S := (Finset.mem_product.mp (Finset.mem_coe.mp h1)).1
      have hz₂ : z₂ ∈ S := (Finset.mem_product.mp (Finset.mem_coe.mp h2)).1
      simp only [mkSol', hz₁, hz₂, ↓reduceDIte] at heq
      have hz_eq := congrArg Prod.fst heq
      have hx_eq := congrArg Prod.snd heq
      have hz12 : z₁ = z₂ := by
        funext j
        have hj := congrArg ZMod.val (congrFun hz_eq j)
        dsimp only [mkZ] at hj
        rw [ZMod.val_natCast_of_lt (hlt _ _), ZMod.val_natCast_of_lt (hlt _ _)] at hj
        have hmod := congrArg (· % p) hj
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (z₁ j).val_lt, Nat.mod_eq_of_lt (z₂ j).val_lt] at hmod
        exact ZMod.val_injective _ hmod
      have hb12 : b₁ = b₂ := by
        funext j
        have hj := congrArg ZMod.val (congrFun hz_eq j)
        dsimp only [mkZ] at hj
        rw [ZMod.val_natCast_of_lt (hlt _ _), ZMod.val_natCast_of_lt (hlt _ _), hz12] at hj
        exact Fin.ext (Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_left_cancel hj))
      have hxr12 : xr₁ = xr₂ := by
        funext ⟨i, hi⟩
        have hxi := congrFun hx_eq i
        simp only [hi, ↓reduceDIte] at hxi
        exact hxi
      rw [hz12, hb12, hxr12]
  rw [Finset.card_product, Finset.card_product, hBcard, hXcard] at hcard_le
  calc (p ^ s) ^ (N + M)
      = (p ^ s) ^ N * (p ^ s) ^ M := pow_add _ _ _
    _ = (p * p ^ (s - 1)) ^ N * (p ^ s * (p ^ s) ^ (M - 1)) := by
        rw [hps, ← pow_succ', Nat.sub_add_cancel hMpos]
    _ = p ^ N * (p ^ (s - 1)) ^ N * (p ^ s * (p ^ s) ^ (M - 1)) := by rw [mul_pow]
    _ ≤ (p * S.card) * (p ^ (s - 1)) ^ N * (p ^ s * (p ^ s) ^ (M - 1)) := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by simpa [S] using hsupp))
    _ = p ^ (s + 1) * (S.card * ((p ^ (s - 1)) ^ N * (p ^ s) ^ (M - 1))) := by
        rw [pow_succ]; ring
    _ ≤ p ^ (s + 1) * _ := Nat.mul_le_mul_left _ hcard_le

/-- Case (b): if every affine factor vanishes modulo `p` and `C` has a smooth mod-`p` zero,
then lifting along the smooth coordinate yields density at least `p ^ (-s - 4)`. -/
private theorem card_zeros_of_smooth_cubic {N M p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    {C : MvPolynomial (Fin N) ℤ} (hC : C.IsHomogeneous 3)
    (a : Fin M → ℤ) {L : Fin M → MvPolynomial (Fin N) ℤ}
    (ha : ∀ i, (p : ℤ) ∣ a i) (hLdiv : ∀ i m, (p : ℤ) ∣ (L i).coeff m)
    {z₀ : Fin N → ZMod p} {j₀ : Fin N}
    (hz₀ : evalMod p z₀ C = 0) (hder₀ : evalMod p z₀ (pderiv j₀ C) ≠ 0) :
    (p ^ s) ^ (N + M) ≤ p ^ (s + 4) *
      (Finset.univ.filter fun zx : (Fin N → ZMod (p ^ s)) × (Fin M → ZMod (p ^ s)) =>
        evalCubicLinear (p ^ s) C a L zx.1 zx.2 = 0).card := by
  classical
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  set Cbar := map (Int.castRingHom (ZMod p)) C
  set H : MvPolynomial (Fin N) (ZMod p) := (1 - Cbar ^ (p - 1)) * (pderiv j₀ Cbar) ^ (p - 1)
  have hHdeg : H.totalDegree ≤ 5 * (p - 1) := by
    refine (totalDegree_mul _ _).trans ?_
    have h1 : (1 - Cbar ^ (p - 1)).totalDegree ≤ 3 * (p - 1) := by
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · rw [show (1 : MvPolynomial (Fin N) (ZMod p)) = MvPolynomial.C 1 from (map_one _).symm,
          totalDegree_C]
        exact Nat.zero_le _
      · refine (totalDegree_pow _ _).trans ?_
        rw [mul_comm]
        exact Nat.mul_le_mul_right _ (isHomogeneous_map _ hC).totalDegree_le
    have h2 : ((pderiv j₀ Cbar) ^ (p - 1)).totalDegree ≤ 2 * (p - 1) := by
      refine (totalDegree_pow _ _).trans ?_
      rw [mul_comm]
      have hd : (pderiv j₀ Cbar).totalDegree ≤ 2 :=
        (totalDegree_pderiv_le j₀ Cbar).trans
          (Nat.sub_le_sub_right (isHomogeneous_map _ hC).totalDegree_le 1)
      exact Nat.mul_le_mul_right _ hd
    omega
  have hHval : ∀ z : Fin N → ZMod p,
      eval z H ≠ 0 ↔ evalMod p z C = 0 ∧ evalMod p z (pderiv j₀ C) ≠ 0 := by
    intro z
    have hpd : eval z (pderiv j₀ Cbar) = evalMod p z (pderiv j₀ C) := by
      simp [Cbar, evalMod, pderiv_map]
    simp only [H, map_mul, map_sub, map_one, map_pow, hpd]
    change (1 - evalMod p z C ^ (p - 1)) * evalMod p z (pderiv j₀ C) ^ (p - 1) ≠ 0 ↔ _
    constructor
    · intro hne
      have h1 : 1 - evalMod p z C ^ (p - 1) ≠ 0 := left_ne_zero_of_mul hne
      have h2 : evalMod p z (pderiv j₀ C) ^ (p - 1) ≠ 0 := right_ne_zero_of_mul hne
      refine ⟨?_, fun h0 => h2 (by rw [h0, zero_pow (by omega)])⟩
      by_contra hne0
      rw [ZMod.pow_card_sub_one_eq_one hne0, sub_self] at h1
      exact h1 rfl
    · rintro ⟨h1, h2⟩
      rw [h1, zero_pow (by omega), sub_zero, ZMod.pow_card_sub_one_eq_one h2, mul_one]
      exact one_ne_zero
  have hHne : ∃ z, eval z H ≠ 0 := ⟨z₀, (hHval z₀).mpr ⟨hz₀, hder₀⟩⟩
  have hsupp := card_le_mul_card_support H hHdeg hHne
  set S := Finset.univ.filter fun z : Fin N → ZMod p =>
    evalMod p z C = 0 ∧ evalMod p z (pderiv j₀ C) ≠ 0
  have hS_ge : p ^ N ≤ p ^ 5 * S.card := by
    simpa [S, Finset.filter_congr fun z _ => hHval z] using hsupp
  -- For every X : Fin M → ZMod (p ^ s), lift smooth zeros of F_X(z)
  have hfiber : ∀ X : Fin M → ZMod (p ^ s),
      S.card * (p ^ (s - 1)) ^ (N - 1) ≤
        (Finset.univ.filter fun z : Fin N → ZMod (p ^ s) =>
          evalCubicLinear (p ^ s) C a L z X = 0).card := by
    intro X
    let FX : MvPolynomial (Fin N) ℤ :=
      C + ∑ i : Fin M, MvPolynomial.C ((X i).val : ℤ) * (MvPolynomial.C (a i) + L i)
    have hFX_mod : map (Int.castRingHom (ZMod p)) FX = Cbar := by
      dsimp only [FX, Cbar]
      rw [map_add, map_sum]
      have hzero_sum : ∑ i : Fin M, map (Int.castRingHom (ZMod p))
          (MvPolynomial.C ((X i).val : ℤ) * (MvPolynomial.C (a i) + L i)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_mul, map_add, map_C, map_C, map_eq_zero_of_coeff_dvd (hLdiv i)]
        have ha0 : (Int.castRingHom (ZMod p)) (a i) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (ha i)
        rw [ha0, map_zero, add_zero, mul_zero]
      rw [hzero_sum, add_zero]
    have hFX_eval_p : ∀ z : Fin N → ZMod p, evalMod p z FX = evalMod p z C := fun z => by
      unfold evalMod; rw [hFX_mod]
    have hFX_der_p : ∀ z : Fin N → ZMod p,
        evalMod p z (pderiv j₀ FX) = evalMod p z (pderiv j₀ C) := fun z => by
      unfold evalMod; rw [← pderiv_map, hFX_mod, pderiv_map]
    have hFX_eval_ps : ∀ z : Fin N → ZMod (p ^ s),
        evalMod (p ^ s) z FX = evalCubicLinear (p ^ s) C a L z X := fun z => by
      dsimp only [FX, evalCubicLinear, evalMod]
      rw [map_add, map_add, map_sum, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_add, map_C, map_C, map_mul, eval_C, map_add, eval_C]
      simp
    have hlift := card_smooth_lifts_ge (p := p) hs FX j₀
    have hS_eq : (Finset.univ.filter fun z : Fin N → ZMod p =>
        evalMod p z FX = 0 ∧ evalMod p z (pderiv j₀ FX) ≠ 0) = S :=
      Finset.filter_congr fun z _ => by rw [hFX_eval_p, hFX_der_p]
    have hT_eq : (Finset.univ.filter fun z : Fin N → ZMod (p ^ s) =>
        evalMod (p ^ s) z FX = 0) =
        (Finset.univ.filter fun z : Fin N → ZMod (p ^ s) =>
          evalCubicLinear (p ^ s) C a L z X = 0) :=
      Finset.filter_congr fun z _ => by rw [hFX_eval_ps]
    rw [hS_eq, hT_eq] at hlift
    exact hlift
  -- Sum over all X : Fin M → ZMod (p ^ s)
  have hsum_le : (p ^ s) ^ M * (S.card * (p ^ (s - 1)) ^ (N - 1)) ≤
      (Finset.univ.filter fun zx : (Fin N → ZMod (p ^ s)) × (Fin M → ZMod (p ^ s)) =>
        evalCubicLinear (p ^ s) C a L zx.1 zx.2 = 0).card := by
    have h1 : ∑ X : Fin M → ZMod (p ^ s), S.card * (p ^ (s - 1)) ^ (N - 1) ≤
        ∑ X : Fin M → ZMod (p ^ s), (Finset.univ.filter fun z : Fin N → ZMod (p ^ s) =>
          evalCubicLinear (p ^ s) C a L z X = 0).card :=
      Finset.sum_le_sum fun X _ => hfiber X
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      smul_eq_mul] at h1
    refine h1.trans ?_
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun q => (q.2, q.1)) ?_ ?_
    · rintro ⟨X, z⟩ hmem
      have hhz := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_coe.mp hmem)).2).2
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhz⟩)
    · rintro ⟨X₁, z₁⟩ _ ⟨X₂, z₂⟩ _ h
      cases h; rfl
  have hNpos : 1 ≤ N := Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 j₀
  have hps : p * p ^ (s - 1) = p ^ s := by
    rw [← pow_succ', Nat.sub_add_cancel hs]
  have hNsplit : p ^ (s - 1) * (p ^ (s - 1)) ^ (N - 1) = (p ^ (s - 1)) ^ N := by
    rw [← pow_succ', Nat.sub_add_cancel hNpos]
  calc (p ^ s) ^ (N + M)
      = (p ^ s) ^ N * (p ^ s) ^ M := pow_add _ _ _
    _ = p ^ N * (p ^ (s - 1)) ^ N * (p ^ s) ^ M := by rw [← hps, mul_pow]
    _ ≤ (p ^ 5 * S.card) * (p ^ (s - 1)) ^ N * (p ^ s) ^ M :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hS_ge)
    _ = p ^ 5 * p ^ (s - 1) * ((p ^ s) ^ M * (S.card * (p ^ (s - 1)) ^ (N - 1))) := by
        rw [← hNsplit]; ring
    _ = p ^ (s + 4) * ((p ^ s) ^ M * (S.card * (p ^ (s - 1)) ^ (N - 1))) := by
        rw [← pow_add, show 5 + (s - 1) = s + 4 by omega]
    _ ≤ p ^ (s + 4) * _ := Nat.mul_le_mul_left _ hsum_le

/-! ### The main theorem of Section 11.1 -/

/-- **Section 11.1 scalar density.** For an integral homogeneous cubic `C` in `N` variables and
`M` linear variables `X_i` multiplied by affine forms `a_i + L_i(z)` (`L_i` homogeneous linear),
the zero set modulo `p ^ s` has density at least `p ^ (-3 * s)`. -/
theorem card_zeros_cubic_linear_ge (p : ℕ) [Fact p.Prime] (N M : ℕ) :
    ∀ (s : ℕ) (C : MvPolynomial (Fin N) ℤ) (a : Fin M → ℤ)
      (L : Fin M → MvPolynomial (Fin N) ℤ),
      C.IsHomogeneous 3 → (∀ i, (L i).IsHomogeneous 1) →
      (p ^ s) ^ (N + M) ≤ p ^ (3 * s) *
        (Finset.univ.filter fun zx : (Fin N → ZMod (p ^ s)) × (Fin M → ZMod (p ^ s)) =>
          evalCubicLinear (p ^ s) C a L zx.1 zx.2 = 0).card := by
  classical
  have hp : p.Prime := Fact.out
  intro s
  induction s with
  | zero =>
    intro C a L _ _
    have hsub : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    have hall : (Finset.univ.filter fun zx : (Fin N → ZMod (p ^ 0)) × (Fin M → ZMod (p ^ 0)) =>
        evalCubicLinear (p ^ 0) C a L zx.1 zx.2 = 0) = Finset.univ :=
      Finset.filter_true_of_mem fun _ _ => Subsingleton.elim _ _
    rw [hall, Finset.card_univ]
    simp
  | succ k ih =>
    intro C a L hC hL
    by_cases hk0 : k = 0
    · -- Base case s = 1: apply SupportBound.card_le_mul_card_zeros to combineCubicLinear
      subst hk0
      have hcard1 : ∀ (m : ℕ) [NeZero m], m = p →
          (Finset.univ.filter fun zx : (Fin N → ZMod m) × (Fin M → ZMod m) =>
            evalCubicLinear m C a L zx.1 zx.2 = 0).card =
          (Finset.univ.filter fun zx : (Fin N → ZMod p) × (Fin M → ZMod p) =>
            evalCubicLinear p C a L zx.1 zx.2 = 0).card := by
        rintro _ _ rfl
        convert rfl
      rw [hcard1 (p ^ (0 + 1)) (pow_one p), show (0 + 1 : ℕ) = 1 from rfl, pow_one, mul_one]
      set Cbar := map (Int.castRingHom (ZMod p)) C
      set abar : Fin M → ZMod p := fun i => (a i : ZMod p)
      set Lbar : Fin M → MvPolynomial (Fin N) (ZMod p) := fun i =>
        map (Int.castRingHom (ZMod p)) (L i)
      set P := combineCubicLinear Cbar abar Lbar
      have hdeg : P.totalDegree ≤ 3 :=
        totalDegree_combineCubicLinear_le (isHomogeneous_map _ hC) abar
          (fun i => isHomogeneous_map _ (hL i))
      have h0 : eval (0 : Fin (N + M) → ZMod p) P = 0 := by
        have hzero : (0 : Fin (N + M) → ZMod p) = Fin.append 0 0 := by
          funext q; cases q using Fin.addCases <;> simp
        rw [hzero, eval_combineCubicLinear,
          eval_zero_of_isHomogeneous_three (isHomogeneous_map _ hC)]
        simp
      have hsupp := card_le_mul_card_zeros P hdeg h0
      have hbij : (Finset.univ.filter fun w : Fin (N + M) → ZMod p => eval w P = 0).card =
          (Finset.univ.filter fun zx : (Fin N → ZMod p) × (Fin M → ZMod p) =>
            evalCubicLinear p C a L zx.1 zx.2 = 0).card := by
        refine Finset.card_bij
          (fun w _ => (fun i => w (Fin.castAdd M i), fun j => w (Fin.natAdd N j))) ?_ ?_ ?_
        · intro w hw
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hw' : w = Fin.append (fun i => w (Fin.castAdd M i))
              (fun j => w (Fin.natAdd N j)) := by
            funext q; cases q using Fin.addCases <;> simp
          have hev := (Finset.mem_filter.mp hw).2
          rw [hw', eval_combineCubicLinear] at hev
          exact hev
        · intro w₁ _ w₂ _ heq
          funext q
          cases q using Fin.addCases with
          | left i => exact congrFun (congrArg Prod.fst heq) i
          | right j => exact congrFun (congrArg Prod.snd heq) j
        · rintro ⟨z, x⟩ hzx
          refine ⟨Fin.append z x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [eval_combineCubicLinear]
            exact (Finset.mem_filter.mp hzx).2
          · ext i <;> simp
      rw [hbij] at hsupp
      exact hsupp
    · -- Inductive case s = k + 1 ≥ 2
      set s := k + 1 with hs_def
      have hs2 : 2 ≤ s := by omega
      have hs1 : 1 ≤ s := by omega
      by_cases haff : ∃ (i₀ : Fin M) (z₀ : Fin N → ZMod p),
          (a i₀ : ZMod p) + evalMod p z₀ (L i₀) ≠ 0
      · -- Case (a): some affine factor is nonzero mod p
        obtain ⟨i₀, z₀, hz₀⟩ := haff
        have hstep := card_zeros_of_affine_nonzero (p := p) hs1 C a hL i₀ hz₀
        refine hstep.trans (Nat.mul_le_mul_right _ ?_)
        exact Nat.pow_le_pow_right hp.pos (by omega)
      · -- All affine factors vanish identically mod p, hence formally divisible by p
        push Not at haff
        have ha_dvd : ∀ i : Fin M, (p : ℤ) ∣ a i := by
          intro i
          have h0 := haff i 0
          have hL0 : evalMod p (0 : Fin N → ZMod p) (L i) = 0 := by
            unfold evalMod
            have hhom := isHomogeneous_map (Int.castRingHom (ZMod p)) (hL i)
            rw [(map (Int.castRingHom (ZMod p)) (L i)).as_sum, map_sum]
            refine Finset.sum_eq_zero fun d hd => ?_
            have hdeg : d.degree = 1 := by
              by_contra h
              exact (mem_support_iff.mp hd) (hhom.coeff_eq_zero h)
            have hne0 : d ≠ 0 := fun h => by rw [h] at hdeg; simp at hdeg
            obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hne0
            rw [eval_monomial]
            have hp0 : d.prod (fun l e => (0 : Fin N → ZMod p) l ^ e) = 0 := by
              rw [Finsupp.prod]
              refine Finset.prod_eq_zero hj ?_
              simp [zero_pow (Finsupp.mem_support_iff.mp hj)]
            rw [hp0, mul_zero]
          rw [hL0, add_zero] at h0
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a i) p).mp h0
        have hL_dvd : ∀ (i : Fin M) (m : Fin N →₀ ℕ), (p : ℤ) ∣ (L i).coeff m := by
          intro i
          refine coeff_dvd_of_isHomogeneous_one (hL i) fun z => ?_
          have hz := haff i z
          have ha0 : (a i : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (a i) p).mpr (ha_dvd i)
          rw [ha0, zero_add] at hz
          exact hz
        by_cases hsmooth : ∃ (z₀ : Fin N → ZMod p) (j₀ : Fin N),
            evalMod p z₀ C = 0 ∧ evalMod p z₀ (pderiv j₀ C) ≠ 0
        · -- Case (b): C has a smooth mod-p zero
          obtain ⟨z₀, j₀, hz₀, hder₀⟩ := hsmooth
          have hstep := card_zeros_of_smooth_cubic (p := p) hs1 hC a ha_dvd hL_dvd hz₀ hder₀
          refine hstep.trans (Nat.mul_le_mul_right _ ?_)
          exact Nat.pow_le_pow_right hp.pos (by omega)
        · -- Case (c): every mod-p zero of C is singular
          push Not at hsmooth
          set Cbar := map (Int.castRingHom (ZMod p)) C
          have hCbar : Cbar.IsHomogeneous 3 := isHomogeneous_map _ hC
          have hsingC : ∀ z : Fin N → ZMod p, eval z Cbar = 0 →
              ∀ j : Fin N, eval z (pderiv j Cbar) = 0 := by
            intro z hz j
            rw [pderiv_map]
            exact hsmooth z j hz
          set Z := zeroSubspace Cbar hCbar hsingC
          set d := Module.finrank (ZMod p) Z
          have hcodim : N ≤ d + 3 := le_finrank_zeroSubspace_add_three Cbar hCbar hsingC
          have hd_le : d ≤ N := by
            have := Submodule.finrank_le Z
            simpa [Module.finrank_fin_fun] using this
          obtain ⟨A, hdet, hAZ⟩ := exists_adapted_matrix Z
          let linSub : Fin N → MvPolynomial (Fin N) ℤ := fun i =>
            ∑ j : Fin N, MvPolynomial.C (A i j) * X j
          have hlin1 : ∀ i, (linSub i).IsHomogeneous 1 := fun i =>
            IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X (A i j) j
          set C' := bind₁ linSub C
          set L' : Fin M → MvPolynomial (Fin N) ℤ := fun i => bind₁ linSub (L i)
          have hC' : C'.IsHomogeneous 3 := isHomogeneous_bind₁_three hC linSub hlin1
          have hL' : ∀ i, (L' i).IsHomogeneous 1 := fun i =>
            isHomogeneous_bind₁_one (hL i) linSub hlin1
          have hL'_dvd : ∀ (i : Fin M) (m : Fin N →₀ ℕ), (p : ℤ) ∣ (L' i).coeff m := fun i m =>
            coeff_dvd_of_map_eq_zero (by
              rw [map_bind₁, map_eq_zero_of_coeff_dvd (hL_dvd i), map_zero]) m
          -- C' vanishes with all derivatives on {y | ∀ j ≥ d, y j = 0} mod p
          have hC'_zero : ∀ y : Fin N → ZMod p, (∀ j : Fin N, d ≤ j.val → y j = 0) →
              evalMod p y C' = 0 := by
            intro y hy
            have heval : evalMod p y C' =
                eval ((A.map (Int.castRingHom (ZMod p))).mulVec y) Cbar := by
              rw [evalMod_bind₁]
              change eval (fun i => evalMod p y (linSub i)) Cbar = _
              refine congrArg (fun f => eval f Cbar) ?_
              funext i
              simp [linSub, evalMod, Matrix.mulVec, dotProduct]
            rw [heval]
            exact mem_zeroSubspace.mp (hAZ y hy)
          have hC'_sing : ∀ y : Fin N → ZMod p, (∀ j : Fin N, d ≤ j.val → y j = 0) →
              ∀ l : Fin N, evalMod p y (pderiv l C') = 0 := by
            intro y hy l
            unfold evalMod
            rw [← pderiv_map, map_bind₁]
            have hlin_map : (fun i => map (Int.castRingHom (ZMod p)) (linSub i)) =
                fun i => ∑ j : Fin N, MvPolynomial.C ((A.map (Int.castRingHom (ZMod p))) i j) * X j := by
              funext i
              simp [linSub]
            rw [hlin_map, eval_pderiv_bind₁_linear]
            refine Finset.sum_eq_zero fun m _ => ?_
            have hmemZ := hAZ y hy
            have hder0 := hsingC _ (mem_zeroSubspace.mp hmemZ) m
            rw [hder0, zero_mul]
          have hC'_sub : ∀ m : Fin N →₀ ℕ, (∀ j ∈ m.support, j.val < d) → (p : ℤ) ∣ C'.coeff m :=
            fun m hm => coeff_dvd_of_singular_subspace hC' hC'_zero hC'_sing hm
          -- Bijection via A preserves solution count modulo p ^ s
          have hcount_eq :
              (Finset.univ.filter fun yX : (Fin N → ZMod (p ^ s)) × (Fin M → ZMod (p ^ s)) =>
                evalCubicLinear (p ^ s) C' a L' yX.1 yX.2 = 0).card =
              (Finset.univ.filter fun zX : (Fin N → ZMod (p ^ s)) × (Fin M → ZMod (p ^ s)) =>
                evalCubicLinear (p ^ s) C a L zX.1 zX.2 = 0).card := by
            let eA := mulVecEquivZModPow (p := p) hs1 A hdet
            have heval_lin : ∀ (F : MvPolynomial (Fin N) ℤ) (y : Fin N → ZMod (p ^ s)),
                evalMod (p ^ s) y (bind₁ linSub F) = evalMod (p ^ s) (eA y) F := by
              intro F y
              rw [evalMod_bind₁]
              congr 1
              funext i
              simp [linSub, eA, mulVecEquivZModPow_apply, evalMod, Matrix.mulVec, dotProduct]
            refine Finset.card_bij (fun yX _ => (eA yX.1, yX.2)) ?_ ?_ ?_
            · rintro ⟨y, X⟩ hyX
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have h0 := (Finset.mem_filter.mp hyX).2
              unfold evalCubicLinear at h0 ⊢
              simpa [C', L', heval_lin] using h0
            · rintro ⟨y₁, X₁⟩ _ ⟨y₂, X₂⟩ _ heq
              have h1 : eA y₁ = eA y₂ := congrArg Prod.fst heq
              have h2 : X₁ = X₂ := congrArg Prod.snd heq
              exact Prod.ext (eA.injective h1) h2
            · rintro ⟨z, X⟩ hzX
              refine ⟨(eA.symm z, X), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
              have h0 := (Finset.mem_filter.mp hzX).2
              unfold evalCubicLinear at h0 ⊢
              simpa [C', L', heval_lin] using h0
          -- Apply IH to the scaled & divided polynomial at precision k = s - 1
          set C'' := divPoly p (bind₁ (scaleSub p d) C')
          set a'' : Fin M → ℤ := fun i => a i / (p : ℤ)
          set L'' : Fin M → MvPolynomial (Fin N) ℤ := fun i =>
            divPoly p (bind₁ (scaleSub p d) (L' i))
          have hC'' : C''.IsHomogeneous 3 :=
            isHomogeneous_divPoly p (isHomogeneous_bind₁_three hC' _ (isHomogeneous_scaleSub p d))
          have hL'' : ∀ i, (L'' i).IsHomogeneous 1 := fun i =>
            isHomogeneous_divPoly p (isHomogeneous_bind₁_one (hL' i) _ (isHomogeneous_scaleSub p d))
          have hih := ih C'' a'' L'' hC'' hL''
          have hlift := card_singular_lifts_ge (p := p) hs2 hd_le hC' a ha_dvd hL'_dvd hC'_sub hC'_sing
          rw [show s - 1 = k by omega] at hlift
          rw [← hcount_eq]
          have hps : p * p ^ k = p ^ s := by rw [← pow_succ', hs_def]
          calc (p ^ s) ^ (N + M)
              = p ^ (N + M) * (p ^ k) ^ (N + M) := by rw [← hps, mul_pow]
            _ ≤ p ^ (d + 3 + M) * (p ^ k) ^ (N + M) :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos (by omega))
            _ ≤ p ^ (d + 3 + M) * (p ^ (3 * k) *
                (Finset.univ.filter fun uY : (Fin N → ZMod (p ^ k)) × (Fin M → ZMod (p ^ k)) =>
                  evalCubicLinear (p ^ k) C'' a'' L'' uY.1 uY.2 = 0).card) :=
                Nat.mul_le_mul_left _ hih
            _ = p ^ (3 * s) * (p ^ (d + M) *
                (Finset.univ.filter fun uY : (Fin N → ZMod (p ^ k)) × (Fin M → ZMod (p ^ k)) =>
                  evalCubicLinear (p ^ k) C'' a'' L'' uY.1 uY.2 = 0).card) := by
                have hexp : d + 3 + M + 3 * k = 3 * s + (d + M) := by omega
                calc p ^ (d + 3 + M) * (p ^ (3 * k) * _)
                    = p ^ (d + 3 + M + 3 * k) * _ := by rw [← mul_assoc, ← pow_add]
                  _ = p ^ (3 * s + (d + M)) * _ := by rw [hexp]
                  _ = p ^ (3 * s) * (p ^ (d + M) * _) := by rw [pow_add, mul_assoc]
            _ ≤ p ^ (3 * s) * _ := Nat.mul_le_mul_left _ hlift

/-- Specialization of Section 11.1 to `M = 0`: any integral homogeneous cubic in `N` variables
has at least `(p ^ s) ^ N / p ^ (3 * s)` zeros modulo `p ^ s`. -/
theorem card_zeros_homogeneous_cubic_ge (p : ℕ) [Fact p.Prime] {N : ℕ} (s : ℕ)
    (C : MvPolynomial (Fin N) ℤ) (hC : C.IsHomogeneous 3) :
    (p ^ s) ^ N ≤ p ^ (3 * s) *
      (Finset.univ.filter fun z : Fin N → ZMod (p ^ s) => evalMod (p ^ s) z C = 0).card := by
  classical
  have h := card_zeros_cubic_linear_ge p N 0 s C Fin.elim0 Fin.elim0 hC (fun i => Fin.elim0 i)
  simp only [Nat.add_zero] at h
  refine h.trans (Nat.mul_le_mul_left _ ?_)
  refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
  · rintro ⟨z, X⟩ hmem
    have hz := (Finset.mem_filter.mp (Finset.mem_coe.mp hmem)).2
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    simpa [evalCubicLinear] using hz
  · rintro ⟨z₁, X₁⟩ _ ⟨z₂, X₂⟩ _ h
    exact Prod.ext h (funext fun i => Fin.elim0 i)

end AmitClass3Rank2
