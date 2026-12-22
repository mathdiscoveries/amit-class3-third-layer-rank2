/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Weight
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Polarization of homogeneous cubics

The counting argument for the third layer needs the exact two-point expansion of a homogeneous
cubic over an arbitrary commutative ring,

  `F (u + v) = F u + F v + ⟪v, ∇F u⟫ + ⟪u, ∇F v⟫`,

with no division by `2` or `3`, so that it stays available at the primes `2` and `3`. Taylor
expansion is unavailable there, and Euler's identity `⟪x, ∇F x⟫ = 3 • F x` loses exactly the
`3`-torsion we cannot afford, so the identity is proved by reducing to a monomial `c * x i * x j
* x k` of degree three, where it is a polynomial identity in six ring elements.

The consequence used downstream is `eval_add_eq_zero_of_pderiv`: the singular zeros of a
homogeneous cubic are closed under addition, which is what makes the locus of singular zeros a
subspace.
-/

public section

namespace AmitClass3Rank2

open MvPolynomial

variable {N : ℕ} {R : Type*} [CommRing R]

/-- The partial derivative of a variable, evaluated anywhere, is a Kronecker delta. -/
theorem eval_pderiv_X (w : Fin N → R) (m i : Fin N) :
    eval w (pderiv m (X i : MvPolynomial (Fin N) R)) = if m = i then (1 : R) else 0 := by
  by_cases h : m = i
  · subst h
    simp
  · simp [pderiv_X_of_ne (Ne.symm h), h]

/-- The gradient of a degree-three monomial, read off coordinate by coordinate. -/
theorem eval_pderiv_triple (c : R) (i j k : Fin N) (w : Fin N → R) (m : Fin N) :
    eval w (pderiv m (C c * (X i * (X j * X k)))) =
      (if m = i then c * (w j * w k) else 0) +
        ((if m = j then c * (w i * w k) else 0) + (if m = k then c * (w i * w j) else 0)) := by
  rw [pderiv_C_mul, pderiv_mul, pderiv_mul]
  simp only [map_add, map_mul, eval_C, eval_X, eval_pderiv_X]
  split_ifs <;> ring

/-- Pairing an arbitrary vector against the gradient of a degree-three monomial. -/
theorem sum_pderiv_triple (c : R) (i j k : Fin N) (w z : Fin N → R) :
    ∑ m, z m * eval w (pderiv m (C c * (X i * (X j * X k)))) =
      c * (z i * (w j * w k) + (w i * (z j * w k) + w i * (w j * z k))) := by
  simp only [eval_pderiv_triple, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, reduceIte]
  ring

/-- Polarization for a single degree-three monomial: a polynomial identity in six elements. -/
theorem eval_add_triple (c : R) (i j k : Fin N) (u v : Fin N → R) :
    eval (u + v) (C c * (X i * (X j * X k))) =
      eval u (C c * (X i * (X j * X k))) + eval v (C c * (X i * (X j * X k))) +
          (∑ m, v m * eval u (pderiv m (C c * (X i * (X j * X k))))) +
        ∑ m, u m * eval v (pderiv m (C c * (X i * (X j * X k)))) := by
  rw [sum_pderiv_triple, sum_pderiv_triple]
  simp only [map_mul, eval_C, eval_X, Pi.add_apply]
  ring

/-- A monomial of degree three is `c` times a product of three variables, repetitions allowed. -/
theorem monomial_eq_triple {d : Fin N →₀ ℕ} (hd : d.degree = 3) (c : R) :
    ∃ i j k : Fin N, (monomial d c : MvPolynomial (Fin N) R) = C c * (X i * (X j * X k)) := by
  classical
  have hcard : Multiset.card (Finsupp.toMultiset d) = 3 := by
    rw [Finsupp.card_toMultiset]
    simpa [Finsupp.degree_apply, Finsupp.sum] using hd
  obtain ⟨i, j, k, hijk⟩ := Multiset.card_eq_three.mp hcard
  refine ⟨i, j, k, ?_⟩
  have hsplit : ({i, j, k} : Multiset (Fin N)) = {i} + ({j} + {k}) := rfl
  have hd' : d = Finsupp.single i 1 + (Finsupp.single j 1 + Finsupp.single k 1) := by
    have h := congrArg Multiset.toFinsupp hijk
    rwa [Finsupp.toMultiset_toFinsupp, hsplit, Multiset.toFinsupp_add, Multiset.toFinsupp_add,
      Multiset.toFinsupp_singleton, Multiset.toFinsupp_singleton,
      Multiset.toFinsupp_singleton] at h
  have hX : ∀ m : Fin N, (X m : MvPolynomial (Fin N) R) = monomial (Finsupp.single m 1) 1 := by
    intro m
    rw [← pow_one (X m : MvPolynomial (Fin N) R), X_pow_eq_monomial]
  subst hd'
  rw [hX i, hX j, hX k]
  simp only [monomial_mul_monomial, C_mul_monomial, mul_one]

/-- **Polarization of a homogeneous cubic.** Over any commutative ring, with no division, the
value at a sum is the sum of the two values and the two gradient pairings. -/
theorem eval_add_of_isHomogeneous_three {F : MvPolynomial (Fin N) R} (hF : F.IsHomogeneous 3)
    (u v : Fin N → R) :
    eval (u + v) F =
      eval u F + eval v F + (∑ i, v i * eval u (pderiv i F)) + ∑ i, u i * eval v (pderiv i F) := by
  classical
  rw [F.as_sum]
  refine Finset.sum_induction (fun d => (monomial d (F.coeff d) : MvPolynomial (Fin N) R))
    (fun G => eval (u + v) G =
      eval u G + eval v G + (∑ i, v i * eval u (pderiv i G)) + ∑ i, u i * eval v (pderiv i G))
    ?_ ?_ ?_
  · intro G H hG hH
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    linear_combination hG + hH
  · simp
  · intro d hd
    have hdeg : d.degree = 3 := by
      by_contra h
      exact (mem_support_iff.mp hd) (hF.coeff_eq_zero h)
    obtain ⟨i, j, k, hmono⟩ := monomial_eq_triple hdeg (F.coeff d)
    rw [hmono]
    exact eval_add_triple _ i j k u v

/-- The singular zeros of a homogeneous cubic are closed under addition: this is what turns the
locus of singular zeros into a subspace, at every prime. -/
theorem eval_add_eq_zero_of_pderiv {F : MvPolynomial (Fin N) R} (hF : F.IsHomogeneous 3)
    {u v : Fin N → R} (hu : eval u F = 0) (hv : eval v F = 0)
    (hgu : ∀ i, eval u (pderiv i F) = 0) (hgv : ∀ i, eval v (pderiv i F) = 0) :
    eval (u + v) F = 0 := by
  rw [eval_add_of_isHomogeneous_three hF, hu, hv]
  simp [hgu, hgv]

end AmitClass3Rank2
