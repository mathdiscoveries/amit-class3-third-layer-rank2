/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.FieldTheory.ChevalleyWarning
public import Mathlib.Algebra.Module.ZMod
public import AmitClass3Rank2.Cubic

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-!
# The singular zeros of a cubic: a subspace of codimension at most three

Case (c) of the density argument for the third layer is the case where every zero of the reduced
cubic over the prime field is singular. The polarization identity of `Cubic` then makes the zero
set closed under addition, and over `ZMod p` a subgroup is automatically a subspace, because every
scalar is a repeated sum of ones. No scaling law `F (c * x) = c ^ 3 * F x` is needed, which is
fortunate: Mathlib carries none.

The codimension bound is Chevalley-Warning. If the zero subspace had codimension four or more,
restricting the cubic to a complement would give a cubic in four or more variables whose only zero
is the origin, and Chevalley-Warning says the number of its zeros is divisible by `p`, hence at
least `p`, so a second zero exists. The restriction is a substitution of linear forms, which keeps
the form homogeneous of degree three; `monomial_eq_triple` from `Cubic` supplies the reduction to a
single degree-three monomial that makes that step short.

The main statement is `le_finrank_zeroSubspace_add_three`.
-/

public section

namespace AmitClass3Rank2

open MvPolynomial

/-- A form that is homogeneous of degree three vanishes at the origin. -/
theorem eval_zero_of_isHomogeneous_three {N : ℕ} {R : Type*} [CommRing R]
    {F : MvPolynomial (Fin N) R} (hF : F.IsHomogeneous 3) :
    eval (0 : Fin N → R) F = 0 := by
  classical
  rw [F.as_sum, map_sum]
  refine Finset.sum_eq_zero ?_
  intro d hd
  have hdeg : d.degree = 3 := by
    by_contra h
    exact (mem_support_iff.mp hd) (hF.coeff_eq_zero h)
  obtain ⟨i, j, k, hmono⟩ := monomial_eq_triple hdeg (F.coeff d)
  rw [hmono]
  simp

/-- Over a ring, `aeval` into the ring itself is `eval`. -/
theorem aeval_eq_eval_self {σ R : Type*} [CommRing R] (f : σ → R) (φ : MvPolynomial σ R) :
    aeval f φ = eval f φ := rfl

/-- Evaluating a substitution is evaluating at the substituted values. -/
theorem eval_bind₁_eq {σ τ R : Type*} [CommRing R] (f : τ → R) (g : σ → MvPolynomial τ R)
    (φ : MvPolynomial σ R) : eval f (bind₁ g φ) = eval (fun i => eval f (g i)) φ := by
  rw [← aeval_eq_eval_self, aeval_bind₁]
  simp only [aeval_eq_eval_self]

/-- Substituting linear forms into a cubic that is homogeneous of degree three gives a cubic that
is homogeneous of degree three. -/
theorem isHomogeneous_bind₁_three {N M : ℕ} {R : Type*} [CommRing R]
    {F : MvPolynomial (Fin N) R} (hF : F.IsHomogeneous 3)
    (L : Fin N → MvPolynomial (Fin M) R) (hL : ∀ i, (L i).IsHomogeneous 1) :
    (bind₁ L F).IsHomogeneous 3 := by
  classical
  rw [F.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ ?_
  intro d hd
  have hdeg : d.degree = 3 := by
    by_contra h
    exact (mem_support_iff.mp hd) (hF.coeff_eq_zero h)
  obtain ⟨i, j, k, hmono⟩ := monomial_eq_triple hdeg (F.coeff d)
  rw [hmono, map_mul, map_mul, map_mul, bind₁_C_right, bind₁_X_right, bind₁_X_right,
    bind₁_X_right, show (3 : ℕ) = 1 + (1 + 1) by norm_num]
  exact ((hL i).mul ((hL j).mul (hL k))).C_mul _

/-- The pullback of a cubic along a linear change of coordinates, given by its matrix `A`. -/
theorem exists_isHomogeneous_comp {N M : ℕ} {R : Type*} [CommRing R]
    {F : MvPolynomial (Fin N) R} (hF : F.IsHomogeneous 3) (A : Fin M → Fin N → R) :
    ∃ G : MvPolynomial (Fin M) R, G.IsHomogeneous 3 ∧
      ∀ y : Fin M → R, eval y G = eval (fun i => ∑ j, y j * A j i) F := by
  refine ⟨bind₁ (fun i => ∑ j, C (A j i) * X j) F, isHomogeneous_bind₁_three hF _ ?_, ?_⟩
  · intro i
    exact IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X (A j i) j
  · intro y
    have hfun : (fun i => eval y (∑ j, C (A j i) * X j)) = fun i => ∑ j, y j * A j i := by
      funext i
      simp [mul_comm]
    rw [eval_bind₁_eq, hfun]

section PrimeField

variable {N p : ℕ} [Fact p.Prime] {F : MvPolynomial (Fin N) (ZMod p)}

/-- The zero set of a cubic whose prime-field zeros are all singular, as an additive subgroup:
closure under addition is the polarization identity, and negation is `p - 1` repeated additions. -/
def zeroSubgroup (F : MvPolynomial (Fin N) (ZMod p)) (hF : F.IsHomogeneous 3)
    (hsing : ∀ x : Fin N → ZMod p, eval x F = 0 → ∀ i, eval x (pderiv i F) = 0) :
    AddSubgroup (Fin N → ZMod p) where
  carrier := {x | eval x F = 0}
  zero_mem' := eval_zero_of_isHomogeneous_three hF
  add_mem' := fun {u v} hu hv =>
    eval_add_eq_zero_of_pderiv hF hu hv (hsing u hu) (hsing v hv)
  neg_mem' := by
    intro x hx
    have hx' : eval x F = 0 := hx
    have hnsmul : ∀ n : ℕ, eval (n • x) F = 0 := by
      intro n
      induction n with
      | zero => simpa using eval_zero_of_isHomogeneous_three (N := N) hF
      | succ n ih =>
        rw [succ_nsmul]
        exact eval_add_eq_zero_of_pderiv hF ih hx' (hsing _ ih) (hsing x hx')
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    have hpx : (p : ℕ) • x = (0 : Fin N → ZMod p) := by
      funext i
      simp [nsmul_eq_mul]
    have hsum : (p - 1) • x + x = 0 := by
      have h1 : (p - 1) • x + 1 • x = (p : ℕ) • x := by
        rw [← add_nsmul, Nat.sub_add_cancel hp1]
      simpa [hpx] using h1
    have hneg : -x = (p - 1) • x := (add_eq_zero_iff_eq_neg.mp hsum).symm
    show eval (-x) F = 0
    rw [hneg]
    exact hnsmul _

/-- The same zero set as a subspace over the prime field. -/
def zeroSubspace (F : MvPolynomial (Fin N) (ZMod p)) (hF : F.IsHomogeneous 3)
    (hsing : ∀ x : Fin N → ZMod p, eval x F = 0 → ∀ i, eval x (pderiv i F) = 0) :
    Submodule (ZMod p) (Fin N → ZMod p) :=
  AddSubgroup.toZModSubmodule p (zeroSubgroup F hF hsing)

theorem mem_zeroSubspace {hF : F.IsHomogeneous 3}
    {hsing : ∀ x : Fin N → ZMod p, eval x F = 0 → ∀ i, eval x (pderiv i F) = 0}
    {x : Fin N → ZMod p} : x ∈ zeroSubspace F hF hsing ↔ eval x F = 0 := Iff.rfl

/-- **Codimension at most three.** When every prime-field zero of a cubic that is homogeneous of
degree three is singular, the zero subspace misses at most three dimensions. A complement of
dimension four or more would carry a pullback cubic whose only zero is the origin, and
Chevalley-Warning forbids that. -/
theorem le_finrank_zeroSubspace_add_three (F : MvPolynomial (Fin N) (ZMod p))
    (hF : F.IsHomogeneous 3)
    (hsing : ∀ x : Fin N → ZMod p, eval x F = 0 → ∀ i, eval x (pderiv i F) = 0) :
    N ≤ Module.finrank (ZMod p) (zeroSubspace F hF hsing) + 3 := by
  classical
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨W, hW⟩ := exists_isCompl (zeroSubspace F hF hsing)
  have hrank : Module.finrank (ZMod p) (zeroSubspace F hF hsing) +
      Module.finrank (ZMod p) W = N := by
    rw [Submodule.finrank_add_eq_of_isCompl hW, Module.finrank_fin_fun]
  have hM3 : 3 < Module.finrank (ZMod p) W := by omega
  set M := Module.finrank (ZMod p) W with hMdef
  let b := Module.finBasis (ZMod p) W
  let ι : (Fin M → ZMod p) →ₗ[ZMod p] Fin N → ZMod p :=
    W.subtype ∘ₗ (b.equivFun.symm : (Fin M → ZMod p) →ₗ[ZMod p] W)
  have hinj : Function.Injective ι := fun y z hyz =>
    b.equivFun.symm.injective (Submodule.injective_subtype W hyz)
  have hmemW : ∀ y : Fin M → ZMod p, ι y ∈ W := fun y => (b.equivFun.symm y).2
  obtain ⟨G, hG, hGeval⟩ := exists_isHomogeneous_comp hF fun j i => ι (Pi.single j 1) i
  have hGι : ∀ y : Fin M → ZMod p, eval y G = eval (ι y) F := by
    intro y
    have hfun : (fun i => ∑ j, y j * ι (Pi.single j 1) i) = (ι y : Fin N → ZMod p) := by
      funext i
      have hy : y = ∑ j, y j • (Pi.single j 1 : Fin M → ZMod p) := by
        funext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hy]
      rw [map_sum]
      simp [Finset.sum_apply]
    rw [hGeval, hfun]
  have hdeg : G.totalDegree < Fintype.card (Fin M) := by
    simpa using lt_of_le_of_lt hG.totalDegree_le hM3
  have hdvd := char_dvd_card_solutions (K := ZMod p) (σ := Fin M) p hdeg
  have h0 : eval (0 : Fin M → ZMod p) G = 0 := eval_zero_of_isHomogeneous_three hG
  have hpos : 0 < Fintype.card {y : Fin M → ZMod p // eval y G = 0} :=
    Fintype.card_pos_iff.mpr ⟨⟨0, h0⟩⟩
  have h1 : 1 < Fintype.card {y : Fin M → ZMod p // eval y G = 0} :=
    lt_of_lt_of_le (Fact.out : p.Prime).one_lt (Nat.le_of_dvd hpos hdvd)
  obtain ⟨⟨y, hy⟩, hne⟩ := Fintype.exists_ne_of_one_lt_card h1 ⟨0, h0⟩
  have hy0 : y ≠ 0 := fun h => hne (by simp [h])
  have hmem : ι y ∈ zeroSubspace F hF hsing ⊓ W :=
    ⟨mem_zeroSubspace.mpr (by rw [← hGι]; exact hy), hmemW y⟩
  rw [hW.inf_eq_bot] at hmem
  have hzero : ι y = 0 := by simpa using hmem
  exact hy0 (hinj (by rw [hzero, map_zero]))

end PrimeField

end AmitClass3Rank2
