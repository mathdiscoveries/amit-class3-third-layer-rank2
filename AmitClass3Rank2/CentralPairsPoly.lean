/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.CentralPairsLift
public import AmitClass3Rank2.ScalarDensity
public import AmitClass3Rank2.Singular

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
# Collected central-pair polynomials for Section 18

For a collected word whose residual pairs all land in the cyclic third layer `D ≃ ZMod (p ^ d)`,
the equation on generator coordinates `(X, z)` in `Fin M_A ⊕ (Fin m × Fin N_V)` has five parts:
linear `cpLin`, `x`-row `cpXRow`, disjoint Smith pairs `cpPair`, repeated-letter triples `cpRep`,
and three-distinct-letter triples `cpDist`.

1. Exact coefficient extraction for each of the disjoint multidegrees (`coeff_centralPairPoly_*`).
2. In `exists_smooth_zero_centralPair` (§18.1), assume `2 * q ≤ m`, `μ r r = 0` for all `r` and
   `C3` zero on repeated indices. At `p = 2` also require `τ a₀ b₀ c₀ + τ a₀ c₀ b₀` odd for some
   `a₀, b₀, c₀` with `b₀ ≠ c₀`. If `p ^ a` divides every coefficient and the divided polynomial
   is nonzero modulo `p`, its reduction has a smooth zero.
3. In the `a = 0` branch of `card_zeros_centralPair_small_ge` (§18.2), generators adapted to
   `K = ker Γ₁` (`ℓ = 1`) allow `card_smooth_of_affine_quad_ge` to give smooth-zero density
   at least `p ^ (-3)`.
4. `card_zeros_centralPair_ge`, `card_zeros_centralPair_small_ge`: resulting zero-density bounds
   modulo `p ^ d` for `m_W ≥ 4` and for `d = 2, m_W = 3, ℓ = 1`.
-/

public section

namespace AmitClass3Rank2

open MvPolynomial

/-- Evaluate an integral polynomial on any variable type modulo `m`. -/
@[expose] noncomputable def evalModS {σ : Type*} (m : ℕ) (z : σ → ZMod m)
    (F : MvPolynomial σ ℤ) : ZMod m :=
  eval z (map (Int.castRingHom (ZMod m)) F)

private theorem poly_coeff_add {σ R : Type*} [CommSemiring R] (P Q : MvPolynomial σ R)
    (d : σ →₀ ℕ) : (P + Q).coeff d = P.coeff d + Q.coeff d := rfl

private theorem poly_coeff_sub {σ R : Type*} [CommRing R] (P Q : MvPolynomial σ R)
    (d : σ →₀ ℕ) : (P - Q).coeff d = P.coeff d - Q.coeff d := rfl

private theorem deg_add {σ : Type*} (d₁ d₂ : σ →₀ ℕ) :
    (d₁ + d₂).degree = d₁.degree + d₂.degree := by
  change (d₁ + d₂).sum (fun _ n => n) = d₁.sum (fun _ n => n) + d₂.sum (fun _ n => n)
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private theorem deg_eq_sum_inl_inr {α β : Type*} [Fintype α] [Fintype β]
    (d : (α ⊕ β) →₀ ℕ) :
    d.degree = (∑ i : α, d (Sum.inl i)) + ∑ b : β, d (Sum.inr b) := by
  rw [Finsupp.degree_apply,
    Finset.sum_subset (Finset.subset_univ d.support)
      (fun x _ hx => Finsupp.notMem_support_iff.mp hx),
    Fintype.sum_sum_type]

private theorem eval_smul_of_isHomogeneous {σ R : Type*} [CommRing R] {n : ℕ}
    {P : MvPolynomial σ R} (hP : P.IsHomogeneous n) (c : R) (x : σ → R) :
    eval (c • x) P = c ^ n * eval x P := by
  classical
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_deg : d.degree = n := by
    by_contra h
    exact (mem_support_iff.mp hd) (hP.coeff_eq_zero h)
  rw [eval_monomial, eval_monomial]
  have hprod : d.prod (fun s k => (c • x) s ^ k) = c ^ d.degree * d.prod (fun s k => x s ^ k) := by
    change (∏ s ∈ d.support, (c * x s) ^ d s) =
      c ^ (∑ s ∈ d.support, d s) * ∏ s ∈ d.support, x s ^ d s
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod, hd_deg]
  ring

/-! ### 1. Monomial helpers and the five parts of `centralPairPoly` -/

section Defs

variable {M_A m N_V : ℕ}

/-- Linear `x ^ n` part in `Fin M_A`. -/
@[expose] noncomputable def cpLin (α : Fin M_A → ℤ) :
    MvPolynomial (Fin M_A ⊕ (Fin m × Fin N_V)) ℤ :=
  ∑ i : Fin M_A, MvPolynomial.C (α i) * X (Sum.inl i)

/-- Bilinear `x`-row part between `Fin M_A` and `Fin m × Fin N_V`. -/
@[expose] noncomputable def cpXRow (β : Fin M_A → Fin m → Fin N_V → ℤ) :
    MvPolynomial (Fin M_A ⊕ (Fin m × Fin N_V)) ℤ :=
  ∑ i : Fin M_A, ∑ r : Fin m, ∑ j : Fin N_V,
    MvPolynomial.C (β i r j) * X (Sum.inl i) * X (Sum.inr (r, j))

/-- Disjoint Smith pair part on `Fin q`. -/
@[expose] noncomputable def cpPair {q : ℕ} (hq : 2 * q ≤ m) (γ : Fin q → Fin N_V → Fin N_V → ℤ) :
    MvPolynomial (Fin M_A ⊕ (Fin m × Fin N_V)) ℤ :=
  ∑ k : Fin q, ∑ j₁ : Fin N_V, ∑ j₂ : Fin N_V,
    MvPolynomial.C (γ k j₁ j₂) * X (Sum.inr (⟨2 * k.val, by omega⟩, j₁)) *
      X (Sum.inr (⟨2 * k.val + 1, by omega⟩, j₂))

/-- Repeated-letter `(r, l, l)` triple part (with `μ r r = 0`). -/
@[expose] noncomputable def cpRep (μ : Fin m → Fin m → ℤ) (τ : Fin N_V → Fin N_V → Fin N_V → ℤ) :
    MvPolynomial (Fin M_A ⊕ (Fin m × Fin N_V)) ℤ :=
  ∑ r : Fin m, ∑ l : Fin m, MvPolynomial.C (μ r l) *
    ∑ j₁ : Fin N_V, ∑ j₂ : Fin N_V, ∑ j₃ : Fin N_V,
      MvPolynomial.C (τ j₁ j₂ j₃) * X (Sum.inr (r, j₁)) *
        X (Sum.inr (l, j₂)) * X (Sum.inr (l, j₃))

/-- Three-distinct-letter `(r, l, s)` triple part. -/
@[expose] noncomputable def cpDist (C3 : Fin m → Fin m → Fin m → ℤ)
    (τ : Fin N_V → Fin N_V → Fin N_V → ℤ) :
    MvPolynomial (Fin M_A ⊕ (Fin m × Fin N_V)) ℤ :=
  ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m, MvPolynomial.C (C3 r l s) *
    ∑ j₁ : Fin N_V, ∑ j₂ : Fin N_V, ∑ j₃ : Fin N_V,
      MvPolynomial.C (τ j₁ j₂ j₃) * X (Sum.inr (r, j₁)) *
        X (Sum.inr (l, j₂)) * X (Sum.inr (s, j₃))

/-- Full collected central-pair integral polynomial. -/
@[expose] noncomputable def centralPairPoly {q : ℕ} (hq : 2 * q ≤ m)
    (α : Fin M_A → ℤ) (β : Fin M_A → Fin m → Fin N_V → ℤ) (γ : Fin q → Fin N_V → Fin N_V → ℤ)
    (μ : Fin m → Fin m → ℤ) (C3 : Fin m → Fin m → Fin m → ℤ)
    (τ : Fin N_V → Fin N_V → Fin N_V → ℤ) :
    MvPolynomial (Fin M_A ⊕ (Fin m × Fin N_V)) ℤ :=
  cpLin α + cpXRow β + cpPair hq γ + (cpRep μ τ + cpDist C3 τ)

private theorem isHomogeneous_cpLin (α : Fin M_A → ℤ) :
    (cpLin (m := m) (N_V := N_V) α).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X (α i) (Sum.inl i)

private theorem isHomogeneous_cpXRow (β : Fin M_A → Fin m → Fin N_V → ℤ) :
    (cpXRow β).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun r _ =>
    IsHomogeneous.sum _ _ _ fun j _ =>
      (isHomogeneous_C_mul_X (β i r j) (Sum.inl i)).mul (isHomogeneous_X ℤ (Sum.inr (r, j)))

private theorem isHomogeneous_cpPair {q : ℕ} (hq : 2 * q ≤ m) (γ : Fin q → Fin N_V → Fin N_V → ℤ) :
    (cpPair (M_A := M_A) hq γ).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun k _ => IsHomogeneous.sum _ _ _ fun j₁ _ =>
    IsHomogeneous.sum _ _ _ fun j₂ _ =>
      (isHomogeneous_C_mul_X (γ k j₁ j₂) _).mul (isHomogeneous_X ℤ _)

private theorem isHomogeneous_cpRep (μ : Fin m → Fin m → ℤ) (τ : Fin N_V → Fin N_V → Fin N_V → ℤ) :
    (cpRep (M_A := M_A) μ τ).IsHomogeneous 3 :=
  IsHomogeneous.sum _ _ _ fun r _ => IsHomogeneous.sum _ _ _ fun l _ =>
    (IsHomogeneous.sum _ _ _ fun j₁ _ => IsHomogeneous.sum _ _ _ fun j₂ _ =>
      IsHomogeneous.sum _ _ _ fun j₃ _ =>
        ((isHomogeneous_C_mul_X (τ j₁ j₂ j₃) _).mul (isHomogeneous_X ℤ _)).mul
          (isHomogeneous_X ℤ _)).C_mul (μ r l)

private theorem isHomogeneous_cpDist (C3 : Fin m → Fin m → Fin m → ℤ)
    (τ : Fin N_V → Fin N_V → Fin N_V → ℤ) :
    (cpDist (M_A := M_A) C3 τ).IsHomogeneous 3 :=
  IsHomogeneous.sum _ _ _ fun r _ => IsHomogeneous.sum _ _ _ fun l _ =>
    IsHomogeneous.sum _ _ _ fun s _ =>
      (IsHomogeneous.sum _ _ _ fun j₁ _ => IsHomogeneous.sum _ _ _ fun j₂ _ =>
        IsHomogeneous.sum _ _ _ fun j₃ _ =>
          ((isHomogeneous_C_mul_X (τ j₁ j₂ j₃) _).mul (isHomogeneous_X ℤ _)).mul
            (isHomogeneous_X ℤ _)).C_mul (C3 r l s)

theorem totalDegree_centralPairPoly_le {q : ℕ} (hq : 2 * q ≤ m)
    (α : Fin M_A → ℤ) (β : Fin M_A → Fin m → Fin N_V → ℤ) (γ : Fin q → Fin N_V → Fin N_V → ℤ)
    (μ : Fin m → Fin m → ℤ) (C3 : Fin m → Fin m → Fin m → ℤ)
    (τ : Fin N_V → Fin N_V → Fin N_V → ℤ) :
    (centralPairPoly hq α β γ μ C3 τ).totalDegree ≤ 3 := by
  unfold centralPairPoly
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (isHomogeneous_cpLin α).totalDegree_le.trans (by omega)
      · exact (isHomogeneous_cpXRow β).totalDegree_le.trans (by omega)
    · exact (isHomogeneous_cpPair hq γ).totalDegree_le.trans (by omega)
  · exact ((isHomogeneous_cpRep μ τ).add (isHomogeneous_cpDist C3 τ)).totalDegree_le

private theorem coeff_C_mul_X {σ R : Type*} [CommRing R] [DecidableEq σ] (c : R) (a : σ)
    (d : σ →₀ ℕ) : (MvPolynomial.C c * X a).coeff d = if Finsupp.single a 1 = d then c else 0 := by
  rw [X, C_mul_monomial, mul_one, coeff_monomial]

private theorem coeff_C_mul_X_mul_X {σ R : Type*} [CommRing R] [DecidableEq σ] (c : R) (a b : σ)
    (d : σ →₀ ℕ) :
    (MvPolynomial.C c * X a * X b).coeff d =
      if Finsupp.single a 1 + Finsupp.single b 1 = d then c else 0 := by
  have h : (MvPolynomial.C c * X a * X b : MvPolynomial σ R) =
      monomial (Finsupp.single a 1 + Finsupp.single b 1) c := by
    rw [X, C_mul_monomial, mul_one, X, monomial_mul_monomial, mul_one]
  rw [h, coeff_monomial]

private theorem coeff_C_mul_X3 {σ R : Type*} [CommRing R] [DecidableEq σ] (c : R) (a b e : σ)
    (d : σ →₀ ℕ) :
    (MvPolynomial.C c * X a * X b * X e).coeff d =
      if Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single e 1 = d then c else 0 := by
  have h : (MvPolynomial.C c * X a * X b * X e : MvPolynomial σ R) =
      monomial (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single e 1) c := by
    rw [X, C_mul_monomial, mul_one, X, monomial_mul_monomial, mul_one, X, monomial_mul_monomial,
      mul_one]
  rw [h, coeff_monomial]

private theorem deg_single_one {σ : Type*} (a : σ) : (Finsupp.single a (1 : ℕ)).degree = 1 := by
  simp [Finsupp.degree_apply]

private theorem deg_single_two {σ : Type*} (a b : σ) :
    (Finsupp.single a (1 : ℕ) + Finsupp.single b 1).degree = 2 := by
  rw [deg_add, deg_single_one, deg_single_one]

private theorem deg_single_three {σ : Type*} (a b e : σ) :
    (Finsupp.single a (1 : ℕ) + Finsupp.single b 1 + Finsupp.single e 1).degree = 3 := by
  rw [deg_add, deg_add, deg_single_one, deg_single_one, deg_single_one]

private theorem coeff_cpLin (α : Fin M_A → ℤ) (i : Fin M_A) :
    (cpLin (m := m) (N_V := N_V) α).coeff (Finsupp.single (Sum.inl i) 1) = α i := by
  unfold cpLin
  rw [coeff_sum, Finset.sum_eq_single i]
  · rw [coeff_C_mul_X]; simp
  · intro i' _ hi'
    rw [coeff_C_mul_X]
    split_ifs with h
    · exfalso
      have h1 := congrFun (congrArg DFunLike.coe h) (Sum.inl i')
      simp [hi'] at h1
    · rfl
  · exact fun h => absurd (Finset.mem_univ _) h

private theorem coeff_cpXRow_eq (β : Fin M_A → Fin m → Fin N_V → ℤ) (i : Fin M_A) (r : Fin m)
    (j : Fin N_V) :
    (cpXRow β).coeff (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr (r, j)) 1) =
      β i r j := by
  unfold cpXRow
  simp only [coeff_sum, coeff_C_mul_X_mul_X]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'
        split_ifs with h
        · exfalso
          have h1 := congrFun (congrArg DFunLike.coe h) (Sum.inr (r, j'))
          simp [hj'] at h1
        · rfl
      · exact fun h => absurd (Finset.mem_univ _) h
    · intro r' _ hr'
      refine Finset.sum_eq_zero fun j' _ => ?_
      split_ifs with h
      · exfalso
        have h1 := congrFun (congrArg DFunLike.coe h) (Sum.inr (r', j'))
        simp [hr'] at h1
      · rfl
    · exact fun h => absurd (Finset.mem_univ _) h
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun j' _ => ?_
    split_ifs with h
    · exfalso
      have h1 := congrFun (congrArg DFunLike.coe h) (Sum.inl i')
      simp [hi'] at h1
    · rfl
  · exact fun h => absurd (Finset.mem_univ _) h

private theorem coeff_cpXRow_of_inl_zero (β : Fin M_A → Fin m → Fin N_V → ℤ)
    {d : (Fin M_A ⊕ (Fin m × Fin N_V)) →₀ ℕ} (hd : ∀ i, d (Sum.inl i) = 0) :
    (cpXRow β).coeff d = 0 := by
  unfold cpXRow
  simp only [coeff_sum, coeff_C_mul_X_mul_X]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ =>
    Finset.sum_eq_zero fun j _ => ?_
  split_ifs with h
  · exfalso
    have h1 := congrFun (congrArg DFunLike.coe h) (Sum.inl i)
    simp [hd i] at h1
  · rfl

private theorem coeff_cpPair_of_inl_ne {q : ℕ} (hq : 2 * q ≤ m)
    (γ : Fin q → Fin N_V → Fin N_V → ℤ)
    {d : (Fin M_A ⊕ (Fin m × Fin N_V)) →₀ ℕ} {i : Fin M_A} (hd : d (Sum.inl i) ≠ 0) :
    (cpPair hq γ).coeff d = 0 := by
  unfold cpPair
  simp only [coeff_sum, coeff_C_mul_X_mul_X]
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j₁ _ =>
    Finset.sum_eq_zero fun j₂ _ => ?_
  split_ifs with h
  · exfalso
    have h1 := congrFun (congrArg DFunLike.coe h) (Sum.inl i)
    simp at h1
    exact hd h1.symm
  · rfl

private theorem coeff_cpPair_eq {q : ℕ} (hq : 2 * q ≤ m) (γ : Fin q → Fin N_V → Fin N_V → ℤ)
    (k : Fin q) (j₁ j₂ : Fin N_V) :
    (cpPair (M_A := M_A) hq γ).coeff
      (Finsupp.single (Sum.inr (⟨2 * k.val, by omega⟩, j₁)) 1 +
        Finsupp.single (Sum.inr (⟨2 * k.val + 1, by omega⟩, j₂)) 1) = γ k j₁ j₂ := by
  unfold cpPair
  simp only [coeff_sum, coeff_C_mul_X_mul_X]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single j₁]
    · rw [Finset.sum_eq_single j₂]
      · simp
      · intro j₂' _ hj₂'
        split_ifs with h
        · exfalso
          have h1 := congrFun (congrArg DFunLike.coe h)
            (Sum.inr (⟨2 * k.val + 1, by omega⟩, j₂'))
          simp [hj₂'] at h1
        · rfl
      · exact fun h => absurd (Finset.mem_univ _) h
    · intro j₁' _ hj₁'
      refine Finset.sum_eq_zero fun j₂' _ => ?_
      split_ifs with h
      · exfalso
        have h1 := congrFun (congrArg DFunLike.coe h) (Sum.inr (⟨2 * k.val, by omega⟩, j₁'))
        simp [hj₁'] at h1
      · rfl
    · exact fun h => absurd (Finset.mem_univ _) h
  · intro k' _ hk'
    refine Finset.sum_eq_zero fun j₁' _ => Finset.sum_eq_zero fun j₂' _ => ?_
    split_ifs with h
    · exfalso
      have h1 := congrFun (congrArg DFunLike.coe h) (Sum.inr (⟨2 * k'.val, by omega⟩, j₁'))
      have hne1 : (⟨2 * k.val, by omega⟩ : Fin m) ≠ ⟨2 * k'.val, by omega⟩ := fun he => by
        have := congrArg Fin.val he; dsimp at this; exact hk' (Fin.ext (by omega))
      have hne2 : (⟨2 * k.val + 1, by omega⟩ : Fin m) ≠ ⟨2 * k'.val, by omega⟩ := fun he => by
        have := congrArg Fin.val he; dsimp at this; omega
      simp [hne1, hne2] at h1
    · rfl
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Block degree of a monomial `d` on block `b : Fin m`. -/
private def blockDeg (d : (Fin M_A ⊕ (Fin m × Fin N_V)) →₀ ℕ) (b : Fin m) : ℕ :=
  ∑ j : Fin N_V, d (Sum.inr (b, j))

private theorem blockDeg_single_inr (r b : Fin m) (j : Fin N_V) :
    blockDeg (M_A := M_A) (Finsupp.single (Sum.inr (r, j)) 1) b = if r = b then 1 else 0 := by
  unfold blockDeg
  by_cases h : r = b
  · subst h
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj']
    · exact fun h => absurd (Finset.mem_univ _) h
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun j' _ => ?_
    simp [h]

private theorem blockDeg_add (d₁ d₂ : (Fin M_A ⊕ (Fin m × Fin N_V)) →₀ ℕ) (b : Fin m) :
    blockDeg (d₁ + d₂) b = blockDeg d₁ b + blockDeg d₂ b := by
  unfold blockDeg
  simp only [Finsupp.add_apply, Finset.sum_add_distrib]

theorem coeff_centralPairPoly_lin {q : ℕ} (hq : 2 * q ≤ m)
    (α : Fin M_A → ℤ) (β : Fin M_A → Fin m → Fin N_V → ℤ) (γ : Fin q → Fin N_V → Fin N_V → ℤ)
    (μ : Fin m → Fin m → ℤ) (C3 : Fin m → Fin m → Fin m → ℤ)
    (τ : Fin N_V → Fin N_V → Fin N_V → ℤ) (i : Fin M_A) :
    (centralPairPoly hq α β γ μ C3 τ).coeff (Finsupp.single (Sum.inl i) 1) = α i := by
  unfold centralPairPoly
  rw [poly_coeff_add, poly_coeff_add, poly_coeff_add, coeff_cpLin,
    (isHomogeneous_cpXRow β).coeff_eq_zero (by rw [deg_single_one]; norm_num),
    (isHomogeneous_cpPair hq γ).coeff_eq_zero (by rw [deg_single_one]; norm_num),
    ((isHomogeneous_cpRep μ τ).add (isHomogeneous_cpDist C3 τ)).coeff_eq_zero
      (by rw [deg_single_one]; norm_num),
    add_zero, add_zero, add_zero]

theorem coeff_centralPairPoly_xrow {q : ℕ} (hq : 2 * q ≤ m)
    (α : Fin M_A → ℤ) (β : Fin M_A → Fin m → Fin N_V → ℤ) (γ : Fin q → Fin N_V → Fin N_V → ℤ)
    (μ : Fin m → Fin m → ℤ) (C3 : Fin m → Fin m → Fin m → ℤ)
    (τ : Fin N_V → Fin N_V → Fin N_V → ℤ) (i : Fin M_A) (r : Fin m) (j : Fin N_V) :
    (centralPairPoly hq α β γ μ C3 τ).coeff
      (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr (r, j)) 1) = β i r j := by
  unfold centralPairPoly
  rw [poly_coeff_add, poly_coeff_add, poly_coeff_add,
    (isHomogeneous_cpLin α).coeff_eq_zero (by rw [deg_single_two]; norm_num), zero_add,
    coeff_cpXRow_eq,
    coeff_cpPair_of_inl_ne hq γ (i := i) (by simp), add_zero,
    ((isHomogeneous_cpRep μ τ).add (isHomogeneous_cpDist C3 τ)).coeff_eq_zero
      (by rw [deg_single_two]; norm_num), add_zero]

theorem coeff_centralPairPoly_pair {q : ℕ} (hq : 2 * q ≤ m)
    (α : Fin M_A → ℤ) (β : Fin M_A → Fin m → Fin N_V → ℤ) (γ : Fin q → Fin N_V → Fin N_V → ℤ)
    (μ : Fin m → Fin m → ℤ) (C3 : Fin m → Fin m → Fin m → ℤ)
    (τ : Fin N_V → Fin N_V → Fin N_V → ℤ) (k : Fin q) (j₁ j₂ : Fin N_V) :
    (centralPairPoly hq α β γ μ C3 τ).coeff
      (Finsupp.single (Sum.inr (⟨2 * k.val, by omega⟩, j₁)) 1 +
        Finsupp.single (Sum.inr (⟨2 * k.val + 1, by omega⟩, j₂)) 1) = γ k j₁ j₂ := by
  unfold centralPairPoly
  rw [poly_coeff_add, poly_coeff_add, poly_coeff_add,
    (isHomogeneous_cpLin α).coeff_eq_zero (by rw [deg_single_two]; norm_num), zero_add,
    coeff_cpXRow_of_inl_zero β (fun i => by simp), zero_add,
    coeff_cpPair_eq,
    ((isHomogeneous_cpRep μ τ).add (isHomogeneous_cpDist C3 τ)).coeff_eq_zero
      (by rw [deg_single_two]; norm_num), add_zero]

theorem coeff_centralPairPoly_rep_distinct {q : ℕ} (hq : 2 * q ≤ m)
    (α : Fin M_A → ℤ) (β : Fin M_A → Fin m → Fin N_V → ℤ) (γ : Fin q → Fin N_V → Fin N_V → ℤ)
    (μ : Fin m → Fin m → ℤ) (hμ : ∀ r, μ r r = 0)
    (C3 : Fin m → Fin m → Fin m → ℤ) (hC3 : ∀ r l s, r = l ∨ l = s ∨ r = s → C3 r l s = 0)
    (τ : Fin N_V → Fin N_V → Fin N_V → ℤ) {r l : Fin m} (hrl : r ≠ l)
    (j₁ : Fin N_V) {j₂ j₃ : Fin N_V} (hj : j₂ ≠ j₃) :
    (centralPairPoly hq α β γ μ C3 τ).coeff
      (Finsupp.single (Sum.inr (r, j₁)) 1 + Finsupp.single (Sum.inr (l, j₂)) 1 +
        Finsupp.single (Sum.inr (l, j₃)) 1) = μ r l * (τ j₁ j₂ j₃ + τ j₁ j₃ j₂) := by
  set target := Finsupp.single (Sum.inr (r, j₁) : Fin M_A ⊕ (Fin m × Fin N_V)) 1 +
    Finsupp.single (Sum.inr (l, j₂)) 1 + Finsupp.single (Sum.inr (l, j₃)) 1 with ht_def
  have hdeg3 : target.degree = 3 := deg_single_three _ _ _
  have hbd_l : blockDeg target l = 2 := by
    simp [ht_def, blockDeg_add, blockDeg_single_inr, hrl]
  have hbd_r : blockDeg target r = 1 := by
    simp [ht_def, blockDeg_add, blockDeg_single_inr, hrl.symm]
  have hdist0 : (cpDist (M_A := M_A) C3 τ).coeff target = 0 := by
    unfold cpDist
    simp only [coeff_sum, coeff_C_mul, coeff_C_mul_X3]
    refine Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun l' _ =>
      Finset.sum_eq_zero fun s' _ => ?_
    by_cases hEq : r' = l' ∨ l' = s' ∨ r' = s'
    · rw [hC3 r' l' s' hEq, zero_mul]
    · push Not at hEq
      have hsum0 : (∑ a : Fin N_V, ∑ b : Fin N_V, ∑ c : Fin N_V,
          if Finsupp.single (Sum.inr (r', a) : Fin M_A ⊕ (Fin m × Fin N_V)) 1 +
              Finsupp.single (Sum.inr (l', b)) 1 + Finsupp.single (Sum.inr (s', c)) 1 = target
          then τ a b c else 0) = 0 := by
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
          Finset.sum_eq_zero fun c _ => ?_
        split_ifs with h
        · exfalso
          have hbd := congrArg (fun d => blockDeg d l) h
          rw [hbd_l, blockDeg_add, blockDeg_add, blockDeg_single_inr, blockDeg_single_inr,
            blockDeg_single_inr] at hbd
          split_ifs at hbd <;> omega
        · rfl
      rw [hsum0, mul_zero]
  have hrep : (cpRep (M_A := M_A) μ τ).coeff target = μ r l * (τ j₁ j₂ j₃ + τ j₁ j₃ j₂) := by
    unfold cpRep
    simp only [coeff_sum, coeff_C_mul, coeff_C_mul_X3]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single l]
      · congr 1
        rw [Finset.sum_eq_single j₁]
        · have hpair : ∀ b c : Fin N_V,
              (Finsupp.single (Sum.inr (r, j₁) : Fin M_A ⊕ (Fin m × Fin N_V)) 1 +
                  Finsupp.single (Sum.inr (l, b)) 1 + Finsupp.single (Sum.inr (l, c)) 1 = target) ↔
                (b = j₂ ∧ c = j₃) ∨ (b = j₃ ∧ c = j₂) := fun b c => by
            constructor
            · intro h
              have hb := congrFun (congrArg DFunLike.coe h) (Sum.inr (l, b))
              have hc := congrFun (congrArg DFunLike.coe h) (Sum.inr (l, c))
              have hj2 := congrFun (congrArg DFunLike.coe h) (Sum.inr (l, j₂))
              have hj3 := congrFun (congrArg DFunLike.coe h) (Sum.inr (l, j₃))
              rw [ht_def] at hb hc hj2 hj3
              simp only [Finsupp.add_apply, Finsupp.single_apply, Sum.inr.injEq, Prod.mk.injEq,
                hrl, false_and, ↓reduceIte, true_and, zero_add] at hb hc hj2 hj3
              by_cases hbc : b = c
              · subst hbc
                simp only [↓reduceIte] at hb
                by_cases hbj2 : j₂ = b <;> by_cases hbj3 : j₃ = b <;> simp_all
              · by_cases hbj2 : b = j₂
                · subst hbj2
                  by_cases hcj3 : c = j₃
                  · exact Or.inl ⟨rfl, hcj3⟩
                  · simp [hj, hcj3] at hj3
                · by_cases hbj3 : b = j₃
                  · subst hbj3
                    by_cases hcj2 : c = j₂
                    · exact Or.inr ⟨rfl, hcj2⟩
                    · simp [hj.symm, hcj2] at hj2
                  · simp [Ne.symm hbj2, Ne.symm hbj3] at hb
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · rfl
              · rw [ht_def]; abel
          simp only [hpair]
          rw [Finset.sum_eq_add j₂ j₃ hj]
          · have h1 : (∑ c : Fin N_V,
                if (j₂ = j₂ ∧ c = j₃) ∨ (j₂ = j₃ ∧ c = j₂) then τ j₁ j₂ c else 0) = τ j₁ j₂ j₃ := by
              rw [Finset.sum_eq_single j₃]
              · simp
              · intro c _ hc; simp [hc, hj]
              · exact fun h => absurd (Finset.mem_univ _) h
            have h2 : (∑ c : Fin N_V,
                if (j₃ = j₂ ∧ c = j₃) ∨ (j₃ = j₃ ∧ c = j₂) then τ j₁ j₃ c else 0) = τ j₁ j₃ j₂ := by
              rw [Finset.sum_eq_single j₂]
              · simp
              · intro c _ hc; simp [hc, hj.symm]
              · exact fun h => absurd (Finset.mem_univ _) h
            rw [h1, h2]
          · intro b _ ⟨hb2, hb3⟩
            exact Finset.sum_eq_zero fun c _ => by simp [hb2, hb3]
          · exact fun h => absurd (Finset.mem_univ _) h
          · exact fun h => absurd (Finset.mem_univ _) h
        · intro a _ ha
          refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
          split_ifs with h
          · exfalso
            have h1 := congrFun (congrArg DFunLike.coe h) (Sum.inr (r, a))
            rw [ht_def] at h1
            simp [hrl.symm, ha] at h1
          · rfl
        · exact fun h => absurd (Finset.mem_univ _) h
      · intro l' _ hl'
        by_cases hrl' : r = l'
        · subst hrl'; rw [hμ r, zero_mul]
        · have hsum0 : (∑ a : Fin N_V, ∑ b : Fin N_V, ∑ c : Fin N_V,
              if Finsupp.single (Sum.inr (r, a) : Fin M_A ⊕ (Fin m × Fin N_V)) 1 +
                  Finsupp.single (Sum.inr (l', b)) 1 + Finsupp.single (Sum.inr (l', c)) 1 = target
              then τ a b c else 0) = 0 := by
            refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
              Finset.sum_eq_zero fun c _ => ?_
            split_ifs with h
            · exfalso
              have hbd := congrArg (fun d => blockDeg d l) h
              simp only [hbd_l, blockDeg_add, blockDeg_single_inr, hrl, hl', ↓reduceIte] at hbd
              omega
            · rfl
          rw [hsum0, mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    · intro r' _ hr'
      refine Finset.sum_eq_zero fun l' _ => ?_
      by_cases hrl' : r' = l'
      · subst hrl'; rw [hμ r', zero_mul]
      · have hsum0 : (∑ a : Fin N_V, ∑ b : Fin N_V, ∑ c : Fin N_V,
            if Finsupp.single (Sum.inr (r', a) : Fin M_A ⊕ (Fin m × Fin N_V)) 1 +
                Finsupp.single (Sum.inr (l', b)) 1 + Finsupp.single (Sum.inr (l', c)) 1 = target
            then τ a b c else 0) = 0 := by
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
            Finset.sum_eq_zero fun c _ => ?_
          split_ifs with h
          · exfalso
            have hbd := congrArg (fun d => blockDeg d r') h
            simp only [blockDeg_add, blockDeg_single_inr, ↓reduceIte, Ne.symm hrl', ht_def,
              Ne.symm hr'] at hbd
            by_cases hr'l : l = r'
            · simp [hr'l] at hbd
            · simp [hr'l] at hbd
          · rfl
        rw [hsum0, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  unfold centralPairPoly
  rw [poly_coeff_add, poly_coeff_add, poly_coeff_add, poly_coeff_add,
    (isHomogeneous_cpLin α).coeff_eq_zero (by rw [hdeg3]; norm_num),
    (isHomogeneous_cpXRow β).coeff_eq_zero (by rw [hdeg3]; norm_num),
    (isHomogeneous_cpPair hq γ).coeff_eq_zero (by rw [hdeg3]; norm_num),
    hrep, hdist0, zero_add, zero_add, zero_add, add_zero]

end Defs

/-! ### 2. Section 18.1: smooth zero after removing common prime powers -/

section SmoothZero

variable {p M_A m N_V q : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
/-- Monomials of `centralPairPoly` decompose by `(deg, inl-part)` into four disjoint pieces, so
`divPolyPow p a` splits additively across them. -/
private theorem divPolyPow_centralPairPoly (hq : 2 * q ≤ m)
    (α : Fin M_A → ℤ) (β : Fin M_A → Fin m → Fin N_V → ℤ) (γ : Fin q → Fin N_V → Fin N_V → ℤ)
    (μ : Fin m → Fin m → ℤ) (C3 : Fin m → Fin m → Fin m → ℤ)
    (τ : Fin N_V → Fin N_V → Fin N_V → ℤ) (a : ℕ) :
    divPolyPow p a (centralPairPoly hq α β γ μ C3 τ) =
      cpLin (fun i => α i / (p : ℤ) ^ a) +
      cpXRow (fun i r j => β i r j / (p : ℤ) ^ a) +
      cpPair hq (fun k j₁ j₂ => γ k j₁ j₂ / (p : ℤ) ^ a) +
      divPolyPow p a (cpRep μ τ + cpDist C3 τ) := by
  ext d
  rw [coeff_divPolyPow, poly_coeff_add, poly_coeff_add, poly_coeff_add, coeff_divPolyPow]
  unfold centralPairPoly
  rw [poly_coeff_add, poly_coeff_add, poly_coeff_add]
  by_cases h1 : d.degree = 1
  · rw [(isHomogeneous_cpXRow β).coeff_eq_zero (by omega),
      (isHomogeneous_cpPair hq γ).coeff_eq_zero (by omega),
      ((isHomogeneous_cpRep μ τ).add (isHomogeneous_cpDist C3 τ)).coeff_eq_zero (by omega),
      (isHomogeneous_cpXRow _).coeff_eq_zero (by omega),
      (isHomogeneous_cpPair hq _).coeff_eq_zero (by omega),
      Int.zero_ediv, add_zero, add_zero, add_zero, add_zero, add_zero, add_zero]
    unfold cpLin
    simp only [coeff_sum, coeff_C_mul_X]
    by_cases hi : ∃ i : Fin M_A, Finsupp.single (Sum.inl i : Fin M_A ⊕ (Fin m × Fin N_V)) 1 = d
    · obtain ⟨i, rfl⟩ := hi
      rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'
        split_ifs with h
        · exfalso
          have := congrFun (congrArg DFunLike.coe h) (Sum.inl i')
          simp [hi'] at this
        · rfl
      · exact fun h => absurd (Finset.mem_univ _) h
      · intro i' _ hi'
        split_ifs with h
        · exfalso
          have := congrFun (congrArg DFunLike.coe h) (Sum.inl i')
          simp [hi'] at this
        · rfl
      · exact fun h => absurd (Finset.mem_univ _) h
    · push Not at hi
      simp [hi]
  · by_cases h2 : d.degree = 2
    · rw [(isHomogeneous_cpLin α).coeff_eq_zero (by omega),
        (isHomogeneous_cpLin _).coeff_eq_zero (by omega),
        ((isHomogeneous_cpRep μ τ).add (isHomogeneous_cpDist C3 τ)).coeff_eq_zero (by omega),
        Int.zero_ediv, zero_add, zero_add, add_zero, add_zero]
      by_cases hinl : ∀ i : Fin M_A, d (Sum.inl i) = 0
      · rw [coeff_cpXRow_of_inl_zero β hinl, coeff_cpXRow_of_inl_zero _ hinl, zero_add, zero_add]
        unfold cpPair
        simp only [coeff_sum, coeff_C_mul_X_mul_X]
        by_cases hp' : ∃ (k : Fin q) (j₁ j₂ : Fin N_V),
            Finsupp.single (Sum.inr (⟨2 * k.val, by omega⟩, j₁) : Fin M_A ⊕ (Fin m × Fin N_V)) 1 +
              Finsupp.single (Sum.inr (⟨2 * k.val + 1, by omega⟩, j₂)) 1 = d
        · obtain ⟨k, j₁, j₂, hd_eq⟩ := hp'
          rw [← hd_eq]
          have hL := coeff_cpPair_eq (M_A := M_A) hq γ k j₁ j₂
          have hR := coeff_cpPair_eq (M_A := M_A) hq (fun k j₁ j₂ => γ k j₁ j₂ / (p : ℤ) ^ a)
            k j₁ j₂
          unfold cpPair at hL hR
          simp only [coeff_sum, coeff_C_mul_X_mul_X] at hL hR
          rw [hL, hR]
        · push Not at hp'
          have hZ : ∀ (g : Fin q → Fin N_V → Fin N_V → ℤ),
              (∑ k : Fin q, ∑ j₁ : Fin N_V, ∑ j₂ : Fin N_V,
                if Finsupp.single (Sum.inr (⟨2 * k.val, by omega⟩, j₁) :
                    Fin M_A ⊕ (Fin m × Fin N_V)) 1 +
                  Finsupp.single (Sum.inr (⟨2 * k.val + 1, by omega⟩, j₂)) 1 = d
                then g k j₁ j₂ else 0) = 0 := fun g =>
            Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j₁ _ =>
              Finset.sum_eq_zero fun j₂ _ => by simp [hp' k j₁ j₂]
          rw [hZ, hZ, Int.zero_ediv]
      · push Not at hinl
        obtain ⟨i₀, hi₀⟩ := hinl
        rw [coeff_cpPair_of_inl_ne hq γ hi₀, coeff_cpPair_of_inl_ne hq _ hi₀, add_zero, add_zero]
        by_cases hx' : ∃ (i : Fin M_A) (r : Fin m) (j : Fin N_V),
            Finsupp.single (Sum.inl i : Fin M_A ⊕ (Fin m × Fin N_V)) 1 +
              Finsupp.single (Sum.inr (r, j)) 1 = d
        · obtain ⟨i, r, j, rfl⟩ := hx'
          rw [coeff_cpXRow_eq, coeff_cpXRow_eq]
        · push Not at hx'
          unfold cpXRow
          simp only [coeff_sum, coeff_C_mul_X_mul_X]
          have hZ : ∀ (g : Fin M_A → Fin m → Fin N_V → ℤ),
              (∑ i : Fin M_A, ∑ r : Fin m, ∑ j : Fin N_V,
                if Finsupp.single (Sum.inl i : Fin M_A ⊕ (Fin m × Fin N_V)) 1 +
                  Finsupp.single (Sum.inr (r, j)) 1 = d then g i r j else 0) = 0 := fun g =>
            Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ =>
              Finset.sum_eq_zero fun j _ => by simp [hx' i r j]
          rw [hZ, hZ, Int.zero_ediv]
    · by_cases h3 : d.degree = 3
      · rw [(isHomogeneous_cpLin α).coeff_eq_zero (by omega),
          (isHomogeneous_cpLin _).coeff_eq_zero (by omega),
          (isHomogeneous_cpXRow β).coeff_eq_zero (by omega),
          (isHomogeneous_cpXRow _).coeff_eq_zero (by omega),
          (isHomogeneous_cpPair hq γ).coeff_eq_zero (by omega),
          (isHomogeneous_cpPair hq _).coeff_eq_zero (by omega)]
        simp only [zero_add]
      · rw [(isHomogeneous_cpLin α).coeff_eq_zero h1,
          (isHomogeneous_cpLin _).coeff_eq_zero h1,
          (isHomogeneous_cpXRow β).coeff_eq_zero h2,
          (isHomogeneous_cpXRow _).coeff_eq_zero h2,
          (isHomogeneous_cpPair hq γ).coeff_eq_zero h2,
          (isHomogeneous_cpPair hq _).coeff_eq_zero h2,
          ((isHomogeneous_cpRep μ τ).add (isHomogeneous_cpDist C3 τ)).coeff_eq_zero h3]
        simp only [add_zero, Int.zero_ediv]

/-- Evaluating a homogeneous degree-3 polynomial on a negated vector negates the value; for a
homogeneous degree-2 polynomial (like a partial derivative of a degree-3 polynomial), evaluating
on a negated vector leaves the value unchanged. -/
private theorem eval_neg_of_isHomogeneous_two {σ R : Type*} [CommRing R]
    {P : MvPolynomial σ R} (hP : P.IsHomogeneous 2) (x : σ → R) : eval (-x) P = eval x P := by
  have h : -x = (-1 : R) • x := by funext i; simp
  rw [h, eval_smul_of_isHomogeneous hP]
  norm_num

omit [Fact p.Prime] in
private theorem eval_block_single_eq_zero_cubic {R : Type*} [CommRing R]
    (μ : Fin m → Fin m → ℤ) (hμ : ∀ r, μ r r = 0)
    (C3 : Fin m → Fin m → Fin m → ℤ) (hC3 : ∀ r l s, r = l ∨ l = s ∨ r = s → C3 r l s = 0)
    (τ : Fin N_V → Fin N_V → Fin N_V → ℤ) (a : ℕ) (l₀ : Fin m)
    (pt : Fin M_A ⊕ (Fin m × Fin N_V) → R)
    (hpt : ∀ s, (∀ j, s ≠ Sum.inr (l₀, j)) → pt s = 0) :
    eval pt (map (Int.castRingHom R) (divPolyPow p a (cpRep (M_A := M_A) μ τ + cpDist C3 τ))) =
      0 := by
  classical
  set P := divPolyPow p a (cpRep (M_A := M_A) μ τ + cpDist C3 τ)
  rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  rw [map_monomial, eval_monomial]
  have hne : (cpRep (M_A := M_A) μ τ + cpDist C3 τ).coeff d ≠ 0 := fun h0 => by
    have h1 := mem_support_iff.mp hd
    rw [coeff_divPolyPow, h0, Int.zero_ediv] at h1
    exact h1 rfl
  have hex : ∃ s ∈ d.support, ∀ j : Fin N_V, s ≠ Sum.inr (l₀, j) := by
    by_contra hall
    push Not at hall
    have hkill : ∀ r l s : Fin m, (r ≠ l ∨ r ≠ s ∨ l ≠ s) → ∀ j₁ j₂ j₃ : Fin N_V,
        Finsupp.single (Sum.inr (r, j₁) : Fin M_A ⊕ (Fin m × Fin N_V)) 1 +
          Finsupp.single (Sum.inr (l, j₂)) 1 + Finsupp.single (Sum.inr (s, j₃)) 1 ≠ d := by
      intro r l s hne3 j₁ j₂ j₃ h
      have hmem : ∀ b j, (Sum.inr (b, j) : Fin M_A ⊕ (Fin m × Fin N_V)) ∈ d.support → b = l₀ := by
        intro b j hb
        obtain ⟨j', hj'⟩ := hall _ hb
        exact (Prod.mk.inj (Sum.inr.inj hj')).1
      have hr : r = l₀ := hmem r j₁ (by rw [← h, Finsupp.mem_support_iff]; simp)
      have hl : l = l₀ := hmem l j₂ (by rw [← h, Finsupp.mem_support_iff]; simp)
      have hs : s = l₀ := hmem s j₃ (by rw [← h, Finsupp.mem_support_iff]; simp)
      rcases hne3 with h1 | h1 | h1 <;> exact h1 (by omega)
    apply hne
    rw [poly_coeff_add]
    have h1 : (cpRep (M_A := M_A) μ τ).coeff d = 0 := by
      unfold cpRep
      simp only [coeff_sum, coeff_C_mul, coeff_C_mul_X3]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun l _ => ?_
      by_cases hrl : r = l
      · subst hrl; rw [hμ r, zero_mul]
      · rw [Finset.sum_eq_zero fun j₁ _ => Finset.sum_eq_zero fun j₂ _ =>
          Finset.sum_eq_zero fun j₃ _ => by simp [hkill r l l (Or.inl hrl) j₁ j₂ j₃], mul_zero]
    have h2 : (cpDist (M_A := M_A) C3 τ).coeff d = 0 := by
      unfold cpDist
      simp only [coeff_sum, coeff_C_mul, coeff_C_mul_X3]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun l _ =>
        Finset.sum_eq_zero fun s _ => ?_
      by_cases heq : r = l ∨ l = s ∨ r = s
      · rw [hC3 r l s heq, zero_mul]
      · push Not at heq
        rw [Finset.sum_eq_zero fun j₁ _ => Finset.sum_eq_zero fun j₂ _ =>
          Finset.sum_eq_zero fun j₃ _ => by simp [hkill r l s (Or.inl heq.1) j₁ j₂ j₃], mul_zero]
    rw [h1, h2, add_zero]
  obtain ⟨s, hs, hne_s⟩ := hex
  have hprod : d.prod (fun x k => pt x ^ k) = 0 :=
    Finset.prod_eq_zero hs (by
      dsimp only; rw [hpt s hne_s, zero_pow (Finsupp.mem_support_iff.mp hs)])
  rw [hprod, mul_zero]

omit [Fact p.Prime] in
/-- At a vector supported solely on block `l₀`, the partial derivative in `(r₀, a₀)` (`r₀ ≠ l₀`) of
the divided cubic polynomial comes exclusively from the `(r₀, l₀, l₀)` term of `cpRep`, provided
`(p : ℤ) ^ a ∣ μ r₀ l₀`. -/
private theorem eval_pderiv_block_single_cubic {R : Type*} [CommRing R]
    (μ : Fin m → Fin m → ℤ) (hμ : ∀ r, μ r r = 0)
    (C3 : Fin m → Fin m → Fin m → ℤ) (hC3 : ∀ r l s, r = l ∨ l = s ∨ r = s → C3 r l s = 0)
    (τ : Fin N_V → Fin N_V → Fin N_V → ℤ) (a : ℕ) {r₀ l₀ : Fin m} (hrl : r₀ ≠ l₀)
    (hμ_dvd : (p : ℤ) ^ a ∣ μ r₀ l₀) (a₀ : Fin N_V) (u : Fin N_V → R) :
    let pt : Fin M_A ⊕ (Fin m × Fin N_V) → R :=
      Sum.elim (fun _ => 0) fun b => if b.1 = l₀ then u b.2 else 0
    eval pt (pderiv (Sum.inr (r₀, a₀)) (map (Int.castRingHom R)
      (divPolyPow p a (cpRep (M_A := M_A) μ τ + cpDist C3 τ)))) =
      ((μ r₀ l₀ / (p : ℤ) ^ a : ℤ) : R) *
        ∑ j₂ : Fin N_V, ∑ j₃ : Fin N_V, (τ a₀ j₂ j₃ : R) * u j₂ * u j₃ := by
  classical
  intro pt
  set P := divPolyPow p a (cpRep (M_A := M_A) μ τ + cpDist C3 τ)
  set Q : MvPolynomial (Fin M_A ⊕ (Fin m × Fin N_V)) ℤ :=
    MvPolynomial.C (μ r₀ l₀ / (p : ℤ) ^ a) *
      ∑ j₂ : Fin N_V, ∑ j₃ : Fin N_V,
        MvPolynomial.C (τ a₀ j₂ j₃) * X (Sum.inr (r₀, a₀)) *
          X (Sum.inr (l₀, j₂)) * X (Sum.inr (l₀, j₃))
  have hQ_eval : eval pt (pderiv (Sum.inr (r₀, a₀)) (map (Int.castRingHom R) Q)) =
      ((μ r₀ l₀ / (p : ℤ) ^ a : ℤ) : R) *
        ∑ j₂ : Fin N_V, ∑ j₃ : Fin N_V, (τ a₀ j₂ j₃ : R) * u j₂ * u j₃ := by
    dsimp only [Q]
    simp only [map_mul, map_sum, map_C, map_X, pderiv_C_mul, eval_C]
    congr 1
    refine Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun j₃ _ => ?_
    have hne2 : (Sum.inr (l₀, j₂) : Fin M_A ⊕ (Fin m × Fin N_V)) ≠ Sum.inr (r₀, a₀) := fun h =>
      hrl (Prod.mk.inj (Sum.inr.inj h)).1.symm
    have hne3 : (Sum.inr (l₀, j₃) : Fin M_A ⊕ (Fin m × Fin N_V)) ≠ Sum.inr (r₀, a₀) := fun h =>
      hrl (Prod.mk.inj (Sum.inr.inj h)).1.symm
    rw [pderiv_mul, pderiv_mul, pderiv_C_mul, pderiv_X_self, pderiv_X_of_ne hne2,
      pderiv_X_of_ne hne3]
    simp [pt]
  rw [← hQ_eval]
  have hdiff : eval pt (pderiv (Sum.inr (r₀, a₀)) (map (Int.castRingHom R) (P - Q))) = 0 := by
    rw [(P - Q).as_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [map_monomial, pderiv_monomial, eval_monomial]
    by_cases hda : d (Sum.inr (r₀, a₀)) = 0
    · simp [hda]
    · by_cases hother : ∃ s ∈ (d - Finsupp.single (Sum.inr (r₀, a₀)) 1).support,
          ∀ j : Fin N_V, s ≠ Sum.inr (l₀, j)
      · obtain ⟨s, hs, hnes⟩ := hother
        have hpts : pt s = 0 := by
          cases s with
          | inl i => rfl
          | inr b =>
            have hne : b.1 ≠ l₀ := fun h => hnes b.2 (by rw [← h])
            simp [pt, hne]
        have hprod : (d - Finsupp.single (Sum.inr (r₀, a₀)) 1).prod (fun x k => pt x ^ k) = 0 :=
          Finset.prod_eq_zero hs (by
            dsimp only; rw [hpts, zero_pow (Finsupp.mem_support_iff.mp hs)])
        rw [hprod, mul_zero]
      · push Not at hother
        exfalso
        have hcoeff0 : (P - Q).coeff d = 0 := by
          rw [poly_coeff_sub]
          by_cases hdeg3 : d.degree = 3
          · have hda1 : d (Sum.inr (r₀, a₀)) = 1 := by
              by_contra hne1
              have hge2 : 2 ≤ d (Sum.inr (r₀, a₀)) := by omega
              have hmem : (Sum.inr (r₀, a₀) : Fin M_A ⊕ (Fin m × Fin N_V)) ∈
                  (d - Finsupp.single (Sum.inr (r₀, a₀)) 1).support := by
                rw [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_eq_same]
                omega
              obtain ⟨j, hj⟩ := hother _ hmem
              exact hrl (Prod.mk.inj (Sum.inr.inj hj)).1
            have hrest_deg : (d - Finsupp.single (Sum.inr (r₀, a₀)) 1).degree = 2 := by
              have hle : Finsupp.single (Sum.inr (r₀, a₀)) 1 ≤ d :=
                Finsupp.single_le_iff.mpr (by omega)
              have hsum := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
              rw [deg_add, deg_single_one] at hsum
              omega
            have hcard : Multiset.card (Finsupp.toMultiset
                (d - Finsupp.single (Sum.inr (r₀, a₀)) 1)) = 2 := by
              rw [Finsupp.card_toMultiset]
              simpa [Finsupp.degree_apply, Finsupp.sum] using hrest_deg
            obtain ⟨s₂, s₃, hs23⟩ := Multiset.card_eq_two.mp hcard
            have hs2m : s₂ ∈ (d - Finsupp.single (Sum.inr (r₀, a₀)) 1).support := by
              rw [← Finsupp.mem_toMultiset, hs23]; simp
            have hs3m : s₃ ∈ (d - Finsupp.single (Sum.inr (r₀, a₀)) 1).support := by
              rw [← Finsupp.mem_toMultiset, hs23]; simp
            obtain ⟨j₂, rfl⟩ := hother s₂ hs2m
            obtain ⟨j₃, rfl⟩ := hother s₃ hs3m
            have hd_eq : d = Finsupp.single (Sum.inr (r₀, a₀) : Fin M_A ⊕ (Fin m × Fin N_V)) 1 +
                Finsupp.single (Sum.inr (l₀, j₂)) 1 + Finsupp.single (Sum.inr (l₀, j₃)) 1 := by
              have h1 := congrArg Multiset.toFinsupp hs23
              have hsplit : ({Sum.inr (l₀, j₂), Sum.inr (l₀, j₃)} :
                  Multiset (Fin M_A ⊕ (Fin m × Fin N_V))) =
                {Sum.inr (l₀, j₂)} + {Sum.inr (l₀, j₃)} := rfl
              rw [Finsupp.toMultiset_toFinsupp, hsplit, Multiset.toFinsupp_add,
                Multiset.toFinsupp_singleton, Multiset.toFinsupp_singleton] at h1
              have hle : Finsupp.single (Sum.inr (r₀, a₀)) 1 ≤ d :=
                Finsupp.single_le_iff.mpr (by omega)
              rw [← tsub_add_cancel_of_le hle, h1]
              abel
            rw [hd_eq]
            have hQ_coeff : Q.coeff (Finsupp.single (Sum.inr (r₀, a₀)) 1 +
                Finsupp.single (Sum.inr (l₀, j₂)) 1 + Finsupp.single (Sum.inr (l₀, j₃)) 1) =
                (μ r₀ l₀ / (p : ℤ) ^ a) *
                  if j₂ = j₃ then τ a₀ j₂ j₂ else τ a₀ j₂ j₃ + τ a₀ j₃ j₂ := by
              dsimp only [Q]
              simp only [coeff_C_mul, coeff_sum, coeff_C_mul_X3]
              congr 1
              by_cases hj : j₂ = j₃
              · subst hj
                simp only [↓reduceIte]
                rw [Finset.sum_eq_single j₂]
                · rw [Finset.sum_eq_single j₂]
                  · simp
                  · intro c _ hc
                    split_ifs with h
                    · exfalso
                      have h1 := congrFun (congrArg DFunLike.coe h) (Sum.inr (l₀, c))
                      simp [hrl, hc] at h1
                    · rfl
                  · exact fun h => absurd (Finset.mem_univ _) h
                · intro b _ hb
                  refine Finset.sum_eq_zero fun c _ => ?_
                  split_ifs with h
                  · exfalso
                    have h1 := congrFun (congrArg DFunLike.coe h) (Sum.inr (l₀, b))
                    simp [hrl, hb] at h1
                  · rfl
                · exact fun h => absurd (Finset.mem_univ _) h
              · simp only [hj, ↓reduceIte]
                rw [Finset.sum_eq_add j₂ j₃ hj]
                · have h1 : (∑ c : Fin N_V,
                      if Finsupp.single (Sum.inr (r₀, a₀) : Fin M_A ⊕ (Fin m × Fin N_V)) 1 +
                          Finsupp.single (Sum.inr (l₀, j₂)) 1 + Finsupp.single (Sum.inr (l₀, c)) 1 =
                        Finsupp.single (Sum.inr (r₀, a₀)) 1 +
                          Finsupp.single (Sum.inr (l₀, j₂)) 1 + Finsupp.single (Sum.inr (l₀, j₃)) 1
                      then τ a₀ j₂ c else 0) = τ a₀ j₂ j₃ := by
                    rw [Finset.sum_eq_single j₃]
                    · simp
                    · intro c _ hc
                      split_ifs with h
                      · exfalso
                        have h1 := congrFun (congrArg DFunLike.coe h) (Sum.inr (l₀, c))
                        simp [hrl, hc] at h1
                      · rfl
                    · exact fun h => absurd (Finset.mem_univ _) h
                  have h2 : (∑ c : Fin N_V,
                      if Finsupp.single (Sum.inr (r₀, a₀) : Fin M_A ⊕ (Fin m × Fin N_V)) 1 +
                          Finsupp.single (Sum.inr (l₀, j₃)) 1 + Finsupp.single (Sum.inr (l₀, c)) 1 =
                        Finsupp.single (Sum.inr (r₀, a₀)) 1 +
                          Finsupp.single (Sum.inr (l₀, j₂)) 1 + Finsupp.single (Sum.inr (l₀, j₃)) 1
                      then τ a₀ j₃ c else 0) = τ a₀ j₃ j₂ := by
                    rw [Finset.sum_eq_single j₂]
                    · have hsw : Finsupp.single (Sum.inr (r₀, a₀) :
                            Fin M_A ⊕ (Fin m × Fin N_V)) 1 +
                          Finsupp.single (Sum.inr (l₀, j₃)) 1 +
                          Finsupp.single (Sum.inr (l₀, j₂)) 1 =
                        Finsupp.single (Sum.inr (r₀, a₀)) 1 +
                          Finsupp.single (Sum.inr (l₀, j₂)) 1 +
                          Finsupp.single (Sum.inr (l₀, j₃)) 1 := by abel
                      simp [hsw]
                    · intro c _ hc
                      split_ifs with h
                      · exfalso
                        have h1 := congrFun (congrArg DFunLike.coe h) (Sum.inr (l₀, c))
                        simp [hrl, hc] at h1
                      · rfl
                    · exact fun h => absurd (Finset.mem_univ _) h
                  rw [h1, h2]
                · intro b _ ⟨hb2, hb3⟩
                  refine Finset.sum_eq_zero fun c _ => ?_
                  split_ifs with h
                  · exfalso
                    have h1 := congrFun (congrArg DFunLike.coe h) (Sum.inr (l₀, b))
                    simp [hrl, hb2, hb3] at h1
                  · rfl
                · exact fun h => absurd (Finset.mem_univ _) h
                · exact fun h => absurd (Finset.mem_univ _) h
            have hP_coeff : P.coeff (Finsupp.single (Sum.inr (r₀, a₀)) 1 +
                Finsupp.single (Sum.inr (l₀, j₂)) 1 + Finsupp.single (Sum.inr (l₀, j₃)) 1) =
                (μ r₀ l₀ / (p : ℤ) ^ a) *
                  if j₂ = j₃ then τ a₀ j₂ j₂ else τ a₀ j₂ j₃ + τ a₀ j₃ j₂ := by
              rw [coeff_divPolyPow]
              have hnum : (cpRep (M_A := M_A) μ τ + cpDist C3 τ).coeff
                  (Finsupp.single (Sum.inr (r₀, a₀)) 1 +
                    Finsupp.single (Sum.inr (l₀, j₂)) 1 + Finsupp.single (Sum.inr (l₀, j₃)) 1) =
                  μ r₀ l₀ * if j₂ = j₃ then τ a₀ j₂ j₂ else τ a₀ j₂ j₃ + τ a₀ j₃ j₂ := by
                by_cases hj : j₂ = j₃
                · subst hj
                  set t := Finsupp.single (Sum.inr (r₀, a₀) : Fin M_A ⊕ (Fin m × Fin N_V)) 1 +
                    Finsupp.single (Sum.inr (l₀, j₂)) 1 + Finsupp.single (Sum.inr (l₀, j₂)) 1
                  have hbd_l : blockDeg t l₀ = 2 := by
                    simp [t, blockDeg_add, blockDeg_single_inr, hrl]
                  have hdist0 : (cpDist (M_A := M_A) C3 τ).coeff t = 0 := by
                    unfold cpDist; simp only [coeff_sum, coeff_C_mul, coeff_C_mul_X3]
                    refine Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun l' _ =>
                      Finset.sum_eq_zero fun s' _ => ?_
                    by_cases hEq : r' = l' ∨ l' = s' ∨ r' = s'
                    · rw [hC3 r' l' s' hEq, zero_mul]
                    · push Not at hEq
                      rw [Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b' _ =>
                        Finset.sum_eq_zero fun c' _ => by
                          split_ifs with h
                          · exfalso
                            have hbd := congrArg (fun d => blockDeg d l₀) h
                            rw [hbd_l, blockDeg_add, blockDeg_add, blockDeg_single_inr,
                              blockDeg_single_inr, blockDeg_single_inr] at hbd
                            split_ifs at hbd <;> omega
                          · rfl, mul_zero]
                  rw [poly_coeff_add, hdist0, add_zero]
                  simp only [↓reduceIte]
                  unfold cpRep; simp only [coeff_sum, coeff_C_mul, coeff_C_mul_X3]
                  rw [Finset.sum_eq_single r₀]
                  · rw [Finset.sum_eq_single l₀]
                    · congr 1
                      rw [Finset.sum_eq_single a₀]
                      · rw [Finset.sum_eq_single j₂]
                        · rw [Finset.sum_eq_single j₂]
                          · simp [t]
                          · intro c _ hc
                            split_ifs with h
                            · exfalso
                              have h1 := congrFun (congrArg DFunLike.coe h) (Sum.inr (l₀, c))
                              simp [t, hrl, hc] at h1
                            · rfl
                          · exact fun h => absurd (Finset.mem_univ _) h
                        · intro b _ hb
                          refine Finset.sum_eq_zero fun c _ => ?_
                          split_ifs with h
                          · exfalso
                            have h1 := congrFun (congrArg DFunLike.coe h) (Sum.inr (l₀, b))
                            simp [t, hrl, hb] at h1
                          · rfl
                        · exact fun h => absurd (Finset.mem_univ _) h
                      · intro a' _ ha'
                        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
                        split_ifs with h
                        · exfalso
                          have h1 := congrFun (congrArg DFunLike.coe h) (Sum.inr (r₀, a'))
                          simp [t, hrl.symm, ha'] at h1
                        · rfl
                      · exact fun h => absurd (Finset.mem_univ _) h
                    · intro l' _ hl'
                      by_cases he : r₀ = l'
                      · subst he; rw [hμ r₀, zero_mul]
                      · rw [Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b _ =>
                          Finset.sum_eq_zero fun c _ => by
                            split_ifs with h
                            · exfalso
                              have hbd := congrArg (fun d => blockDeg d l₀) h
                              simp only [hbd_l, blockDeg_add, blockDeg_single_inr, hrl, hl',
                                ↓reduceIte] at hbd
                              omega
                            · rfl, mul_zero]
                    · exact fun h => absurd (Finset.mem_univ _) h
                  · intro r' _ hr'
                    refine Finset.sum_eq_zero fun l' _ => ?_
                    by_cases he : r' = l'
                    · subst he; rw [hμ r', zero_mul]
                    · rw [Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b _ =>
                        Finset.sum_eq_zero fun c _ => by
                          split_ifs with h
                          · exfalso
                            have hbd := congrArg (fun d => blockDeg d r') h
                            by_cases hr'l : l₀ = r'
                            · simp [t, blockDeg_add, blockDeg_single_inr, Ne.symm he, Ne.symm hr',
                                hr'l] at hbd
                            · simp [t, blockDeg_add, blockDeg_single_inr, Ne.symm he, Ne.symm hr',
                                hr'l] at hbd
                          · rfl, mul_zero]
                  · exact fun h => absurd (Finset.mem_univ _) h
                · simp only [hj, ↓reduceIte]
                  have hmain := coeff_centralPairPoly_rep_distinct (M_A := M_A) (q := 0)
                    (Nat.zero_le m) (fun _ => 0) (fun _ _ _ => 0) (fun k => Fin.elim0 k)
                    μ hμ C3 hC3 τ hrl a₀ hj
                  unfold centralPairPoly at hmain
                  have hlin0 : cpLin (M_A := M_A) (m := m) (N_V := N_V) (fun _ => 0) = 0 := by
                    unfold cpLin; simp
                  have hxrow0 : cpXRow (M_A := M_A) (m := m) (N_V := N_V) (fun _ _ _ => 0) = 0 := by
                    unfold cpXRow; simp
                  have hpair0 : cpPair (M_A := M_A) (Nat.zero_le m) (N_V := N_V)
                      (fun k => Fin.elim0 k) = 0 := by
                    unfold cpPair; simp
                  rw [hlin0, hxrow0, hpair0, zero_add, zero_add, zero_add] at hmain
                  exact hmain
              rw [hnum, mul_comm (μ r₀ l₀), Int.mul_ediv_assoc _ hμ_dvd, mul_comm]
            rw [hP_coeff, hQ_coeff, sub_self]
          · have hP0 : P.coeff d = 0 := by
              rw [coeff_divPolyPow,
                ((isHomogeneous_cpRep μ τ).add (isHomogeneous_cpDist C3 τ)).coeff_eq_zero hdeg3,
                Int.zero_ediv]
            have hQhom : Q.IsHomogeneous 3 :=
              (IsHomogeneous.sum _ _ _ fun j₂ _ => IsHomogeneous.sum _ _ _ fun j₃ _ =>
                ((isHomogeneous_C_mul_X (τ a₀ j₂ j₃) _).mul (isHomogeneous_X ℤ _)).mul
                  (isHomogeneous_X ℤ _)).C_mul _
            rw [hP0, hQhom.coeff_eq_zero hdeg3, sub_self]
        exact (mem_support_iff.mp hd) hcoeff0
  rw [map_sub, map_sub, map_sub, sub_eq_zero] at hdiff
  exact hdiff

private theorem isHomogeneous_pderiv {σ R : Type*} [CommSemiring R] {n : ℕ}
    {P : MvPolynomial σ R} (hP : P.IsHomogeneous (n + 1)) (j : σ) :
    (pderiv j P).IsHomogeneous n := by
  classical
  rw [P.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  have hd_deg : d.degree = n + 1 := by
    by_contra h
    exact (mem_support_iff.mp hd) (hP.coeff_eq_zero h)
  rw [pderiv_monomial]
  by_cases hj : d j = 0
  · rw [hj, Nat.cast_zero, mul_zero, map_zero]
    exact isHomogeneous_zero σ R n
  · intro m hm
    rw [coeff_monomial] at hm
    by_cases hmeq : d - Finsupp.single j 1 = m
    · rw [← hmeq]
      have hle : Finsupp.single j 1 ≤ d := Finsupp.single_le_iff.mpr (by omega)
      have hsum := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
      rw [deg_add, deg_single_one, hd_deg] at hsum
      simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one]
      change (d - Finsupp.single j 1).degree = n
      omega
    · simp [hmeq] at hm

private theorem isHomogeneous_rename {σ τ R : Type*} [CommSemiring R] {n : ℕ}
    (e : σ ≃ τ) {P : MvPolynomial σ R} (hP : P.IsHomogeneous n) :
    (rename e P).IsHomogeneous n := by
  intro d hd
  have hcoeff : (rename e P).coeff d = P.coeff (Finsupp.mapDomain e.symm d) := by
    have h := MvPolynomial.coeff_rename_mapDomain e e.injective P (Finsupp.mapDomain e.symm d)
    rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id] at h
    exact h
  rw [hcoeff] at hd
  have hdeg := hP hd
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hdeg ⊢
  rw [← hdeg]
  exact (Finsupp.sum_mapDomain_index (h := fun _ k => k) (fun _ => rfl) (fun _ _ _ => rfl)).symm

private theorem eval_zero_of_isHomogeneous_pos {σ R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    {P : MvPolynomial σ R} (hP : P.IsHomogeneous n) : eval (0 : σ → R) P = 0 := by
  have h0 : (0 : σ → R) = (0 : R) • (0 : σ → R) := by funext s; simp
  rw [h0, eval_smul_of_isHomogeneous hP, zero_pow (by omega), zero_mul]

private theorem eval_inl_single_eq_zero_of_only_inr {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin M_A ⊕ (Fin m × Fin N_V)) R}
    (hP : ∀ d ∈ P.support, ∃ b : Fin m × Fin N_V, d (Sum.inr b) ≠ 0) (i₀ : Fin M_A) :
    eval (Pi.single (Sum.inl i₀) (1 : R)) P = 0 := by
  classical
  rw [P.as_sum, map_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  rw [eval_monomial]
  obtain ⟨b, hb⟩ := hP d hd
  have hprod : d.prod (fun x k => ((Pi.single (Sum.inl i₀) (1 : R) :
      Fin M_A ⊕ (Fin m × Fin N_V) → R) x) ^ k) = 0 :=
    Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hb) (by
      dsimp only
      rw [Pi.single_eq_of_ne (Sum.inr_ne_inl), zero_pow hb])
  rw [hprod, mul_zero]

private theorem eval_pderiv_inl_single_eq_zero_of_two_inr {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin M_A ⊕ (Fin m × Fin N_V)) R}
    (hP : ∀ d ∈ P.support, 2 ≤ ∑ b : Fin m × Fin N_V, d (Sum.inr b))
    (i₀ : Fin M_A) (b₀ : Fin m × Fin N_V) :
    eval (Pi.single (Sum.inl i₀) (1 : R)) (pderiv (Sum.inr b₀) P) = 0 := by
  classical
  rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  rw [pderiv_monomial, eval_monomial]
  by_cases h0 : d (Sum.inr b₀) = 0
  · simp [h0]
  · have hge2 := hP d hd
    have hex : ∃ b : Fin m × Fin N_V,
        (d - Finsupp.single (Sum.inr b₀ : Fin M_A ⊕ (Fin m × Fin N_V)) (1 : ℕ))
          (Sum.inr b) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hsum : ∑ b : Fin m × Fin N_V, d (Sum.inr b) ≤ 1 := by
        have hle : ∀ b : Fin m × Fin N_V,
            d (Sum.inr b) ≤ if b = b₀ then 1 else 0 := fun b => by
          have hb := hall b
          rw [Finsupp.tsub_apply, Finsupp.single_apply] at hb
          by_cases hbb : b = b₀
          · subst hbb; simp only [↓reduceIte] at hb ⊢; omega
          · have hne : (Sum.inr b₀ : Fin M_A ⊕ (Fin m × Fin N_V)) ≠ Sum.inr b :=
              fun h => hbb (Sum.inr.inj h).symm
            simp only [hne, hbb, ↓reduceIte] at hb ⊢; omega
        calc ∑ b : Fin m × Fin N_V, d (Sum.inr b)
            ≤ ∑ b : Fin m × Fin N_V, (if b = b₀ then 1 else 0) :=
              Finset.sum_le_sum fun b _ => hle b
          _ = 1 := by simp
      omega
    obtain ⟨b, hb⟩ := hex
    have hprod : (d - Finsupp.single (Sum.inr b₀ : Fin M_A ⊕ (Fin m × Fin N_V)) (1 : ℕ)).prod
        (fun x k => ((Pi.single (Sum.inl i₀) (1 : R) :
          Fin M_A ⊕ (Fin m × Fin N_V) → R) x) ^ k) = 0 :=
      Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hb) (by
        dsimp only
        rw [Pi.single_eq_of_ne (Sum.inr_ne_inl), zero_pow hb])
    rw [hprod, mul_zero]

/-- **Section 18.1 (smooth zero after factor removal).** The diagonal restrictions on `μ`
and `C3` isolate the relevant coefficients. At `p = 2` the proof also uses the odd sum
`τ a₀ b₀ c₀ + τ a₀ c₀ b₀` with `b₀ ≠ c₀`. -/
theorem exists_smooth_zero_centralPair (hq : 2 * q ≤ m)
    (α : Fin M_A → ℤ) (β : Fin M_A → Fin m → Fin N_V → ℤ) (γ : Fin q → Fin N_V → Fin N_V → ℤ)
    (μ : Fin m → Fin m → ℤ) (hμ : ∀ r, μ r r = 0)
    (C3 : Fin m → Fin m → Fin m → ℤ) (hC3 : ∀ r l s, r = l ∨ l = s ∨ r = s → C3 r l s = 0)
    (τ : Fin N_V → Fin N_V → Fin N_V → ℤ)
    (h2 : p = 2 → ∃ a₀ b₀ c₀ : Fin N_V, b₀ ≠ c₀ ∧ ¬ (2 : ℤ) ∣ (τ a₀ b₀ c₀ + τ a₀ c₀ b₀))
    {a : ℕ} (hdvd : ∀ d, (p : ℤ) ^ a ∣ (centralPairPoly hq α β γ μ C3 τ).coeff d)
    (hndvd : ∃ d, ¬ (p : ℤ) ∣ (divPolyPow p a (centralPairPoly hq α β γ μ C3 τ)).coeff d) :
    ∃ (x₀ : Fin M_A ⊕ (Fin m × Fin N_V) → ZMod p) (j₀ : Fin M_A ⊕ (Fin m × Fin N_V)),
      evalModS p x₀ (divPolyPow p a (centralPairPoly hq α β γ μ C3 τ)) = 0 ∧
        evalModS p x₀ (pderiv j₀ (divPolyPow p a (centralPairPoly hq α β γ μ C3 τ))) ≠ 0 := by
  classical
  have hp : p.Prime := Fact.out
  set F := centralPairPoly hq α β γ μ C3 τ
  set G := divPolyPow p a F
  set α' : Fin M_A → ℤ := fun i => α i / (p : ℤ) ^ a
  set β' : Fin M_A → Fin m → Fin N_V → ℤ := fun i r j => β i r j / (p : ℤ) ^ a
  set γ' : Fin q → Fin N_V → Fin N_V → ℤ := fun k j₁ j₂ => γ k j₁ j₂ / (p : ℤ) ^ a
  set Pcub : MvPolynomial (Fin M_A ⊕ (Fin m × Fin N_V)) ℤ :=
    divPolyPow p a (cpRep (M_A := M_A) μ τ + cpDist C3 τ)
  have hsplit : G = cpLin α' + cpXRow β' + cpPair hq γ' + Pcub :=
    divPolyPow_centralPairPoly hq α β γ μ C3 τ a
  have hcub_hom : Pcub.IsHomogeneous 3 := by
    intro d hd
    rw [coeff_divPolyPow] at hd
    exact ((isHomogeneous_cpRep μ τ).add (isHomogeneous_cpDist C3 τ))
      fun h0 => hd (by rw [h0, Int.zero_ediv])
  have hG0 : evalModS p 0 G = 0 := by
    change eval 0 (map (Int.castRingHom (ZMod p)) G) = 0
    rw [hsplit, map_add, map_add, map_add, map_add, map_add, map_add,
      eval_zero_of_isHomogeneous_pos (by omega) (isHomogeneous_map _ (isHomogeneous_cpLin α')),
      eval_zero_of_isHomogeneous_pos (by omega) (isHomogeneous_map _ (isHomogeneous_cpXRow β')),
      eval_zero_of_isHomogeneous_pos (by omega) (isHomogeneous_map _ (isHomogeneous_cpPair hq γ')),
      eval_zero_of_isHomogeneous_pos (by omega) (isHomogeneous_map _ hcub_hom)]
    simp
  -- Case 1: linear part survives mod p
  by_cases hlin : ∃ i : Fin M_A, ¬ (p : ℤ) ∣ α' i
  · obtain ⟨i₀, hi₀⟩ := hlin
    refine ⟨0, Sum.inl i₀, hG0, ?_⟩
    have hder : evalModS p 0 (pderiv (Sum.inl i₀) G) = (α' i₀ : ZMod p) := by
      change eval 0 (map (Int.castRingHom (ZMod p)) (pderiv (Sum.inl i₀) G)) = _
      rw [← pderiv_map, hsplit, map_add, map_add, map_add, map_add, map_add, map_add,
        map_add, map_add, map_add]
      rw [eval_zero_of_isHomogeneous_pos (by omega)
          (isHomogeneous_pderiv (n := 1) (isHomogeneous_map _ (isHomogeneous_cpXRow β')) _),
        eval_zero_of_isHomogeneous_pos (by omega)
          (isHomogeneous_pderiv (n := 1) (isHomogeneous_map _ (isHomogeneous_cpPair hq γ')) _),
        eval_zero_of_isHomogeneous_pos (by omega)
          (isHomogeneous_pderiv (n := 2) (isHomogeneous_map _ hcub_hom) _),
        add_zero, add_zero, add_zero]
      unfold cpLin
      simp only [map_sum, map_mul, map_C, map_X, pderiv_C_mul]
      rw [Finset.sum_eq_single i₀]
      · rw [pderiv_X_self, map_one, mul_one, eval_C]; rfl
      · intro i _ hi
        rw [pderiv_X_of_ne (fun h => hi (Sum.inl.inj h)), map_zero, mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [hder]
    exact fun h0 => hi₀ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
  push Not at hlin
  have hlin0 : map (Int.castRingHom (ZMod p)) (cpLin (m := m) (N_V := N_V) α') = 0 := by
    unfold cpLin
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : (Int.castRingHom (ZMod p)) (α' i) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hlin i)
    rw [map_mul, map_C, h0, map_zero, zero_mul]
  -- Case 2: x-row survives mod p
  by_cases hxrow : ∃ (i : Fin M_A) (r : Fin m) (j : Fin N_V), ¬ (p : ℤ) ∣ β' i r j
  · obtain ⟨i₀, r₀, j₀, hβ₀⟩ := hxrow
    set x₀ : Fin M_A ⊕ (Fin m × Fin N_V) → ZMod p := Pi.single (Sum.inl i₀) 1
    have hpair_inr : ∀ d ∈ (map (Int.castRingHom (ZMod p)) (cpPair (M_A := M_A) hq γ')).support,
        2 ≤ ∑ b : Fin m × Fin N_V, d (Sum.inr b) := by
      intro d hd
      have hdeg2 : d.degree = 2 := by
        by_contra h
        exact (mem_support_iff.mp hd)
          ((isHomogeneous_map _ (isHomogeneous_cpPair hq γ')).coeff_eq_zero h)
      have hinl0 : ∀ i : Fin M_A, d (Sum.inl i) = 0 := by
        intro i
        by_contra hne
        have h0 := mem_support_iff.mp hd
        rw [coeff_map, coeff_cpPair_of_inl_ne hq γ' hne, map_zero] at h0
        exact h0 rfl
      have htot := deg_eq_sum_inl_inr d
      rw [Finset.sum_eq_zero fun i _ => hinl0 i, zero_add] at htot
      omega
    have hcub_inr : ∀ d ∈ (map (Int.castRingHom (ZMod p)) Pcub).support,
        2 ≤ ∑ b : Fin m × Fin N_V, d (Sum.inr b) := by
      intro d hd
      have hdeg3 : d.degree = 3 := by
        by_contra h
        exact (mem_support_iff.mp hd) ((isHomogeneous_map _ hcub_hom).coeff_eq_zero h)
      have hinl0 : ∀ i : Fin M_A, d (Sum.inl i) = 0 := by
        intro i
        by_contra hne
        have h0 := mem_support_iff.mp hd
        rw [coeff_map, coeff_divPolyPow, poly_coeff_add] at h0
        have h1 : (cpRep (M_A := M_A) μ τ).coeff d = 0 := by
          unfold cpRep; simp only [coeff_sum, coeff_C_mul, coeff_C_mul_X3]
          refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun l _ => ?_
          rw [Finset.sum_eq_zero fun j₁ _ => Finset.sum_eq_zero fun j₂ _ =>
            Finset.sum_eq_zero fun j₃ _ => by
              split_ifs with h
              · exfalso
                have h1 := congrFun (congrArg DFunLike.coe h) (Sum.inl i)
                simp at h1
                exact hne h1.symm
              · rfl, mul_zero]
        have h2 : (cpDist (M_A := M_A) C3 τ).coeff d = 0 := by
          unfold cpDist; simp only [coeff_sum, coeff_C_mul, coeff_C_mul_X3]
          refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun l _ =>
            Finset.sum_eq_zero fun s _ => ?_
          rw [Finset.sum_eq_zero fun j₁ _ => Finset.sum_eq_zero fun j₂ _ =>
            Finset.sum_eq_zero fun j₃ _ => by
              split_ifs with h
              · exfalso
                have h1 := congrFun (congrArg DFunLike.coe h) (Sum.inl i)
                simp at h1
                exact hne h1.symm
              · rfl, mul_zero]
        rw [h1, h2, add_zero, Int.zero_ediv, map_zero] at h0
        exact h0 rfl
      have htot := deg_eq_sum_inl_inr d
      rw [Finset.sum_eq_zero fun i _ => hinl0 i, zero_add] at htot
      omega
    have hx0_eval : evalModS p x₀ G = 0 := by
      change eval x₀ (map (Int.castRingHom (ZMod p)) G) = 0
      simp only [hsplit, map_add, hlin0, zero_add]
      have hxrow_ev : eval x₀ (map (Int.castRingHom (ZMod p)) (cpXRow β')) = 0 := by
        unfold cpXRow
        simp only [map_sum, map_mul, map_C, map_X, eval_X]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ =>
          Finset.sum_eq_zero fun j _ => ?_
        simp [x₀]
      have hpair_ev : eval x₀ (map (Int.castRingHom (ZMod p)) (cpPair hq γ')) = 0 :=
        eval_inl_single_eq_zero_of_only_inr (fun d hd => by
          by_contra hall; push Not at hall
          have h := hpair_inr d hd
          rw [Finset.sum_eq_zero fun b _ => hall b] at h; omega) i₀
      have hcub_ev : eval x₀ (map (Int.castRingHom (ZMod p)) Pcub) = 0 :=
        eval_inl_single_eq_zero_of_only_inr (fun d hd => by
          by_contra hall; push Not at hall
          have h := hcub_inr d hd
          rw [Finset.sum_eq_zero fun b _ => hall b] at h; omega) i₀
      rw [hxrow_ev, hpair_ev, hcub_ev, add_zero, add_zero]
    have hx0_der : evalModS p x₀ (pderiv (Sum.inr (r₀, j₀)) G) = (β' i₀ r₀ j₀ : ZMod p) := by
      change eval x₀ (map (Int.castRingHom (ZMod p)) (pderiv (Sum.inr (r₀, j₀)) G)) = _
      rw [← pderiv_map]
      simp only [hsplit, map_add, hlin0, zero_add]
      rw [eval_pderiv_inl_single_eq_zero_of_two_inr hpair_inr i₀ (r₀, j₀),
        eval_pderiv_inl_single_eq_zero_of_two_inr hcub_inr i₀ (r₀, j₀), add_zero, add_zero]
      unfold cpXRow
      simp only [map_sum, map_mul, map_C, map_X, pderiv_mul, pderiv_C,
        pderiv_X_of_ne (Sum.inl_ne_inr), mul_zero, zero_mul, zero_add]
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single r₀]
        · rw [Finset.sum_eq_single j₀]
          · rw [pderiv_X_self]
            simp [x₀]
          · intro j _ hj
            rw [pderiv_X_of_ne (fun h => hj (Prod.mk.inj (Sum.inr.inj h)).2)]
            simp
          · exact fun h => absurd (Finset.mem_univ _) h
        · intro r _ hr
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [pderiv_X_of_ne (fun h => hr (Prod.mk.inj (Sum.inr.inj h)).1)]
          simp
        · exact fun h => absurd (Finset.mem_univ _) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun j _ => ?_
        simp [x₀, hi]
      · exact fun h => absurd (Finset.mem_univ _) h
    refine ⟨x₀, Sum.inr (r₀, j₀), hx0_eval, ?_⟩
    rw [hx0_der]
    exact fun h0 => hβ₀ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
  push Not at hxrow
  have hxrow0 : map (Int.castRingHom (ZMod p)) (cpXRow β') = 0 := by
    unfold cpXRow
    simp only [map_sum, map_mul, map_C]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ =>
      Finset.sum_eq_zero fun j _ => ?_
    have h0 : (Int.castRingHom (ZMod p)) (β' i r j) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hxrow i r j)
    rw [h0, map_zero, zero_mul, zero_mul]
  -- Case 3: pair part survives mod p
  by_cases hpair : ∃ (k : Fin q) (j₁ j₂ : Fin N_V), ¬ (p : ℤ) ∣ γ' k j₁ j₂
  · obtain ⟨k₀, j₁, j₂, hγ₀⟩ := hpair
    let r₀ : Fin m := ⟨2 * k₀.val, by omega⟩
    let l₀ : Fin m := ⟨2 * k₀.val + 1, by omega⟩
    have hrl : r₀ ≠ l₀ := fun h => by have := congrArg Fin.val h; dsimp [r₀, l₀] at this; omega
    let pt : (Fin N_V → ZMod p) → (Fin M_A ⊕ (Fin m × Fin N_V) → ZMod p) :=
      fun u => Sum.elim (fun _ => 0) fun b => if b.1 = l₀ then u b.2 else 0
    have hpt_zero : ∀ u : Fin N_V → ZMod p, evalModS p (pt u) G = 0 := fun u => by
      change eval (pt u) (map (Int.castRingHom (ZMod p)) G) = 0
      simp only [hsplit, map_add, hlin0, hxrow0, zero_add]
      have hp0 : eval (pt u) (map (Int.castRingHom (ZMod p)) (cpPair hq γ')) = 0 := by
        unfold cpPair
        simp only [map_sum, map_mul, map_C, map_X, eval_X]
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun a₁ _ =>
          Finset.sum_eq_zero fun a₂ _ => ?_
        have hne : (⟨2 * k.val, by omega⟩ : Fin m) ≠ l₀ := fun h => by
          have := congrArg Fin.val h; dsimp [l₀] at this; omega
        simp [pt, hne]
      have hc0 : eval (pt u) (map (Int.castRingHom (ZMod p)) Pcub) = 0 :=
        eval_block_single_eq_zero_cubic (p := p) μ hμ C3 hC3 τ a l₀ (pt u) fun s hs => by
          cases s with
          | inl i => rfl
          | inr b =>
            have hne : b.1 ≠ l₀ := fun h => hs b.2 (by rw [← h])
            simp [pt, hne]
      rw [hp0, hc0, add_zero]
    have hpair_der : ∀ (a₀ : Fin N_V) (u : Fin N_V → ZMod p),
        eval (pt u) (pderiv (Sum.inr (r₀, a₀)) (map (Int.castRingHom (ZMod p)) (cpPair hq γ'))) =
          ∑ b₂ : Fin N_V, (γ' k₀ a₀ b₂ : ZMod p) * u b₂ := fun a₀ u => by
      unfold cpPair
      simp only [map_sum, map_mul, map_C, map_X, pderiv_mul, pderiv_C]
      rw [Finset.sum_eq_single k₀]
      · rw [Finset.sum_eq_single a₀]
        · refine Finset.sum_congr rfl fun b₂ _ => ?_
          have hne2 : (Sum.inr (⟨2 * k₀.val + 1, by omega⟩, b₂) :
              Fin M_A ⊕ (Fin m × Fin N_V)) ≠ Sum.inr (r₀, a₀) := fun h =>
            hrl (Prod.mk.inj (Sum.inr.inj h)).1.symm
          rw [pderiv_X_self, pderiv_X_of_ne hne2]
          dsimp only [pt, l₀]
          simp
        · intro a₁ _ ha₁
          refine Finset.sum_eq_zero fun b₂ _ => ?_
          have hne1 : (Sum.inr (⟨2 * k₀.val, by omega⟩, a₁) :
              Fin M_A ⊕ (Fin m × Fin N_V)) ≠ Sum.inr (r₀, a₀) := fun h =>
            ha₁ (Prod.mk.inj (Sum.inr.inj h)).2
          have hne2 : (Sum.inr (⟨2 * k₀.val + 1, by omega⟩, b₂) :
              Fin M_A ⊕ (Fin m × Fin N_V)) ≠ Sum.inr (r₀, a₀) := fun h =>
            hrl (Prod.mk.inj (Sum.inr.inj h)).1.symm
          rw [pderiv_X_of_ne hne1, pderiv_X_of_ne hne2]
          simp
        · exact fun h => absurd (Finset.mem_univ _) h
      · intro k _ hk
        refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun b₂ _ => ?_
        have hne1 : (Sum.inr (⟨2 * k.val, by omega⟩, a₁) :
            Fin M_A ⊕ (Fin m × Fin N_V)) ≠ Sum.inr (r₀, a₀) := fun h => by
          have h1 := congrArg Fin.val (Prod.mk.inj (Sum.inr.inj h)).1
          dsimp [r₀] at h1
          exact hk (Fin.ext (by omega))
        have hne2 : (Sum.inr (⟨2 * k.val + 1, by omega⟩, b₂) :
            Fin M_A ⊕ (Fin m × Fin N_V)) ≠ Sum.inr (r₀, a₀) := fun h => by
          have h1 := congrArg Fin.val (Prod.mk.inj (Sum.inr.inj h)).1
          dsimp [r₀] at h1
          omega
        rw [pderiv_X_of_ne hne1, pderiv_X_of_ne hne2]
        simp
      · exact fun h => absurd (Finset.mem_univ _) h
    have hG_der : ∀ (a₀ : Fin N_V) (u : Fin N_V → ZMod p),
        evalModS p (pt u) (pderiv (Sum.inr (r₀, a₀)) G) =
          (∑ b₂ : Fin N_V, (γ' k₀ a₀ b₂ : ZMod p) * u b₂) +
            eval (pt u) (pderiv (Sum.inr (r₀, a₀)) (map (Int.castRingHom (ZMod p)) Pcub)) := by
      intro a₀ u
      change eval (pt u) (map (Int.castRingHom (ZMod p)) (pderiv (Sum.inr (r₀, a₀)) G)) = _
      rw [← pderiv_map]
      simp only [hsplit, map_add, hlin0, hxrow0, zero_add]
      rw [hpair_der]
    by_cases hp2 : p = 2
    · obtain ⟨a₀, b₀, c₀, hbc, hτ2⟩ := h2 hp2
      have hμ_dvd : (p : ℤ) ^ a ∣ μ r₀ l₀ := by
        have hcd := hdvd (Finsupp.single (Sum.inr (r₀, a₀)) 1 +
          Finsupp.single (Sum.inr (l₀, b₀)) 1 + Finsupp.single (Sum.inr (l₀, c₀)) 1)
        rw [coeff_centralPairPoly_rep_distinct hq α β γ μ hμ C3 hC3 τ hrl a₀ hbc] at hcd
        have hcop : IsCoprime ((p : ℤ) ^ a) (τ a₀ b₀ c₀ + τ a₀ c₀ b₀) := by
          have hnd : ¬ (p : ℤ) ∣ (τ a₀ b₀ c₀ + τ a₀ c₀ b₀) := by rw [hp2]; exact hτ2
          exact ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hnd).pow_left
        exact hcop.dvd_of_dvd_mul_right hcd
      by_cases hμ2 : (p : ℤ) ∣ (μ r₀ l₀ / (p : ℤ) ^ a)
      · refine ⟨pt (Pi.single j₂ 1), Sum.inr (r₀, j₁), hpt_zero _, ?_⟩
        rw [hG_der, eval_pderiv_block_single_cubic (p := p) μ hμ C3 hC3 τ a hrl hμ_dvd j₁]
        rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hμ2, zero_mul, add_zero]
        have hsum : (∑ b₂ : Fin N_V, (γ' k₀ j₁ b₂ : ZMod p) *
            (Pi.single j₂ (1 : ZMod p) : Fin N_V → ZMod p) b₂) =
            (γ' k₀ j₁ j₂ : ZMod p) := by
          rw [Finset.sum_eq_single j₂]
          · simp
          · intro b₂ _ hb₂; simp [Pi.single_eq_of_ne hb₂]
          · exact fun h => absurd (Finset.mem_univ _) h
        rw [hsum]
        exact fun h0 => hγ₀ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
      · subst hp2
        have hμ1 : ((μ r₀ l₀ / ((2 : ℕ) : ℤ) ^ a : ℤ) : ZMod 2) = 1 := by
          have hne : ((μ r₀ l₀ / ((2 : ℕ) : ℤ) ^ a : ℤ) : ZMod 2) ≠ 0 :=
            fun h0 => hμ2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0)
          generalize ((μ r₀ l₀ / ((2 : ℕ) : ℤ) ^ a : ℤ) : ZMod 2) = z at hne ⊢
          fin_cases z
          · exact absurd rfl hne
          · rfl
        let g : (Fin N_V → ZMod 2) → ZMod 2 := fun u =>
          evalModS 2 (pt u) (pderiv (Sum.inr (r₀, a₀)) G)
        have hg_eq : ∀ u : Fin N_V → ZMod 2, g u =
            (∑ b₂ : Fin N_V, (γ' k₀ a₀ b₂ : ZMod 2) * u b₂) +
              ∑ b₂ : Fin N_V, ∑ b₃ : Fin N_V, (τ a₀ b₂ b₃ : ZMod 2) * u b₂ * u b₃ := fun u => by
          dsimp only [g]
          rw [hG_der, eval_pderiv_block_single_cubic (p := 2) μ hμ C3 hC3 τ a hrl hμ_dvd a₀,
            hμ1, one_mul]
        have hsum3 : g (Pi.single b₀ 1) + g (Pi.single c₀ 1) +
            g (Pi.single b₀ 1 + Pi.single c₀ 1) = ((τ a₀ b₀ c₀ + τ a₀ c₀ b₀ : ℤ) : ZMod 2) := by
          have hlin_add : ∀ u v : Fin N_V → ZMod 2,
              (∑ b₂ : Fin N_V, (γ' k₀ a₀ b₂ : ZMod 2) * (u + v) b₂) =
                (∑ b₂ : Fin N_V, (γ' k₀ a₀ b₂ : ZMod 2) * u b₂) +
                  ∑ b₂ : Fin N_V, (γ' k₀ a₀ b₂ : ZMod 2) * v b₂ := fun u v => by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun b₂ _ => by simp [mul_add]
          have hq_single : ∀ b : Fin N_V,
              (∑ b₂ : Fin N_V, ∑ b₃ : Fin N_V, (τ a₀ b₂ b₃ : ZMod 2) *
                (Pi.single b (1 : ZMod 2) : Fin N_V → ZMod 2) b₂ *
                (Pi.single b (1 : ZMod 2) : Fin N_V → ZMod 2) b₃) =
                (τ a₀ b b : ZMod 2) := fun b => by
            rw [Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single b]
              · simp
              · intro b₃ _ hb₃; simp [hb₃]
              · exact fun h => absurd (Finset.mem_univ _) h
            · intro b₂ _ hb₂
              exact Finset.sum_eq_zero fun b₃ _ => by simp [hb₂]
            · exact fun h => absurd (Finset.mem_univ _) h
          have hq_cross : ∀ b c : Fin N_V,
              (∑ b₂ : Fin N_V, ∑ b₃ : Fin N_V, (τ a₀ b₂ b₃ : ZMod 2) *
                (Pi.single b (1 : ZMod 2) : Fin N_V → ZMod 2) b₂ *
                (Pi.single c (1 : ZMod 2) : Fin N_V → ZMod 2) b₃) =
                (τ a₀ b c : ZMod 2) := fun b c => by
            rw [Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single c]
              · simp
              · intro b₃ _ hb₃; simp [hb₃]
              · exact fun h => absurd (Finset.mem_univ _) h
            · intro b₂ _ hb₂
              exact Finset.sum_eq_zero fun b₃ _ => by simp [hb₂]
            · exact fun h => absurd (Finset.mem_univ _) h
          have hq_add : (∑ b₂ : Fin N_V, ∑ b₃ : Fin N_V, (τ a₀ b₂ b₃ : ZMod 2) *
              (Pi.single b₀ (1 : ZMod 2) + Pi.single c₀ (1 : ZMod 2) : Fin N_V → ZMod 2) b₂ *
              (Pi.single b₀ (1 : ZMod 2) + Pi.single c₀ (1 : ZMod 2) : Fin N_V → ZMod 2) b₃) =
              (τ a₀ b₀ b₀ : ZMod 2) + (τ a₀ b₀ c₀ : ZMod 2) +
                (τ a₀ c₀ b₀ : ZMod 2) + (τ a₀ c₀ c₀ : ZMod 2) := by
            have hexp : ∀ b₂ b₃ : Fin N_V,
                (τ a₀ b₂ b₃ : ZMod 2) *
                    (Pi.single b₀ (1 : ZMod 2) + Pi.single c₀ (1 : ZMod 2) : Fin N_V → ZMod 2) b₂ *
                    (Pi.single b₀ (1 : ZMod 2) + Pi.single c₀ (1 : ZMod 2) : Fin N_V → ZMod 2) b₃ =
                  (τ a₀ b₂ b₃ : ZMod 2) * (Pi.single b₀ (1 : ZMod 2) : Fin N_V → ZMod 2) b₂ *
                      (Pi.single b₀ (1 : ZMod 2) : Fin N_V → ZMod 2) b₃ +
                    (τ a₀ b₂ b₃ : ZMod 2) * (Pi.single b₀ (1 : ZMod 2) : Fin N_V → ZMod 2) b₂ *
                      (Pi.single c₀ (1 : ZMod 2) : Fin N_V → ZMod 2) b₃ +
                    (τ a₀ b₂ b₃ : ZMod 2) * (Pi.single c₀ (1 : ZMod 2) : Fin N_V → ZMod 2) b₂ *
                      (Pi.single b₀ (1 : ZMod 2) : Fin N_V → ZMod 2) b₃ +
                    (τ a₀ b₂ b₃ : ZMod 2) * (Pi.single c₀ (1 : ZMod 2) : Fin N_V → ZMod 2) b₂ *
                      (Pi.single c₀ (1 : ZMod 2) : Fin N_V → ZMod 2) b₃ := fun b₂ b₃ => by
              simp only [Pi.add_apply]; ring
            simp only [hexp, Finset.sum_add_distrib, hq_single, hq_cross]
          rw [hg_eq, hg_eq, hg_eq, hlin_add, hq_single, hq_single, hq_add]
          have h2z : ∀ x : ZMod 2, x + x = 0 := fun x => by fin_cases x <;> rfl
          push_cast
          set A₁ := ∑ b₂ : Fin N_V, (γ' k₀ a₀ b₂ : ZMod 2) *
            (Pi.single b₀ (1 : ZMod 2) : Fin N_V → ZMod 2) b₂
          set A₂ := ∑ b₂ : Fin N_V, (γ' k₀ a₀ b₂ : ZMod 2) *
            (Pi.single c₀ (1 : ZMod 2) : Fin N_V → ZMod 2) b₂
          set T₁ : ZMod 2 := (τ a₀ b₀ b₀ : ZMod 2)
          set T₂ : ZMod 2 := (τ a₀ c₀ c₀ : ZMod 2)
          calc (A₁ + T₁) + (A₂ + T₂) + (A₁ + A₂ + (T₁ + (τ a₀ b₀ c₀ : ZMod 2) +
                (τ a₀ c₀ b₀ : ZMod 2) + T₂))
              = (A₁ + A₁) + (A₂ + A₂) + (T₁ + T₁) + (T₂ + T₂) +
                  ((τ a₀ b₀ c₀ : ZMod 2) + (τ a₀ c₀ b₀ : ZMod 2)) := by ring
            _ = (τ a₀ b₀ c₀ : ZMod 2) + (τ a₀ c₀ b₀ : ZMod 2) := by
                rw [h2z A₁, h2z A₂, h2z T₁, h2z T₂]; simp
        have hnz : g (Pi.single b₀ 1) + g (Pi.single c₀ 1) +
            g (Pi.single b₀ 1 + Pi.single c₀ 1) ≠ 0 := by
          rw [hsum3]
          exact fun h0 => hτ2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0)
        by_cases hgb : g (Pi.single b₀ 1) ≠ 0
        · exact ⟨pt (Pi.single b₀ 1), Sum.inr (r₀, a₀), hpt_zero _, hgb⟩
        · by_cases hgc : g (Pi.single c₀ 1) ≠ 0
          · exact ⟨pt (Pi.single c₀ 1), Sum.inr (r₀, a₀), hpt_zero _, hgc⟩
          · push Not at hgb hgc
            rw [hgb, hgc, add_zero, zero_add] at hnz
            exact ⟨pt (Pi.single b₀ 1 + Pi.single c₀ 1), Sum.inr (r₀, a₀), hpt_zero _, hnz⟩
    · -- p odd: negate u
      let u : Fin N_V → ZMod p := Pi.single j₂ 1
      have hneg_pt : pt (-u) = -pt u := by
        funext s
        cases s with
        | inl i => simp [pt]
        | inr b =>
          by_cases hb : b.1 = l₀ <;> simp [pt, hb]
      have hB : (∑ b₂ : Fin N_V, (γ' k₀ j₁ b₂ : ZMod p) * u b₂) = (γ' k₀ j₁ j₂ : ZMod p) := by
        rw [Finset.sum_eq_single j₂]
        · simp [u]
        · intro b₂ _ hb₂; simp [u, Pi.single_eq_of_ne hb₂]
        · exact fun h => absurd (Finset.mem_univ _) h
      have hBneg : (∑ b₂ : Fin N_V, (γ' k₀ j₁ b₂ : ZMod p) * (-u) b₂) =
          -(γ' k₀ j₁ j₂ : ZMod p) := by
        have h1 : (∑ b₂ : Fin N_V, (γ' k₀ j₁ b₂ : ZMod p) * (-u) b₂) =
            -(∑ b₂ : Fin N_V, (γ' k₀ j₁ b₂ : ZMod p) * u b₂) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun b₂ _ => by simp
        rw [h1, hB]
      have hRneg : eval (pt (-u))
          (pderiv (Sum.inr (r₀, j₁)) (map (Int.castRingHom (ZMod p)) Pcub)) =
          eval (pt u) (pderiv (Sum.inr (r₀, j₁)) (map (Int.castRingHom (ZMod p)) Pcub)) := by
        rw [hneg_pt]
        exact eval_neg_of_isHomogeneous_two
          (isHomogeneous_pderiv (n := 2) (isHomogeneous_map _ hcub_hom) _) (pt u)
      by_cases hpos : evalModS p (pt u) (pderiv (Sum.inr (r₀, j₁)) G) ≠ 0
      · exact ⟨pt u, Sum.inr (r₀, j₁), hpt_zero u, hpos⟩
      · refine ⟨pt (-u), Sum.inr (r₀, j₁), hpt_zero (-u), fun hneg => ?_⟩
        push Not at hpos
        rw [hG_der, hB] at hpos
        rw [hG_der, hBneg, hRneg] at hneg
        have h2B : (2 : ZMod p) * (γ' k₀ j₁ j₂ : ZMod p) = 0 := by
          linear_combination hpos - hneg
        have h2ne : (2 : ZMod p) ≠ 0 := by
          intro h0
          have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
          have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hd
          have hge := hp.two_le
          omega
        exact hγ₀ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
          ((mul_eq_zero.mp h2B).resolve_left h2ne))
  push Not at hpair
  have hpair0 : map (Int.castRingHom (ZMod p)) (cpPair (M_A := M_A) hq γ') = 0 := by
    unfold cpPair
    simp only [map_sum, map_mul, map_C]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j₁ _ =>
      Finset.sum_eq_zero fun j₂ _ => ?_
    have h0 : (Int.castRingHom (ZMod p)) (γ' k j₁ j₂) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hpair k j₁ j₂)
    rw [h0, map_zero, zero_mul, zero_mul]
  -- Case 4: only the homogeneous cubic survives mod p
  have hGbar_eq : map (Int.castRingHom (ZMod p)) G = map (Int.castRingHom (ZMod p)) Pcub := by
    rw [hsplit, map_add, map_add, map_add, hlin0, hxrow0, hpair0, zero_add, zero_add, zero_add]
  by_contra hnosm
  push Not at hnosm
  let e : (Fin M_A ⊕ (Fin m × Fin N_V)) ≃ Fin (Fintype.card (Fin M_A ⊕ (Fin m × Fin N_V))) :=
    Fintype.equivFin _
  set N := Fintype.card (Fin M_A ⊕ (Fin m × Fin N_V))
  let C' : MvPolynomial (Fin N) ℤ := rename e Pcub
  have hC'_hom : C'.IsHomogeneous 3 := isHomogeneous_rename e hcub_hom
  have hCbar_hom : (map (Int.castRingHom (ZMod p)) C').IsHomogeneous 3 :=
    isHomogeneous_map _ hC'_hom
  have hsing : ∀ y : Fin N → ZMod p, eval y (map (Int.castRingHom (ZMod p)) C') = 0 →
      ∀ k : Fin N, eval y (pderiv k (map (Int.castRingHom (ZMod p)) C')) = 0 := by
    intro y hy k
    have hev : evalModS p (y ∘ e) G = 0 := by
      change eval (y ∘ e) (map (Int.castRingHom (ZMod p)) G) = 0
      rw [hGbar_eq]
      have h1 : map (Int.castRingHom (ZMod p)) C' =
          rename e (map (Int.castRingHom (ZMod p)) Pcub) :=
        MvPolynomial.map_rename _ e Pcub
      rw [h1, eval_rename] at hy
      exact hy
    have hder := hnosm (y ∘ e) (e.symm k) hev
    change eval (y ∘ e) (map (Int.castRingHom (ZMod p)) (pderiv (e.symm k) G)) = 0 at hder
    rw [← pderiv_map, hGbar_eq] at hder
    have h1 : map (Int.castRingHom (ZMod p)) C' =
        rename e (map (Int.castRingHom (ZMod p)) Pcub) :=
      MvPolynomial.map_rename _ e Pcub
    have h2 : pderiv k (rename e (map (Int.castRingHom (ZMod p)) Pcub)) =
        rename e (pderiv (e.symm k) (map (Int.castRingHom (ZMod p)) Pcub)) := by
      have hk := pderiv_rename e.injective (e.symm k) (map (Int.castRingHom (ZMod p)) Pcub)
      rwa [Equiv.apply_symm_apply] at hk
    rw [h1, h2, eval_rename]
    exact hder
  have haxes : ∀ j : Fin N, eval (Pi.single j (1 : ZMod p))
      (map (Int.castRingHom (ZMod p)) C') = 0 := fun j => by
    have h1 : map (Int.castRingHom (ZMod p)) C' =
        rename e (map (Int.castRingHom (ZMod p)) Pcub) :=
      MvPolynomial.map_rename _ e Pcub
    rw [h1, eval_rename]
    have hcomp : Pi.single j (1 : ZMod p) ∘ e = Pi.single (e.symm j) (1 : ZMod p) := by
      funext s
      by_cases hs : s = e.symm j
      · subst hs; simp
      · have hne : e s ≠ j := fun h => hs (by rw [← h, Equiv.symm_apply_apply])
        simp [Function.comp_apply, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hs]
    rw [hcomp]
    cases h : e.symm j with
    | inl i =>
      refine eval_inl_single_eq_zero_of_only_inr (fun d hd => ?_) i
      have hdeg3 : d.degree = 3 := by
        by_contra hne
        exact (mem_support_iff.mp hd) ((isHomogeneous_map _ hcub_hom).coeff_eq_zero hne)
      have hinl0 : ∀ i' : Fin M_A, d (Sum.inl i') = 0 := by
        intro i'; by_contra hne
        have h0 := mem_support_iff.mp hd
        rw [coeff_map, coeff_divPolyPow, poly_coeff_add] at h0
        have ha : (cpRep (M_A := M_A) μ τ).coeff d = 0 := by
          unfold cpRep; simp only [coeff_sum, coeff_C_mul, coeff_C_mul_X3]
          refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun l _ => ?_
          rw [Finset.sum_eq_zero fun j₁ _ => Finset.sum_eq_zero fun j₂ _ =>
            Finset.sum_eq_zero fun j₃ _ => by
              split_ifs with h'
              · exfalso
                have h2 := congrFun (congrArg DFunLike.coe h') (Sum.inl i')
                simp at h2; exact hne h2.symm
              · rfl, mul_zero]
        have hb : (cpDist (M_A := M_A) C3 τ).coeff d = 0 := by
          unfold cpDist; simp only [coeff_sum, coeff_C_mul, coeff_C_mul_X3]
          refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun l _ =>
            Finset.sum_eq_zero fun s _ => ?_
          rw [Finset.sum_eq_zero fun j₁ _ => Finset.sum_eq_zero fun j₂ _ =>
            Finset.sum_eq_zero fun j₃ _ => by
              split_ifs with h'
              · exfalso
                have h2 := congrFun (congrArg DFunLike.coe h') (Sum.inl i')
                simp at h2; exact hne h2.symm
              · rfl, mul_zero]
        rw [ha, hb, add_zero, Int.zero_ediv, map_zero] at h0
        exact h0 rfl
      by_contra hall; push Not at hall
      have htot := deg_eq_sum_inl_inr d
      rw [Finset.sum_eq_zero fun i' _ => hinl0 i', Finset.sum_eq_zero fun b _ => hall b] at htot
      omega
    | inr b =>
      refine eval_block_single_eq_zero_cubic (p := p) μ hμ C3 hC3 τ a b.1
        (Pi.single (Sum.inr b) (1 : ZMod p)) fun s hs => ?_
      have hne : s ≠ Sum.inr b := hs b.2
      simp [hne]
  let Z := zeroSubspace (map (Int.castRingHom (ZMod p)) C') hCbar_hom hsing
  have hZall : ∀ y : Fin N → ZMod p, evalMod p y C' = 0 := fun y => by
    have hy : y = ∑ j : Fin N, y j • Pi.single j (1 : ZMod p) := by
      funext k
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne (Ne.symm hj)]
      · exact fun h => absurd (Finset.mem_univ _) h
    have hmem : y ∈ Z := by
      rw [hy]
      exact Submodule.sum_mem Z fun j _ =>
        Submodule.smul_mem Z (y j) (mem_zeroSubspace.mpr (haxes j))
    exact mem_zeroSubspace.mp hmem
  have hall_dvd : ∀ d : Fin N →₀ ℕ, (p : ℤ) ∣ C'.coeff d := fun d =>
    coeff_dvd_of_singular_subspace (d := N) hC'_hom (fun y _ => hZall y)
      (fun y _ k => by
        change eval y (map (Int.castRingHom (ZMod p)) (pderiv k C')) = 0
        rw [← pderiv_map]
        exact hsing y (hZall y) k)
      (fun j _ => j.isLt)
  obtain ⟨d, hd⟩ := hndvd
  have hPcub_dvd : (p : ℤ) ∣ Pcub.coeff d := by
    have h1 := hall_dvd (Finsupp.mapDomain e d)
    have h2 : C'.coeff (Finsupp.mapDomain e d) = Pcub.coeff d :=
      MvPolynomial.coeff_rename_mapDomain e e.injective Pcub d
    rwa [h2] at h1
  have hG_coeff : (G.coeff d : ZMod p) = (Pcub.coeff d : ZMod p) := by
    change (map (Int.castRingHom (ZMod p)) G).coeff d =
      (map (Int.castRingHom (ZMod p)) Pcub).coeff d
    rw [hGbar_eq]
  exact hd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    (hG_coeff.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hPcub_dvd)))

/-- **Section 18.1 zero density for `m_W ≥ 4`.** For `d ≥ 1` and `m_W ≥ 4`, the equation
`centralPairPoly = 0 mod p ^ d` has zero density at least `p ^ (-(d + m_W))`. -/
theorem card_zeros_centralPair_ge (hq : 2 * q ≤ m)
    (α : Fin M_A → ℤ) (β : Fin M_A → Fin m → Fin N_V → ℤ) (γ : Fin q → Fin N_V → Fin N_V → ℤ)
    (μ : Fin m → Fin m → ℤ) (hμ : ∀ r, μ r r = 0)
    (C3 : Fin m → Fin m → Fin m → ℤ) (hC3 : ∀ r l s, r = l ∨ l = s ∨ r = s → C3 r l s = 0)
    (τ : Fin N_V → Fin N_V → Fin N_V → ℤ)
    (h2 : p = 2 → ∃ a₀ b₀ c₀ : Fin N_V, b₀ ≠ c₀ ∧ ¬ (2 : ℤ) ∣ (τ a₀ b₀ c₀ + τ a₀ c₀ b₀))
    {d m_W : ℕ} (hmW : 4 ≤ m_W) :
    (p ^ d) ^ Fintype.card (Fin M_A ⊕ (Fin m × Fin N_V)) ≤ p ^ (d + m_W) *
      (Finset.univ.filter fun z : Fin M_A ⊕ (Fin m × Fin N_V) → ZMod (p ^ d) =>
        evalModS (p ^ d) z (centralPairPoly hq α β γ μ C3 τ) = 0).card := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ d) := ⟨pow_ne_zero d hp.ne_zero⟩
  set F := centralPairPoly hq α β γ μ C3 τ
  let e : (Fin M_A ⊕ (Fin m × Fin N_V)) ≃ Fin (Fintype.card (Fin M_A ⊕ (Fin m × Fin N_V))) :=
    Fintype.equivFin _
  set N := Fintype.card (Fin M_A ⊕ (Fin m × Fin N_V))
  let F' : MvPolynomial (Fin N) ℤ := rename e F
  have hbij : (Finset.univ.filter fun z : Fin N → ZMod (p ^ d) => evalMod (p ^ d) z F' = 0).card =
      (Finset.univ.filter fun z : Fin M_A ⊕ (Fin m × Fin N_V) → ZMod (p ^ d) =>
        evalModS (p ^ d) z F = 0).card := by
    refine Finset.card_bij (fun y _ => y ∘ e) (fun y hy => ?_)
      (fun y₁ _ y₂ _ heq => funext fun i => by simpa using congrFun heq (e.symm i))
      (fun x hx => ⟨x ∘ e.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        funext fun s => by simp⟩)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h1 := (Finset.mem_filter.mp hy).2
      change eval y (map (Int.castRingHom (ZMod (p ^ d))) (rename e F)) = 0 at h1
      rwa [MvPolynomial.map_rename, eval_rename] at h1
    · change eval (x ∘ e.symm) (map (Int.castRingHom (ZMod (p ^ d))) (rename e F)) = 0
      rw [MvPolynomial.map_rename, eval_rename]
      have hcomp : (x ∘ e.symm) ∘ e = x := funext fun s => by simp
      rw [hcomp]
      exact (Finset.mem_filter.mp hx).2
  rw [← hbij]
  rcases exists_max_pow_dvd p d F with hall | ⟨a, ha, hdvd, m₀, hm₀⟩
  · have hall0 : ∀ z : Fin N → ZMod (p ^ d), evalMod (p ^ d) z F' = 0 := fun z => by
      have hmap : map (Int.castRingHom (ZMod (p ^ d))) F' = 0 := by
        ext m'
        rw [coeff_map, AddMonoidAlgebra.coeff_zero]
        have h1 : F'.coeff m' = F.coeff (Finsupp.mapDomain e.symm m') := by
          have h2 := MvPolynomial.coeff_rename_mapDomain e e.injective F
            (Finsupp.mapDomain e.symm m')
          rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id] at h2
          exact h2
        rw [h1]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ d)).mpr (by
          simpa only [Nat.cast_pow] using hall (Finsupp.mapDomain e.symm m'))
      change eval z (map (Int.castRingHom (ZMod (p ^ d))) F') = 0
      rw [hmap, map_zero]
    rw [Finset.filter_true_of_mem (fun z _ => hall0 z), Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
    exact Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)
  · obtain ⟨x₀, j₀, h0, hder⟩ := exists_smooth_zero_centralPair hq α β γ μ hμ C3 hC3 τ h2 hdvd
      ⟨m₀, hm₀⟩
    have hdvd' : ∀ m', (p : ℤ) ^ a ∣ F'.coeff m' := fun m' => by
      have h2 := MvPolynomial.coeff_rename_mapDomain e e.injective F (Finsupp.mapDomain e.symm m')
      rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id] at h2
      rw [h2]
      exact hdvd _
    have hdiv_eq : divPolyPow p a F' = rename e (divPolyPow p a F) := by
      ext m'
      rw [coeff_divPolyPow]
      have h1 := MvPolynomial.coeff_rename_mapDomain e e.injective F (Finsupp.mapDomain e.symm m')
      have h2 := MvPolynomial.coeff_rename_mapDomain e e.injective (divPolyPow p a F)
        (Finsupp.mapDomain e.symm m')
      rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id] at h1 h2
      rw [h1, h2, coeff_divPolyPow]
    have hdeg' : (divPolyPow p a F').totalDegree ≤ 3 :=
      (totalDegree_divPolyPow_le p a F').trans
        ((totalDegree_rename_le e F).trans (totalDegree_centralPairPoly_le hq α β γ μ C3 τ))
    have h0' : evalMod p (x₀ ∘ e.symm) (divPolyPow p a F') = 0 := by
      change eval (x₀ ∘ e.symm) (map (Int.castRingHom (ZMod p)) (divPolyPow p a F')) = 0
      rw [hdiv_eq, MvPolynomial.map_rename, eval_rename]
      have hcomp : (x₀ ∘ e.symm) ∘ e = x₀ := funext fun s => by simp
      rw [hcomp]
      exact h0
    have hder' : evalMod p (x₀ ∘ e.symm) (pderiv (e j₀) (divPolyPow p a F')) ≠ 0 := by
      change eval (x₀ ∘ e.symm) (map (Int.castRingHom (ZMod p))
        (pderiv (e j₀) (divPolyPow p a F'))) ≠ 0
      rw [← pderiv_map, hdiv_eq, MvPolynomial.map_rename, pderiv_rename e.injective, eval_rename]
      have hcomp : (x₀ ∘ e.symm) ∘ e = x₀ := funext fun s => by simp
      rw [hcomp, pderiv_map]
      exact hder
    have hsm := card_zeros_of_smooth_zero_ge (by omega : 1 ≤ d - a) (divPolyPow p a F') hdeg'
      h0' hder'
    have hpull := card_zeros_of_div_ge ha.le F' hdvd' hsm
    refine hpull.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos (by omega)))

end SmoothZero

/-! ### 3. Section 18.2: small `m_W = 3, d = 2, ℓ = 1` density -/

section SmallSmooth

variable {p M_A m L q : ℕ} [Fact p.Prime]

private def smallSplitEquiv (M_A m L : ℕ) :
    (Fin M_A ⊕ (Fin m × Fin (L + 1))) ≃ Fin m ⊕ (Fin M_A ⊕ (Fin m × Fin L)) where
  toFun
    | Sum.inl i => Sum.inr (Sum.inl i)
    | Sum.inr (r, j) => Fin.cases (Sum.inl r) (fun j' => Sum.inr (Sum.inr (r, j'))) j
  invFun
    | Sum.inl r => Sum.inr (r, 0)
    | Sum.inr (Sum.inl i) => Sum.inl i
    | Sum.inr (Sum.inr (r, j')) => Sum.inr (r, j'.succ)
  left_inv x := by
    rcases x with i | ⟨r, j⟩
    · rfl
    · refine Fin.cases ?_ (fun j' => ?_) j <;> rfl
  right_inv x := by
    rcases x with r | (i | ⟨r, j'⟩) <;> rfl

private theorem sum_fin_succ3_single_nz {A : Type*} [AddCommMonoid A]
    (f : Fin (L + 1) → Fin (L + 1) → Fin (L + 1) → A)
    (hf : ∀ j₁ j₂ j₃ : Fin (L + 1),
      (if j₁ = 0 then 0 else 1) + (if j₂ = 0 then 0 else 1) +
        (if j₃ = 0 then 0 else 1) ≠ 1 → f j₁ j₂ j₃ = 0) :
    (∑ j₁ : Fin (L + 1), ∑ j₂ : Fin (L + 1), ∑ j₃ : Fin (L + 1), f j₁ j₂ j₃) =
      ∑ j : Fin L, (f j.succ 0 0 + f 0 j.succ 0 + f 0 0 j.succ) := by
  simp only [Fin.sum_univ_succ]
  have h000 : f 0 0 0 = 0 := hf 0 0 0 (by simp)
  have h011 : ∀ j₂ j₃ : Fin L, f 0 j₂.succ j₃.succ = 0 := fun j₂ j₃ =>
    hf 0 j₂.succ j₃.succ (by simp [Fin.succ_ne_zero])
  have h101 : ∀ j₁ j₃ : Fin L, f j₁.succ 0 j₃.succ = 0 := fun j₁ j₃ =>
    hf j₁.succ 0 j₃.succ (by simp [Fin.succ_ne_zero])
  have h110 : ∀ j₁ j₂ : Fin L, f j₁.succ j₂.succ 0 = 0 := fun j₁ j₂ =>
    hf j₁.succ j₂.succ 0 (by simp [Fin.succ_ne_zero])
  have h111 : ∀ j₁ j₂ j₃ : Fin L, f j₁.succ j₂.succ j₃.succ = 0 := fun j₁ j₂ j₃ =>
    hf j₁.succ j₂.succ j₃.succ (by simp [Fin.succ_ne_zero])
  simp only [h000, h011, h101, h110, h111, Finset.sum_const_zero, zero_add, add_zero,
    Finset.sum_add_distrib]
  abel

private theorem totalDegree_ite_zero {σ R : Type*} [CommSemiring R] [DecidableEq σ]
    (P : Prop) [Decidable P] (f : MvPolynomial σ R) {k : ℕ} (hf : f.totalDegree ≤ k) :
    (if P then f else 0).totalDegree ≤ k := by
  split_ifs
  · exact hf
  · rw [totalDegree_zero]; exact Nat.zero_le k

private theorem totalDegree_C_mul_X_le {σ R : Type*} [CommSemiring R] (c : R) (a : σ) :
    (MvPolynomial.C c * X a).totalDegree ≤ 1 :=
  (isHomogeneous_C_mul_X c a).totalDegree_le

private theorem totalDegree_C_mul_X_mul_X_le {σ R : Type*} [CommSemiring R] (c : R) (a b : σ) :
    (MvPolynomial.C c * X a * X b).totalDegree ≤ 2 :=
  ((isHomogeneous_C_mul_X c a).mul (isHomogeneous_X R b)).totalDegree_le

private def smallSplitMap {N_Y : ℕ} (eY : (Fin M_A ⊕ (Fin m × Fin L)) ≃ Fin N_Y) :
    (Fin M_A ⊕ (Fin m × Fin (L + 1))) ≃ Fin m ⊕ Fin N_Y :=
  (smallSplitEquiv M_A m L).trans (Equiv.sumCongr (Equiv.refl (Fin m)) eY)

private theorem smallSplitMap_inl {N_Y : ℕ} (eY : (Fin M_A ⊕ (Fin m × Fin L)) ≃ Fin N_Y)
    (i : Fin M_A) : smallSplitMap eY (Sum.inl i) = Sum.inr (eY (Sum.inl i)) := rfl

private theorem smallSplitMap_inr_zero {N_Y : ℕ} (eY : (Fin M_A ⊕ (Fin m × Fin L)) ≃ Fin N_Y)
    (r : Fin m) : smallSplitMap eY (Sum.inr (r, 0)) = Sum.inl r := rfl

private theorem smallSplitMap_inr_succ {N_Y : ℕ} (eY : (Fin M_A ⊕ (Fin m × Fin L)) ≃ Fin N_Y)
    (r : Fin m) (j' : Fin L) :
    smallSplitMap eY (Sum.inr (r, j'.succ)) = Sum.inr (eY (Sum.inr (r, j'))) := rfl

private noncomputable def smallLPair (p : ℕ) (hq : 2 * q ≤ m)
    (γ : Fin q → Fin (L + 1) → Fin (L + 1) → ℤ) (b : Fin m) (j' : Fin L) :
    MvPolynomial (Fin m) (ZMod p) :=
  ∑ k : Fin q,
    ((if (⟨2 * k.val, by omega⟩ : Fin m) = b then
        MvPolynomial.C (γ k j'.succ 0 : ZMod p) * X ⟨2 * k.val + 1, by omega⟩ else 0) +
     (if (⟨2 * k.val + 1, by omega⟩ : Fin m) = b then
        MvPolynomial.C (γ k 0 j'.succ : ZMod p) * X ⟨2 * k.val, by omega⟩ else 0))

private noncomputable def smallLRep (p : ℕ) (μ : Fin m → Fin m → ℤ)
    (τ : Fin (L + 1) → Fin (L + 1) → Fin (L + 1) → ℤ) (b : Fin m) (j' : Fin L) :
    MvPolynomial (Fin m) (ZMod p) :=
  ∑ r : Fin m, ∑ l : Fin m, MvPolynomial.C (μ r l : ZMod p) *
    ((if r = b then MvPolynomial.C (τ j'.succ 0 0 : ZMod p) * X l * X l else 0) +
     (if l = b then MvPolynomial.C (τ 0 j'.succ 0 : ZMod p) * X r * X l else 0) +
     (if l = b then MvPolynomial.C (τ 0 0 j'.succ : ZMod p) * X r * X l else 0))

private noncomputable def smallLDist (p : ℕ) (C3 : Fin m → Fin m → Fin m → ℤ)
    (τ : Fin (L + 1) → Fin (L + 1) → Fin (L + 1) → ℤ) (b : Fin m) (j' : Fin L) :
    MvPolynomial (Fin m) (ZMod p) :=
  ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m, MvPolynomial.C (C3 r l s : ZMod p) *
    ((if r = b then MvPolynomial.C (τ j'.succ 0 0 : ZMod p) * X l * X s else 0) +
     (if l = b then MvPolynomial.C (τ 0 j'.succ 0 : ZMod p) * X r * X s else 0) +
     (if s = b then MvPolynomial.C (τ 0 0 j'.succ : ZMod p) * X r * X l else 0))

private noncomputable def smallLRaw (p : ℕ) (hq : 2 * q ≤ m)
    (α : Fin M_A → ℤ) (β : Fin M_A → Fin m → Fin (L + 1) → ℤ)
    (γ : Fin q → Fin (L + 1) → Fin (L + 1) → ℤ)
    (μ : Fin m → Fin m → ℤ) (C3 : Fin m → Fin m → Fin m → ℤ)
    (τ : Fin (L + 1) → Fin (L + 1) → Fin (L + 1) → ℤ) :
    (Fin M_A ⊕ (Fin m × Fin L)) → MvPolynomial (Fin m) (ZMod p)
  | Sum.inl i => MvPolynomial.C (α i : ZMod p) +
      ∑ r : Fin m, MvPolynomial.C (β i r 0 : ZMod p) * X r
  | Sum.inr (b, j') => smallLPair p hq γ b j' + smallLRep p μ τ b j' + smallLDist p C3 τ b j'

private noncomputable def smallQ (p : ℕ) {N_Y : ℕ}
    (eY : (Fin M_A ⊕ (Fin m × Fin L)) ≃ Fin N_Y) (hq : 2 * q ≤ m)
    (γ : Fin q → Fin (L + 1) → Fin (L + 1) → ℤ) : MvPolynomial (Fin N_Y) (ZMod p) :=
  ∑ k : Fin q, ∑ j₁ : Fin L, ∑ j₂ : Fin L,
    MvPolynomial.C (γ k j₁.succ j₂.succ : ZMod p) *
      X (eY (Sum.inr (⟨2 * k.val, by omega⟩, j₁))) *
      X (eY (Sum.inr (⟨2 * k.val + 1, by omega⟩, j₂)))

omit [Fact p.Prime] in
private theorem smallLRaw_totalDegree_le (hq : 2 * q ≤ m)
    (α : Fin M_A → ℤ) (β : Fin M_A → Fin m → Fin (L + 1) → ℤ)
    (γ : Fin q → Fin (L + 1) → Fin (L + 1) → ℤ)
    (μ : Fin m → Fin m → ℤ) (C3 : Fin m → Fin m → Fin m → ℤ)
    (τ : Fin (L + 1) → Fin (L + 1) → Fin (L + 1) → ℤ)
    (u : Fin M_A ⊕ (Fin m × Fin L)) :
    (smallLRaw p hq α β γ μ C3 τ u).totalDegree ≤ 2 := by
  cases u with
  | inl i =>
    dsimp only [smallLRaw]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_C]; omega
    · exact totalDegree_finsetSum_le fun r _ => (totalDegree_C_mul_X_le _ _).trans (by omega)
  | inr bj =>
    rcases bj with ⟨b, j'⟩
    dsimp only [smallLRaw, smallLPair, smallLRep, smallLDist]
    refine (totalDegree_add _ _).trans
      (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
    · refine totalDegree_finsetSum_le fun k _ => (totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact totalDegree_ite_zero _ _ ((totalDegree_C_mul_X_le _ _).trans (by omega))
      · exact totalDegree_ite_zero _ _ ((totalDegree_C_mul_X_le _ _).trans (by omega))
    · refine totalDegree_finsetSum_le fun r _ => totalDegree_finsetSum_le fun l _ => ?_
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
        (max_le ?_ ?_)) ?_)
      · exact totalDegree_ite_zero _ _ (totalDegree_C_mul_X_mul_X_le _ _ _)
      · exact totalDegree_ite_zero _ _ (totalDegree_C_mul_X_mul_X_le _ _ _)
      · exact totalDegree_ite_zero _ _ (totalDegree_C_mul_X_mul_X_le _ _ _)
    · refine totalDegree_finsetSum_le fun r _ => totalDegree_finsetSum_le fun l _ =>
        totalDegree_finsetSum_le fun s _ => ?_
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
        (max_le ?_ ?_)) ?_)
      · exact totalDegree_ite_zero _ _ (totalDegree_C_mul_X_mul_X_le _ _ _)
      · exact totalDegree_ite_zero _ _ (totalDegree_C_mul_X_mul_X_le _ _ _)
      · exact totalDegree_ite_zero _ _ (totalDegree_C_mul_X_mul_X_le _ _ _)

omit [Fact p.Prime] in
private theorem smallQ_isHomogeneous {N_Y : ℕ}
    (eY : (Fin M_A ⊕ (Fin m × Fin L)) ≃ Fin N_Y) (hq : 2 * q ≤ m)
    (γ : Fin q → Fin (L + 1) → Fin (L + 1) → ℤ) :
    (smallQ p eY hq γ).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun _ _ => IsHomogeneous.sum _ _ _ fun _ _ =>
    IsHomogeneous.sum _ _ _ fun _ _ =>
      (isHomogeneous_C_mul_X _ _).mul (isHomogeneous_X (ZMod p) _)

private theorem smallQ_smooth {N_Y : ℕ}
    (eY : (Fin M_A ⊕ (Fin m × Fin L)) ≃ Fin N_Y) (hq : 2 * q ≤ m)
    (γ : Fin q → Fin (L + 1) → Fin (L + 1) → ℤ) (hQne : smallQ p eY hq γ ≠ 0) :
    ∃ y₁ y₂ : Fin N_Y,
      eval (Pi.single y₂ (1 : ZMod p)) (smallQ p eY hq γ) = 0 ∧
        eval (Pi.single y₂ (1 : ZMod p)) (pderiv y₁ (smallQ p eY hq γ)) ≠ 0 := by
  have hex : ∃ (k : Fin q) (j₁ j₂ : Fin L), (γ k j₁.succ j₂.succ : ZMod p) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hQne
    dsimp only [smallQ]
    exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j₁ _ =>
      Finset.sum_eq_zero fun j₂ _ => by rw [hall k j₁ j₂, map_zero, zero_mul, zero_mul]
  obtain ⟨k₀, j₁₀, j₂₀, hγne⟩ := hex
  let y₁ : Fin N_Y := eY (Sum.inr (⟨2 * k₀.val, by omega⟩, j₁₀))
  let y₂ : Fin N_Y := eY (Sum.inr (⟨2 * k₀.val + 1, by omega⟩, j₂₀))
  refine ⟨y₁, y₂, ?_, ?_⟩
  · dsimp only [smallQ]
    rw [map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun j₁ _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun j₂ _ => ?_
    have hne : eY (Sum.inr (⟨2 * k.val, by omega⟩, j₁)) ≠ y₂ := fun h => by
      have h1 := congrArg Fin.val (Prod.mk.inj (Sum.inr.inj (eY.injective h))).1
      dsimp at h1; omega
    simp [eval_mul, eval_X, Pi.single_eq_of_ne hne]
  · have hderQ : eval (Pi.single y₂ (1 : ZMod p)) (pderiv y₁ (smallQ p eY hq γ)) =
        (γ k₀ j₁₀.succ j₂₀.succ : ZMod p) := by
      dsimp only [smallQ]
      simp only [map_sum, pderiv_mul, pderiv_C]
      rw [Finset.sum_eq_single k₀]
      · rw [Finset.sum_eq_single j₁₀]
        · rw [Finset.sum_eq_single j₂₀]
          · have hne2 : eY (Sum.inr (⟨2 * k₀.val + 1, by omega⟩, j₂₀)) ≠ y₁ := fun h => by
              have h1 := congrArg Fin.val (Prod.mk.inj (Sum.inr.inj (eY.injective h))).1
              dsimp at h1; omega
            rw [pderiv_X_self, pderiv_X_of_ne hne2]
            simp [y₂]
          · intro j₂ _ hj₂
            have hne2 : eY (Sum.inr (⟨2 * k₀.val + 1, by omega⟩, j₂)) ≠ y₁ := fun h => by
              have h1 := congrArg Fin.val (Prod.mk.inj (Sum.inr.inj (eY.injective h))).1
              dsimp at h1; omega
            have hne_y2 : eY (Sum.inr (⟨2 * k₀.val + 1, by omega⟩, j₂)) ≠ y₂ := fun h =>
              hj₂ (Prod.mk.inj (Sum.inr.inj (eY.injective h))).2
            rw [pderiv_X_self, pderiv_X_of_ne hne2]
            simp [Pi.single_eq_of_ne hne_y2]
          · exact fun h => absurd (Finset.mem_univ _) h
        · intro j₁ _ hj₁
          refine Finset.sum_eq_zero fun j₂ _ => ?_
          have hne1 : eY (Sum.inr (⟨2 * k₀.val, by omega⟩, j₁)) ≠ y₁ := fun h =>
            hj₁ (Prod.mk.inj (Sum.inr.inj (eY.injective h))).2
          have hne2 : eY (Sum.inr (⟨2 * k₀.val + 1, by omega⟩, j₂)) ≠ y₁ := fun h => by
            have h1 := congrArg Fin.val (Prod.mk.inj (Sum.inr.inj (eY.injective h))).1
            dsimp at h1; omega
          rw [pderiv_X_of_ne hne1, pderiv_X_of_ne hne2]
          simp
        · exact fun h => absurd (Finset.mem_univ _) h
      · intro k _ hk
        refine Finset.sum_eq_zero fun j₁ _ => Finset.sum_eq_zero fun j₂ _ => ?_
        have hne1 : eY (Sum.inr (⟨2 * k.val, by omega⟩, j₁)) ≠ y₁ := fun h => by
          have h1 := congrArg Fin.val (Prod.mk.inj (Sum.inr.inj (eY.injective h))).1
          dsimp at h1; exact hk (Fin.ext (by omega))
        have hne2 : eY (Sum.inr (⟨2 * k.val + 1, by omega⟩, j₂)) ≠ y₁ := fun h => by
          have h1 := congrArg Fin.val (Prod.mk.inj (Sum.inr.inj (eY.injective h))).1
          dsimp at h1; omega
        rw [pderiv_X_of_ne hne1, pderiv_X_of_ne hne2]
        simp
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [hderQ]
    exact hγne

private theorem small_lin_xrow_eq {N_Y : ℕ}
    (eY : (Fin M_A ⊕ (Fin m × Fin L)) ≃ Fin N_Y)
    (α : Fin M_A → ℤ) (β : Fin M_A → Fin m → Fin (L + 1) → ℤ)
    (hβK : ∀ (i : Fin M_A) (r : Fin m) (j : Fin L), (p : ℤ) ∣ β i r j.succ) :
    rename (smallSplitMap eY) (map (Int.castRingHom (ZMod p)) (cpLin α)) +
      rename (smallSplitMap eY) (map (Int.castRingHom (ZMod p)) (cpXRow β)) =
      ∑ i : Fin M_A, rename Sum.inl (MvPolynomial.C (α i : ZMod p) +
        ∑ r : Fin m, MvPolynomial.C (β i r 0 : ZMod p) * X r) *
          X (Sum.inr (eY (Sum.inl i))) := by
  unfold cpLin cpXRow
  simp only [map_sum, map_mul, map_C, map_X, rename_C, rename_X]
  have hxrow_s : (∑ i : Fin M_A, ∑ r : Fin m, ∑ j : Fin (L + 1),
      MvPolynomial.C ((Int.castRingHom (ZMod p)) (β i r j)) *
        X (smallSplitMap eY (Sum.inl i)) * X (smallSplitMap eY (Sum.inr (r, j)))) =
      ∑ i : Fin M_A, ∑ r : Fin m,
        MvPolynomial.C (β i r 0 : ZMod p) * X (Sum.inl r) *
          X (Sum.inr (eY (Sum.inl i))) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
    rw [Fin.sum_univ_succ]
    have hrest : (∑ j' : Fin L,
        MvPolynomial.C ((Int.castRingHom (ZMod p)) (β i r j'.succ)) *
          X (smallSplitMap eY (Sum.inl i)) * X (smallSplitMap eY (Sum.inr (r, j'.succ)))) = 0 :=
      Finset.sum_eq_zero fun j' _ => by
        have h0 : (Int.castRingHom (ZMod p)) (β i r j'.succ) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hβK i r j')
        rw [h0, map_zero, zero_mul, zero_mul]
    rw [hrest, add_zero, smallSplitMap_inl, smallSplitMap_inr_zero]
    change MvPolynomial.C (β i r 0 : ZMod p) * X (Sum.inr (eY (Sum.inl i))) * X (Sum.inl r) = _
    ring
  rw [hxrow_s, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_add, map_sum, map_mul, rename_C, rename_X, add_mul, Finset.sum_mul,
    smallSplitMap_inl]
  rfl

private theorem small_pair_eq {N_Y : ℕ}
    (eY : (Fin M_A ⊕ (Fin m × Fin L)) ≃ Fin N_Y) (hq : 2 * q ≤ m)
    (γ : Fin q → Fin (L + 1) → Fin (L + 1) → ℤ)
    (hγ0 : ∀ k : Fin q, (p : ℤ) ∣ γ k 0 0) :
    rename (smallSplitMap eY) (map (Int.castRingHom (ZMod p)) (cpPair hq γ)) =
      (∑ b : Fin m, ∑ j' : Fin L,
        rename Sum.inl (smallLPair p hq γ b j') * X (Sum.inr (eY (Sum.inr (b, j'))))) +
      rename Sum.inr (smallQ p eY hq γ) := by
  unfold cpPair
  simp only [map_sum, map_mul, map_C, map_X, rename_C, rename_X]
  have h1 : ∀ k : Fin q,
      (∑ j₁ : Fin (L + 1), ∑ j₂ : Fin (L + 1),
        MvPolynomial.C ((Int.castRingHom (ZMod p)) (γ k j₁ j₂)) *
          X (smallSplitMap eY (Sum.inr (⟨2 * k.val, by omega⟩, j₁))) *
          X (smallSplitMap eY (Sum.inr (⟨2 * k.val + 1, by omega⟩, j₂)))) =
      (∑ j' : Fin L,
        (MvPolynomial.C (γ k j'.succ 0 : ZMod p) * X (Sum.inl ⟨2 * k.val + 1, by omega⟩) *
            X (Sum.inr (eY (Sum.inr (⟨2 * k.val, by omega⟩, j')))) +
         MvPolynomial.C (γ k 0 j'.succ : ZMod p) * X (Sum.inl ⟨2 * k.val, by omega⟩) *
            X (Sum.inr (eY (Sum.inr (⟨2 * k.val + 1, by omega⟩, j')))))) +
      ∑ j₁ : Fin L, ∑ j₂ : Fin L,
        MvPolynomial.C (γ k j₁.succ j₂.succ : ZMod p) *
          X (Sum.inr (eY (Sum.inr (⟨2 * k.val, by omega⟩, j₁)))) *
          X (Sum.inr (eY (Sum.inr (⟨2 * k.val + 1, by omega⟩, j₂)))) := fun k => by
    simp only [Fin.sum_univ_succ, smallSplitMap_inr_zero, smallSplitMap_inr_succ]
    have h00 : (Int.castRingHom (ZMod p)) (γ k 0 0) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hγ0 k)
    rw [h00, map_zero, zero_mul, zero_mul, zero_add, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    have hA : (∑ j₁ : Fin L,
        MvPolynomial.C ((Int.castRingHom (ZMod p)) (γ k j₁.succ 0)) *
          X (Sum.inr (eY (Sum.inr (⟨2 * k.val, by omega⟩, j₁)))) *
          X (Sum.inl (⟨2 * k.val + 1, by omega⟩ : Fin m))) =
        ∑ j' : Fin L,
          MvPolynomial.C (γ k j'.succ 0 : ZMod p) *
            X (Sum.inl (⟨2 * k.val + 1, by omega⟩ : Fin m)) *
            X (Sum.inr (eY (Sum.inr (⟨2 * k.val, by omega⟩, j')))) :=
      Finset.sum_congr rfl fun j' _ => by
        change MvPolynomial.C (γ k j'.succ 0 : ZMod p) *
          X (Sum.inr (eY (Sum.inr (⟨2 * k.val, by omega⟩, j')))) *
          X (Sum.inl (⟨2 * k.val + 1, by omega⟩ : Fin m)) = _
        ring
    rw [hA]
    simp only [eq_intCast]
    abel
  simp_rw [h1, Finset.sum_add_distrib]
  congr 1
  · dsimp only [smallLPair]
    simp only [map_sum, map_add, Finset.sum_mul, add_mul]
    symm
    rw [Finset.sum_comm]
    have hswap : ∀ j' : Fin L,
        (∑ b : Fin m, ∑ k : Fin q,
          (rename (Sum.inl : Fin m → Fin m ⊕ Fin N_Y)
              (if (⟨2 * k.val, by omega⟩ : Fin m) = b then
                MvPolynomial.C (γ k j'.succ 0 : ZMod p) * X (⟨2 * k.val + 1, by omega⟩ : Fin m)
                else 0) * X (Sum.inr (eY (Sum.inr (b, j')))) +
           rename (Sum.inl : Fin m → Fin m ⊕ Fin N_Y)
              (if (⟨2 * k.val + 1, by omega⟩ : Fin m) = b then
                MvPolynomial.C (γ k 0 j'.succ : ZMod p) * X (⟨2 * k.val, by omega⟩ : Fin m)
                else 0) * X (Sum.inr (eY (Sum.inr (b, j')))))) =
        ∑ k : Fin q,
          (MvPolynomial.C (γ k j'.succ 0 : ZMod p) *
              X (Sum.inl (⟨2 * k.val + 1, by omega⟩ : Fin m)) *
              X (Sum.inr (eY (Sum.inr (⟨2 * k.val, by omega⟩, j')))) +
           MvPolynomial.C (γ k 0 j'.succ : ZMod p) *
              X (Sum.inl (⟨2 * k.val, by omega⟩ : Fin m)) *
              X (Sum.inr (eY (Sum.inr (⟨2 * k.val + 1, by omega⟩, j'))))) := fun j' => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single ⟨2 * k.val, by omega⟩]
        · simp [rename_X]
        · intro b _ hb; simp [Ne.symm hb]
        · exact fun h => absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_single ⟨2 * k.val + 1, by omega⟩]
        · simp [rename_X]
        · intro b _ hb; simp [Ne.symm hb]
        · exact fun h => absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl fun j' _ => hswap j', Finset.sum_comm]
    simp only [Finset.sum_add_distrib]
  · dsimp only [smallQ]
    simp only [map_sum, map_mul, rename_C, rename_X]

private theorem small_rep_eq {N_Y : ℕ}
    (eY : (Fin M_A ⊕ (Fin m × Fin L)) ≃ Fin N_Y)
    (μ : Fin m → Fin m → ℤ) (τ : Fin (L + 1) → Fin (L + 1) → Fin (L + 1) → ℤ)
    (hτ_ne : ∀ j₁ j₂ j₃ : Fin (L + 1),
      (if j₁ = 0 then 0 else 1) + (if j₂ = 0 then 0 else 1) +
        (if j₃ = 0 then 0 else 1) ≠ 1 → (p : ℤ) ∣ τ j₁ j₂ j₃) :
    rename (smallSplitMap eY) (map (Int.castRingHom (ZMod p)) (cpRep μ τ)) =
      ∑ b : Fin m, ∑ j' : Fin L,
        rename Sum.inl (smallLRep p μ τ b j') * X (Sum.inr (eY (Sum.inr (b, j')))) := by
  unfold cpRep
  simp only [map_sum, map_mul, map_C, map_X, rename_C, rename_X]
  have hinner : ∀ r l : Fin m,
      (∑ j₁ : Fin (L + 1), ∑ j₂ : Fin (L + 1), ∑ j₃ : Fin (L + 1),
        MvPolynomial.C ((Int.castRingHom (ZMod p)) (τ j₁ j₂ j₃)) *
          X (smallSplitMap eY (Sum.inr (r, j₁))) * X (smallSplitMap eY (Sum.inr (l, j₂))) *
          X (smallSplitMap eY (Sum.inr (l, j₃)))) =
      ∑ j' : Fin L,
        (MvPolynomial.C (τ j'.succ 0 0 : ZMod p) * X (Sum.inl l) * X (Sum.inl l) *
            X (Sum.inr (eY (Sum.inr (r, j')))) +
         MvPolynomial.C (τ 0 j'.succ 0 : ZMod p) * X (Sum.inl r) * X (Sum.inl l) *
            X (Sum.inr (eY (Sum.inr (l, j')))) +
         MvPolynomial.C (τ 0 0 j'.succ : ZMod p) * X (Sum.inl r) * X (Sum.inl l) *
            X (Sum.inr (eY (Sum.inr (l, j'))))) := fun r l => by
    rw [sum_fin_succ3_single_nz _ fun j₁ j₂ j₃ hne => by
      have h0 : (Int.castRingHom (ZMod p)) (τ j₁ j₂ j₃) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hτ_ne j₁ j₂ j₃ hne)
      rw [h0, map_zero, zero_mul, zero_mul, zero_mul]]
    refine Finset.sum_congr rfl fun j' _ => ?_
    simp only [smallSplitMap_inr_zero, smallSplitMap_inr_succ]
    change (MvPolynomial.C (τ j'.succ 0 0 : ZMod p) *
        X (Sum.inr (eY (Sum.inr (r, j')))) * X (Sum.inl l) * X (Sum.inl l) +
      MvPolynomial.C (τ 0 j'.succ 0 : ZMod p) *
        X (Sum.inl r) * X (Sum.inr (eY (Sum.inr (l, j')))) * X (Sum.inl l) +
      MvPolynomial.C (τ 0 0 j'.succ : ZMod p) *
        X (Sum.inl r) * X (Sum.inl l) * X (Sum.inr (eY (Sum.inr (l, j'))))) = _
    ring
  simp_rw [hinner, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  have hswap : ∀ j' : Fin L,
      (∑ b : Fin m, rename Sum.inl (smallLRep p μ τ b j') * X (Sum.inr (eY (Sum.inr (b, j'))))) =
      ∑ r : Fin m, ∑ l : Fin m, MvPolynomial.C (μ r l : ZMod p) *
        (MvPolynomial.C (τ j'.succ 0 0 : ZMod p) * X (Sum.inl l) * X (Sum.inl l) *
            X (Sum.inr (eY (Sum.inr (r, j')))) +
         MvPolynomial.C (τ 0 j'.succ 0 : ZMod p) * X (Sum.inl r) * X (Sum.inl l) *
            X (Sum.inr (eY (Sum.inr (l, j')))) +
         MvPolynomial.C (τ 0 0 j'.succ : ZMod p) * X (Sum.inl r) * X (Sum.inl l) *
            X (Sum.inr (eY (Sum.inr (l, j'))))) := fun j' => by
    dsimp only [smallLRep]
    simp only [map_sum, map_mul, map_add, rename_C, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · rw [Finset.sum_eq_single r]
        · simp [rename_X]; ring
        · intro b _ hb; simp [Ne.symm hb]
        · exact fun h => absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_single l]
        · simp [rename_X]; ring
        · intro b _ hb; simp [Ne.symm hb]
        · exact fun h => absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single l]
      · simp [rename_X]; ring
      · intro b _ hb; simp [Ne.symm hb]
      · exact fun h => absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun j' _ => hswap j']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  rfl

private theorem small_dist_eq {N_Y : ℕ}
    (eY : (Fin M_A ⊕ (Fin m × Fin L)) ≃ Fin N_Y)
    (C3 : Fin m → Fin m → Fin m → ℤ) (τ : Fin (L + 1) → Fin (L + 1) → Fin (L + 1) → ℤ)
    (hτ_ne : ∀ j₁ j₂ j₃ : Fin (L + 1),
      (if j₁ = 0 then 0 else 1) + (if j₂ = 0 then 0 else 1) +
        (if j₃ = 0 then 0 else 1) ≠ 1 → (p : ℤ) ∣ τ j₁ j₂ j₃) :
    rename (smallSplitMap eY) (map (Int.castRingHom (ZMod p)) (cpDist C3 τ)) =
      ∑ b : Fin m, ∑ j' : Fin L,
        rename Sum.inl (smallLDist p C3 τ b j') * X (Sum.inr (eY (Sum.inr (b, j')))) := by
  unfold cpDist
  simp only [map_sum, map_mul, map_C, map_X, rename_C, rename_X]
  have hinner : ∀ r l s : Fin m,
      (∑ j₁ : Fin (L + 1), ∑ j₂ : Fin (L + 1), ∑ j₃ : Fin (L + 1),
        MvPolynomial.C ((Int.castRingHom (ZMod p)) (τ j₁ j₂ j₃)) *
          X (smallSplitMap eY (Sum.inr (r, j₁))) * X (smallSplitMap eY (Sum.inr (l, j₂))) *
          X (smallSplitMap eY (Sum.inr (s, j₃)))) =
      ∑ j' : Fin L,
        (MvPolynomial.C (τ j'.succ 0 0 : ZMod p) * X (Sum.inl l) * X (Sum.inl s) *
            X (Sum.inr (eY (Sum.inr (r, j')))) +
         MvPolynomial.C (τ 0 j'.succ 0 : ZMod p) * X (Sum.inl r) * X (Sum.inl s) *
            X (Sum.inr (eY (Sum.inr (l, j')))) +
         MvPolynomial.C (τ 0 0 j'.succ : ZMod p) * X (Sum.inl r) * X (Sum.inl l) *
            X (Sum.inr (eY (Sum.inr (s, j'))))) := fun r l s => by
    rw [sum_fin_succ3_single_nz _ fun j₁ j₂ j₃ hne => by
      have h0 : (Int.castRingHom (ZMod p)) (τ j₁ j₂ j₃) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hτ_ne j₁ j₂ j₃ hne)
      rw [h0, map_zero, zero_mul, zero_mul, zero_mul]]
    refine Finset.sum_congr rfl fun j' _ => ?_
    simp only [smallSplitMap_inr_zero, smallSplitMap_inr_succ]
    change (MvPolynomial.C (τ j'.succ 0 0 : ZMod p) *
        X (Sum.inr (eY (Sum.inr (r, j')))) * X (Sum.inl l) * X (Sum.inl s) +
      MvPolynomial.C (τ 0 j'.succ 0 : ZMod p) *
        X (Sum.inl r) * X (Sum.inr (eY (Sum.inr (l, j')))) * X (Sum.inl s) +
      MvPolynomial.C (τ 0 0 j'.succ : ZMod p) *
        X (Sum.inl r) * X (Sum.inl l) * X (Sum.inr (eY (Sum.inr (s, j'))))) = _
    ring
  simp_rw [hinner, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  have hswap : ∀ j' : Fin L,
      (∑ b : Fin m, rename Sum.inl (smallLDist p C3 τ b j') *
          X (Sum.inr (eY (Sum.inr (b, j'))))) =
      ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m, MvPolynomial.C (C3 r l s : ZMod p) *
        (MvPolynomial.C (τ j'.succ 0 0 : ZMod p) * X (Sum.inl l) * X (Sum.inl s) *
            X (Sum.inr (eY (Sum.inr (r, j')))) +
         MvPolynomial.C (τ 0 j'.succ 0 : ZMod p) * X (Sum.inl r) * X (Sum.inl s) *
            X (Sum.inr (eY (Sum.inr (l, j')))) +
         MvPolynomial.C (τ 0 0 j'.succ : ZMod p) * X (Sum.inl r) * X (Sum.inl l) *
            X (Sum.inr (eY (Sum.inr (s, j'))))) := fun j' => by
    dsimp only [smallLDist]
    simp only [map_sum, map_mul, map_add, rename_C, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · rw [Finset.sum_eq_single r]
        · simp [rename_X]; ring
        · intro b _ hb; simp [Ne.symm hb]
        · exact fun h => absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_single l]
        · simp [rename_X]; ring
        · intro b _ hb; simp [Ne.symm hb]
        · exact fun h => absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single s]
      · simp [rename_X]; ring
      · intro b _ hb; simp [Ne.symm hb]
      · exact fun h => absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun j' _ => hswap j']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  rfl

private theorem small_Fbar_eq {N_Y : ℕ}
    (eY : (Fin M_A ⊕ (Fin m × Fin L)) ≃ Fin N_Y) (hq : 2 * q ≤ m)
    (α : Fin M_A → ℤ) (β : Fin M_A → Fin m → Fin (L + 1) → ℤ)
    (γ : Fin q → Fin (L + 1) → Fin (L + 1) → ℤ)
    (μ : Fin m → Fin m → ℤ) (C3 : Fin m → Fin m → Fin m → ℤ)
    (τ : Fin (L + 1) → Fin (L + 1) → Fin (L + 1) → ℤ)
    (hβK : ∀ (i : Fin M_A) (r : Fin m) (j : Fin L), (p : ℤ) ∣ β i r j.succ)
    (hγ0 : ∀ k : Fin q, (p : ℤ) ∣ γ k 0 0)
    (hτ_ne : ∀ j₁ j₂ j₃ : Fin (L + 1),
      (if j₁ = 0 then 0 else 1) + (if j₂ = 0 then 0 else 1) +
        (if j₃ = 0 then 0 else 1) ≠ 1 → (p : ℤ) ∣ τ j₁ j₂ j₃) :
    rename (smallSplitMap eY)
        (map (Int.castRingHom (ZMod p)) (centralPairPoly hq α β γ μ C3 τ)) =
      (∑ y : Fin N_Y,
        rename Sum.inl (smallLRaw p hq α β γ μ C3 τ (eY.symm y)) * X (Sum.inr y)) +
      rename Sum.inr (smallQ p eY hq γ) := by
  have hsum_y : (∑ y : Fin N_Y,
        rename Sum.inl (smallLRaw p hq α β γ μ C3 τ (eY.symm y)) * X (Sum.inr y)) =
      (∑ i : Fin M_A, rename Sum.inl (MvPolynomial.C (α i : ZMod p) +
          ∑ r : Fin m, MvPolynomial.C (β i r 0 : ZMod p) * X r) *
            X (Sum.inr (eY (Sum.inl i)))) +
      (∑ b : Fin m, ∑ j' : Fin L,
        rename Sum.inl (smallLPair p hq γ b j') * X (Sum.inr (eY (Sum.inr (b, j'))))) +
      (∑ b : Fin m, ∑ j' : Fin L,
        rename Sum.inl (smallLRep p μ τ b j') * X (Sum.inr (eY (Sum.inr (b, j'))))) +
      (∑ b : Fin m, ∑ j' : Fin L,
        rename Sum.inl (smallLDist p C3 τ b j') * X (Sum.inr (eY (Sum.inr (b, j'))))) := by
    have h1 : (∑ y : Fin N_Y,
          rename Sum.inl (smallLRaw p hq α β γ μ C3 τ (eY.symm y)) * X (Sum.inr y)) =
        ∑ u : Fin M_A ⊕ (Fin m × Fin L),
          rename Sum.inl (smallLRaw p hq α β γ μ C3 τ u) * X (Sum.inr (eY u)) := by
      rw [← eY.sum_comp]
      exact Finset.sum_congr rfl fun u _ => by simp
    rw [h1, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [smallLRaw, map_add, add_mul, Finset.sum_add_distrib]
    abel
  unfold centralPairPoly
  simp only [map_add]
  rw [hsum_y, small_lin_xrow_eq eY α β hβK, small_pair_eq eY hq γ hγ0,
    small_rep_eq eY μ τ hτ_ne, small_dist_eq eY C3 τ hτ_ne]
  abel

/-- **Section 18.2 zero density for `d = 2, m_W = 3, ℓ = 1`.** With `N_V = L + 1` generators where
index `0` generates `V / K` and indices `j.succ` lie in `K = ker Γ₁`, the equation
`centralPairPoly = 0 mod p ^ 2` has zero density at least `p ^ (-5)`. -/
theorem card_zeros_centralPair_small_ge (hq : 2 * q ≤ m)
    (α : Fin M_A → ℤ) (β : Fin M_A → Fin m → Fin (L + 1) → ℤ)
    (γ : Fin q → Fin (L + 1) → Fin (L + 1) → ℤ)
    (μ : Fin m → Fin m → ℤ) (hμ : ∀ r, μ r r = 0)
    (C3 : Fin m → Fin m → Fin m → ℤ) (hC3 : ∀ r l s, r = l ∨ l = s ∨ r = s → C3 r l s = 0)
    (τ : Fin (L + 1) → Fin (L + 1) → Fin (L + 1) → ℤ)
    (hβK : ∀ (i : Fin M_A) (r : Fin m) (j : Fin L), (p : ℤ) ∣ β i r j.succ)
    (hγ0 : ∀ k : Fin q, (p : ℤ) ∣ γ k 0 0)
    (hτ_ne : ∀ j₁ j₂ j₃ : Fin (L + 1),
      (if j₁ = 0 then 0 else 1) + (if j₂ = 0 then 0 else 1) +
        (if j₃ = 0 then 0 else 1) ≠ 1 → (p : ℤ) ∣ τ j₁ j₂ j₃)
    (h2 : p = 2 → ∃ a₀ b₀ c₀ : Fin (L + 1),
      b₀ ≠ c₀ ∧ ¬ (2 : ℤ) ∣ (τ a₀ b₀ c₀ + τ a₀ c₀ b₀)) :
    (p ^ 2) ^ Fintype.card (Fin M_A ⊕ (Fin m × Fin (L + 1))) ≤ p ^ 5 *
      (Finset.univ.filter fun z : Fin M_A ⊕ (Fin m × Fin (L + 1)) → ZMod (p ^ 2) =>
        evalModS (p ^ 2) z (centralPairPoly hq α β γ μ C3 τ) = 0).card := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  set F := centralPairPoly hq α β γ μ C3 τ
  set N_Y := Fintype.card (Fin M_A ⊕ (Fin m × Fin L))
  let eY : (Fin M_A ⊕ (Fin m × Fin L)) ≃ Fin N_Y := Fintype.equivFin _
  let eSplit : (Fin M_A ⊕ (Fin m × Fin (L + 1))) ≃ Fin m ⊕ Fin N_Y := smallSplitMap eY
  set N := Fintype.card (Fin M_A ⊕ (Fin m × Fin (L + 1)))
  let eFin : (Fin m ⊕ Fin N_Y) ≃ Fin N :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin]
      exact (Fintype.card_congr eSplit).symm)
  let eAll : (Fin M_A ⊕ (Fin m × Fin (L + 1))) ≃ Fin N := eSplit.trans eFin
  let F' : MvPolynomial (Fin N) ℤ := rename eAll F
  have hbij : (Finset.univ.filter fun z : Fin N → ZMod (p ^ 2) => evalMod (p ^ 2) z F' = 0).card =
      (Finset.univ.filter fun z : Fin M_A ⊕ (Fin m × Fin (L + 1)) → ZMod (p ^ 2) =>
        evalModS (p ^ 2) z F = 0).card := by
    refine Finset.card_bij (fun y _ => y ∘ eAll) (fun y hy => ?_)
      (fun y₁ _ y₂ _ heq => funext fun i => by simpa using congrFun heq (eAll.symm i))
      (fun x hx => ⟨x ∘ eAll.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        funext fun s => by simp⟩)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h1 := (Finset.mem_filter.mp hy).2
      change eval y (map (Int.castRingHom (ZMod (p ^ 2))) (rename eAll F)) = 0 at h1
      rwa [MvPolynomial.map_rename, eval_rename] at h1
    · change eval (x ∘ eAll.symm) (map (Int.castRingHom (ZMod (p ^ 2))) (rename eAll F)) = 0
      rw [MvPolynomial.map_rename, eval_rename]
      have hcomp : (x ∘ eAll.symm) ∘ eAll = x := funext fun s => by simp
      rw [hcomp]
      exact (Finset.mem_filter.mp hx).2
  rw [← hbij]
  rcases exists_max_pow_dvd p 2 F with hall | ⟨a, ha, hdvd, m₀, hm₀⟩
  · have hall0 : ∀ z : Fin N → ZMod (p ^ 2), evalMod (p ^ 2) z F' = 0 := fun z => by
      have hmap : map (Int.castRingHom (ZMod (p ^ 2))) F' = 0 := by
        ext m'
        rw [coeff_map, AddMonoidAlgebra.coeff_zero]
        have h1 : F'.coeff m' = F.coeff (Finsupp.mapDomain eAll.symm m') := by
          have h2 := MvPolynomial.coeff_rename_mapDomain eAll eAll.injective F
            (Finsupp.mapDomain eAll.symm m')
          rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id] at h2
          exact h2
        rw [h1]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mpr (by
          simpa only [Nat.cast_pow] using hall (Finsupp.mapDomain eAll.symm m'))
      change eval z (map (Int.castRingHom (ZMod (p ^ 2))) F') = 0
      rw [hmap, map_zero]
    rw [Finset.filter_true_of_mem (fun z _ => hall0 z), Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
    exact Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)
  · obtain ⟨x₀, j₀, h0, hder⟩ := exists_smooth_zero_centralPair hq α β γ μ hμ C3 hC3 τ h2 hdvd
      ⟨m₀, hm₀⟩
    have ha_cases : a = 0 ∨ a = 1 := by omega
    rcases ha_cases with rfl | rfl
    · have hdiv0 : divPolyPow p 0 F = F := by
        ext d; rw [coeff_divPolyPow, pow_zero, Int.ediv_one]
      rw [hdiv0] at h0 hder
      set Fbar : MvPolynomial (Fin m ⊕ Fin N_Y) (ZMod p) :=
        rename eSplit (map (Int.castRingHom (ZMod p)) F)
      have hQ_hom := smallQ_isHomogeneous (p := p) eY hq γ
      have hsmooth_any : ∃ x₁ : Fin m ⊕ Fin N_Y → ZMod p, ∃ j₁,
          eval x₁ Fbar = 0 ∧ eval x₁ (pderiv j₁ Fbar) ≠ 0 := by
        refine ⟨x₀ ∘ eSplit.symm, eSplit j₀, ?_, ?_⟩
        · dsimp only [Fbar]
          rw [eval_rename]
          have hcomp : (x₀ ∘ eSplit.symm) ∘ eSplit = x₀ := funext fun s => by simp
          rw [hcomp]
          exact h0
        · dsimp only [Fbar]
          rw [pderiv_rename eSplit.injective, eval_rename]
          have hcomp : (x₀ ∘ eSplit.symm) ∘ eSplit = x₀ := funext fun s => by simp
          rw [hcomp]
          change eval x₀ (pderiv j₀ (map (Int.castRingHom (ZMod p)) F)) ≠ 0
          rw [pderiv_map]
          exact hder
      have hsm_split := card_smooth_of_affine_quad_ge
        (fun y => smallLRaw p hq α β γ μ C3 τ (eY.symm y))
        (fun y => smallLRaw_totalDegree_le hq α β γ μ C3 τ (eY.symm y))
        (smallQ p eY hq γ) hQ_hom.totalDegree_le
        (eval_zero_of_isHomogeneous_pos (by omega) hQ_hom)
        (fun y => eval_zero_of_isHomogeneous_pos (by omega)
          (isHomogeneous_pderiv (n := 1) hQ_hom y))
        (smallQ_smooth eY hq γ)
        Fbar (small_Fbar_eq eY hq α β γ μ C3 τ hβK hγ0 hτ_ne) hsmooth_any
      have hN_eq : m + N_Y = N := by
        have hc : N = Fintype.card (Fin m ⊕ Fin N_Y) := Fintype.card_congr eSplit
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hc
        exact hc.symm
      rw [hN_eq] at hsm_split
      have hsm_fin : p ^ N ≤ p ^ 3 * (Finset.univ.filter fun z : Fin N → ZMod p =>
          evalMod p z F' = 0 ∧ ∃ j : Fin N, evalMod p z (pderiv j F') ≠ 0).card := by
        refine hsm_split.trans (Nat.mul_le_mul_left _ (le_of_eq ?_))
        refine Finset.card_bij (fun x _ => x ∘ eFin.symm) (fun x hx => ?_)
          (fun x₁ _ x₂ _ heq => funext fun s => by simpa using congrFun heq (eFin s))
          (fun y hy => ⟨y ∘ eFin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            funext fun i => by simp⟩)
        · obtain ⟨h1, j₁, h2⟩ := (Finset.mem_filter.mp hx).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, eFin j₁, ?_⟩
          · change eval (x ∘ eFin.symm) (map (Int.castRingHom (ZMod p)) (rename eAll F)) = 0
            have heAll : rename eAll F = rename eFin (rename eSplit F) :=
              (rename_rename eSplit eFin F).symm
            rw [heAll, MvPolynomial.map_rename, MvPolynomial.map_rename, eval_rename]
            have hcomp : (x ∘ eFin.symm) ∘ eFin = x := funext fun s => by simp
            rw [hcomp]
            exact h1
          · change eval (x ∘ eFin.symm) (map (Int.castRingHom (ZMod p))
              (pderiv (eFin j₁) (rename eAll F))) ≠ 0
            have heAll : rename eAll F = rename eFin (rename eSplit F) :=
              (rename_rename eSplit eFin F).symm
            rw [← pderiv_map, heAll, MvPolynomial.map_rename, MvPolynomial.map_rename,
              pderiv_rename eFin.injective, eval_rename]
            have hcomp : (x ∘ eFin.symm) ∘ eFin = x := funext fun s => by simp
            rw [hcomp]
            exact h2
        · obtain ⟨h1, k₁, h2⟩ := (Finset.mem_filter.mp hy).2
          have heAll : rename eAll F = rename eFin (rename eSplit F) :=
            (rename_rename eSplit eFin F).symm
          refine ⟨?_, eFin.symm k₁, ?_⟩
          · change eval y (map (Int.castRingHom (ZMod p)) (rename eAll F)) = 0 at h1
            rwa [heAll, MvPolynomial.map_rename, MvPolynomial.map_rename, eval_rename] at h1
          · change eval y (map (Int.castRingHom (ZMod p)) (pderiv k₁ (rename eAll F))) ≠ 0 at h2
            rw [← pderiv_map, heAll, MvPolynomial.map_rename, MvPolynomial.map_rename] at h2
            have hpd := pderiv_rename eFin.injective (eFin.symm k₁) Fbar
            rw [Equiv.apply_symm_apply] at hpd
            dsimp only [Fbar] at hpd ⊢
            rwa [hpd, eval_rename] at h2
      have hlifted := card_zeros_of_smooth_density_ge (k := 3) (s := 2) (by omega) F' hsm_fin
      refine hlifted.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos (by omega)))
    · have hdvd' : ∀ m', (p : ℤ) ^ 1 ∣ F'.coeff m' := fun m' => by
        have h2 := MvPolynomial.coeff_rename_mapDomain eAll eAll.injective F
          (Finsupp.mapDomain eAll.symm m')
        rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id] at h2
        rw [h2]
        exact hdvd _
      have hdiv_eq : divPolyPow p 1 F' = rename eAll (divPolyPow p 1 F) := by
        ext m'
        rw [coeff_divPolyPow]
        have h1 := MvPolynomial.coeff_rename_mapDomain eAll eAll.injective F
          (Finsupp.mapDomain eAll.symm m')
        have h2 := MvPolynomial.coeff_rename_mapDomain eAll eAll.injective (divPolyPow p 1 F)
          (Finsupp.mapDomain eAll.symm m')
        rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id] at h1 h2
        rw [h1, h2, coeff_divPolyPow]
      have hdeg' : (divPolyPow p 1 F').totalDegree ≤ 3 :=
        (totalDegree_divPolyPow_le p 1 F').trans
          ((totalDegree_rename_le eAll F).trans (totalDegree_centralPairPoly_le hq α β γ μ C3 τ))
      have h0' : evalMod p (x₀ ∘ eAll.symm) (divPolyPow p 1 F') = 0 := by
        change eval (x₀ ∘ eAll.symm) (map (Int.castRingHom (ZMod p)) (divPolyPow p 1 F')) = 0
        rw [hdiv_eq, MvPolynomial.map_rename, eval_rename]
        have hcomp : (x₀ ∘ eAll.symm) ∘ eAll = x₀ := funext fun s => by simp
        rw [hcomp]
        exact h0
      have hder' : evalMod p (x₀ ∘ eAll.symm) (pderiv (eAll j₀) (divPolyPow p 1 F')) ≠ 0 := by
        change eval (x₀ ∘ eAll.symm) (map (Int.castRingHom (ZMod p))
          (pderiv (eAll j₀) (divPolyPow p 1 F'))) ≠ 0
        rw [← pderiv_map, hdiv_eq, MvPolynomial.map_rename, pderiv_rename eAll.injective,
          eval_rename]
        have hcomp : (x₀ ∘ eAll.symm) ∘ eAll = x₀ := funext fun s => by simp
        rw [hcomp, pderiv_map]
        exact hder
      have hsm := card_zeros_of_smooth_zero_ge (s := 1) (by omega) (divPolyPow p 1 F') hdeg'
        h0' hder'
      exact card_zeros_of_div_ge (d := 2) (a := 1) (by omega) F' hdvd' hsm

end SmallSmooth

end AmitClass3Rank2
