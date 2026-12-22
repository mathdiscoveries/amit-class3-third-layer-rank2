/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.Lifting
public import AmitClass3Rank2.Singular
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integral polynomial evaluation, smooth lifting, and coordinate changes modulo prime powers

Reusable machinery for the scalar density bounds modulo `p ^ s`:
- `evalMod` evaluates an integral polynomial at a `ZMod m` tuple;
- `pderiv_bind₁` is the chain rule for polynomial substitution;
- `divPoly` divides an integral polynomial whose coefficients are all divisible by `p`;
- `card_smooth_lifts_ge` lifts smooth mod-`p` zeros to at least `(p ^ (s - 1)) ^ (N - 1)`
  solutions modulo `p ^ s` per smooth mod-`p` zero using `Lifting.exists_lift_dvd`;
- `exists_adapted_matrix` lifts a subspace-adapted basis over `ZMod p` to an integer matrix
  invertible modulo every `p ^ s`.
-/

public section

namespace AmitClass3Rank2

open MvPolynomial

/-! ### Evaluation modulo `m` -/

/-- Evaluate an integral polynomial at a tuple modulo `m`. -/
@[expose] noncomputable def evalMod (m : ℕ) {N : ℕ} (z : Fin N → ZMod m)
    (F : MvPolynomial (Fin N) ℤ) : ZMod m :=
  eval z (map (Int.castRingHom (ZMod m)) F)

theorem evalMod_intCast (m : ℕ) {N : ℕ} (x : Fin N → ℤ) (F : MvPolynomial (Fin N) ℤ) :
    evalMod m (fun i => (x i : ZMod m)) F = (eval x F : ZMod m) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [evalMod]
  | add P Q hP hQ => simp [evalMod] at hP hQ ⊢; rw [hP, hQ]
  | mul_X P i hP => simp [evalMod] at hP ⊢; rw [hP]

theorem evalMod_eq_zero_iff_dvd (m : ℕ) [NeZero m] {N : ℕ} (z : Fin N → ZMod m)
    (F : MvPolynomial (Fin N) ℤ) :
    evalMod m z F = 0 ↔ (m : ℤ) ∣ eval (fun i => ((z i).val : ℤ)) F := by
  have hz : (fun i => (((z i).val : ℤ) : ZMod m)) = z := by
    funext i
    simp
  conv_lhs => rw [← hz, evalMod_intCast]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ m

theorem evalMod_add (m : ℕ) {N : ℕ} (z : Fin N → ZMod m) (F G : MvPolynomial (Fin N) ℤ) :
    evalMod m z (F + G) = evalMod m z F + evalMod m z G := by
  simp [evalMod]

theorem evalMod_mul (m : ℕ) {N : ℕ} (z : Fin N → ZMod m) (F G : MvPolynomial (Fin N) ℤ) :
    evalMod m z (F * G) = evalMod m z F * evalMod m z G := by
  simp [evalMod]

theorem evalMod_C (m : ℕ) {N : ℕ} (z : Fin N → ZMod m) (c : ℤ) :
    evalMod m z (C c) = (c : ZMod m) := by
  simp [evalMod]

theorem evalMod_X (m : ℕ) {N : ℕ} (z : Fin N → ZMod m) (i : Fin N) :
    evalMod m z (X i) = z i := by
  simp [evalMod]

theorem evalMod_bind₁ (m : ℕ) {N M : ℕ} (z : Fin M → ZMod m)
    (S : Fin N → MvPolynomial (Fin M) ℤ) (F : MvPolynomial (Fin N) ℤ) :
    evalMod m z (bind₁ S F) = evalMod m (fun i => evalMod m z (S i)) F := by
  unfold evalMod
  rw [map_bind₁, eval_bind₁_eq]

/-! ### Units modulo prime powers -/

theorem isUnit_intCast_zmod_pow {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s) {d : ℤ}
    (hd : ¬ (p : ℤ) ∣ d) : IsUnit (d : ZMod (p ^ s)) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  set n : ℕ := (d : ZMod (p ^ s)).val with hn
  have hcast : (n : ZMod (p ^ s)) = (d : ZMod (p ^ s)) := ZMod.natCast_zmod_val _
  rw [← hcast]
  refine (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).mpr fun hpn => hd ?_
  have hdvd : p ∣ p ^ s := dvd_pow_self p (by omega)
  have h1 : ZMod.castHom hdvd (ZMod p) (n : ZMod (p ^ s)) =
      ZMod.castHom hdvd (ZMod p) (d : ZMod (p ^ s)) := by rw [hcast]
  rw [map_natCast, map_intCast] at h1
  have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hpn
  rw [hn0] at h1
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h1.symm

/-! ### Homogeneity, partial derivatives, and chain rule -/

theorem isHomogeneous_map {σ R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    {φ : MvPolynomial σ R} {n : ℕ} (hφ : φ.IsHomogeneous n) : (map f φ).IsHomogeneous n := by
  intro d hd
  rw [coeff_map] at hd
  exact hφ fun h => hd (by rw [h, map_zero])

theorem isHomogeneous_bind₁_one {N M : ℕ} {R : Type*} [CommRing R]
    {F : MvPolynomial (Fin N) R} (hF : F.IsHomogeneous 1)
    (L : Fin N → MvPolynomial (Fin M) R) (hL : ∀ i, (L i).IsHomogeneous 1) :
    (bind₁ L F).IsHomogeneous 1 := by
  classical
  rw [F.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ ?_
  intro d hd
  have hdeg : d.degree = 1 := by
    by_contra h
    exact (mem_support_iff.mp hd) (hF.coeff_eq_zero h)
  have hcard : Multiset.card (Finsupp.toMultiset d) = 1 := by
    rw [Finsupp.card_toMultiset]
    simpa [Finsupp.degree_apply, Finsupp.sum] using hdeg
  obtain ⟨i, hi⟩ := Multiset.card_eq_one.mp hcard
  have hd' : d = Finsupp.single i 1 := by
    have h := congrArg Multiset.toFinsupp hi
    rwa [Finsupp.toMultiset_toFinsupp, Multiset.toFinsupp_singleton] at h
  subst hd'
  have hmono : (monomial (Finsupp.single i 1) (F.coeff (Finsupp.single i 1)) :
      MvPolynomial (Fin N) R) = C (F.coeff (Finsupp.single i 1)) * X i := by
    rw [← pow_one (X i : MvPolynomial (Fin N) R), X_pow_eq_monomial, C_mul_monomial, mul_one]
  rw [hmono, map_mul, bind₁_C_right, bind₁_X_right]
  exact (hL i).C_mul _

theorem totalDegree_pderiv_le {σ R : Type*} [CommSemiring R] (i : σ) (φ : MvPolynomial σ R) :
    (pderiv i φ).totalDegree ≤ φ.totalDegree - 1 := by
  classical
  conv_lhs => rw [φ.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun d hd => ?_
  rw [pderiv_monomial]
  by_cases hi : d i = 0
  · rw [hi, Nat.cast_zero, mul_zero, map_zero, totalDegree_zero]
    exact Nat.zero_le _
  · refine (totalDegree_monomial_le _ _).trans ?_
    have hdle : (d.sum fun _ => id) ≤ φ.totalDegree := le_totalDegree hd
    have h1 : (d - Finsupp.single i 1) + Finsupp.single i 1 = d :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
    have h2 := congrArg (fun f : σ →₀ ℕ => f.sum fun _ => id) h1
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl] at h2
    dsimp only [id_eq] at h2
    omega

/-- The chain rule for polynomial substitution. -/
theorem pderiv_bind₁ {N M : ℕ} {R : Type*} [CommRing R] (k : Fin M)
    (S : Fin N → MvPolynomial (Fin M) R) (φ : MvPolynomial (Fin N) R) :
    pderiv k (bind₁ S φ) = ∑ m : Fin N, bind₁ S (pderiv m φ) * pderiv k (S m) := by
  classical
  induction φ using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    rw [hP, hQ]
  | mul_X P j hP =>
    rw [map_mul, bind₁_X_right, pderiv_mul, hP, Finset.sum_mul]
    have hterm : ∀ m : Fin N,
        bind₁ S (pderiv m (P * X j)) * pderiv k (S m) =
          bind₁ S (pderiv m P) * pderiv k (S m) * S j +
            (if m = j then bind₁ S P * pderiv k (S j) else 0) := by
      intro m
      rw [pderiv_mul, map_add, map_mul, bind₁_X_right]
      by_cases hmj : m = j
      · subst hmj
        rw [pderiv_X_self, mul_one, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
        ring
      · rw [pderiv_X_of_ne (Ne.symm hmj), mul_zero, map_zero, add_zero,
          ite_eq_right_iff.mpr (fun h => absurd h hmj)]
        ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, reduceIte]

/-- The chain rule evaluated on a linear change of coordinates `S i = ∑ j, A i j * X j`. -/
theorem eval_pderiv_bind₁_linear {N M : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin N) (Fin M) R) (φ : MvPolynomial (Fin N) R) (y : Fin M → R) (k : Fin M) :
    eval y (pderiv k (bind₁ (fun i => ∑ j, C (A i j) * X j) φ)) =
      ∑ m : Fin N, eval (A.mulVec y) (pderiv m φ) * A m k := by
  rw [pderiv_bind₁, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, eval_bind₁_eq]
  have h1 : (fun i => eval y (∑ j, C (A i j) * X j)) = A.mulVec y := by
    funext i
    simp [Matrix.mulVec, dotProduct]
  have h2 : eval y (pderiv k (∑ j, C (A m j) * X j)) = A m k := by
    rw [map_sum, map_sum]
    simp only [pderiv_C_mul, map_mul, eval_C, eval_pderiv_X, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, reduceIte]
  rw [h1, h2]

/-! ### Exact division by `p` on integral polynomials -/

/-- Divide every coefficient of an integral polynomial by `p`. -/
@[expose] noncomputable def divPoly {N : ℕ} (p : ℕ)
    (F : MvPolynomial (Fin N) ℤ) : MvPolynomial (Fin N) ℤ :=
  ∑ d ∈ F.support, monomial d (F.coeff d / (p : ℤ))

theorem coeff_divPoly {N : ℕ} (p : ℕ) (F : MvPolynomial (Fin N) ℤ) (d : Fin N →₀ ℕ) :
    (divPoly p F).coeff d = F.coeff d / (p : ℤ) := by
  classical
  unfold divPoly
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases hd : d ∈ F.support
  · simp [hd]
  · simp [hd, notMem_support_iff.mp hd]

theorem C_mul_divPoly {N : ℕ} (p : ℕ) {F : MvPolynomial (Fin N) ℤ}
    (hdiv : ∀ d, (p : ℤ) ∣ F.coeff d) : C (p : ℤ) * divPoly p F = F := by
  ext d
  rw [coeff_C_mul, coeff_divPoly, Int.mul_ediv_cancel' (hdiv d)]

theorem isHomogeneous_divPoly {N : ℕ} (p : ℕ) {F : MvPolynomial (Fin N) ℤ} {n : ℕ}
    (hF : F.IsHomogeneous n) : (divPoly p F).IsHomogeneous n := by
  intro d hd
  rw [coeff_divPoly] at hd
  exact hF fun h => hd (by rw [h, Int.zero_ediv])

theorem coeff_dvd_of_map_eq_zero {N p : ℕ} {F : MvPolynomial (Fin N) ℤ}
    (h : map (Int.castRingHom (ZMod p)) F = 0) (d : Fin N →₀ ℕ) : (p : ℤ) ∣ F.coeff d := by
  have h1 := congrArg (fun G : MvPolynomial (Fin N) (ZMod p) => G.coeff d) h
  simp only [coeff_map, Int.coe_castRingHom] at h1
  have h0 : (0 : MvPolynomial (Fin N) (ZMod p)).coeff d = 0 := by simp
  rw [h0] at h1
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h1

theorem map_eq_zero_of_coeff_dvd {N p : ℕ} {F : MvPolynomial (Fin N) ℤ}
    (h : ∀ d, (p : ℤ) ∣ F.coeff d) : map (Int.castRingHom (ZMod p)) F = 0 := by
  ext d
  simp only [coeff_map, Int.coe_castRingHom]
  have h0 : (0 : MvPolynomial (Fin N) (ZMod p)).coeff d = 0 := by simp
  rw [h0]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (h d)

/-- A homogeneous degree-one polynomial that vanishes on `Fin N → ZMod p` vanishes formally. -/
theorem coeff_dvd_of_isHomogeneous_one {N p : ℕ} [Fact p.Prime]
    {L : MvPolynomial (Fin N) ℤ} (hL : L.IsHomogeneous 1)
    (hz : ∀ z : Fin N → ZMod p, evalMod p z L = 0) (d : Fin N →₀ ℕ) : (p : ℤ) ∣ L.coeff d := by
  classical
  by_cases hdeg : d.degree = 1
  · have hcard : Multiset.card (Finsupp.toMultiset d) = 1 := by
      rw [Finsupp.card_toMultiset]
      simpa [Finsupp.degree_apply, Finsupp.sum] using hdeg
    obtain ⟨i, hi⟩ := Multiset.card_eq_one.mp hcard
    have hd' : d = Finsupp.single i 1 := by
      have h := congrArg Multiset.toFinsupp hi
      rwa [Finsupp.toMultiset_toFinsupp, Multiset.toFinsupp_singleton] at h
    subst hd'
    have hev := hz (Pi.single i 1)
    unfold evalMod at hev
    set Lbar := map (Int.castRingHom (ZMod p)) L with hLbar
    have hLbar_hom : Lbar.IsHomogeneous 1 := isHomogeneous_map _ hL
    have heval : eval (Pi.single i (1 : ZMod p)) Lbar = Lbar.coeff (Finsupp.single i 1) := by
      rw [Lbar.as_sum, map_sum]
      have hterm : ∀ m ∈ Lbar.support,
          eval (Pi.single i (1 : ZMod p)) (monomial m (Lbar.coeff m)) =
            if m = Finsupp.single i 1 then Lbar.coeff m else 0 := by
        intro m hm
        have hmdeg : m.degree = 1 := by
          by_contra hc
          exact (mem_support_iff.mp hm) (hLbar_hom.coeff_eq_zero hc)
        have hmc : Multiset.card (Finsupp.toMultiset m) = 1 := by
          rw [Finsupp.card_toMultiset]
          simpa [Finsupp.degree_apply, Finsupp.sum] using hmdeg
        obtain ⟨j, hj⟩ := Multiset.card_eq_one.mp hmc
        have hm' : m = Finsupp.single j 1 := by
          have h := congrArg Multiset.toFinsupp hj
          rwa [Finsupp.toMultiset_toFinsupp, Multiset.toFinsupp_singleton] at h
        subst hm'
        rw [eval_monomial, Finsupp.prod_single_index (by simp), pow_one]
        by_cases hji : j = i
        · subst hji
          simp [Pi.single_eq_same]
        · have hne : Finsupp.single j 1 ≠ Finsupp.single i 1 := by
            intro heq
            have := congrArg (fun f : Fin N →₀ ℕ => f j) heq
            simp [hji] at this
          simp [Pi.single_eq_of_ne hji, hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hmem : Finsupp.single i 1 ∈ Lbar.support
      · simp [hmem]
      · simp [hmem, notMem_support_iff.mp hmem]
    rw [heval, hLbar, coeff_map] at hev
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hev
  · rw [hL.coeff_eq_zero hdeg]
    exact dvd_zero _

/-! ### Smooth Hensel lifting count -/

/-- Lift a smooth mod-`p` zero to a zero modulo `p ^ s`, changing only coordinate `j₀` and
preserving coordinate `j₀` modulo `p`. -/
theorem exists_lift_pow {N p : ℕ} [Fact p.Prime] (F : MvPolynomial (Fin N) ℤ) (j₀ : Fin N)
    (x : Fin N → ℤ) (hx : (p : ℤ) ∣ eval x F) (hder : ¬ (p : ℤ) ∣ eval x (pderiv j₀ F)) :
    ∀ s : ℕ, 1 ≤ s → ∃ x' : Fin N → ℤ,
      (p : ℤ) ^ s ∣ eval x' F ∧ (∀ j, j ≠ j₀ → x' j = x j) ∧ x' j₀ ≡ x j₀ [ZMOD (p : ℤ)] := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact ⟨x, by simpa using hx, fun _ _ => rfl, Int.ModEq.refl _⟩
  | succ t ht ih =>
    obtain ⟨xt, hFt, hne, hmod⟩ := ih
    have hall : ∀ j, xt j ≡ x j [ZMOD (p : ℤ)] := fun j => by
      by_cases h : j = j₀
      · subst h; exact hmod
      · rw [hne j h]
    have hdert : ¬ (p : ℤ) ∣ eval xt (pderiv j₀ F) := by
      intro hd
      apply hder
      exact Int.modEq_zero_iff_dvd.mp
        ((eval_modEq xt x (p : ℤ) hall (pderiv j₀ F)).symm.trans (Int.modEq_zero_iff_dvd.mpr hd))
    obtain ⟨c, hc⟩ := exists_lift_dvd (p := p) xt ht F hFt hdert
    refine ⟨xt + ((p : ℤ) ^ t * c) • Pi.single j₀ 1, hc, fun j hj => ?_, ?_⟩
    · simp [Pi.single_eq_of_ne hj, hne j hj]
    · have hpt : (p : ℤ) ∣ (p : ℤ) ^ t * c :=
        dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) (by omega)) c
      have hstep : (xt + ((p : ℤ) ^ t * c) • (Pi.single j₀ 1 : Fin N → ℤ)) j₀ ≡
          xt j₀ [ZMOD (p : ℤ)] := by
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        exact (Int.modEq_iff_dvd.mpr (by simpa using dvd_neg.mpr hpt)).symm
      exact hstep.trans hmod

/-- Each smooth mod-`p` zero in coordinate `j₀` lifts to at least `(p ^ (s - 1)) ^ (N - 1)`
distinct solutions modulo `p ^ s`. -/
theorem card_smooth_lifts_ge {N p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    (F : MvPolynomial (Fin N) ℤ) (j₀ : Fin N) :
    (Finset.univ.filter fun z : Fin N → ZMod p =>
      evalMod p z F = 0 ∧ evalMod p z (pderiv j₀ F) ≠ 0).card * (p ^ (s - 1)) ^ (N - 1) ≤
      (Finset.univ.filter fun z : Fin N → ZMod (p ^ s) => evalMod (p ^ s) z F = 0).card := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  set S := Finset.univ.filter fun z : Fin N → ZMod p =>
    evalMod p z F = 0 ∧ evalMod p z (pderiv j₀ F) ≠ 0
  set B := (Finset.univ : Finset ({j : Fin N // j ≠ j₀} → Fin (p ^ (s - 1))))
  have hBcard : B.card = (p ^ (s - 1)) ^ (N - 1) := by
    simp only [B, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    congr 1
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [← hBcard, ← Finset.card_product]
  let mkBase : (Fin N → ZMod p) × ({j : Fin N // j ≠ j₀} → Fin (p ^ (s - 1))) → (Fin N → ℤ) :=
    fun q j => if h : j = j₀ then ((q.1 j).val : ℤ)
      else ((q.1 j).val : ℤ) + (p : ℤ) * ((q.2 ⟨j, h⟩).val : ℤ)
  have hbaseMod : ∀ q j, (mkBase q j : ZMod p) = q.1 j := fun q j => by
    dsimp only [mkBase]
    split_ifs <;> simp
  have hlift : ∀ q ∈ S ×ˢ B, ∃ x : Fin N → ℤ,
      (p : ℤ) ^ s ∣ eval x F ∧ (∀ j, j ≠ j₀ → x j = mkBase q j) ∧
        x j₀ ≡ mkBase q j₀ [ZMOD (p : ℤ)] := by
    intro q hq
    obtain ⟨h0, hder⟩ := (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2
    have h0' : (p : ℤ) ∣ eval (mkBase q) F := by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_
      rw [← evalMod_intCast]
      have hf : (fun j => (mkBase q j : ZMod p)) = q.1 := funext (hbaseMod q)
      rw [hf]
      exact h0
    have hder' : ¬ (p : ℤ) ∣ eval (mkBase q) (pderiv j₀ F) := by
      intro hd
      apply hder
      have hf : (fun j => (mkBase q j : ZMod p)) = q.1 := funext (hbaseMod q)
      rw [← hf, evalMod_intCast]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
    exact exists_lift_pow F j₀ (mkBase q) h0' hder' s hs
  let liftFn : (Fin N → ZMod p) × ({j : Fin N // j ≠ j₀} → Fin (p ^ (s - 1))) →
      (Fin N → ZMod (p ^ s)) :=
    fun q => if hq : q ∈ S ×ˢ B then fun j => ((hlift q hq).choose j : ZMod (p ^ s)) else 0
  refine Finset.card_le_card_of_injOn liftFn ?_ ?_
  · intro q hq
    have hq' : q ∈ S ×ˢ B := Finset.mem_coe.mp hq
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    simp only [liftFn, hq', ↓reduceDIte, evalMod_intCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ s)).mpr (hlift q hq').choose_spec.1
  · intro q₁ hq₁ q₂ hq₂ heq
    have hq₁' : q₁ ∈ S ×ˢ B := Finset.mem_coe.mp hq₁
    have hq₂' : q₂ ∈ S ×ˢ B := Finset.mem_coe.mp hq₂
    simp only [liftFn, hq₁', hq₂', ↓reduceDIte] at heq
    let x₁ := (hlift q₁ hq₁').choose
    let x₂ := (hlift q₂ hq₂').choose
    have hx₁ : (p : ℤ) ^ s ∣ eval x₁ F ∧ (∀ j, j ≠ j₀ → x₁ j = mkBase q₁ j) ∧
        x₁ j₀ ≡ mkBase q₁ j₀ [ZMOD (p : ℤ)] := (hlift q₁ hq₁').choose_spec
    have hx₂ : (p : ℤ) ^ s ∣ eval x₂ F ∧ (∀ j, j ≠ j₀ → x₂ j = mkBase q₂ j) ∧
        x₂ j₀ ≡ mkBase q₂ j₀ [ZMOD (p : ℤ)] := (hlift q₂ hq₂').choose_spec
    have hq1_eq : q₁.1 = q₂.1 := by
      funext j
      have hdvd : p ∣ p ^ s := dvd_pow_self p (by omega)
      have hc := congrArg (ZMod.castHom hdvd (ZMod p)) (congrFun heq j)
      rw [map_intCast, map_intCast] at hc
      have hm : ∀ (q : (Fin N → ZMod p) × _) (x : Fin N → ℤ),
          (∀ l, l ≠ j₀ → x l = mkBase q l) → x j₀ ≡ mkBase q j₀ [ZMOD (p : ℤ)] →
          (x j : ZMod p) = q.1 j := fun q x hne hmod => by
        by_cases hj : j = j₀
        · rw [hj, ← hbaseMod q j₀]
          exact (ZMod.intCast_eq_intCast_iff _ _ p).mpr hmod
        · rw [hne j hj, hbaseMod q j]
      rw [hm q₁ x₁ hx₁.2.1 hx₁.2.2, hm q₂ x₂ hx₂.2.1 hx₂.2.2] at hc
      exact hc
    have hq2_eq : q₁.2 = q₂.2 := by
      funext ⟨j, hj⟩
      have h1 : x₁ j = (((q₁.1 j).val + p * (q₁.2 ⟨j, hj⟩).val : ℕ) : ℤ) := by
        rw [hx₁.2.1 j hj]
        simp [mkBase, hj]
      have h2 : x₂ j = (((q₂.1 j).val + p * (q₂.2 ⟨j, hj⟩).val : ℕ) : ℤ) := by
        rw [hx₂.2.1 j hj]
        simp [mkBase, hj]
      have hlt : ∀ (a : ZMod p) (b : Fin (p ^ (s - 1))), a.val + p * b.val < p ^ s := by
        intro a b
        have ha : a.val < p := a.val_lt
        have hb : b.val + 1 ≤ p ^ (s - 1) := b.isLt
        have hps : p * p ^ (s - 1) = p ^ s := by
          rw [← pow_succ', Nat.sub_add_cancel hs]
        nlinarith
      have hcast : (x₁ j : ZMod (p ^ s)) = (x₂ j : ZMod (p ^ s)) := congrFun heq j
      rw [h1, h2, Int.cast_natCast, Int.cast_natCast] at hcast
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt (hlt _ _), ZMod.val_natCast_of_lt (hlt _ _), hq1_eq] at hval
      have hppos : 0 < p := hp.pos
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hppos (Nat.add_left_cancel hval))
    exact Prod.ext hq1_eq hq2_eq

/-! ### Invertible integer coordinate change adapted to a prime-field subspace -/

/-- Lift a subspace-adapted basis over `ZMod p` to an integer matrix with determinant prime to `p`
whose first `finrank Z` columns span `Z` modulo `p`. -/
theorem exists_adapted_matrix {N p : ℕ} [Fact p.Prime] (Z : Submodule (ZMod p) (Fin N → ZMod p)) :
    ∃ A : Matrix (Fin N) (Fin N) ℤ,
      ¬ (p : ℤ) ∣ A.det ∧
      ∀ y : Fin N → ZMod p, (∀ j : Fin N, Module.finrank (ZMod p) Z ≤ j.val → y j = 0) →
        (A.map (Int.castRingHom (ZMod p))).mulVec y ∈ Z := by
  classical
  obtain ⟨W, hW⟩ := exists_isCompl Z
  set d := Module.finrank (ZMod p) Z
  set r := Module.finrank (ZMod p) W
  have hrank : d + r = N := by
    rw [Submodule.finrank_add_eq_of_isCompl hW, Module.finrank_fin_fun]
  let bZ := Module.finBasis (ZMod p) Z
  let bW := Module.finBasis (ZMod p) W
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
    split.trans ((bZ.equivFun.symm.prodCongr bW.equivFun.symm).trans (Z.prodEquivOfIsCompl W hW))
  let Abar : Matrix (Fin N) (Fin N) (ZMod p) := LinearMap.toMatrix' e.toLinearMap
  let Bbar : Matrix (Fin N) (Fin N) (ZMod p) := LinearMap.toMatrix' e.symm.toLinearMap
  have hmul : Abar * Bbar = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
      ext y; simp
    rw [hcomp, LinearMap.toMatrix'_id]
  have hdet_ne : Abar.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  let A : Matrix (Fin N) (Fin N) ℤ := fun i j => ((Abar i j).val : ℤ)
  have hmap : A.map (Int.castRingHom (ZMod p)) = Abar := by
    ext i j
    change (((Abar i j).val : ℤ) : ZMod p) = Abar i j
    simp
  refine ⟨A, ?_, ?_⟩
  · intro hd
    apply hdet_ne
    have h1 := (Int.castRingHom (ZMod p)).map_det A
    change (A.det : ZMod p) = (A.map (Int.castRingHom (ZMod p))).det at h1
    rw [hmap] at h1
    rw [← h1]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd A.det p).mpr hd
  · intro y hy
    rw [hmap]
    have hlin : Abar.mulVec y = e y := by
      change Matrix.toLin' Abar y = e y
      rw [Matrix.toLin'_toMatrix']
      rfl
    rw [hlin]
    have hy2 : (split y).2 = 0 := by
      funext j
      exact hy ⟨d + j.1, by omega⟩ (by simp)
    change (Z.prodEquivOfIsCompl W hW)
      (bZ.equivFun.symm (split y).1, bW.equivFun.symm (split y).2) ∈ Z
    rw [hy2, map_zero, Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, add_zero]
    exact (bZ.equivFun.symm (split y).1).2

/-- Multiplying by an integer matrix with determinant prime to `p` is a bijection on
`Fin N → ZMod (p ^ s)`. -/
noncomputable def mulVecEquivZModPow {N p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    (A : Matrix (Fin N) (Fin N) ℤ) (hdet : ¬ (p : ℤ) ∣ A.det) :
    (Fin N → ZMod (p ^ s)) ≃ (Fin N → ZMod (p ^ s)) := by
  let Amod : Matrix (Fin N) (Fin N) (ZMod (p ^ s)) := A.map (Int.castRingHom (ZMod (p ^ s)))
  have hunit : IsUnit Amod.det := by
    have h1 := (Int.castRingHom (ZMod (p ^ s))).map_det A
    change (A.det : ZMod (p ^ s)) = Amod.det at h1
    rw [← h1]
    exact isUnit_intCast_zmod_pow hs hdet
  exact
    { toFun := Amod.mulVec
      invFun := Amod⁻¹.mulVec
      left_inv := fun y => by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Amod hunit, Matrix.one_mulVec]
      right_inv := fun z => by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Amod hunit, Matrix.one_mulVec] }

theorem mulVecEquivZModPow_apply {N p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    (A : Matrix (Fin N) (Fin N) ℤ) (hdet : ¬ (p : ℤ) ∣ A.det) (y : Fin N → ZMod (p ^ s)) :
    mulVecEquivZModPow hs A hdet y = (A.map (Int.castRingHom (ZMod (p ^ s)))).mulVec y := by
  unfold mulVecEquivZModPow
  rfl

/-! ### Scaling complementary coordinates by `p` -/

/-- Substitution keeping coordinates `< d` and multiplying coordinates `≥ d` by `p`. -/
@[expose] noncomputable def scaleSub (p d : ℕ) {N : ℕ} : Fin N → MvPolynomial (Fin N) ℤ :=
  fun j => if j.val < d then X j else C (p : ℤ) * X j

theorem isHomogeneous_scaleSub (p d : ℕ) {N : ℕ} (j : Fin N) :
    (scaleSub p d j).IsHomogeneous 1 := by
  unfold scaleSub
  split_ifs
  · exact isHomogeneous_X ℤ j
  · exact isHomogeneous_C_mul_X (p : ℤ) j

theorem coeff_dvd_bind₁_scaleSub {N p d : ℕ}
    {C : MvPolynomial (Fin N) ℤ}
    (hsub : ∀ m : Fin N →₀ ℕ, (∀ j ∈ m.support, j.val < d) → (p : ℤ) ∣ C.coeff m)
    (m : Fin N →₀ ℕ) : (p : ℤ) ∣ (bind₁ (scaleSub p d) C).coeff m := by
  classical
  refine coeff_dvd_of_map_eq_zero ?_ m
  rw [map_bind₁]
  set Cbar := map (Int.castRingHom (ZMod p)) C with hCbar
  have hS : (fun j : Fin N => map (Int.castRingHom (ZMod p)) (scaleSub p d j)) =
      fun j => if j.val < d then X j else (0 : MvPolynomial (Fin N) (ZMod p)) := by
    funext j
    unfold scaleSub
    split_ifs <;> simp
  rw [hS, Cbar.as_sum, map_sum]
  refine Finset.sum_eq_zero fun n hn => ?_
  have hex : ∃ j ∈ n.support, ¬ j.val < d := by
    by_contra hall
    push Not at hall
    have hdvd := hsub n hall
    have h0 : Cbar.coeff n = 0 := by
      rw [hCbar, coeff_map]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    exact (mem_support_iff.mp hn) h0
  obtain ⟨j₀, hj₀, hge⟩ := hex
  rw [bind₁_monomial]
  have hprod : (∏ j ∈ n.support,
      (if j.val < d then X j else (0 : MvPolynomial (Fin N) (ZMod p))) ^ n j) = 0 :=
    Finset.prod_eq_zero hj₀ (by
      rw [ite_eq_right_iff.mpr (fun h => absurd h hge), zero_pow (Finsupp.mem_support_iff.mp hj₀)])
  rw [hprod, mul_zero]

end AmitClass3Rank2
