/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.QuadraticLift
public import AmitClass3Rank2.ScalarDensity

import AmitClass3Rank2.AbelianSampling
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 11.3: the split-variable scalar density bound

For `1 ≤ t`, `b ≤ t` and `t + b ≤ rW` in `ℕ`, `card_zeros_cubic_linear_split_ge` gives zero
density at least `p ^ (-(t + rW))` modulo `p ^ t` for `C(s,u) + ∑ i, X i * (a i + L i (s,u))`.
Each `L i` is homogeneous linear. The integral cubic form `C` has no pure `s` terms and every
coefficient of `u`-degree at least two is divisible by `p ^ (t-b)`. The induction on `t-b`
combines `card_zeros_cubic_linear_ge`,
`card_zeros_of_affine_nonzero`, `coeff_dvd_of_quad_subspace`, `card_le_mul_card_support` and
`exists_lift_pow`.
-/

public section

namespace AmitClass3Rank2

open MvPolynomial Multiplicative

/-! ### The split-variable bound -/

/-- Extract the coefficient polynomial of `X (Fin.natAdd m j)` in `C` with all `U`-variables
specialized to `0`. -/
private noncomputable def uLinearCoeff {m N_U : ℕ} (C : MvPolynomial (Fin (m + N_U)) ℤ)
    (j : Fin N_U) : MvPolynomial (Fin m) ℤ :=
  bind₁ (fun q : Fin (m + N_U) => if h : q.val < m then X ⟨q.val, h⟩ else 0)
    (pderiv (Fin.natAdd m j) C)

private theorem eval_bind₁_aux {σ τ R : Type*} [CommSemiring R] (g : τ → R)
    (h : σ → MvPolynomial τ R) (φ : MvPolynomial σ R) :
    eval g (bind₁ h φ) = eval (fun i => eval g (h i)) φ :=
  eval₂Hom_bind₁ (RingHom.id R) g h φ

private theorem isHomogeneous_uLinearCoeff {m N_U : ℕ} {C : MvPolynomial (Fin (m + N_U)) ℤ}
    (hC : C.IsHomogeneous 3) (j : Fin N_U) : (uLinearCoeff C j).IsHomogeneous 2 := by
  classical
  let proj : Fin (m + N_U) → MvPolynomial (Fin m) ℤ := fun q =>
    if h : q.val < m then X ⟨q.val, h⟩ else 0
  have hproj : ∀ q, (proj q).IsHomogeneous 1 := fun q => by
    dsimp only [proj]
    split_ifs
    · exact isHomogeneous_X ℤ _
    · exact isHomogeneous_zero _ _ _
  have hpd : (pderiv (Fin.natAdd m j) C).IsHomogeneous 2 := by
    intro d hd
    rw [coeff_pderiv] at hd
    have hne : C.coeff (d + Finsupp.single (Fin.natAdd m j) 1) ≠ 0 :=
      left_ne_zero_of_mul hd
    have h3 : (d + Finsupp.single (Fin.natAdd m j) 1).degree = 3 := by
      by_contra h
      exact hne (hC.coeff_eq_zero h)
    change Finsupp.weight (fun _ => 1) d = 2; rw [← Finsupp.degree_eq_weight_one]
    have hadd : (d + Finsupp.single (Fin.natAdd m j) 1).degree = d.degree + 1 := by
      rw [map_add, Finsupp.degree_single]
    omega
  -- bind₁ of homogeneous degree-1 polynomials preserves homogeneity of degree 2
  unfold uLinearCoeff
  change (bind₁ proj (pderiv (Fin.natAdd m j) C)).IsHomogeneous 2
  rw [(pderiv (Fin.natAdd m j) C).as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  have hdeg : d.degree = 2 := by
    by_contra h; exact (mem_support_iff.mp hd) (hpd.coeff_eq_zero h)
  rw [bind₁_monomial]
  have hprod : (∏ i ∈ d.support, proj i ^ d i).IsHomogeneous 2 := by
    have hsum : ∑ i ∈ d.support, d i = 2 := by
      simpa [Finsupp.degree_apply] using hdeg
    rw [← hsum]
    have : ∀ s : Finset (Fin (m + N_U)),
        (∏ i ∈ s, proj i ^ d i).IsHomogeneous (∑ i ∈ s, d i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using isHomogeneous_one (Fin m) ℤ
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have ha_hom : (proj a ^ d a).IsHomogeneous (d a) := by
          simpa using (hproj a).pow (d a)
        exact ha_hom.mul ih
    exact this d.support
  simpa using (isHomogeneous_C _ _).mul hprod

private theorem coeff_uLinearCoeff {m N_U : ℕ} (C : MvPolynomial (Fin (m + N_U)) ℤ)
    (j : Fin N_U) (dS : Fin m →₀ ℕ) :
    (uLinearCoeff C j).coeff dS =
      C.coeff (dS.mapDomain (Fin.castAdd N_U) + Finsupp.single (Fin.natAdd m j) 1) := by
  classical
  let proj : Fin (m + N_U) → MvPolynomial (Fin m) ℤ := fun q =>
    if h : q.val < m then X ⟨q.val, h⟩ else 0
  unfold uLinearCoeff
  change (bind₁ proj (pderiv (Fin.natAdd m j) C)).coeff dS = _
  rw [(pderiv (Fin.natAdd m j) C).as_sum, map_sum, coeff_sum]
  set target : Fin (m + N_U) →₀ ℕ := dS.mapDomain (Fin.castAdd N_U)
  have hterm : ∀ d ∈ (pderiv (Fin.natAdd m j) C).support,
      (bind₁ proj (monomial d ((pderiv (Fin.natAdd m j) C).coeff d))).coeff dS =
        if d = target then (pderiv (Fin.natAdd m j) C).coeff d else 0 := by
    intro d _
    rw [bind₁_monomial]
    by_cases hsupp : ∀ q ∈ d.support, q.val < m
    · let d' : Fin m →₀ ℕ := d.comapDomain (Fin.castAdd N_U) (Fin.castAdd_injective m N_U).injOn
      have hd_map : d'.mapDomain (Fin.castAdd N_U) = d := by
        ext q
        by_cases hq : q.val < m
        · have hq' : q = Fin.castAdd N_U ⟨q.val, hq⟩ := Fin.ext rfl
          rw [hq', Finsupp.mapDomain_apply_of_injective (Fin.castAdd_injective m N_U)]
          exact Finsupp.comapDomain_apply _ _ _ _
        · have hnot : q ∉ d.support := fun h => hq (hsupp q h)
          rw [Finsupp.notMem_support_iff.mp hnot]
          rw [Finsupp.mapDomain_notin_range]
          rintro ⟨a, ha⟩
          exact hq (by rw [← ha]; exact a.isLt)
      have hprod : (∏ q ∈ d.support, proj q ^ d q) = monomial d' (1 : ℤ) := by
        rw [monomial_eq, map_one, one_mul, Finsupp.prod]
        refine Finset.prod_bij (fun q hq => (⟨q.val, hsupp q hq⟩ : Fin m)) ?_ ?_ ?_ ?_
        · intro q hq
          have hq0 := Finsupp.mem_support_iff.mp hq; rw [Finsupp.mem_support_iff]
          have : d' ⟨q.val, hsupp q hq⟩ = d q := by
            have := DFunLike.congr_fun hd_map q
            have hq' : q = Fin.castAdd N_U ⟨q.val, hsupp q hq⟩ := Fin.ext rfl
            rw [hq', Finsupp.mapDomain_apply_of_injective (Fin.castAdd_injective m N_U)] at this
            rwa [← hq'] at this
          rw [this]; exact hq0
        · intro q₁ h1 q₂ h2 heq
          have h := congrArg Fin.val heq; exact Fin.ext h
        · intro a ha
          refine ⟨Fin.castAdd N_U a, ?_, Fin.ext rfl⟩
          rw [Finsupp.mem_support_iff] at ha ⊢
          have := DFunLike.congr_fun hd_map (Fin.castAdd N_U a)
          rw [Finsupp.mapDomain_apply_of_injective (Fin.castAdd_injective m N_U)] at this
          rwa [← this]
        · intro q hq
          have hlt := hsupp q hq
          have hval : d' ⟨q.val, hlt⟩ = d q := by
            have := DFunLike.congr_fun hd_map q
            have hq' : q = Fin.castAdd N_U ⟨q.val, hlt⟩ := Fin.ext rfl
            rw [hq', Finsupp.mapDomain_apply_of_injective (Fin.castAdd_injective m N_U)] at this
            rwa [← hq'] at this
          simp only [proj, hlt, ↓reduceDIte, hval]
      rw [hprod, C_mul_monomial, mul_one, coeff_monomial]
      have hiff : d' = dS ↔ d = target := by
        constructor
        · intro h; rw [← hd_map, h]
        · intro h
          ext a
          have := DFunLike.congr_fun (hd_map.trans h) (Fin.castAdd N_U a)
          simpa [target, Finsupp.mapDomain_apply_of_injective (Fin.castAdd_injective m N_U)] using this
      by_cases h : d' = dS
      · simp [h, hiff.mp h]
      · simp [h, mt hiff.mpr h]
    · push Not at hsupp
      obtain ⟨q, hq, hge⟩ := hsupp
      have hne : d ≠ target := by
        intro heq
        rw [heq] at hq
        have h0 : target q = 0 := by
          apply Finsupp.mapDomain_notin_range
          rintro ⟨a, ha⟩
          have := a.isLt
          have := congrArg Fin.val ha
          dsimp at this; omega
        exact Finsupp.mem_support_iff.mp hq h0
      have hprod0 : (∏ l ∈ d.support, proj l ^ d l) = 0 := by
        refine Finset.prod_eq_zero hq ?_
        have hnot : ¬ q.val < m := by omega
        simp [proj, hnot, zero_pow (Finsupp.mem_support_iff.mp hq)]
      rw [hprod0, mul_zero]
      simp [hne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have htarget_val : (pderiv (Fin.natAdd m j) C).coeff target =
      C.coeff (target + Finsupp.single (Fin.natAdd m j) 1) := by
    rw [coeff_pderiv]
    have h0 : target (Fin.natAdd m j) = 0 := by
      apply Finsupp.mapDomain_notin_range
      rintro ⟨a, ha⟩
      have := a.isLt; have := congrArg Fin.val ha; dsimp at this; omega
    simp [h0]
  by_cases hmem : target ∈ (pderiv (Fin.natAdd m j) C).support
  · simp [hmem, htarget_val]
  · simp [hmem, notMem_support_iff.mp hmem, ← htarget_val]

private theorem evalMod_p_eq_sum_uLinearCoeff {m N_U p : ℕ} [Fact p.Prime]
    {C : MvPolynomial (Fin (m + N_U)) ℤ}
    (hpureS : ∀ d : Fin (m + N_U) →₀ ℕ, (∀ j : Fin N_U, d (Fin.natAdd m j) = 0) → C.coeff d = 0)
    (hquadU : ∀ d : Fin (m + N_U) →₀ ℕ,
      2 ≤ (∑ j : Fin N_U, d (Fin.natAdd m j)) → (p : ℤ) ∣ C.coeff d)
    (s : Fin m → ZMod p) (zU : Fin N_U → ZMod p) :
    evalMod p (Fin.append s zU) C = ∑ j : Fin N_U, zU j * evalMod p s (uLinearCoeff C j) := by
  classical
  -- Compare via as_sum of C over ZMod p
  set f := Int.castRingHom (ZMod p)
  have hsum_C : evalMod p (Fin.append s zU) C =
      ∑ d ∈ C.support, ((C.coeff d : ℤ) : ZMod p) *
        d.prod (fun q e => Fin.append s zU q ^ e) := by
    unfold evalMod
    conv_lhs => rw [C.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_monomial, eval_monomial]; rfl
  -- Every term in C.support with ∑_{j} d(m+j) ≠ 1 vanishes mod p
  have hterm_C : ∀ d ∈ C.support,
      ((C.coeff d : ℤ) : ZMod p) * d.prod (fun q e => Fin.append s zU q ^ e) =
        ∑ j : Fin N_U, if (∑ l : Fin N_U, d (Fin.natAdd m l)) = 1 ∧ d (Fin.natAdd m j) = 1
          then ((C.coeff d : ℤ) : ZMod p) * d.prod (fun q e => Fin.append s zU q ^ e) else 0 := by
    intro d _
    by_cases h0 : (∑ l : Fin N_U, d (Fin.natAdd m l)) = 0
    · have hall0 : ∀ j : Fin N_U, d (Fin.natAdd m j) = 0 := fun j =>
        (Finset.sum_eq_zero_iff.mp h0) j (Finset.mem_univ j)
      rw [hpureS d hall0]
      simp [h0]
    · by_cases h2 : 2 ≤ ∑ l : Fin N_U, d (Fin.natAdd m l)
      · have hdvd : ((C.coeff d : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hquadU d h2)
        rw [hdvd]
        simp
      · have h1 : (∑ l : Fin N_U, d (Fin.natAdd m l)) = 1 := by omega
        have hex : ∃ j₀ : Fin N_U, d (Fin.natAdd m j₀) = 1 ∧
            ∀ j : Fin N_U, j ≠ j₀ → d (Fin.natAdd m j) = 0 := by
          have hne : ∃ j₀ : Fin N_U, d (Fin.natAdd m j₀) ≠ 0 := by
            by_contra hall; push Not at hall
            have : (∑ l : Fin N_U, d (Fin.natAdd m l)) = 0 := Finset.sum_eq_zero fun l _ => hall l
            omega
          obtain ⟨j₀, hj₀⟩ := hne
          have hle : d (Fin.natAdd m j₀) ≤ 1 := by
            rw [← h1]
            exact Finset.single_le_sum (f := fun l : Fin N_U => d (Fin.natAdd m l)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀)
          have hj1 : d (Fin.natAdd m j₀) = 1 := by omega
          refine ⟨j₀, hj1, fun j hj => ?_⟩
          have hrest : ∑ l ∈ Finset.univ.erase j₀, d (Fin.natAdd m l) = 0 := by
            have := Finset.add_sum_erase Finset.univ (fun l : Fin N_U => d (Fin.natAdd m l))
              (Finset.mem_univ j₀)
            omega
          exact (Finset.sum_eq_zero_iff.mp hrest) j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
        obtain ⟨j₀, hj₀, hother⟩ := hex
        rw [Finset.sum_eq_single j₀]
        · simp [h1, hj₀]
        · intro j _ hj; simp [hother j hj]
        · intro h; exact absurd (Finset.mem_univ j₀) h
  rw [hsum_C, Finset.sum_congr rfl hterm_C, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  -- Evaluate uLinearCoeff C j on s and match term-by-term with C
  have hQ_eval : evalMod p s (uLinearCoeff C j) =
      ∑ d ∈ C.support, if (∑ l : Fin N_U, d (Fin.natAdd m l)) = 1 ∧ d (Fin.natAdd m j) = 1
        then ((C.coeff d : ℤ) : ZMod p) *
          (d.comapDomain (Fin.castAdd N_U) (Fin.castAdd_injective m N_U).injOn).prod
            (fun a e => s a ^ e) else 0 := by
    let proj : Fin (m + N_U) → MvPolynomial (Fin m) ℤ := fun q =>
      if h : q.val < m then X ⟨q.val, h⟩ else 0
    unfold uLinearCoeff evalMod
    rw [map_bind₁, eval_bind₁_aux, ← pderiv_map]
    conv_lhs => rw [C.as_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_monomial, pderiv_monomial, eval_monomial]
    by_cases h1 : (∑ l : Fin N_U, d (Fin.natAdd m l)) = 1 ∧ d (Fin.natAdd m j) = 1
    · simp only [h1, and_self, ↓reduceIte, Nat.cast_one, mul_one]
      congr 1
      have hother : ∀ l : Fin N_U, l ≠ j → d (Fin.natAdd m l) = 0 := by
        intro l hl
        have := Finset.add_sum_erase Finset.univ (fun q : Fin N_U => d (Fin.natAdd m q))
          (Finset.mem_univ j)
        have hrest : ∑ q ∈ Finset.univ.erase j, d (Fin.natAdd m q) = 0 := by omega
        exact (Finset.sum_eq_zero_iff.mp hrest) l (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩)
      rw [Finsupp.prod, Finsupp.prod]
      refine Finset.prod_bij
        (fun q hq => (⟨q.val, by
          by_contra hge
          have hq' : q = Fin.natAdd m ⟨q.val - m, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hq', Finsupp.mem_support_iff, Finsupp.tsub_apply] at hq
          by_cases hlj : (⟨q.val - m, by omega⟩ : Fin N_U) = j
          · rw [hlj, Finsupp.single_eq_same, h1.2] at hq; simp at hq
          · rw [hother _ hlj] at hq; simp at hq⟩ : Fin m))
        ?_ ?_ ?_ ?_
      · intro q hq
        rw [Finsupp.mem_support_iff] at hq ⊢
        have hlt : q.val < m := by
          by_contra hge
          have hq' : q = Fin.natAdd m ⟨q.val - m, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hq', Finsupp.tsub_apply] at hq
          by_cases hlj : (⟨q.val - m, by omega⟩ : Fin N_U) = j
          · rw [hlj, Finsupp.single_eq_same, h1.2] at hq; simp at hq
          · rw [hother _ hlj] at hq; simp at hq
        have hne : q ≠ Fin.natAdd m j := fun h => by subst h; simp at hlt
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne, Nat.sub_zero] at hq
        simpa [Finsupp.comapDomain_apply] using hq
      · intro q₁ _ q₂ _ heq; have h := congrArg Fin.val heq; exact Fin.ext h
      · intro a ha
        rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at ha
        refine ⟨Fin.castAdd N_U a, ?_, Fin.ext rfl⟩
        rw [Finsupp.mem_support_iff, Finsupp.tsub_apply]
        have hne : Fin.castAdd N_U a ≠ Fin.natAdd m j := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        rwa [Finsupp.single_eq_of_ne hne, Nat.sub_zero]
      · intro q hq
        have hlt : q.val < m := by
          by_contra hge
          have hq' : q = Fin.natAdd m ⟨q.val - m, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hq', Finsupp.mem_support_iff, Finsupp.tsub_apply] at hq
          by_cases hlj : (⟨q.val - m, by omega⟩ : Fin N_U) = j
          · rw [hlj, Finsupp.single_eq_same, h1.2] at hq; simp at hq
          · rw [hother _ hlj] at hq; simp at hq
        have hne : q ≠ Fin.natAdd m j := fun h => by subst h; simp at hlt
        simp only [proj, hlt, ↓reduceDIte, map_X, eval_X, Finsupp.tsub_apply,
          Finsupp.single_eq_of_ne hne, Nat.sub_zero, Finsupp.comapDomain_apply]
        rfl
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h1)]
      by_cases hj0 : d (Fin.natAdd m j) = 0
      · simp [hj0]
      · have h2 : 2 ≤ ∑ l : Fin N_U, d (Fin.natAdd m l) := by
          have hge1 : 1 ≤ ∑ l : Fin N_U, d (Fin.natAdd m l) :=
            le_trans (by omega : 1 ≤ d (Fin.natAdd m j))
              (Finset.single_le_sum (f := fun l : Fin N_U => d (Fin.natAdd m l)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
          by_contra hlt
          have hsum1 : ∑ l : Fin N_U, d (Fin.natAdd m l) = 1 := by omega
          have hle1 : d (Fin.natAdd m j) ≤ 1 := by
            rw [← hsum1]
            exact Finset.single_le_sum (f := fun l : Fin N_U => d (Fin.natAdd m l)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          exact h1 ⟨hsum1, by omega⟩
        have hdvd : ((C.coeff d : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hquadU d h2)
        simp [hdvd]
  rw [hQ_eval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs with h1
  · have hother : ∀ l : Fin N_U, l ≠ j → d (Fin.natAdd m l) = 0 := by
      intro l hl
      have := Finset.add_sum_erase Finset.univ (fun q : Fin N_U => d (Fin.natAdd m q))
        (Finset.mem_univ j)
      have hrest : ∑ q ∈ Finset.univ.erase j, d (Fin.natAdd m q) = 0 := by omega
      exact (Finset.sum_eq_zero_iff.mp hrest) l (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩)
    have hprod_split : d.prod (fun q e => Fin.append s zU q ^ e) =
        zU j * (d.comapDomain (Fin.castAdd N_U) (Fin.castAdd_injective m N_U).injOn).prod
          (fun a e => s a ^ e) := by
      have hjmem : Fin.natAdd m j ∈ d.support := by
        rw [Finsupp.mem_support_iff, h1.2]; exact one_ne_zero
      rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hjmem, h1.2, pow_one, Fin.append_right]
      congr 1
      rw [Finsupp.prod]
      refine Finset.prod_bij
        (fun q hq => (⟨q.val, by
          have hne := (Finset.mem_erase.mp hq).1
          have hmem := (Finset.mem_erase.mp hq).2
          by_contra hge
          have hq' : q = Fin.natAdd m ⟨q.val - m, by omega⟩ := Fin.ext (by dsimp; omega)
          have hlj : (⟨q.val - m, by omega⟩ : Fin N_U) ≠ j := fun h => hne (hq'.trans (congrArg _ h))
          rw [hq', Finsupp.mem_support_iff] at hmem
          exact hmem (hother _ hlj)⟩ : Fin m))
        ?_ ?_ ?_ ?_
      · intro q hq
        have hmem := (Finset.mem_erase.mp hq).2
        rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply]
        have hq' : ∀ h : q.val < m, Fin.castAdd N_U ⟨q.val, h⟩ = q := fun _ => Fin.ext rfl
        rw [hq']
        exact Finsupp.mem_support_iff.mp hmem
      · intro q₁ _ q₂ _ heq; have h := congrArg Fin.val heq; exact Fin.ext h
      · intro a ha
        rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at ha
        refine ⟨Fin.castAdd N_U a, Finset.mem_erase.mpr ⟨fun h => by
          have := congrArg Fin.val h; dsimp at this; omega,
          Finsupp.mem_support_iff.mpr ha⟩, Fin.ext rfl⟩
      · intro q hq
        have hq' : ∀ h : q.val < m, Fin.append s zU q = s ⟨q.val, h⟩ := fun h =>
          Fin.append_left s zU ⟨q.val, h⟩
        rw [hq', Finsupp.comapDomain_apply]
        rfl
    rw [hprod_split]; ring
  · ring

private theorem evalMod_p_pderiv_eq_uLinearCoeff {m N_U p : ℕ} [Fact p.Prime]
    {C : MvPolynomial (Fin (m + N_U)) ℤ}
    (hquadU : ∀ d : Fin (m + N_U) →₀ ℕ,
      2 ≤ (∑ j : Fin N_U, d (Fin.natAdd m j)) → (p : ℤ) ∣ C.coeff d)
    (j : Fin N_U) (s : Fin m → ZMod p) (zU : Fin N_U → ZMod p) :
    evalMod p (Fin.append s zU) (pderiv (Fin.natAdd m j) C) = evalMod p s (uLinearCoeff C j) := by
  classical
  let proj : Fin (m + N_U) → MvPolynomial (Fin m) ℤ := fun q =>
    if h : q.val < m then X ⟨q.val, h⟩ else 0
  unfold uLinearCoeff evalMod
  rw [map_bind₁, eval_bind₁_aux, ← pderiv_map]
  conv_lhs => rw [C.as_sum, map_sum, map_sum, map_sum]
  conv_rhs => rw [C.as_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_monomial, pderiv_monomial, eval_monomial, eval_monomial]
  by_cases hj0 : d (Fin.natAdd m j) = 0
  · simp [hj0]
  · by_cases h2 : 2 ≤ ∑ l : Fin N_U, d (Fin.natAdd m l)
    · have hdvd : ((C.coeff d : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hquadU d h2)
      simp [hdvd]
    · have h1 : (∑ l : Fin N_U, d (Fin.natAdd m l)) = 1 := by
        have hge1 : 1 ≤ ∑ l : Fin N_U, d (Fin.natAdd m l) :=
          le_trans (by omega : 1 ≤ d (Fin.natAdd m j))
            (Finset.single_le_sum (f := fun l : Fin N_U => d (Fin.natAdd m l)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
        omega
      have hj1 : d (Fin.natAdd m j) = 1 := by
        have hle1 : d (Fin.natAdd m j) ≤ 1 := by
          rw [← h1]
          exact Finset.single_le_sum (f := fun l : Fin N_U => d (Fin.natAdd m l)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        omega
      have hother : ∀ l : Fin N_U, l ≠ j → d (Fin.natAdd m l) = 0 := by
        intro l hl
        have := Finset.add_sum_erase Finset.univ (fun q : Fin N_U => d (Fin.natAdd m q))
          (Finset.mem_univ j)
        have hrest : ∑ q ∈ Finset.univ.erase j, d (Fin.natAdd m q) = 0 := by omega
        exact (Finset.sum_eq_zero_iff.mp hrest) l (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩)
      congr 1
      refine Finsupp.prod_congr fun q hq => ?_
      have hlt : q.val < m := by
        by_contra hge
        have hq' : q = Fin.natAdd m ⟨q.val - m, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hq', Finsupp.mem_support_iff, Finsupp.tsub_apply] at hq
        by_cases hlj : (⟨q.val - m, by omega⟩ : Fin N_U) = j
        · rw [hlj, Finsupp.single_eq_same, hj1] at hq; simp at hq
        · rw [hother _ hlj] at hq; simp at hq
      have hq' : q = Fin.castAdd N_U ⟨q.val, hlt⟩ := Fin.ext rfl
      simp only [proj, hlt, ↓reduceDIte, map_X, eval_X]
      conv_lhs => rw [hq']
      rw [Fin.append_left]
      rfl

/-- **Section 11.3 split-variable scalar density bound.** -/
theorem card_zeros_cubic_linear_split_ge (p : ℕ) [Fact p.Prime] {m N_U M : ℕ} :
    ∀ (k t b rW : ℕ), k = t - b → 1 ≤ t → b ≤ t → t + b ≤ rW →
      ∀ (C : MvPolynomial (Fin (m + N_U)) ℤ) (a : Fin M → ℤ)
        (L : Fin M → MvPolynomial (Fin (m + N_U)) ℤ),
      C.IsHomogeneous 3 → (∀ i, (L i).IsHomogeneous 1) →
      (∀ d : Fin (m + N_U) →₀ ℕ, (∀ j : Fin N_U, d (Fin.natAdd m j) = 0) → C.coeff d = 0) →
      (∀ d : Fin (m + N_U) →₀ ℕ,
        2 ≤ (∑ j : Fin N_U, d (Fin.natAdd m j)) → (p : ℤ) ^ (t - b) ∣ C.coeff d) →
      (p ^ t) ^ (m + N_U + M) ≤ p ^ (t + rW) *
        (Finset.univ.filter fun zx : (Fin (m + N_U) → ZMod (p ^ t)) × (Fin M → ZMod (p ^ t)) =>
          evalCubicLinear (p ^ t) C a L zx.1 zx.2 = 0).card := by
  classical
  have hp : p.Prime := Fact.out
  intro k
  induction k with
  | zero =>
    intro t b rW hk ht hbt htb C a L hC hL _ _
    have hbase := card_zeros_cubic_linear_ge p (m + N_U) M t C a L hC hL
    refine hbase.trans (Nat.mul_le_mul_right _ ?_)
    exact Nat.pow_le_pow_right hp.pos (by omega)
  | succ k' ih =>
    intro t b rW hk ht hbt htb C a L hC hL hpureS hquadU
    have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
    by_cases hall_div :
        (∀ d, (p : ℤ) ∣ C.coeff d) ∧ (∀ i, (p : ℤ) ∣ a i) ∧ (∀ i d, (p : ℤ) ∣ (L i).coeff d)
    · obtain ⟨hCdiv, hadiv, hLdiv⟩ := hall_div
      by_cases ht1 : t = 1
      · subst ht1
        have hall : (Finset.univ.filter fun zx :
            (Fin (m + N_U) → ZMod (p ^ 1)) × (Fin M → ZMod (p ^ 1)) =>
            evalCubicLinear (p ^ 1) C a L zx.1 zx.2 = 0) = Finset.univ := by
          refine Finset.filter_true_of_mem fun ⟨z, X⟩ _ => ?_
          have hp1 : p ^ 1 = p := pow_one p
          let e1 : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr hp1
          apply e1.injective
          rw [map_zero]
          have hC0 : map (Int.castRingHom (ZMod (p ^ 1))) C = 0 := by
            ext d; rw [coeff_map, MvPolynomial.coeff_zero]
            have := (ZMod.intCast_zmod_eq_zero_iff_dvd (C.coeff d) (p ^ 1)).mpr (by simpa using hCdiv d)
            exact this
          have hL0 : ∀ i, map (Int.castRingHom (ZMod (p ^ 1))) (L i) = 0 := fun i => by
            ext d; rw [coeff_map, MvPolynomial.coeff_zero]
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd ((L i).coeff d) (p ^ 1)).mpr (by simpa using hLdiv i d)
          have ha0 : ∀ i, (a i : ZMod (p ^ 1)) = 0 := fun i =>
            (ZMod.intCast_zmod_eq_zero_iff_dvd (a i) (p ^ 1)).mpr (by simpa using hadiv i)
          unfold evalCubicLinear evalMod
          simp [hC0, hL0, ha0]
        rw [hall, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
          ZMod.card, Fintype.card_fin, Fintype.card_fin, ← pow_add]
        exact Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)
      · have ht2 : 2 ≤ t := by omega
        set C' := divPoly p C
        set a' : Fin M → ℤ := fun i => a i / (p : ℤ)
        set L' : Fin M → MvPolynomial (Fin (m + N_U)) ℤ := fun i => divPoly p (L i)
        have hC' : C'.IsHomogeneous 3 := isHomogeneous_divPoly p hC
        have hL' : ∀ i, (L' i).IsHomogeneous 1 := fun i => isHomogeneous_divPoly p (hL i)
        have hpureS' : ∀ d, (∀ j : Fin N_U, d (Fin.natAdd m j) = 0) → C'.coeff d = 0 := fun d hd => by
          rw [coeff_divPoly, hpureS d hd, Int.zero_ediv]
        have hquadU' : ∀ d, 2 ≤ (∑ j : Fin N_U, d (Fin.natAdd m j)) →
            (p : ℤ) ^ (t - 1 - b) ∣ C'.coeff d := by
          intro d hd
          have hmul : (p : ℤ) * C'.coeff d = C.coeff d := by
            rw [← coeff_C_mul, C_mul_divPoly p hCdiv]
          have hdvd := hquadU d hd
          rw [← hmul, show (p : ℤ) ^ (t - b) = (p : ℤ) * (p : ℤ) ^ (t - 1 - b) by
            rw [← pow_succ', show t - 1 - b + 1 = t - b by omega]] at hdvd
          exact (mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)).mp hdvd
        have hih := ih (t - 1) b rW (by omega) (by omega) (by omega) (by omega) C' a' L'
          hC' hL' hpureS' hquadU'
        -- Any lift of a zero of (C', a', L') mod p^(t-1) is a zero of (C, a, L) mod p^t
        have hle : t - 1 ≤ t := by omega
        have : NeZero (p ^ (t - 1)) := ⟨pow_ne_zero (t - 1) hp.ne_zero⟩
        let castV : (Fin (m + N_U) → ZMod (p ^ t)) × (Fin M → ZMod (p ^ t)) →
            (Fin (m + N_U) → ZMod (p ^ (t - 1))) × (Fin M → ZMod (p ^ (t - 1))) := fun zx =>
          (fun q => ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ (t - 1))) (zx.1 q),
           fun i => ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ (t - 1))) (zx.2 i))
        have hlifts :
            (Finset.univ.filter fun zx :
              (Fin (m + N_U) → ZMod (p ^ t)) × (Fin M → ZMod (p ^ t)) =>
              evalCubicLinear (p ^ (t - 1)) C' a' L' (castV zx).1 (castV zx).2 = 0).card ≤
            (Finset.univ.filter fun zx :
              (Fin (m + N_U) → ZMod (p ^ t)) × (Fin M → ZMod (p ^ t)) =>
              evalCubicLinear (p ^ t) C a L zx.1 zx.2 = 0).card := by
          refine Finset.card_le_card fun ⟨z, X⟩ hzx => ?_
          have h0 := (Finset.mem_filter.mp hzx).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          let zInt : Fin (m + N_U) → ℤ := fun q => ((z q).val : ℤ)
          let XInt : Fin M → ℤ := fun i => ((X i).val : ℤ)
          have hcast_z : (castV (z, X)).1 = fun q => (zInt q : ZMod (p ^ (t - 1))) := by
            funext q
            change ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ (t - 1))) (z q) = (((z q).val : ℤ) : ZMod (p ^ (t - 1)))
            rw [Int.cast_natCast, ← map_natCast (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ (t - 1)))), ZMod.natCast_zmod_val]
          have hcast_X : (castV (z, X)).2 = fun i => (XInt i : ZMod (p ^ (t - 1))) := by
            funext i
            change ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ (t - 1))) (X i) = (((X i).val : ℤ) : ZMod (p ^ (t - 1)))
            rw [Int.cast_natCast, ← map_natCast (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ (t - 1)))), ZMod.natCast_zmod_val]
          have hprev_dvd : (p : ℤ) ^ (t - 1) ∣
              eval zInt C' + ∑ i : Fin M, XInt i * (a' i + eval zInt (L' i)) := by
            refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ (t - 1))).mp ?_
            rw [Int.cast_add, Int.cast_sum, ← evalMod_intCast]
            have hsum_eq : (∑ i : Fin M, ((XInt i * (a' i + eval zInt (L' i)) : ℤ) : ZMod (p ^ (t - 1)))) =
                ∑ i : Fin M, (castV (z, X)).2 i * ((a' i : ZMod (p ^ (t - 1))) +
                  evalMod (p ^ (t - 1)) (castV (z, X)).1 (L' i)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Int.cast_mul, Int.cast_add, ← evalMod_intCast, ← hcast_z, congrFun hcast_X i]
            rw [hsum_eq, ← hcast_z]
            exact h0
          have hmul_eq : eval zInt C + ∑ i : Fin M, XInt i * (a i + eval zInt (L i)) =
              (p : ℤ) * (eval zInt C' + ∑ i : Fin M, XInt i * (a' i + eval zInt (L' i))) := by
            have hCmul : eval zInt C = (p : ℤ) * eval zInt C' := by
              rw [← C_mul_divPoly p hCdiv, map_mul, eval_C]
            have hLmul : ∀ i, a i + eval zInt (L i) = (p : ℤ) * (a' i + eval zInt (L' i)) := fun i => by
              have h1 : a i = (p : ℤ) * a' i := (Int.mul_ediv_cancel' (hadiv i)).symm
              have h2 : eval zInt (L i) = (p : ℤ) * eval zInt (L' i) := by
                rw [← C_mul_divPoly p (hLdiv i), map_mul, eval_C]
              rw [h1, h2, mul_add]
            rw [hCmul]
            rw [mul_add, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hLmul i]; ring
          have hdvd_t : (p : ℤ) ^ t ∣ eval zInt C + ∑ i : Fin M, XInt i * (a i + eval zInt (L i)) := by
            rw [hmul_eq, show (p : ℤ) ^ t = (p : ℤ) * (p : ℤ) ^ (t - 1) by
              rw [← pow_succ', Nat.sub_add_cancel ht]]
            exact mul_dvd_mul_left (p : ℤ) hprev_dvd
          have hz_eq : z = fun q => (zInt q : ZMod (p ^ t)) := by
            funext q; simp [zInt, ZMod.natCast_zmod_val]
          have hX_eq : X = fun i => (XInt i : ZMod (p ^ t)) := by
            funext i; simp [XInt, ZMod.natCast_zmod_val]
          unfold evalCubicLinear
          rw [hz_eq, hX_eq, evalMod_intCast]
          have h0t := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ t)).mpr hdvd_t
          rw [Int.cast_add, Int.cast_sum] at h0t
          convert h0t using 2
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Int.cast_mul, Int.cast_add, evalMod_intCast]
        -- Use card_filter_castVec via Fin (m + N_U + M) to compute the density of castV
        have hcast_card :
            (p ^ (t - 1)) ^ (m + N_U + M) *
              (Finset.univ.filter fun zx :
                (Fin (m + N_U) → ZMod (p ^ t)) × (Fin M → ZMod (p ^ t)) =>
                evalCubicLinear (p ^ (t - 1)) C' a' L' (castV zx).1 (castV zx).2 = 0).card =
            (p ^ t) ^ (m + N_U + M) *
              (Finset.univ.filter fun zx :
                (Fin (m + N_U) → ZMod (p ^ (t - 1))) × (Fin M → ZMod (p ^ (t - 1))) =>
                evalCubicLinear (p ^ (t - 1)) C' a' L' zx.1 zx.2 = 0).card := by
          let P : (Fin (m + N_U + M) → ZMod (p ^ (t - 1))) → Prop := fun w =>
            evalCubicLinear (p ^ (t - 1)) C' a' L'
              (fun q => w (Fin.castAdd M q)) (fun i => w (Fin.natAdd (m + N_U) i)) = 0
          have hcv := card_filter_castVec (N := m + N_U + M) (p := p) hle P
          have heq1 : (Finset.univ.filter fun w : Fin (m + N_U + M) → ZMod (p ^ t) =>
              P (fun q => ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ (t - 1))) (w q))).card =
            (Finset.univ.filter fun zx :
              (Fin (m + N_U) → ZMod (p ^ t)) × (Fin M → ZMod (p ^ t)) =>
              evalCubicLinear (p ^ (t - 1)) C' a' L' (castV zx).1 (castV zx).2 = 0).card := by
            refine Finset.card_bij
              (fun w _ => (fun q => w (Fin.castAdd M q), fun i => w (Fin.natAdd (m + N_U) i)))
              (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
              (fun w₁ _ w₂ _ heq => by
                funext q; cases q using Fin.addCases with
                | left a => exact congrFun (congrArg Prod.fst heq) a
                | right b => exact congrFun (congrArg Prod.snd heq) b)
              (fun ⟨z, X⟩ hzx => ⟨Fin.append z X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have h := (Finset.mem_filter.mp hzx).2
                simpa [P, castV] using h⟩, by ext i <;> simp⟩)
          have heq2 : (Finset.univ.filter fun u : Fin (m + N_U + M) → ZMod (p ^ (t - 1)) => P u).card =
            (Finset.univ.filter fun zx :
              (Fin (m + N_U) → ZMod (p ^ (t - 1))) × (Fin M → ZMod (p ^ (t - 1))) =>
              evalCubicLinear (p ^ (t - 1)) C' a' L' zx.1 zx.2 = 0).card := by
            refine Finset.card_bij
              (fun u _ => (fun q => u (Fin.castAdd M q), fun i => u (Fin.natAdd (m + N_U) i)))
              (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
              (fun u₁ _ u₂ _ heq => by
                funext q; cases q using Fin.addCases with
                | left a => exact congrFun (congrArg Prod.fst heq) a
                | right b => exact congrFun (congrArg Prod.snd heq) b)
              (fun ⟨z, X⟩ hzx => ⟨Fin.append z X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have h := (Finset.mem_filter.mp hzx).2
                simpa [P] using h⟩, by ext i <;> simp⟩)
          rw [heq1, heq2] at hcv
          exact hcv
        have hpos : 0 < (p ^ (t - 1)) ^ (m + N_U + M) := pow_pos (pow_pos hp.pos _) _
        have hmul : (p ^ (t - 1)) ^ (m + N_U + M) * (p ^ t) ^ (m + N_U + M) ≤
            (p ^ (t - 1)) ^ (m + N_U + M) *
              (p ^ (t + rW) * (Finset.univ.filter fun zx :
                (Fin (m + N_U) → ZMod (p ^ t)) × (Fin M → ZMod (p ^ t)) =>
                evalCubicLinear (p ^ t) C a L zx.1 zx.2 = 0).card) := by
          calc (p ^ (t - 1)) ^ (m + N_U + M) * (p ^ t) ^ (m + N_U + M)
              ≤ (p ^ (t - 1 + rW) * (Finset.univ.filter fun zx :
                  (Fin (m + N_U) → ZMod (p ^ (t - 1))) × (Fin M → ZMod (p ^ (t - 1))) =>
                  evalCubicLinear (p ^ (t - 1)) C' a' L' zx.1 zx.2 = 0).card) *
                  (p ^ t) ^ (m + N_U + M) := Nat.mul_le_mul_right _ hih
            _ = p ^ (t - 1 + rW) * ((p ^ t) ^ (m + N_U + M) *
                  (Finset.univ.filter fun zx :
                    (Fin (m + N_U) → ZMod (p ^ (t - 1))) × (Fin M → ZMod (p ^ (t - 1))) =>
                    evalCubicLinear (p ^ (t - 1)) C' a' L' zx.1 zx.2 = 0).card) := by ring
            _ = p ^ (t - 1 + rW) * ((p ^ (t - 1)) ^ (m + N_U + M) *
                  (Finset.univ.filter fun zx :
                    (Fin (m + N_U) → ZMod (p ^ t)) × (Fin M → ZMod (p ^ t)) =>
                    evalCubicLinear (p ^ (t - 1)) C' a' L' (castV zx).1 (castV zx).2 = 0).card) := by
                  rw [← hcast_card]
            _ ≤ (p ^ (t - 1)) ^ (m + N_U + M) * (p ^ (t + rW) *
                  (Finset.univ.filter fun zx :
                    (Fin (m + N_U) → ZMod (p ^ t)) × (Fin M → ZMod (p ^ t)) =>
                    evalCubicLinear (p ^ t) C a L zx.1 zx.2 = 0).card) := by
                  rw [mul_left_comm]
                  refine Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ hlifts)
                  exact Nat.pow_le_pow_right hp.pos (by omega)
        exact Nat.le_of_mul_le_mul_left hmul hpos
    · -- Branch 2: not all coefficients are divisible by p
      by_cases haff : ∃ (i₀ : Fin M) (w₀ : Fin (m + N_U) → ZMod p),
          (a i₀ : ZMod p) + evalMod p w₀ (L i₀) ≠ 0
      · obtain ⟨i₀, w₀, hw₀⟩ := haff
        have hstep := card_zeros_of_affine_nonzero (p := p) ht C a hL i₀ hw₀
        refine hstep.trans (Nat.mul_le_mul_right _ ?_)
        exact Nat.pow_le_pow_right hp.pos (by omega)
      · push Not at haff
        -- All affine factors vanish mod p, hence p ∣ a and p ∣ L
        have ha_dvd : ∀ i : Fin M, (p : ℤ) ∣ a i := by
          intro i
          have h0 := haff i 0
          have hL0 : evalMod p (0 : Fin (m + N_U) → ZMod p) (L i) = 0 := by
            unfold evalMod
            have hhom := isHomogeneous_map (Int.castRingHom (ZMod p)) (hL i)
            rw [(map (Int.castRingHom (ZMod p)) (L i)).as_sum, map_sum]
            refine Finset.sum_eq_zero fun d hd => ?_
            have hdeg : d.degree = 1 := by
              by_contra h; exact (mem_support_iff.mp hd) (hhom.coeff_eq_zero h)
            have hne0 : d ≠ 0 := fun h => by rw [h] at hdeg; simp at hdeg
            obtain ⟨q, hq⟩ := Finsupp.support_nonempty_iff.mpr hne0
            rw [eval_monomial]
            have hp0 : d.prod (fun l e => (0 : Fin (m + N_U) → ZMod p) l ^ e) = 0 := by
              rw [Finsupp.prod]; refine Finset.prod_eq_zero hq ?_
              simp [zero_pow (Finsupp.mem_support_iff.mp hq)]
            rw [hp0, mul_zero]
          rw [hL0, add_zero] at h0
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a i) p).mp h0
        have hL_dvd : ∀ (i : Fin M) (d : Fin (m + N_U) →₀ ℕ), (p : ℤ) ∣ (L i).coeff d := by
          intro i
          refine coeff_dvd_of_isHomogeneous_one (hL i) fun w => ?_
          have hw := haff i w
          have ha0 : (a i : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (a i) p).mpr (ha_dvd i)
          rwa [ha0, zero_add] at hw
        have hquadU1 : ∀ d, 2 ≤ (∑ j : Fin N_U, d (Fin.natAdd m j)) → (p : ℤ) ∣ C.coeff d :=
          fun d hd => dvd_trans (dvd_pow_self (p : ℤ) (by omega)) (hquadU d hd)
        -- Some monomial d₀ of C is not divisible by p
        have hex_d0 : ∃ d₀ : Fin (m + N_U) →₀ ℕ, ¬ (p : ℤ) ∣ C.coeff d₀ := by
          by_contra hallC
          push Not at hallC
          exact hall_div ⟨hallC, ha_dvd, hL_dvd⟩
        obtain ⟨d₀, hd₀_ndvd⟩ := hex_d0
        -- d₀ has ∑_j d₀(m+j) = 1, so some j₀ : Fin N_U has d₀ = dS.mapDomain castAdd + single (m+j₀) 1
        have hd₀_sum1 : ∑ j : Fin N_U, d₀ (Fin.natAdd m j) = 1 := by
          have hne0 : ∑ j : Fin N_U, d₀ (Fin.natAdd m j) ≠ 0 := by
            intro h0
            have hall0 : ∀ j : Fin N_U, d₀ (Fin.natAdd m j) = 0 := fun j =>
              (Finset.sum_eq_zero_iff.mp h0) j (Finset.mem_univ j)
            exact hd₀_ndvd (by rw [hpureS d₀ hall0]; exact dvd_zero _)
          have hlt2 : ¬ 2 ≤ ∑ j : Fin N_U, d₀ (Fin.natAdd m j) := fun h2 =>
            hd₀_ndvd (hquadU1 d₀ h2)
          omega
        have hex_j0 : ∃ j₀ : Fin N_U, d₀ (Fin.natAdd m j₀) = 1 ∧
            ∀ j : Fin N_U, j ≠ j₀ → d₀ (Fin.natAdd m j) = 0 := by
          have hex : ∃ j₀ : Fin N_U, d₀ (Fin.natAdd m j₀) ≠ 0 := by
            by_contra hall; push Not at hall
            have : ∑ j : Fin N_U, d₀ (Fin.natAdd m j) = 0 := Finset.sum_eq_zero fun j _ => hall j
            omega
          obtain ⟨j₀, hj₀⟩ := hex
          have hle1 : d₀ (Fin.natAdd m j₀) ≤ 1 := by
            rw [← hd₀_sum1]
            exact Finset.single_le_sum (f := fun l : Fin N_U => d₀ (Fin.natAdd m l)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀)
          have hj1 : d₀ (Fin.natAdd m j₀) = 1 := by omega
          refine ⟨j₀, hj1, fun j hj => ?_⟩
          have := Finset.add_sum_erase Finset.univ (fun l : Fin N_U => d₀ (Fin.natAdd m l))
            (Finset.mem_univ j₀)
          have hrest : ∑ l ∈ Finset.univ.erase j₀, d₀ (Fin.natAdd m l) = 0 := by omega
          exact (Finset.sum_eq_zero_iff.mp hrest) j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
        obtain ⟨j₀, hj₀, hj₀_other⟩ := hex_j0
        let dS : Fin m →₀ ℕ := d₀.comapDomain (Fin.castAdd N_U) (Fin.castAdd_injective m N_U).injOn
        have hd₀_eq : d₀ = dS.mapDomain (Fin.castAdd N_U) + Finsupp.single (Fin.natAdd m j₀) 1 := by
          ext q
          rw [Finsupp.add_apply]
          by_cases hq : q.val < m
          · have hq' : q = Fin.castAdd N_U ⟨q.val, hq⟩ := Fin.ext rfl
            have hne : q ≠ Fin.natAdd m j₀ := fun h => by subst h; simp at hq
            rw [Finsupp.single_eq_of_ne hne, add_zero, hq',
              Finsupp.mapDomain_apply_of_injective (Fin.castAdd_injective m N_U), Finsupp.comapDomain_apply]
          · have hq' : q = Fin.natAdd m ⟨q.val - m, by omega⟩ := Fin.ext (by dsimp; omega)
            have h0 : dS.mapDomain (Fin.castAdd N_U) q = 0 := by
              apply Finsupp.mapDomain_notin_range
              rintro ⟨a, ha⟩; have := a.isLt; have := congrArg Fin.val ha; dsimp at this; omega
            rw [h0, zero_add, hq']
            by_cases hlj : (⟨q.val - m, by omega⟩ : Fin N_U) = j₀
            · rw [hlj, Finsupp.single_eq_same, hj₀]
            · rw [hj₀_other _ hlj, Finsupp.single_eq_of_ne (fun h => hlj (Fin.natAdd_injective _ _ h))]
        -- Now Q := uLinearCoeff C j₀ is homogeneous of degree 2 and has a coefficient not divisible by p
        set Q := uLinearCoeff C j₀
        have hQ_hom : Q.IsHomogeneous 2 := isHomogeneous_uLinearCoeff hC j₀
        have hQ_ndvd : ¬ (p : ℤ) ∣ Q.coeff dS := by
          rw [coeff_uLinearCoeff, ← hd₀_eq]; exact hd₀_ndvd
        by_cases hrW1 : rW = 1
        · -- Subcase rW = 1: necessarily t = 1, b = 0; equation mod p is homogeneous linear in z_U!
          have ht1 : t = 1 := by omega
          subst ht1
          have hcard1 : ∀ (q : ℕ) [NeZero q], q = p →
              (Finset.univ.filter fun zx : (Fin (m + N_U) → ZMod q) × (Fin M → ZMod q) =>
                evalCubicLinear q C a L zx.1 zx.2 = 0).card =
              (Finset.univ.filter fun zx : (Fin (m + N_U) → ZMod p) × (Fin M → ZMod p) =>
                evalCubicLinear p C a L zx.1 zx.2 = 0).card := by
            rintro _ _ rfl; convert rfl
          rw [hcard1 (p ^ 1) (pow_one p), pow_one, hrW1]
          -- For every fixed (s, X), zU ↦ evalCubicLinear p C a L (Fin.append s zU) X is linear!
          have hper_sX : ∀ (s : Fin m → ZMod p) (X : Fin M → ZMod p),
              p ^ N_U ≤ p * (Finset.univ.filter fun zU : Fin N_U → ZMod p =>
                evalCubicLinear p C a L (Fin.append s zU) X = 0).card := by
            intro s X
            let f : (Fin N_U → ZMod p) →ₗ[ZMod p] ZMod p :=
              { toFun := fun zU => ∑ j : Fin N_U, zU j * evalMod p s (uLinearCoeff C j)
                map_add' := fun u v => by simp [add_mul, Finset.sum_add_distrib]
                map_smul' := fun c u => by simp [mul_assoc, Finset.mul_sum] }
            have hev_eq : ∀ zU : Fin N_U → ZMod p,
                evalCubicLinear p C a L (Fin.append s zU) X = f zU := fun zU => by
              unfold evalCubicLinear
              have hsum0 : (∑ i : Fin M, X i * ((a i : ZMod p) + evalMod p (Fin.append s zU) (L i))) = 0 :=
                Finset.sum_eq_zero fun i _ => by rw [haff i, mul_zero]
              rw [hsum0, add_zero]
              exact evalMod_p_eq_sum_uLinearCoeff hpureS hquadU1 s zU
            have hker : (Finset.univ.filter fun zU : Fin N_U → ZMod p =>
                evalCubicLinear p C a L (Fin.append s zU) X = 0).card =
                Nat.card f.toAddMonoidHom.ker := by
              simp_rw [hev_eq]
              rw [← Fintype.card_subtype, Nat.card_eq_fintype_card]
              exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)
            rw [hker]
            have hlag : Nat.card (Fin N_U → ZMod p) =
                Nat.card f.toAddMonoidHom.range * Nat.card f.toAddMonoidHom.ker := by
              have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.toAddMonoidHom.ker
              have h2 : Nat.card ((Fin N_U → ZMod p) ⧸ f.toAddMonoidHom.ker) =
                  Nat.card f.toAddMonoidHom.range :=
                Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f.toAddMonoidHom).toEquiv
              rw [h2] at h1
              exact h1
            have hdom : Nat.card (Fin N_U → ZMod p) = p ^ N_U := by
              rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
            have hr_le : Nat.card f.toAddMonoidHom.range ≤ p := by
              have := Nat.card_le_card_of_injective (Subtype.val : f.toAddMonoidHom.range → ZMod p) Subtype.val_injective
              rwa [Nat.card_zmod] at this
            rw [← hdom, hlag]
            exact Nat.mul_le_mul_right _ hr_le
          -- Sum hper_sX over all (s, X)
          have hsum_eq :
              (Finset.univ.filter fun zx : (Fin (m + N_U) → ZMod p) × (Fin M → ZMod p) =>
                evalCubicLinear p C a L zx.1 zx.2 = 0).card =
              ∑ sX : (Fin m → ZMod p) × (Fin M → ZMod p),
                (Finset.univ.filter fun zU : Fin N_U → ZMod p =>
                  evalCubicLinear p C a L (Fin.append sX.1 zU) sX.2 = 0).card := by
            rw [← Finset.card_sigma]
            refine Finset.card_bij
              (fun zx _ => ⟨(fun a => zx.1 (Fin.castAdd N_U a), zx.2), fun j => zx.1 (Fin.natAdd m j)⟩)
              (fun ⟨w, X⟩ h => Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  have h' := (Finset.mem_filter.mp h).2
                  have hw : Fin.append (fun a => w (Fin.castAdd N_U a)) (fun j => w (Fin.natAdd m j)) = w := by
                    funext q; cases q using Fin.addCases <;> simp
                  rwa [hw]⟩⟩)
              (fun ⟨w₁, X₁⟩ _ ⟨w₂, X₂⟩ _ heq => by
                have h1 : (fun a => w₁ (Fin.castAdd N_U a), X₁) = (fun a => w₂ (Fin.castAdd N_U a), X₂) :=
                  congrArg Sigma.fst heq
                have h2 : (fun j => w₁ (Fin.natAdd m j)) = fun j => w₂ (Fin.natAdd m j) := by
                  have := congrArg Sigma.snd heq; simpa using this
                refine Prod.ext (funext fun q => ?_) (by have h := congrArg Prod.snd h1; exact h)
                cases q using Fin.addCases with
                | left a => have h := congrArg Prod.fst h1; exact congrFun h a
                | right j => exact congrFun h2 j)
              (fun ⟨⟨s, X⟩, zU⟩ h => ⟨(Fin.append s zU, X), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp (Finset.mem_sigma.mp h).2).2⟩, by
                refine Sigma.ext (Prod.ext (funext fun a => by simp) rfl) (heq_of_eq (funext fun j => by simp))⟩)
          have htot : p ^ (m + N_U + M) ≤
              p * (Finset.univ.filter fun zx : (Fin (m + N_U) → ZMod p) × (Fin M → ZMod p) =>
                evalCubicLinear p C a L zx.1 zx.2 = 0).card := by
            rw [hsum_eq, Finset.mul_sum]
            calc p ^ (m + N_U + M)
                = (p ^ m * p ^ M) * p ^ N_U := by rw [← pow_add, ← pow_add]; congr 1; omega
              _ = ∑ _sX : (Fin m → ZMod p) × (Fin M → ZMod p), p ^ N_U := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
                      Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
              _ ≤ _ := Finset.sum_le_sum fun sX _ => hper_sX sX.1 sX.2
          exact htot.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) p))
        · -- Subcase 2 ≤ rW: Q = uLinearCoeff C j₀ is nonzero as a function on (ZMod p)^m!
          have hrW2 : 2 ≤ rW := by omega
          have hQ_ne : ∃ s₀ : Fin m → ZMod p, evalMod p s₀ Q ≠ 0 := by
            by_contra hall0
            push Not at hall0
            exact hQ_ndvd (coeff_dvd_of_quad_subspace (d := m) (isHomogeneous_map _ hQ_hom)
              (fun y _ => hall0 y) (fun a _ => a.isLt))
          obtain ⟨s₀, hs₀⟩ := hQ_ne
          set Qbar := map (Int.castRingHom (ZMod p)) Q
          have hQbar_deg : Qbar.totalDegree ≤ 2 * (p - 1) := by
            have h2 : Qbar.totalDegree ≤ 2 := (isHomogeneous_map _ hQ_hom).totalDegree_le
            have hp2 : 2 ≤ p := hp.two_le
            omega
          have hsupp := card_le_mul_card_support Qbar hQbar_deg ⟨s₀, hs₀⟩
          set GoodS := Finset.univ.filter fun sbar : Fin m → ZMod p => evalMod p sbar Q ≠ 0
          have hGoodS_ge : p ^ m ≤ p ^ 2 * GoodS.card := by simpa [GoodS, Qbar, evalMod] using hsupp
          -- Combine (w, X) into one polynomial F_comb in m + N_U + M variables
          set F_comb : MvPolynomial (Fin (m + N_U + M)) ℤ := combineCubicLinear C a L
          let j_comb : Fin (m + N_U + M) := Fin.castAdd M (Fin.natAdd m j₀)
          have hp_t : p * p ^ (t - 1) = p ^ t := by rw [← pow_succ', Nat.sub_add_cancel ht]
          have : NeZero (p ^ (t - 1)) := ⟨pow_ne_zero (t - 1) hp.ne_zero⟩
          -- For every (sbar ∈ GoodS, s_hi : Fin m → Fin (p^(t-1)), u_rest, X), lift coordinate j_comb!
          let Other := {q : Fin (m + N_U + M) // q ≠ j_comb ∧ m ≤ q.val}
          have hcard_Other : Fintype.card Other = N_U - 1 + M := by
            have hN_U_pos : 1 ≤ N_U := Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 j₀
            let eO : Other ≃ ({j : Fin N_U // j ≠ j₀} ⊕ Fin M) :=
              { toFun := fun ⟨q, hne, hge⟩ =>
                  if h : q.val < m + N_U then
                    Sum.inl ⟨⟨q.val - m, by omega⟩, fun hj => hne (Fin.ext (by
                      have := congrArg Fin.val hj; dsimp [j_comb] at this ⊢; omega))⟩
                  else Sum.inr ⟨q.val - (m + N_U), by omega⟩
                invFun := Sum.elim
                  (fun ⟨j, hj⟩ => ⟨Fin.castAdd M (Fin.natAdd m j),
                    fun h => hj (Fin.natAdd_injective _ _ (Fin.castAdd_injective _ _ h)), by simp⟩)
                  (fun i => ⟨Fin.natAdd (m + N_U) i,
                    fun h => by have := congrArg Fin.val h; dsimp [j_comb] at this; omega, by dsimp; omega⟩)
                left_inv := fun ⟨q, hne, hge⟩ => by
                  dsimp only; split_ifs with h <;> exact Subtype.ext (Fin.ext (by dsimp; omega))
                right_inv := fun x => by
                  rcases x with ⟨j, hj⟩ | i
                  · have h : (Fin.castAdd M (Fin.natAdd m j)).val < m + N_U := by simp
                    simp only [Sum.elim_inl, h, ↓reduceDIte]
                    congr 1; exact Subtype.ext (Fin.ext (by dsimp; omega))
                  · have h : ¬ (Fin.natAdd (m + N_U) i).val < m + N_U := by simp
                    simp only [Sum.elim_inr, h, ↓reduceDIte]
                    congr 1; exact Fin.ext (by dsimp; omega) }
            rw [Fintype.card_congr eO, Fintype.card_sum, Fintype.card_subtype_compl,
              Fintype.card_fin, Fintype.card_unique, Fintype.card_fin]
          let S_hi := Fin m → Fin (p ^ (t - 1))
          let Rest := Other → ZMod (p ^ t)
          -- For each (sbar ∈ GoodS, shi : S_hi, rest : Rest), produce a zero of F_comb mod p^t
          have hlift_ex : ∀ (sbar : Fin m → ZMod p) (_hs : evalMod p sbar Q ≠ 0)
              (shi : S_hi) (rest : Rest),
              ∃ w : Fin (m + N_U + M) → ZMod (p ^ t),
                evalMod (p ^ t) w F_comb = 0 ∧
                (∀ a : Fin m, w (Fin.castAdd M (Fin.castAdd N_U a)) =
                  (((sbar a).val + p * (shi a).val : ℕ) : ZMod (p ^ t))) ∧
                (∀ o : Other, w o.1 = rest o) := by
            intro sbar hsbar shi rest
            -- Build base integer vector x0 with coordinate j_comb = 0
            let uInt_other : Fin N_U → ℤ := fun j =>
              if h : j = j₀ then 0
              else ((rest ⟨Fin.castAdd M (Fin.natAdd m j),
                fun he => h (Fin.natAdd_injective _ _ (Fin.castAdd_injective _ _ he)), by simp⟩).val : ℤ)
            let sInt : Fin m → ℤ := fun a => ((sbar a).val + p * (shi a).val : ℕ)
            let XInt : Fin M → ℤ := fun i =>
              ((rest ⟨Fin.natAdd (m + N_U) i,
                fun he => by have := congrArg Fin.val he; dsimp [j_comb] at this; omega, by dsimp; omega⟩).val : ℤ)
            -- Choose mod-p value r0 for coordinate j₀ so evalMod p = 0
            let ubar_other : Fin N_U → ZMod p := fun j => (uInt_other j : ZMod p)
            let rem : ZMod p := ∑ j ∈ Finset.univ.erase j₀, ubar_other j * evalMod p sbar (uLinearCoeff C j)
            let r0 : ZMod p := -(rem * (evalMod p sbar Q)⁻¹)
            let uInt : Fin N_U → ℤ := fun j => if j = j₀ then (r0.val : ℤ) else uInt_other j
            let x0 : Fin (m + N_U + M) → ℤ := Fin.append (Fin.append sInt uInt) XInt
            have hx0_mod : (fun q => (x0 q : ZMod p)) =
                Fin.append (Fin.append sbar (fun j => if j = j₀ then r0 else ubar_other j))
                  (fun i => (XInt i : ZMod p)) := by
              funext q
              cases q using Fin.addCases with
              | left w =>
                cases w using Fin.addCases with
                | left a => simp [x0, sInt, ZMod.natCast_zmod_val]
                | right j =>
                  by_cases hj : j = j₀ <;>
                    simp [x0, uInt, ubar_other, hj, ZMod.natCast_zmod_val]
              | right i => simp [x0]
            have hx0_zero : (p : ℤ) ∣ eval x0 F_comb := by
              refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_
              rw [← evalMod_intCast, hx0_mod]
              have hcomb : evalMod p (Fin.append (Fin.append sbar (fun j => if j = j₀ then r0 else ubar_other j))
                  (fun i => (XInt i : ZMod p))) F_comb =
                  evalCubicLinear p C a L (Fin.append sbar (fun j => if j = j₀ then r0 else ubar_other j))
                    (fun i => (XInt i : ZMod p)) := by
                unfold F_comb evalMod evalCubicLinear
                rw [show map (Int.castRingHom (ZMod p)) (combineCubicLinear C a L) =
                  combineCubicLinear (map (Int.castRingHom (ZMod p)) C)
                    (fun i => (a i : ZMod p)) (fun i => map (Int.castRingHom (ZMod p)) (L i)) by
                  unfold combineCubicLinear; simp [map_rename]]
                rw [eval_combineCubicLinear]
                rfl
              rw [hcomb]
              unfold evalCubicLinear
              have hsum0 : (∑ i : Fin M, (XInt i : ZMod p) *
                  ((a i : ZMod p) + evalMod p
                    (Fin.append sbar (fun j => if j = j₀ then r0 else ubar_other j)) (L i))) = 0 :=
                Finset.sum_eq_zero fun i _ => by rw [haff i, mul_zero]
              rw [hsum0, add_zero, evalMod_p_eq_sum_uLinearCoeff hpureS hquadU1,
                ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
              have hrest_eq : (∑ j ∈ Finset.univ.erase j₀,
                  (if j = j₀ then r0 else ubar_other j) * evalMod p sbar (uLinearCoeff C j)) = rem := by
                refine Finset.sum_congr rfl fun j hj => ?_
                simp [(Finset.mem_erase.mp hj).1]
              have hinv : (evalMod p sbar Q)⁻¹ * evalMod p sbar (uLinearCoeff C j₀) = 1 :=
                inv_mul_cancel₀ hsbar
              rw [hrest_eq]
              simp only [↓reduceIte, r0, neg_mul, mul_assoc, hinv, mul_one, neg_add_cancel]
            have hx0_der : ¬ (p : ℤ) ∣ eval x0 (pderiv j_comb F_comb) := by
              intro hdvd
              apply hsbar
              have h0 : evalMod p (fun q => (x0 q : ZMod p)) (pderiv j_comb F_comb) = 0 := by
                rw [evalMod_intCast]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
              rw [hx0_mod] at h0
              -- pderiv j_comb F_comb mod p = pderiv (Fin.natAdd m j₀) C (since p ∣ L)
              have hpd_eq : evalMod p
                  (Fin.append (Fin.append sbar (fun j => if j = j₀ then r0 else ubar_other j))
                    (fun i => (XInt i : ZMod p))) (pderiv j_comb F_comb) =
                  evalMod p sbar Q := by
                unfold F_comb evalMod
                rw [← pderiv_map]
                have hmapF : map (Int.castRingHom (ZMod p)) (combineCubicLinear C a L) =
                    rename (Fin.castAdd M) (map (Int.castRingHom (ZMod p)) C) := by
                  unfold combineCubicLinear
                  simp only [map_add, map_sum, map_mul, map_X, map_C, map_rename]
                  have hzero : (∑ i : Fin M, X (Fin.natAdd (m + N_U) i) *
                      (MvPolynomial.C (Int.castRingHom (ZMod p) (a i)) +
                        rename (Fin.castAdd M) (map (Int.castRingHom (ZMod p)) (L i)))) = 0 := by
                    refine Finset.sum_eq_zero fun i _ => ?_
                    have ha0 : ((a i : ℤ) : ZMod p) = 0 :=
                      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (ha_dvd i)
                    have hL0 : map (Int.castRingHom (ZMod p)) (L i) = 0 :=
                      map_eq_zero_of_coeff_dvd (hL_dvd i)
                    simp [ha0, hL0]
                  rw [hzero, add_zero]
                rw [hmapF]
                have hpd_ren : pderiv j_comb (rename (Fin.castAdd M) (map (Int.castRingHom (ZMod p)) C)) =
                    rename (Fin.castAdd M) (pderiv (Fin.natAdd m j₀) (map (Int.castRingHom (ZMod p)) C)) := by
                  -- Directly via as_sum of Cbar
                  set Cbar := map (Int.castRingHom (ZMod p)) C
                  rw [Cbar.as_sum, map_sum, map_sum, map_sum, map_sum]
                  refine Finset.sum_congr rfl fun d _ => ?_
                  rw [rename_monomial, pderiv_monomial, pderiv_monomial, rename_monomial]
                  have hval : d.mapDomain (Fin.castAdd M) j_comb = d (Fin.natAdd m j₀) :=
                    Finsupp.mapDomain_apply_of_injective (Fin.castAdd_injective (m + N_U) M) d (Fin.natAdd m j₀)
                  have he : d.mapDomain (Fin.castAdd M) - Finsupp.single j_comb 1 =
                      (d - Finsupp.single (Fin.natAdd m j₀) 1).mapDomain (Fin.castAdd M) := by
                    refine Finsupp.ext fun q => ?_
                    cases q using Fin.addCases with
                    | left w =>
                      rw [Finsupp.tsub_apply, Finsupp.mapDomain_apply_of_injective (Fin.castAdd_injective (m + N_U) M),
                        Finsupp.mapDomain_apply_of_injective (Fin.castAdd_injective (m + N_U) M), Finsupp.tsub_apply]
                      by_cases hw : w = Fin.natAdd m j₀
                      · subst hw; simp [j_comb]
                      · have hne : Fin.castAdd M w ≠ j_comb := fun h => hw (Fin.castAdd_injective _ _ h)
                        simp [hw, hne]
                    | right i =>
                      have hnot : ∀ f : Fin (m + N_U) →₀ ℕ, f.mapDomain (Fin.castAdd M) (Fin.natAdd (m + N_U) i) = 0 :=
                        fun f => Finsupp.mapDomain_notin_range _ _ (by
                          rintro ⟨a, ha⟩; have := a.isLt; have := congrArg Fin.val ha; dsimp at this; omega)
                      have hne : Fin.natAdd (m + N_U) i ≠ j_comb := fun h => by
                        have := congrArg Fin.val h; dsimp [j_comb] at this; omega
                      simp [Finsupp.tsub_apply, hnot, hne]
                  rw [hval, he]
                rw [hpd_ren, eval_rename]
                have hcomp : Fin.append (Fin.append sbar (fun j => if j = j₀ then r0 else ubar_other j))
                    (fun i => (XInt i : ZMod p)) ∘ Fin.castAdd M =
                    Fin.append sbar (fun j => if j = j₀ then r0 else ubar_other j) := by
                  funext w; exact Fin.append_left _ _ w
                rw [hcomp, pderiv_map]
                exact evalMod_p_pderiv_eq_uLinearCoeff hquadU1 j₀ sbar _
              rwa [hpd_eq] at h0
            obtain ⟨x', hx'_dvd, hx'_eq, _⟩ := exists_lift_pow F_comb j_comb x0 hx0_zero hx0_der t ht
            refine ⟨fun q => (x' q : ZMod (p ^ t)), ?_, ?_, ?_⟩
            · rw [evalMod_intCast]
              exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ t)).mpr hx'_dvd
            · intro a
              have hne : Fin.castAdd M (Fin.castAdd N_U a) ≠ j_comb := fun h => by
                have := congrArg Fin.val h; dsimp [j_comb] at this; omega
              change ((x' _ : ℤ) : ZMod (p ^ t)) = _; rw [hx'_eq _ hne]
              simp [x0, sInt]
            · rintro ⟨q, hne, hge⟩
              change ((x' _ : ℤ) : ZMod (p ^ t)) = _; rw [hx'_eq q hne]
              by_cases hq : q.val < m + N_U
              · have hq_eq : q = Fin.castAdd M (Fin.natAdd m ⟨q.val - m, by omega⟩) :=
                  Fin.ext (by dsimp; omega)
                have hjne : (⟨q.val - m, by omega⟩ : Fin N_U) ≠ j₀ := fun h =>
                  hne (hq_eq.trans (congrArg (fun j => Fin.castAdd M (Fin.natAdd m j)) h))
                conv_lhs => rw [hq_eq]
                simp only [x0, Fin.append_left, Fin.append_right, uInt, hjne, ↓reduceIte,
                  ↓reduceDIte, uInt_other, Int.cast_natCast, ZMod.natCast_zmod_val]
                exact congrArg rest (Subtype.ext (by exact hq_eq.symm))
              · have hq_eq : q = Fin.natAdd (m + N_U) ⟨q.val - (m + N_U), by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                conv_lhs => rw [hq_eq]
                simp only [x0, Fin.append_right, XInt, Int.cast_natCast, ZMod.natCast_zmod_val]
                exact congrArg rest (Subtype.ext (by exact hq_eq.symm))
          -- Choose one lifted zero per triple (sbar ∈ GoodS, shi : S_hi, rest : Rest) — injective!
          have hlt_s : ∀ (a : ZMod p) (b : Fin (p ^ (t - 1))), a.val + p * b.val < p ^ t := by
            intro a b; have ha := a.val_lt; have hb : b.val + 1 ≤ p ^ (t - 1) := b.isLt; nlinarith
          choose liftW hlift_zero hlift_s hlift_o using hlift_ex
          let injFn : (Fin m → ZMod p) × S_hi × Rest →
              (Fin (m + N_U) → ZMod (p ^ t)) × (Fin M → ZMod (p ^ t)) := fun p3 =>
            if h : evalMod p p3.1 Q ≠ 0 then
              let w := liftW p3.1 h p3.2.1 p3.2.2
              (fun q => w (Fin.castAdd M q), fun i => w (Fin.natAdd (m + N_U) i))
            else (0, 0)
          have hinj_count : (GoodS ×ˢ ((Finset.univ : Finset S_hi) ×ˢ (Finset.univ : Finset Rest))).card ≤
              (Finset.univ.filter fun zx :
                (Fin (m + N_U) → ZMod (p ^ t)) × (Fin M → ZMod (p ^ t)) =>
                evalCubicLinear (p ^ t) C a L zx.1 zx.2 = 0).card := by
            refine Finset.card_le_card_of_injOn injFn ?_ ?_
            · rintro ⟨sbar, shi, rest⟩ hmem
              have hsbar : evalMod p sbar Q ≠ 0 :=
                (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_coe.mp hmem)).1).2
              refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
              dsimp only [injFn]
              simp only [ne_eq, hsbar, not_false_eq_true, ↓reduceDIte]
              have h0 := hlift_zero sbar hsbar shi rest
              set w := liftW sbar hsbar shi rest
              have hw : w = Fin.append (fun q => w (Fin.castAdd M q)) (fun i => w (Fin.natAdd (m + N_U) i)) := by
                funext q; cases q using Fin.addCases <;> simp
              rw [hw] at h0
              unfold F_comb evalMod at h0
              rw [show map (Int.castRingHom (ZMod (p ^ t))) (combineCubicLinear C a L) =
                combineCubicLinear (map (Int.castRingHom (ZMod (p ^ t))) C)
                  (fun i => (a i : ZMod (p ^ t)))
                  (fun i => map (Int.castRingHom (ZMod (p ^ t))) (L i)) by
                unfold combineCubicLinear; simp [map_rename]] at h0
              rw [eval_combineCubicLinear] at h0
              exact h0
            · rintro ⟨s₁, h₁, r₁⟩ hm₁ ⟨s₂, h₂, r₂⟩ hm₂ heq
              have hs₁ : evalMod p s₁ Q ≠ 0 :=
                (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_coe.mp hm₁)).1).2
              have hs₂ : evalMod p s₂ Q ≠ 0 :=
                (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_coe.mp hm₂)).1).2
              dsimp only [injFn] at heq
              simp only [ne_eq, hs₁, hs₂, not_false_eq_true, ↓reduceDIte] at heq
              have hw_eq : liftW s₁ hs₁ h₁ r₁ = liftW s₂ hs₂ h₂ r₂ := by
                funext q; cases q using Fin.addCases with
                | left a => exact congrFun (congrArg Prod.fst heq) a
                | right i => exact congrFun (congrArg Prod.snd heq) i
              have hs_eq : s₁ = s₂ ∧ h₁ = h₂ := by
                have hpair : ∀ a : Fin m, s₁ a = s₂ a ∧ h₁ a = h₂ a := fun a => by
                  have ha := congrFun hw_eq (Fin.castAdd M (Fin.castAdd N_U a))
                  rw [hlift_s s₁ hs₁ h₁ r₁ a, hlift_s s₂ hs₂ h₂ r₂ a] at ha
                  have hval := congrArg ZMod.val ha
                  rw [ZMod.val_natCast_of_lt (hlt_s _ _), ZMod.val_natCast_of_lt (hlt_s _ _)] at hval
                  have hmod := congrArg (· % p) hval
                  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
                    Nat.mod_eq_of_lt (s₁ a).val_lt, Nat.mod_eq_of_lt (s₂ a).val_lt] at hmod
                  have hsa : s₁ a = s₂ a := ZMod.val_injective p hmod
                  rw [hsa] at hval
                  have hha : h₁ a = h₂ a :=
                    Fin.ext (Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_left_cancel hval))
                  exact ⟨hsa, hha⟩
                exact ⟨funext fun a => (hpair a).1, funext fun a => (hpair a).2⟩
              have hr_eq : r₁ = r₂ := by
                funext o
                have ho := congrFun hw_eq o.1
                rwa [hlift_o s₁ hs₁ h₁ r₁ o, hlift_o s₂ hs₂ h₂ r₂ o] at ho
              rw [hs_eq.1, hs_eq.2, hr_eq]
          have hN_U_pos : 1 ≤ N_U := Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 j₀
          have hprod_card :
              (GoodS ×ˢ ((Finset.univ : Finset S_hi) ×ˢ (Finset.univ : Finset Rest))).card =
              GoodS.card * (p ^ (t - 1)) ^ m * (p ^ t) ^ (N_U - 1 + M) := by
            simp only [Finset.card_product, Finset.card_univ, S_hi, Rest, Fintype.card_fun,
              Fintype.card_fin, ZMod.card, hcard_Other, mul_assoc]
          rw [hprod_card] at hinj_count
          have hexp_N : m + N_U + M = m + 1 + (N_U - 1 + M) := by omega
          calc (p ^ t) ^ (m + N_U + M)
              = (p ^ t) ^ m * p ^ t * (p ^ t) ^ (N_U - 1 + M) := by
                  rw [hexp_N, pow_add, pow_add, pow_one]
            _ = p ^ m * (p ^ (t - 1)) ^ m * p ^ t * (p ^ t) ^ (N_U - 1 + M) := by
                  rw [← hp_t, mul_pow]
            _ ≤ (p ^ 2 * GoodS.card) * (p ^ (t - 1)) ^ m * p ^ t * (p ^ t) ^ (N_U - 1 + M) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hGoodS_ge))
            _ = p ^ (t + 2) * (GoodS.card * (p ^ (t - 1)) ^ m * (p ^ t) ^ (N_U - 1 + M)) := by
                  rw [pow_add]; ring
            _ ≤ p ^ (t + rW) * _ :=
                  Nat.mul_le_mul (Nat.pow_le_pow_right hp.pos (by omega)) hinj_count

end AmitClass3Rank2
