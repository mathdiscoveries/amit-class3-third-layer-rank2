/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.IntermSlice
public import AmitClass3Rank2.NoncyclicAbsorbSetup

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Branch 3, §§23.3–23.4a: `w_+ = 0` closure, plain joint count, and `t ∈ {1, 2}` closures

Proves the intermediate-valuation closures for elementary abelian rank-two third layer
`D = [[G, G], G] ≅ C_p × C_p` across all primes `p ≥ 2` and arbitrary word arity:

1. `weff_le_finrank_W1Space`, `finrank_W1Space_le_mI`, `four_le_mI_add_sI`: basic rank
   inequalities linking `w_eff`, `dim W₁`, `mI`, and `sI`.
2. `fibreBoundWF_interm_wplus_zero`: complete arbitrary-arity closure of `pʳW = ⊥`
   (Theorem 23.3, assuming `2 ≤ w_eff`).
3. `cost_joint_plain`: plain enlarged-slice joint count on `H × G^m` (Theorem 23.4(1)).
4. `even_codim_ker_of_alt`, `card_Lspace_le_p_mul_surj_of_tI_one`,
   `card_Lspace_le_p_mul_surj_of_tI_two`: surjectivity density bounds for `β₊ : L × L → P`
   when `dim P ∈ {1, 2}` (all primes `p ≥ 2`, including the exact `p = 2` radical argument).
5. `fibreBoundWF_interm_t_one_ge6`, `fibreBoundWF_interm_t_two_ge7`: Corollaries 23.4a(1)–(2),
   closing `(t = 1, m + s ≥ 6)` and `(t = 2, m + s ≥ 7)`.
-/

public section

namespace AmitClass3Rank2

open MvPolynomial Multiplicative
open scoped commutatorElement

/-! ### 1. Basic parameter inequalities -/

theorem weff_le_finrank_W1Space {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) :
    weff (p := p) h3 eD ≤ Module.finrank (ZMod p) (W1Space p h3) :=
  LinearMap.finrank_le_finrank_of_surjective
    (Submodule.mkQ_surjective (weffSubspace (p := p) h3 eD))

theorem finrank_W1Space_le_mI {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    {r : ℕ} (hr : 1 ≤ r) :
    Module.finrank (ZMod p) (W1Space p h3) ≤ mI p h3 r := by
  let := derivedThirdQuotCommGroup h3
  let W := commutator G ⧸ derivedThirdLayer G
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have hsub : (powMonoidHom p : W →* W).ker ≤ torsW p h3 (k + 1) := by
    intro w hw
    apply MonoidHom.mem_ker.mpr
    have hwp : w ^ p = 1 := MonoidHom.mem_ker.mp hw
    rw [powMonoidHom_apply, pow_succ' p k, pow_mul, hwp, one_pow]
  have hcard : p ^ Module.finrank (ZMod p) (W1Space p h3) ≤ p ^ mI p h3 (k + 1) := by
    rw [← ModPVec.card_eq_pow_finrank (p := p) W, ModPVec.card_eq_card_ker p W,
      ← card_torsW p hP h3 (k + 1)]
    exact Nat.card_le_card_of_injective (Subgroup.inclusion hsub)
      (Subgroup.inclusion_injective hsub)
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp hcard

theorem four_le_mI_add_sI {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    (hweff : 2 ≤ weff (p := p) h3 eD) {r : ℕ} (hr : 1 ≤ r) (hne : pRW p h3 r ≠ ⊥) :
    4 ≤ mI p h3 r + sI p G r := by
  have hm2 : 2 ≤ mI p h3 r :=
    hweff.trans ((weff_le_finrank_W1Space h3 eD).trans (finrank_W1Space_le_mI hP h3 hr))
  have ht1 : 1 ≤ tI p h3 r := (one_le_tI_or_pRW_bot hP h3 r).resolve_right hne
  have hch : 1 ≤ sI p G r * (sI p G r - 1) / 2 := ht1.trans (tI_le_choose p h3 r)
  have hs2 : 2 ≤ sI p G r := by
    by_contra hlt
    have hs1 : sI p G r ≤ 1 := by omega
    have hz : sI p G r * (sI p G r - 1) = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs1 with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hz] at hch
    omega
  omega

/-! ### 2. Class-3 power identity at `p ^ 2` and quadratic coboundary polynomiality -/

section ClassThreePower

private def sumId (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, i
private def sumSq (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, i ^ 2
private def sumC2 (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, sumId i

private theorem two_mul_sumId (k : ℕ) : 2 * sumId k = k * (k - 1) := by
  induction k with
  | zero => rfl
  | succ n ih =>
    unfold sumId at ih ⊢
    rw [Finset.sum_range_succ, mul_add, ih]
    cases n with
    | zero => simp
    | succ m =>
      have : m + 1 - 1 = m := by omega
      have : m + 1 + 1 - 1 = m + 1 := by omega
      nlinarith

private theorem six_mul_sumSq (k : ℕ) : 6 * sumSq (k + 1) = k * (k + 1) * (2 * k + 1) := by
  induction k with
  | zero => simp [sumSq]
  | succ n ih =>
    unfold sumSq at ih ⊢
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private theorem six_mul_sumC2 (k : ℕ) : 6 * sumC2 (k + 2) = k * (k + 1) * (k + 2) := by
  induction k with
  | zero =>
    simp [sumC2, sumId, Finset.sum_range_succ]
  | succ n ih =>
    unfold sumC2 at ih ⊢
    rw [Finset.sum_range_succ, mul_add, ih]
    have h2 := two_mul_sumId (n + 2)
    have hsub : n + 2 - 1 = n + 1 := by omega
    rw [hsub] at h2
    linarith

private theorem coprime_six_of_prime_ge5 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    Nat.Coprime p 6 := by
  rw [hp.coprime_iff_not_dvd]
  intro hd
  have hle := Nat.le_of_dvd (by decide) hd
  have hcases : p = 5 ∨ p = 6 := by omega
  rcases hcases with rfl | rfl
  · exact absurd hd (by decide)
  · exact absurd hp (by decide)

private theorem prime_dvd_sumSq_sq {p : ℕ} (hp : p.Prime) : p ∣ sumSq (p ^ 2) := by
  by_cases h2 : p = 2
  · subst h2
    have h := six_mul_sumSq 3
    norm_num at h
    have h1 : sumSq 4 = 14 := by omega
    rw [show (2 : ℕ) ^ 2 = 4 from rfl, h1]
    exact ⟨7, rfl⟩
  · by_cases h3 : p = 3
    · subst h3
      have h := six_mul_sumSq 8
      norm_num at h
      have h1 : sumSq 9 = 204 := by omega
      rw [show (3 : ℕ) ^ 2 = 9 from rfl, h1]
      exact ⟨68, rfl⟩
    · have hp5 : 5 ≤ p := by
        have := hp.two_le
        have hne4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
        omega
      have hcop := coprime_six_of_prime_ge5 hp hp5
      have h1 : 1 ≤ p ^ 2 := by nlinarith
      have hmul : 6 * sumSq (p ^ 2) = (p ^ 2 - 1) * p ^ 2 * (2 * (p ^ 2 - 1) + 1) := by
        have h := six_mul_sumSq (p ^ 2 - 1)
        rwa [Nat.sub_add_cancel h1] at h
      have hdvd6 : p ∣ 6 * sumSq (p ^ 2) := by
        rw [hmul]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p (by decide)) _) _
      exact hcop.dvd_of_dvd_mul_left hdvd6

private theorem prime_dvd_sumC2_sq {p : ℕ} (hp : p.Prime) : p ∣ sumC2 (p ^ 2) := by
  by_cases h2 : p = 2
  · subst h2
    have h := six_mul_sumC2 2
    norm_num at h
    have h1 : sumC2 4 = 4 := by omega
    rw [show (2 : ℕ) ^ 2 = 4 from rfl, h1]
    exact ⟨2, rfl⟩
  · by_cases h3 : p = 3
    · subst h3
      have h := six_mul_sumC2 7
      norm_num at h
      have h1 : sumC2 9 = 84 := by omega
      rw [show (3 : ℕ) ^ 2 = 9 from rfl, h1]
      exact ⟨28, rfl⟩
    · have hp5 : 5 ≤ p := by
        have := hp.two_le
        have hne4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
        omega
      have hcop := coprime_six_of_prime_ge5 hp hp5
      have h2le : 2 ≤ p ^ 2 := by nlinarith
      have hmul : 6 * sumC2 (p ^ 2) = (p ^ 2 - 2) * (p ^ 2 - 1) * p ^ 2 := by
        have h := six_mul_sumC2 (p ^ 2 - 2)
        have ha : p ^ 2 - 2 + 1 = p ^ 2 - 1 := by omega
        have hb : p ^ 2 - 2 + 2 = p ^ 2 := by omega
        rwa [ha, hb] at h
      have hdvd6 : p ∣ 6 * sumC2 (p ^ 2) := by
        rw [hmul]
        exact dvd_mul_of_dvd_right (dvd_pow_self p (by decide)) _
      exact hcop.dvd_of_dvd_mul_left hdvd6

private theorem sumId_sq_eq (p : ℕ) : sumId (p ^ 2) = p * (p * (p ^ 2 - 1) / 2) := by
  have h2 := two_mul_sumId (p ^ 2)
  have heven : 2 ∣ p * (p ^ 2 - 1) := by
    rcases Nat.even_or_odd p with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (p ^ 2 - 1), by rw [hk]; ring⟩
    · have hsub : p ^ 2 - 1 = 2 * (2 * k ^ 2 + 2 * k) := by
        have hsq : p ^ 2 = 4 * k ^ 2 + 4 * k + 1 := by rw [hk]; ring
        omega
      exact ⟨p * (2 * k ^ 2 + 2 * k), by rw [hsub]; ring⟩
  have hmul : 2 * (p * (p * (p ^ 2 - 1) / 2)) = p ^ 2 * (p ^ 2 - 1) := by
    calc 2 * (p * (p * (p ^ 2 - 1) / 2))
        = p * (2 * (p * (p ^ 2 - 1) / 2)) := by ring
      _ = p * (p * (p ^ 2 - 1)) := by rw [Nat.mul_div_cancel' heven]
      _ = p ^ 2 * (p ^ 2 - 1) := by ring
  omega

/-- Exact class-3 `ℕ`-power collection formula:
`(x * y) ^ k = ⁅⁅y, x⁆, x⁆⁻¹ ^ sumSq k * ⁅⁅y, x⁆, y⁆⁻¹ ^ sumC2 k *`
`⁅y, x⁆ ^ sumId k * x ^ k * y ^ k`. -/
private theorem mul_pow_class3 {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (x y : G) (k : ℕ) :
    (x * y) ^ k = ⁅⁅y, x⁆, x⁆⁻¹ ^ sumSq k * ⁅⁅y, x⁆, y⁆⁻¹ ^ sumC2 k *
      ⁅y, x⁆ ^ sumId k * x ^ k * y ^ k := by
  let c := ⁅y, x⁆
  let tx := ⁅c, x⁆
  let ty := ⁅c, y⁆
  have htx : ∀ g : G, Commute tx g := fun g =>
    (Subgroup.mem_center_iff.mp (bracket_mem_center h3 (bracket_mem y x) x) g).symm
  have hty : ∀ g : G, Commute ty g := fun g =>
    (Subgroup.mem_center_iff.mp (bracket_mem_center h3 (bracket_mem y x) y) g).symm
  have htxi : ∀ g : G, Commute tx⁻¹ g := fun g => (htx g).inv_left
  have htyi : ∀ g : G, Commute ty⁻¹ g := fun g => (hty g).inv_left
  have hswap_yx : y * x = c * x * y := by
    change y * x = ⁅y, x⁆ * x * y
    rw [commutatorElement_def]; group
  have hswap_xc : x * c = tx⁻¹ * c * x := by
    change x * c = ⁅c, x⁆⁻¹ * c * x
    rw [commutatorElement_def]; group
  have hswap_yc : y * c = ty⁻¹ * c * y := by
    change y * c = ⁅c, y⁆⁻¹ * c * y
    rw [commutatorElement_def]; group
  have hxc_pow : ∀ m : ℕ, x * c ^ m = tx⁻¹ ^ m * c ^ m * x := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      calc x * c ^ (m + 1) = (x * c ^ m) * c := by rw [pow_succ, mul_assoc]
        _ = tx⁻¹ ^ m * c ^ m * (x * c) := by rw [ih]; simp only [mul_assoc]
        _ = tx⁻¹ ^ m * c ^ m * (tx⁻¹ * c * x) := by rw [hswap_xc]
        _ = tx⁻¹ ^ m * (c ^ m * tx⁻¹) * c * x := by simp only [mul_assoc]
        _ = tx⁻¹ ^ m * (tx⁻¹ * c ^ m) * c * x := by rw [(htxi (c ^ m)).symm.eq]
        _ = tx⁻¹ ^ (m + 1) * c ^ (m + 1) * x := by
              rw [pow_succ, pow_succ]; simp only [mul_assoc]
  have hx_pow_c : ∀ n m : ℕ, x ^ n * c ^ m = tx⁻¹ ^ (n * m) * c ^ m * x ^ n := fun n m => by
    induction n with
    | zero => simp
    | succ n ih =>
      calc x ^ (n + 1) * c ^ m = x ^ n * (x * c ^ m) := by rw [pow_succ, mul_assoc]
        _ = x ^ n * (tx⁻¹ ^ m * c ^ m * x) := by rw [hxc_pow m]
        _ = (x ^ n * tx⁻¹ ^ m) * c ^ m * x := by simp only [mul_assoc]
        _ = (tx⁻¹ ^ m * x ^ n) * c ^ m * x := by rw [((htxi (x ^ n)).pow_left m).symm.eq]
        _ = tx⁻¹ ^ m * (x ^ n * c ^ m) * x := by simp only [mul_assoc]
        _ = tx⁻¹ ^ m * (tx⁻¹ ^ (n * m) * c ^ m * x ^ n) * x := by rw [ih]
        _ = (tx⁻¹ ^ m * tx⁻¹ ^ (n * m)) * c ^ m * (x ^ n * x) := by simp only [mul_assoc]
        _ = tx⁻¹ ^ ((n + 1) * m) * c ^ m * x ^ (n + 1) := by
              rw [← pow_add, ← pow_succ, show m + n * m = (n + 1) * m by ring]
  have hyc_pow : ∀ m : ℕ, y * c ^ m = ty⁻¹ ^ m * c ^ m * y := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      calc y * c ^ (m + 1) = (y * c ^ m) * c := by rw [pow_succ, mul_assoc]
        _ = ty⁻¹ ^ m * c ^ m * (y * c) := by rw [ih]; simp only [mul_assoc]
        _ = ty⁻¹ ^ m * c ^ m * (ty⁻¹ * c * y) := by rw [hswap_yc]
        _ = ty⁻¹ ^ m * (c ^ m * ty⁻¹) * c * y := by simp only [mul_assoc]
        _ = ty⁻¹ ^ m * (ty⁻¹ * c ^ m) * c * y := by rw [(htyi (c ^ m)).symm.eq]
        _ = ty⁻¹ ^ (m + 1) * c ^ (m + 1) * y := by
              rw [pow_succ, pow_succ]; simp only [mul_assoc]
  have hy_pow_x : ∀ n : ℕ, y ^ n * x = ty⁻¹ ^ sumId n * c ^ n * x * y ^ n := fun n => by
    induction n with
    | zero => simp [sumId]
    | succ n ih =>
      have hsid : sumId (n + 1) = sumId n + n := Finset.sum_range_succ _ n
      calc y ^ (n + 1) * x = y * (y ^ n * x) := by rw [pow_succ', mul_assoc]
        _ = y * (ty⁻¹ ^ sumId n * c ^ n * x * y ^ n) := by rw [ih]
        _ = (y * ty⁻¹ ^ sumId n) * c ^ n * x * y ^ n := by simp only [mul_assoc]
        _ = (ty⁻¹ ^ sumId n * y) * c ^ n * x * y ^ n := by
              rw [((htyi y).pow_left (sumId n)).symm.eq]
        _ = ty⁻¹ ^ sumId n * (y * c ^ n) * x * y ^ n := by simp only [mul_assoc]
        _ = ty⁻¹ ^ sumId n * (ty⁻¹ ^ n * c ^ n * y) * x * y ^ n := by rw [hyc_pow n]
        _ = (ty⁻¹ ^ sumId n * ty⁻¹ ^ n) * c ^ n * (y * x) * y ^ n := by simp only [mul_assoc]
        _ = ty⁻¹ ^ sumId (n + 1) * c ^ n * (c * x * y) * y ^ n := by
              rw [← pow_add, ← hsid, hswap_yx]
        _ = ty⁻¹ ^ sumId (n + 1) * (c ^ n * c) * x * (y * y ^ n) := by simp only [mul_assoc]
        _ = ty⁻¹ ^ sumId (n + 1) * c ^ (n + 1) * x * y ^ (n + 1) := by
              rw [← pow_succ, ← pow_succ']
  induction k with
  | zero => simp [sumSq, sumC2, sumId]
  | succ k ih =>
    have hsq : sumSq (k + 1) = sumSq k + k ^ 2 := Finset.sum_range_succ _ k
    have hc2 : sumC2 (k + 1) = sumC2 k + sumId k := Finset.sum_range_succ _ k
    have hid : sumId (k + 1) = sumId k + k := Finset.sum_range_succ _ k
    calc (x * y) ^ (k + 1)
        = (tx⁻¹ ^ sumSq k * ty⁻¹ ^ sumC2 k * c ^ sumId k * x ^ k * y ^ k) * (x * y) := by
            rw [pow_succ, ih]
      _ = tx⁻¹ ^ sumSq k * ty⁻¹ ^ sumC2 k * c ^ sumId k * x ^ k * (y ^ k * x) * y := by
            simp only [mul_assoc]
      _ = tx⁻¹ ^ sumSq k * ty⁻¹ ^ sumC2 k * c ^ sumId k * x ^ k *
            (ty⁻¹ ^ sumId k * c ^ k * x * y ^ k) * y := by rw [hy_pow_x k]
      _ = tx⁻¹ ^ sumSq k * ty⁻¹ ^ sumC2 k * (c ^ sumId k * x ^ k * ty⁻¹ ^ sumId k) *
            c ^ k * x * y ^ k * y := by simp only [mul_assoc]
      _ = tx⁻¹ ^ sumSq k * ty⁻¹ ^ sumC2 k * (ty⁻¹ ^ sumId k * (c ^ sumId k * x ^ k)) *
            c ^ k * x * y ^ k * y := by
            rw [((htyi (c ^ sumId k * x ^ k)).pow_left (sumId k)).symm.eq]
      _ = tx⁻¹ ^ sumSq k * (ty⁻¹ ^ sumC2 k * ty⁻¹ ^ sumId k) * c ^ sumId k *
            (x ^ k * c ^ k) * x * (y ^ k * y) := by simp only [mul_assoc]
      _ = tx⁻¹ ^ sumSq k * ty⁻¹ ^ sumC2 (k + 1) * c ^ sumId k *
            (tx⁻¹ ^ (k * k) * c ^ k * x ^ k) * x * y ^ (k + 1) := by
            rw [← pow_add, ← hc2, hx_pow_c k k, ← pow_succ]
      _ = tx⁻¹ ^ sumSq k * (ty⁻¹ ^ sumC2 (k + 1) * c ^ sumId k * tx⁻¹ ^ (k * k)) *
            c ^ k * (x ^ k * x) * y ^ (k + 1) := by simp only [mul_assoc]
      _ = tx⁻¹ ^ sumSq k * (tx⁻¹ ^ (k * k) * (ty⁻¹ ^ sumC2 (k + 1) * c ^ sumId k)) *
            c ^ k * x ^ (k + 1) * y ^ (k + 1) := by
            rw [((htxi (ty⁻¹ ^ sumC2 (k + 1) * c ^ sumId k)).pow_left (k * k)).symm.eq,
              ← pow_succ]
      _ = (tx⁻¹ ^ sumSq k * tx⁻¹ ^ (k * k)) * ty⁻¹ ^ sumC2 (k + 1) *
            (c ^ sumId k * c ^ k) * x ^ (k + 1) * y ^ (k + 1) := by simp only [mul_assoc]
      _ = tx⁻¹ ^ sumSq (k + 1) * ty⁻¹ ^ sumC2 (k + 1) * c ^ sumId (k + 1) *
            x ^ (k + 1) * y ^ (k + 1) := by
            rw [← pow_add, ← sq, ← hsq, ← pow_add, ← hid]

/-- When `D` has exponent `p` and `h3` holds, all triple corrections in `(x * y) ^ (p ^ 2)`
vanish for every prime `p ≥ 2`. -/
private theorem mul_pow_sq_class3 {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    (x y : G) :
    (x * y) ^ (p ^ 2) = ⁅y, x⁆ ^ (p * (p * (p ^ 2 - 1) / 2)) * x ^ (p ^ 2) * y ^ (p ^ 2) := by
  have hp : p.Prime := Fact.out
  have htr : ∀ a b c : G, ∀ n : ℕ, p ∣ n → ⁅⁅a, b⁆, c⁆⁻¹ ^ n = 1 := by
    rintro a b c _ ⟨t, rfl⟩
    have hmem : ⁅⁅a, b⁆, c⁆ ∈ thirdLayer (⊤ : Subgroup G) :=
      Subgroup.commutator_mem_commutator (bracket_mem a b) (Subgroup.mem_top c)
    have hdp : ⁅⁅a, b⁆, c⁆ ^ p = 1 := by
      have h := congrArg Subtype.val (elemThirdLayer_pow_p eD ⟨_, hmem⟩)
      rwa [Subgroup.coe_pow, Subgroup.coe_one] at h
    rw [pow_mul, inv_pow, hdp, inv_one, one_pow]
  rw [mul_pow_class3 h3 x y (p ^ 2), htr y x x _ (prime_dvd_sumSq_sq hp),
    htr y x y _ (prime_dvd_sumC2_sq hp), one_mul, one_mul, sumId_sq_eq p]

/-- Bilinear `zpow` map composed with homomorphisms is a polynomial map of degree `2`. -/
private theorem isPolyMap_bilin_zpow {p : ℕ} {Z U V D : Type*} [CommGroup Z] [CommGroup U]
    [CommGroup V] [CommGroup D] (P : U →* V →* D) (κ : D →* Multiplicative (ZMod p)) (c : ℤ)
    (u : Z →* U) (v : Z →* V) :
    IsPolyMap p 2 fun z => toAdd (κ (P (u z) (v z) ^ c)) := by
  let bil : U →* V →* Multiplicative (ZMod p) :=
    { toFun := fun a =>
        { toFun := fun b => κ (P a b ^ c)
          map_one' := by rw [map_one, one_zpow, map_one]
          map_mul' := fun b₁ b₂ => by rw [map_mul, mul_zpow, map_mul] }
      map_one' := MonoidHom.ext fun b => by
        change κ (P 1 b ^ c) = 1
        rw [map_one P, MonoidHom.one_apply, one_zpow, map_one]
      map_mul' := fun a₁ a₂ => MonoidHom.ext fun b => by
        change κ (P (a₁ * a₂) b ^ c) = κ (P a₁ b ^ c) * κ (P a₂ b ^ c)
        rw [map_mul P, MonoidHom.mul_apply, mul_zpow, map_mul] }
  exact IsPolyMap.bilin bil u v

/-- Trilinear map composed with a target character is a polynomial map of degree `3`. -/
private theorem isPolyMap_trilin_comp {p : ℕ} {Z V D : Type*} [CommGroup Z] [CommGroup V]
    [CommGroup D] (T : V →* V →* V →* D) (κ : D →* Multiplicative (ZMod p)) (u : Z →* V) :
    IsPolyMap p 3 fun z => toAdd (κ (T (u z) (u z) (u z))) := by
  let tril : V →* V →* V →* Multiplicative (ZMod p) :=
    { toFun := fun a =>
        { toFun := fun b => κ.comp (T a b)
          map_one' := MonoidHom.ext fun c => by
            change κ (T a 1 c) = 1
            rw [map_one (T a), MonoidHom.one_apply, map_one]
          map_mul' := fun b₁ b₂ => MonoidHom.ext fun c => by
            change κ (T a (b₁ * b₂) c) = κ (T a b₁ c) * κ (T a b₂ c)
            rw [map_mul (T a), MonoidHom.mul_apply, map_mul] }
      map_one' := MonoidHom.ext fun b => MonoidHom.ext fun c => by
        change κ (T 1 b c) = 1
        rw [map_one T, MonoidHom.one_apply, MonoidHom.one_apply, map_one]
      map_mul' := fun a₁ a₂ => MonoidHom.ext fun b => MonoidHom.ext fun c => by
        change κ (T (a₁ * a₂) b c) = κ (T a₁ b c) * κ (T a₂ b c)
        rw [map_mul T, MonoidHom.mul_apply, MonoidHom.mul_apply, map_mul] }
  exact IsPolyMap.trilin tril u u u

/-- A map `f : H → ZMod p` with `f 1 = 0` whose coboundary `f (x * y) - f x - f y` is an
alternating bilinear map is a polynomial map of degree at most `2` (for all `p ≥ 2`). -/
private theorem isPolyMap_of_alt_bilin_coboundary {p : ℕ} [Fact p.Prime] {H : Type*}
    [CommGroup H] (f : H → ZMod p) (hf1 : f 1 = 0)
    (B : H →* H →* Multiplicative (ZMod p)) (hB_self : ∀ x, B x x = 1)
    (hB : ∀ x y, f (x * y) = f x + f y + toAdd (B x y)) :
    IsPolyMap p 2 f := fun N n _ hpn φ => by
  classical
  have hB_symm : ∀ x y, toAdd (B x y) = toAdd (B y x) := fun x y => by
    have h1 := hB x y
    have h2 := hB y x
    rw [mul_comm x y] at h1
    have h3 : f x + f y + toAdd (B x y) = f x + f y + toAdd (B y x) := by
      rw [← h1, h2, add_comm (f y) (f x)]
    exact add_left_cancel h3
  have hf_pow : ∀ (h : H) (k : ℕ), f (h ^ k) = (k : ZMod p) * f h := fun h k => by
    induction k with
    | zero => simp [hf1]
    | succ k ih =>
      rw [pow_succ, hB, ih, map_pow, MonoidHom.pow_apply, hB_self, one_pow, toAdd_one, add_zero]
      push_cast
      ring
  let e : Fin N → H := fun i => φ (ofAdd (Pi.single i 1))
  have hf_prod : ∀ (s : Finset (Fin N)) (k : Fin N → ℕ),
      f (∏ i ∈ s, e i ^ k i) =
        (∑ i ∈ s, (k i : ZMod p) * f (e i)) +
          ∑ i ∈ s, ∑ j ∈ s.filter (fun j => i < j),
            (k i : ZMod p) * (k j : ZMod p) * toAdd (B (e i) (e j)) := by
    intro s k
    induction s using Finset.induction_on with
    | empty => simp [hf1]
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, hB, hf_pow, ih, Finset.sum_insert ha, Finset.sum_insert ha]
      have hB_prod : toAdd (B (e a ^ k a) (∏ i ∈ s, e i ^ k i)) =
          ∑ i ∈ s, (k a : ZMod p) * (k i : ZMod p) * toAdd (B (e a) (e i)) := by
        rw [map_prod, toAdd_prod]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_pow (B (e a ^ k a)), map_pow B, MonoidHom.pow_apply, toAdd_pow, toAdd_pow,
          nsmul_eq_mul, nsmul_eq_mul]
        ring
      have hfilt_a : (insert a s).filter (fun j => a < j) = s.filter (fun j => a < j) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hj, hlt⟩
          · exact absurd hlt (lt_irrefl _)
          · exact ⟨hj, hlt⟩
        · rintro ⟨hj, hlt⟩; exact ⟨Or.inr hj, hlt⟩
      have hrest : ∀ i ∈ s,
          (∑ j ∈ (insert a s).filter (fun j => i < j),
            (k i : ZMod p) * (k j : ZMod p) * toAdd (B (e i) (e j))) =
          (∑ j ∈ s.filter (fun j => i < j),
            (k i : ZMod p) * (k j : ZMod p) * toAdd (B (e i) (e j))) +
            if i < a then (k a : ZMod p) * (k i : ZMod p) * toAdd (B (e a) (e i)) else 0 := by
        intro i hi
        by_cases hia : i < a
        · have hset : (insert a s).filter (fun j => i < j) =
              insert a (s.filter (fun j => i < j)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hj, hlt⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hj, hlt⟩
            · rintro (rfl | ⟨hj, hlt⟩)
              · exact ⟨Or.inl rfl, hia⟩
              · exact ⟨Or.inr hj, hlt⟩
          have ha' : a ∉ s.filter (fun j => i < j) := fun h => ha (Finset.mem_filter.mp h).1
          rw [hset, Finset.sum_insert ha', ite_eq_left hia, hB_symm (e i) (e a)]
          ring
        · have hset : (insert a s).filter (fun j => i < j) = s.filter (fun j => i < j) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hj, hlt⟩
              · exact absurd hlt hia
              · exact ⟨hj, hlt⟩
            · rintro ⟨hj, hlt⟩; exact ⟨Or.inr hj, hlt⟩
          rw [hset, ite_eq_right hia, add_zero]
      have hsplit_s : (∑ i ∈ s, (k a : ZMod p) * (k i : ZMod p) * toAdd (B (e a) (e i))) =
          (∑ j ∈ s.filter (fun j => a < j),
            (k a : ZMod p) * (k j : ZMod p) * toAdd (B (e a) (e j))) +
          (∑ i ∈ s,
            if i < a then (k a : ZMod p) * (k i : ZMod p) * toAdd (B (e a) (e i)) else 0) := by
        rw [← Finset.sum_filter (p := fun i => i < a)]
        rw [← Finset.sum_union]
        · refine Finset.sum_congr ?_ fun _ _ => rfl
          ext i; simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hi
            rcases lt_trichotomy a i with h | rfl | h
            · exact Or.inl ⟨hi, h⟩
            · exact absurd hi ha
            · exact Or.inr ⟨hi, h⟩
          · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
        · rw [Finset.disjoint_left]
          intro i h1 h2
          exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [hB_prod, hfilt_a, Finset.sum_congr rfl hrest, Finset.sum_add_distrib, hsplit_s]
      ring
  let F : MvPolynomial (Fin N) ℤ :=
    (∑ i : Fin N, C ((f (e i)).val : ℤ) * X i) +
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
        C ((toAdd (B (e i) (e j))).val : ℤ) * X i * X j
  refine ⟨F, ?_, fun z => ?_⟩
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine totalDegree_finsetSum_le fun i _ => ?_
      exact (totalDegree_mul _ _).trans
        (Nat.add_le_add (totalDegree_C _).le (totalDegree_X i).le) |>.trans (by norm_num)
    · refine totalDegree_finsetSum_le fun i _ => totalDegree_finsetSum_le fun j _ => ?_
      have h1 : (C ((toAdd (B (e i) (e j))).val : ℤ) * X i : MvPolynomial (Fin N) ℤ).totalDegree
          ≤ 1 := (totalDegree_mul _ _).trans
        (Nat.add_le_add (totalDegree_C _).le (totalDegree_X i).le)
      exact (totalDegree_mul _ _).trans (Nat.add_le_add h1 (totalDegree_X j).le)
  · have hsplit : φ (ofAdd z) = ∏ i : Fin N, e i ^ (z i).val := by
      have h1 : z = ∑ i, (z i).val • (Pi.single i (1 : ZMod n) : Fin N → ZMod n) := by
        funext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · rw [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
        · intro i _ hij
          rw [Pi.smul_apply, Pi.single_eq_of_ne hij.symm, smul_zero]
        · exact fun h => absurd (Finset.mem_univ j) h
      have h2 : ofAdd z =
          ∏ i, ofAdd (Pi.single i (1 : ZMod n) : Fin N → ZMod n) ^ (z i).val := by
        conv_lhs => rw [h1]
        rw [ofAdd_sum]
        exact Finset.prod_congr rfl fun i _ => ofAdd_nsmul _ _
      rw [h2, map_prod]
      exact Finset.prod_congr rfl fun i _ => map_pow φ _ _
    have hcast : ∀ i : Fin N,
        ZMod.castHom hpn (ZMod p) (z i) = ((z i).val : ZMod p) := fun i => by
      rw [← map_natCast (ZMod.castHom hpn (ZMod p)), ZMod.natCast_zmod_val]
    rw [hsplit, hf_prod]
    dsimp only [F]
    rw [evalMod_add]
    congr 1
    · rw [evalMod, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change _ = evalMod p _ (C ((f (e i)).val : ℤ) * X i)
      rw [evalMod_mul, evalMod_C, evalMod_X, hcast i, Int.cast_natCast, ZMod.natCast_zmod_val,
        mul_comm]
    · rw [evalMod, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change _ = evalMod p _ (C ((toAdd (B (e i) (e j))).val : ℤ) * X i * X j)
      rw [evalMod_mul, evalMod_mul, evalMod_C, evalMod_X, evalMod_X, hcast i, hcast j,
        Int.cast_natCast, ZMod.natCast_zmod_val]
      ring

end ClassThreePower

/-! ### 3. Theorem 23.3: complete arbitrary-arity closure of `pʳW = ⊥` (`w_+ = 0`) -/

section WplusZero

private theorem card_commutator_of_pRW_bot {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (h0 : pRW p h3 r = ⊥) :
    Nat.card (commutator G) = p ^ (mI p h3 r + 2) := by
  have h1 : Nat.card (pRW p h3 r) = 1 := Subgroup.card_eq_one.mpr h0
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (derivedThirdLayer G),
    card_W_eq p h3 r, card_torsW p hP h3 r, h1, mul_one, card_derivedThirdLayer eD, pow_add]

private theorem pow_pr_mem_thirdLayer_of_pRW_bot {p : ℕ} {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) {r : ℕ}
    (h0 : pRW p h3 r = ⊥) (a : commutator G) :
    ((a ^ (p ^ r) : commutator G) : G) ∈ thirdLayer (⊤ : Subgroup G) := by
  let := derivedCommGroup h3
  let := derivedThirdQuotCommGroup h3
  have hmem : QuotientGroup.mk' (derivedThirdLayer G) a ^ (p ^ r) ∈ pRW p h3 r :=
    ⟨QuotientGroup.mk' (derivedThirdLayer G) a, rfl⟩
  rw [h0, Subgroup.mem_bot, ← map_pow] at hmem
  exact Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp hmem)

private theorem pow_pr1_eq_one_of_pRW_bot {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (h0 : pRW p h3 r = ⊥) (a : commutator G) :
    a ^ (p ^ (r + 1)) = 1 := by
  have hd := pow_pr_mem_thirdLayer_of_pRW_bot h3 h0 a
  have hp := congrArg Subtype.val (elemThirdLayer_pow_p eD ⟨_, hd⟩)
  rw [Subgroup.coe_pow, Subgroup.coe_one] at hp
  refine Subtype.ext ?_
  rw [Subgroup.coe_pow, Subgroup.coe_one, pow_succ, pow_mul, ← Subgroup.coe_pow]
  exact hp

private theorem zpow_n_eq_one_of_pRW_bot {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (h0 : pRW p h3 r = ⊥) {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n)
    (a : commutator G) : a ^ n = 1 := by
  obtain ⟨t, rfl⟩ := hn
  rw [zpow_mul, zpow_natCast, pow_pr1_eq_one_of_pRW_bot h3 eD h0 a, one_zpow]

private theorem finrank_W1_add_r_sub_one_le_mI {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) (hexpA : p ^ (r + 1) ∣ Monoid.exponent (commutator G))
    (h0 : pRW p h3 r = ⊥) :
    Module.finrank (ZMod p) (W1Space p h3) + (r - 1) ≤ mI p h3 r := by
  let := derivedCommGroup h3
  let := derivedThirdQuotCommGroup h3
  let W := commutator G ⧸ derivedThirdLayer G
  have hp : p.Prime := Fact.out
  have hex : ∃ w₀ : W, w₀ ^ (p ^ (r - 1)) ≠ 1 := by
    by_contra hall
    push Not at hall
    have hA_pr : ∀ a : commutator G, a ^ (p ^ r) = 1 := fun a => by
      have h1 : QuotientGroup.mk' (derivedThirdLayer G) (a ^ (p ^ (r - 1))) = 1 := by
        rw [map_pow]; exact hall _
      have hd : ((a ^ (p ^ (r - 1)) : commutator G) : G) ∈ thirdLayer (⊤ : Subgroup G) :=
        Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp h1)
      have hdp := congrArg Subtype.val (elemThirdLayer_pow_p eD ⟨_, hd⟩)
      rw [Subgroup.coe_pow, Subgroup.coe_one] at hdp
      refine Subtype.ext ?_
      rw [Subgroup.coe_pow, Subgroup.coe_one, show r = (r - 1) + 1 by omega, pow_succ, pow_mul,
        ← Subgroup.coe_pow]
      exact hdp
    have hdvd : p ^ (r + 1) ∣ p ^ r :=
      hexpA.trans (Monoid.exponent_dvd_of_forall_pow_eq_one hA_pr)
    have hle : p ^ (r + 1) ≤ p ^ r := Nat.le_of_dvd (pow_pos hp.pos r) hdvd
    have hlt : p ^ r < p ^ (r + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self r)
    omega
  obtain ⟨w₀, hw₀⟩ := hex
  have hw₀_pr : w₀ ^ (p ^ r) = 1 := by
    have hmem : w₀ ^ (p ^ r) ∈ pRW p h3 r := ⟨w₀, rfl⟩
    rw [h0, Subgroup.mem_bot] at hmem
    exact hmem
  have hord : orderOf w₀ = p ^ r := by
    obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hw₀_pr)
    have hkr : k = r := by
      by_contra hne
      have hle : k ≤ r - 1 := by omega
      have h1 : w₀ ^ (p ^ (r - 1)) = 1 := by
        rw [show r - 1 = k + (r - 1 - k) by omega, pow_add, pow_mul, ← hk_eq,
          pow_orderOf_eq_one, one_pow]
      exact hw₀ h1
    rw [hk_eq, hkr]
  have hord_p : orderOf (w₀ ^ p) = p ^ (r - 1) := by
    rw [orderOf_pow' w₀ hp.ne_zero, hord, show r = 1 + (r - 1) by omega, pow_add, pow_one,
      Nat.gcd_eq_right (dvd_mul_right p _), Nat.mul_div_cancel_left _ hp.pos]
    congr 1; omega
  have hle_rng : Subgroup.zpowers (w₀ ^ p) ≤ (powMonoidHom p : W →* W).range :=
    Subgroup.zpowers_le.mpr ⟨w₀, rfl⟩
  have hrng_ge : p ^ (r - 1) ≤ Nat.card (powMonoidHom p : W →* W).range := by
    rw [← hord_p, ← Nat.card_zpowers]
    exact Subgroup.card_le_of_le hle_rng
  have hW_card : Nat.card W = p ^ mI p h3 r := by
    rw [card_W_eq p h3 r, card_torsW p hP h3 r, Subgroup.card_eq_one.mpr h0, mul_one]
  have hker_card : Nat.card (powMonoidHom p : W →* W).ker =
      p ^ Module.finrank (ZMod p) (W1Space p h3) := by
    rw [← ModPVec.card_eq_card_ker p W, ModPVec.card_eq_pow_finrank (p := p) W]
  have hpow_le : p ^ (Module.finrank (ZMod p) (W1Space p h3) + (r - 1)) ≤ p ^ mI p h3 r := by
    rw [pow_add, ← hker_card, ← hW_card,
      ← Subgroup.card_ker_mul_card_range (powMonoidHom p : W →* W)]
    exact Nat.mul_le_mul_left _ hrng_ge
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow_le

private theorem fibreBoundWF_of_commutator_slice_pRW_bot {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] [Finite G] (hP : IsPGroup p G)
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW r c : ℕ} {W : WordForm mW} (h0 : pRW p h3 r = ⊥) (hc : c ≤ mI p h3 r + 2)
    (hcount : Nat.card (commutator G) * Nat.card G ^ mW ≤
      p ^ c * Nat.card {z : commutator G × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1}) :
    FibreBoundWF G h3 W := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hA : p ^ c ≤ Nat.card (commutator G) := by
    rw [card_commutator_of_pRW_bot hP h3 eD h0]
    exact Nat.pow_le_pow_right hp hc
  have hinj : Nat.card {z : commutator G × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1} ≤
      Nat.card {z : G × (Fin mW → G) // W.eval h3 z.1 z.2 = 1} := by
    refine Nat.card_le_card_of_injective (fun z => ⟨((z.1.1 : G), z.1.2), z.2⟩) ?_
    rintro ⟨⟨x, y⟩, _⟩ ⟨⟨x', y'⟩, _⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    exact Subtype.ext (Prod.ext (Subtype.ext h.1) h.2)
  unfold FibreBoundWF
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos hp c)
  calc p ^ c * Nat.card G ^ mW
      ≤ Nat.card (commutator G) * Nat.card G ^ mW := Nat.mul_le_mul_right _ hA
    _ ≤ p ^ c * Nat.card {z : commutator G × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1} :=
        hcount
    _ ≤ p ^ c * Nat.card {z : G × (Fin mW → G) // W.eval h3 z.1 z.2 = 1} :=
        Nat.mul_le_mul_left _ hinj

/-- When `pRW r = ⊥`, there exists an alternating bilinear pairing `pairD : V →* V →* D`
satisfying `pairD (mk x) (mk y) = ⁅x, y⁆ ^ (p ^ r)`. -/
private theorem exists_pairD_of_pRW_bot {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) (h0 : pRW p h3 r = ⊥) :
    let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
    ∃ pairD : (G ⧸ commutator G) →* (G ⧸ commutator G) →* thirdLayer (⊤ : Subgroup G),
      (∀ x y : G, (pairD (QuotientGroup.mk' (commutator G) x)
        (QuotientGroup.mk' (commutator G) y) : G) = ⁅x, y⁆ ^ (p ^ r)) ∧
      (∀ v : G ⧸ commutator G, pairD v v = 1) := by
  let := thirdLayerCommGroup h3
  let := ESubCommGroup p h3 r
  have hE_in_D : ∀ e : ESub p h3 r, e ∈ DInE p h3 r := fun e => by
    rw [← ker_ESubToPRW p h3 r, MonoidHom.mem_ker]
    have hsub : Subsingleton (pRW p h3 r) :=
      (Nat.card_eq_one_iff_unique.mp (Subgroup.card_eq_one.mpr h0)).1
    exact Subsingleton.elim _ _
  let toD : ESub p h3 r →* thirdLayer (⊤ : Subgroup G) :=
    (DInE_equiv_thirdLayer p h3 r).toMonoidHom.comp
      ((MonoidHom.id (ESub p h3 r)).codRestrict (DInE p h3 r) hE_in_D)
  refine ⟨(MonoidHom.compHom toD).comp (pairPowE p h3 eD hr), fun x y => ?_, fun v => ?_⟩
  · change ((pairOf x y ^ (p ^ r) : commutator G) : G) = ⁅x, y⁆ ^ (p ^ r)
    rw [Subgroup.coe_pow, coe_pairOf]
  · change toD (pairPowE p h3 eD hr v v) = 1
    rw [pairPowE_self, map_one]

/-- Subcase 1 of Theorem 23.3: `4 ≤ mI p h3 r`. -/
private theorem density_wplus_zero_mI_ge4 {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} (hq : 2 * q ≤ mW) (W : WordForm mW) (f : Fin q → ℤ)
    (pairD : let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
      (G ⧸ commutator G) →* (G ⧸ commutator G) →* thirdLayer (⊤ : Subgroup G)) :
    let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
    Nat.card (commutator G × (Fin mW → G ⧸ commutator G)) ≤ p ^ 6 *
      Nat.card {xv : commutator G × (Fin mW → G ⧸ commutator G) //
        (∏ k : Fin q, pairD (xv.2 ⟨2 * k.val, by omega⟩)
          (xv.2 ⟨2 * k.val + 1, by omega⟩) ^ f k) *
        linTail h3 W.b xv.1 xv.2 *
        cubicTail h3 (fun a b c => W.c (a.succ, b.succ, c.succ)) xv.2 xv.2 xv.2 = 1} := by
  let := commutatorQuotientCommGroup G
  let := derivedCommGroup h3
  let := thirdLayerCommGroup h3
  let V := G ⧸ commutator G
  let D := thirdLayer (⊤ : Subgroup G)
  let A := commutator G
  let valA : A × (Fin mW → V) → D := fun xv =>
    (∏ k : Fin q,
      pairD (xv.2 ⟨2 * k.val, by omega⟩) (xv.2 ⟨2 * k.val + 1, by omega⟩) ^ f k) *
      linTail h3 W.b xv.1 xv.2 *
      cubicTail h3 (fun a b c => W.c (a.succ, b.succ, c.succ)) xv.2 xv.2 xv.2
  let κ : Fin 2 → D →* Multiplicative (ZMod p) := fun j =>
    if j = 0 then (MonoidHom.fst _ _).comp eD.toMonoidHom
    else (MonoidHom.snd _ _).comp eD.toMonoidHom
  have hκ_inj : ∀ d : D, (∀ j, toAdd (κ j d) = 0) → d = 1 := fun d hd =>
    eD.injective (by
      rw [map_one]
      exact Prod.ext (toAdd.injective (hd 0)) (toAdd.injective (hd 1)))
  have hpoly : ∀ j : Fin 2,
      IsPolyMap p 3 fun xv : A × (Fin mW → V) => toAdd (κ j (valA xv)) := by
    intro j
    have h1 : IsPolyMap p 3 fun xv : A × (Fin mW → V) =>
        toAdd (κ j (∏ k : Fin q, pairD (xv.2 ⟨2 * k.val, by omega⟩)
          (xv.2 ⟨2 * k.val + 1, by omega⟩) ^ f k)) := by
      have hsum : (fun xv : A × (Fin mW → V) =>
            toAdd (κ j (∏ k : Fin q, pairD (xv.2 ⟨2 * k.val, by omega⟩)
              (xv.2 ⟨2 * k.val + 1, by omega⟩) ^ f k))) =
          fun xv => ∑ k : Fin q, toAdd (κ j (pairD (xv.2 ⟨2 * k.val, by omega⟩)
            (xv.2 ⟨2 * k.val + 1, by omega⟩) ^ f k)) := funext fun xv => by
        rw [map_prod, toAdd_prod]
      rw [hsum]
      refine IsPolyMap.sum Finset.univ fun k _ => ?_
      let ev1 : A × (Fin mW → V) →* V :=
        (Pi.evalMonoidHom (fun _ : Fin mW => V) ⟨2 * k.val, by omega⟩).comp (MonoidHom.snd _ _)
      let ev2 : A × (Fin mW → V) →* V :=
        (Pi.evalMonoidHom (fun _ : Fin mW => V) ⟨2 * k.val + 1, by omega⟩).comp
          (MonoidHom.snd _ _)
      exact (isPolyMap_bilin_zpow pairD (κ j) (f k) ev1 ev2).mono (l := 3) (by norm_num)
    have h2 : IsPolyMap p 3 fun xv : A × (Fin mW → V) =>
        toAdd (κ j (linTail h3 W.b xv.1 xv.2)) := by
      have hsum : (fun xv : A × (Fin mW → V) => toAdd (κ j (linTail h3 W.b xv.1 xv.2))) =
          fun xv => ∑ i : Fin mW, toAdd (κ j (bracketAV h3 xv.1 (xv.2 i) ^ W.b i)) :=
        funext fun xv => by
          change toAdd (κ j (∏ i : Fin mW, bracketAV h3 xv.1 (xv.2 i) ^ W.b i)) = _
          rw [map_prod, toAdd_prod]
      rw [hsum]
      refine IsPolyMap.sum Finset.univ fun i _ => ?_
      let ev2 : A × (Fin mW → V) →* V :=
        (Pi.evalMonoidHom (fun _ : Fin mW => V) i).comp (MonoidHom.snd A (Fin mW → V))
      exact (isPolyMap_bilin_zpow (bracketAV h3) (κ j) (W.b i)
        (MonoidHom.fst A (Fin mW → V)) ev2).mono (l := 3) (by norm_num)
    have h3' : IsPolyMap p 3 fun xv : A × (Fin mW → V) =>
        toAdd (κ j (cubicTail h3 (fun a b c => W.c (a.succ, b.succ, c.succ))
          xv.2 xv.2 xv.2)) :=
      isPolyMap_trilin_comp (cubicTail h3 (fun a b c => W.c (a.succ, b.succ, c.succ)))
        (κ j) (MonoidHom.snd A (Fin mW → V))
    have hsplit : (fun xv : A × (Fin mW → V) => toAdd (κ j (valA xv))) = fun xv =>
        toAdd (κ j (∏ k : Fin q, pairD (xv.2 ⟨2 * k.val, by omega⟩)
          (xv.2 ⟨2 * k.val + 1, by omega⟩) ^ f k)) +
        toAdd (κ j (linTail h3 W.b xv.1 xv.2)) +
        toAdd (κ j (cubicTail h3 (fun a b c => W.c (a.succ, b.succ, c.succ))
          xv.2 xv.2 xv.2)) := funext fun xv => by
      dsimp only [valA]; rw [map_mul (κ j), map_mul (κ j), toAdd_mul, toAdd_mul]
    rw [hsplit]
    exact (h1.add h2).add h3'
  have hval1 : valA 1 = 1 := by
    dsimp only [valA]
    have hp1 : (∏ k : Fin q, pairD ((1 : Fin mW → V) ⟨2 * k.val, by omega⟩)
        ((1 : Fin mW → V) ⟨2 * k.val + 1, by omega⟩) ^ f k) = 1 :=
      Finset.prod_eq_one fun k _ => by
        change pairD 1 1 ^ f k = 1; rw [map_one pairD, MonoidHom.one_apply, one_zpow]
    change (∏ k : Fin q, pairD ((1 : Fin mW → V) ⟨2 * k.val, by omega⟩)
        ((1 : Fin mW → V) ⟨2 * k.val + 1, by omega⟩) ^ f k) *
      linTail h3 W.b 1 1 * cubicTail h3 _ 1 1 1 = 1
    rw [hp1, map_one, map_one]
    simp
  have hP_dom : IsPGroup p (A × (Fin mW → V)) :=
    isPGroup_prod (hP.to_subgroup A) (isPGroup_tuple (hP.to_quotient A))
  have hcnt := card_zeros_system_ge (k := fun _ : Fin 2 => 3) hP_dom hpoly 1 fun j => by
    rw [hval1, map_one, toAdd_one]
  rw [show (∑ _ : Fin 2, (3 : ℕ)) = 6 by simp] at hcnt
  exact hcnt.trans (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective
    (fun z => ⟨z.1, hκ_inj _ z.2⟩) fun _ _ h => Subtype.ext (by
      have h' := congrArg Subtype.val h; exact h')))

/-- Subcase 2 of Theorem 23.3: unit `x`-row `¬ (p : ℤ) ∣ W.b j₀` gives density `p ^ (-4)`. -/
private theorem density_wplus_zero_unit_row {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    (hweff : 2 ≤ weff (p := p) h3 eD) {mW q : ℕ} (hq : 2 * q ≤ mW) (W : WordForm mW)
    (f : Fin q → ℤ) {j₀ : Fin mW} (hj₀ : ¬ (p : ℤ) ∣ W.b j₀)
    (pairD : let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
      (G ⧸ commutator G) →* (G ⧸ commutator G) →* thirdLayer (⊤ : Subgroup G)) :
    let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
    Nat.card (commutator G × (Fin mW → G ⧸ commutator G)) ≤ p ^ 4 *
      Nat.card {xv : commutator G × (Fin mW → G ⧸ commutator G) //
        (∏ k : Fin q, pairD (xv.2 ⟨2 * k.val, by omega⟩)
          (xv.2 ⟨2 * k.val + 1, by omega⟩) ^ f k) *
        linTail h3 W.b xv.1 xv.2 *
        cubicTail h3 (fun a b c => W.c (a.succ, b.succ, c.succ)) xv.2 xv.2 xv.2 = 1} := by
  classical
  let := commutatorQuotientCommGroup G
  let := derivedCommGroup h3
  let := thirdLayerCommGroup h3
  have hp : p.Prime := Fact.out
  let V := G ⧸ commutator G
  let D := thirdLayer (⊤ : Subgroup G)
  let A := commutator G
  let valA : A × (Fin mW → V) → D := fun xv =>
    (∏ k : Fin q,
      pairD (xv.2 ⟨2 * k.val, by omega⟩) (xv.2 ⟨2 * k.val + 1, by omega⟩) ^ f k) *
      linTail h3 W.b xv.1 xv.2 *
      cubicTail h3 (fun a b c => W.c (a.succ, b.succ, c.succ)) xv.2 xv.2 xv.2
  let Bv : (Fin mW → V) →* V :=
    MonoidHom.mk' (fun v => ∏ i : Fin mW, v i ^ W.b i) fun v₁ v₂ => by
      simp only [Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]
  have hBv_surj : Function.Surjective Bv := by
    have hVP : IsPGroup p V := hP.to_quotient A
    have hpow_inj : Function.Injective (zpowGroupHom (W.b j₀) : V →* V) := by
      refine (injective_iff_map_eq_one _).mpr fun v hv => ?_
      have hv' : v ^ W.b j₀ = 1 := hv
      obtain ⟨k, hk⟩ := hVP v
      have hcop : IsCoprime (W.b j₀) ((p ^ k : ℕ) : ℤ) := by
        push_cast
        have h1 := ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr hj₀).symm
        exact h1.pow_right
      obtain ⟨a, b, hab⟩ := hcop
      calc v = v ^ (1 : ℤ) := (zpow_one v).symm
        _ = v ^ (a * W.b j₀ + b * ((p ^ k : ℕ) : ℤ)) := by rw [hab]
        _ = (v ^ W.b j₀) ^ a * (v ^ (p ^ k)) ^ b := by
              rw [zpow_add, mul_comm a, mul_comm b, zpow_mul, zpow_mul, zpow_natCast]
        _ = 1 := by rw [hv', hk, one_zpow, one_zpow, mul_one]
    have hpow_surj : Function.Surjective (zpowGroupHom (W.b j₀) : V →* V) :=
      Finite.injective_iff_surjective.mp hpow_inj
    intro v
    obtain ⟨w, hw⟩ := hpow_surj v
    refine ⟨Pi.mulSingle j₀ w, ?_⟩
    change ∏ i : Fin mW, Pi.mulSingle j₀ w i ^ W.b i = v
    rw [Finset.prod_eq_single j₀]
    · rw [Pi.mulSingle_eq_same]; exact hw
    · intro i _ hi; rw [Pi.mulSingle_eq_of_ne hi, one_zpow]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  let goodV : V → Prop := fun v =>
    Function.Surjective (gamma1Lin (p := p) h3 eD (ModPVec.mk p v))
  have hG_good := (card_surj_rightBracketHom_ge hP h3 eD
    (exists_surj_rightBracketHom_of_weff_ge_two h3 eD hweff)).1
  have hV_good : Nat.card V ≤ p ^ 2 * Nat.card {v : V // goodV v} := by
    refine (density_of_pullback (QuotientGroup.mk' A) (QuotientGroup.mk'_surjective A) goodV
      (p ^ 2)).mp ?_
    refine hG_good.trans (Nat.mul_le_mul_left _ (le_of_eq (Nat.card_congr
      (Equiv.subtypeEquivRight fun g => rightBracketHom_range_eq_top_iff h3 eD g))))
  have hVm_good : Nat.card (Fin mW → V) ≤
      p ^ 2 * Nat.card {v : Fin mW → V // goodV (Bv v)} :=
    (density_of_pullback Bv hBv_surj goodV (p ^ 2)).mpr hV_good
  have hfib : ∀ v : {v : Fin mW → V // goodV (Bv v)},
      Nat.card A ≤ p ^ 2 * Nat.card {x : A // valA (x, v.1) = 1} := by
    rintro ⟨v, hv⟩
    let L : A →* D := (bracketAV h3).flip (Bv v)
    have hL_lin : ∀ x : A, linTail h3 W.b x v = L x := fun x => by
      change (∏ i : Fin mW, bracketAV h3 x (v i) ^ W.b i) = bracketAV h3 x (∏ i, v i ^ W.b i)
      rw [map_prod]
      exact Finset.prod_congr rfl fun i _ => (map_zpow _ _ _).symm
    have hL_surj : Function.Surjective L := by
      obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk'_surjective A (Bv v)
      have htop : (rightBracketHom h3 g₀).range = ⊤ :=
        (rightBracketHom_range_eq_top_iff h3 eD g₀).mpr (hg₀.symm ▸ hv)
      intro d
      obtain ⟨a, ha⟩ := htop ▸ Subgroup.mem_top d⁻¹
      refine ⟨a, ?_⟩
      have hneg : L a = (rightBracketHom h3 g₀ a)⁻¹ := Subtype.ext (by
        change (bracketAV h3 a (Bv v) : G) = ⁅g₀, (a : G)⁆⁻¹
        rw [← hg₀, coe_bracketAV]
        exact (commutatorElement_inv g₀ a.1).symm)
      rw [hneg, ha, inv_inv]
    let rem : D :=
      (∏ k : Fin q, pairD (v ⟨2 * k.val, by omega⟩)
        (v ⟨2 * k.val + 1, by omega⟩) ^ f k) *
        cubicTail h3 (fun a b c => W.c (a.succ, b.succ, c.succ)) v v v
    obtain ⟨x₀, hx₀⟩ := hL_surj rem⁻¹
    have hcard_eq : Nat.card {x : A // valA (x, v) = 1} = Nat.card L.ker := by
      refine Nat.card_congr
        { toFun := fun ⟨x, hx⟩ => ⟨x₀⁻¹ * x, MonoidHom.mem_ker.mpr (by
            have hxv : L x * rem = 1 := by
              have h1 : valA (x, v) = L x * rem := by
                dsimp only [valA, rem]; rw [hL_lin x]; ac_rfl
              rw [← h1]; exact hx
            rw [map_mul, map_inv, hx₀, inv_inv]
            exact mul_comm rem (L x) ▸ hxv)⟩
          invFun := fun ⟨k, hk⟩ => ⟨x₀ * k, by
            have h1 : valA (x₀ * k, v) = L (x₀ * k) * rem := by
              dsimp only [valA, rem]; rw [hL_lin]; ac_rfl
            rw [h1, map_mul, hx₀, MonoidHom.mem_ker.mp hk, mul_one, inv_mul_cancel]⟩
          left_inv := fun ⟨x, _⟩ => Subtype.ext (mul_inv_cancel_left x₀ x)
          right_inv := fun ⟨k, _⟩ => Subtype.ext (inv_mul_cancel_left x₀ k) }
    rw [hcard_eq, ← elemThirdLayer_card eD,
      ← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective L hL_surj).toEquiv,
      Subgroup.card_eq_card_quotient_mul_card_subgroup L.ker]
  have hsum := card_le_mul_card_of_fiberwise
    (fun (v : {v : Fin mW → V // goodV (Bv v)}) (x : A) => valA (x, v.1) = 1) (p ^ 2) hfib
  have hinj : Nat.card {vx : {v : Fin mW → V // goodV (Bv v)} × A // valA (vx.2, vx.1.1) = 1} ≤
      Nat.card {xv : A × (Fin mW → V) // valA xv = 1} := by
    refine Nat.card_le_card_of_injective (fun z => ⟨(z.1.2, z.1.1.1), z.2⟩) ?_
    rintro ⟨⟨⟨v, _⟩, x⟩, _⟩ ⟨⟨⟨v', _⟩, x'⟩, _⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    exact Subtype.ext (Prod.ext (Subtype.ext h.2) h.1)
  calc Nat.card (A × (Fin mW → V))
      = Nat.card (Fin mW → V) * Nat.card A := by rw [Nat.card_prod, mul_comm]
    _ ≤ p ^ 2 * Nat.card {v : Fin mW → V // goodV (Bv v)} * Nat.card A :=
        Nat.mul_le_mul_right _ hVm_good
    _ = p ^ 2 * Nat.card ({v : Fin mW → V // goodV (Bv v)} × A) := by
        rw [Nat.card_prod, mul_assoc]
    _ ≤ p ^ 2 * (p ^ 2 * Nat.card {xv : A × (Fin mW → V) // valA xv = 1}) :=
        Nat.mul_le_mul_left _ (hsum.trans (Nat.mul_le_mul_left _ hinj))
    _ = p ^ 4 * Nat.card {xv : A × (Fin mW → V) // valA xv = 1} := by ring

/-- Subcase 3a of Theorem 23.3: `r = 1`, `pRW 1 = ⊥`, divisible `x`-row `∀ j, p ∣ W.b j`. -/
private theorem fibreBoundWF_wplus_zero_r1_div {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hweff : 2 ≤ weff (p := p) h3 eD) (hq_pos : 0 < q)
    {u : ℤ} (he : diag ⟨0, hq_pos⟩ = ((p ^ 1 : ℕ) : ℤ) * u)
    (hp2_n : ((p ^ 2 : ℕ) : ℤ) ∣ W.n) (hdiv : ∀ j : Fin mW, (p : ℤ) ∣ W.b j)
    (h0 : pRW p h3 1 = ⊥) :
    FibreBoundWF G h3 W := by
  let := commutatorQuotientCommGroup G
  let := derivedCommGroup h3
  let := thirdLayerCommGroup h3
  have hp : p.Prime := Fact.out
  let V := G ⧸ commutator G
  let D := thirdLayer (⊤ : Subgroup G)
  let Vp : Subgroup V := (powMonoidHom p : V →* V).ker
  let G1 : Subgroup G := Vp.comap (QuotientGroup.mk' (commutator G))
  have hG1_xp : ∀ x ∈ G1, x ^ p ∈ commutator G := fun x hx =>
    (QuotientGroup.eq_one_iff (x ^ p)).mp (by
      rw [QuotientGroup.mk_pow]; exact MonoidHom.mem_ker.mp hx)
  have hG1_xp2 : ∀ x ∈ G1, x ^ (p ^ 2) ∈ D := fun x hx => by
    have h := pow_pr_mem_thirdLayer_of_pRW_bot h3 h0 ⟨x ^ p, hG1_xp x hx⟩
    simpa only [Subgroup.coe_pow, pow_one, ← pow_mul, ← sq] using h
  obtain ⟨qn, hqn⟩ := hp2_n
  have hG1_xn : ∀ x ∈ G1, x ^ W.n ∈ D := fun x hx => by
    rw [hqn, zpow_mul, zpow_natCast]
    exact zpow_mem (hG1_xp2 x hx) qn
  have hG1_mulA : ∀ x ∈ G1, ∀ a : commutator G,
      (x * (a : G)) ^ W.n = x ^ W.n := fun x hx a => by
    have hbr : ⁅(a : G), x⁆ ∈ D :=
      Subgroup.commutator_mem_commutator a.2 (Subgroup.mem_top x)
    have hcx : Commute ⁅(a : G), x⁆ x := (Subgroup.mem_center_iff.mp (h3 hbr) x).symm
    have hca : Commute ⁅(a : G), x⁆ (a : G) := (Subgroup.mem_center_iff.mp (h3 hbr) a.1).symm
    have hbp : ⁅(a : G), x⁆ ^ p = 1 := by
      have h := congrArg Subtype.val (elemThirdLayer_pow_p eD ⟨_, hbr⟩)
      rwa [Subgroup.coe_pow, Subgroup.coe_one] at h
    have han : (a : G) ^ W.n = 1 := by
      have h := congrArg Subtype.val
        (zpow_n_eq_one_of_pRW_bot h3 eD h0 (r := 1) (hqn ▸ dvd_mul_right _ _) a)
      rwa [Subgroup.coe_zpow, Subgroup.coe_one] at h
    have hsq_dvd : ((p * p : ℕ) : ℤ) ∣ W.n := by
      rw [hqn, ← sq]; exact dvd_mul_right _ _
    obtain ⟨t, ht⟩ := dvd_choose2_of_sq_dvd hsq_dvd
    rw [mul_zpow_eq_zpow_mul_zpow_mul_choose2 rfl hcx hca W.n, han, mul_one, ht, zpow_mul,
      zpow_natCast, hbp, one_zpow, mul_one]
  obtain ⟨pairD, hpairD_coe, hpairD_self⟩ := exists_pairD_of_pRW_bot h3 eD le_rfl h0
  -- Power map `powD : Vp → D` descending `x ↦ x ^ W.n`.
  let liftVp : Vp → G := fun v =>
    Function.surjInv (QuotientGroup.mk'_surjective (commutator G)) v.1
  have hliftVp_mk : ∀ v : Vp, QuotientGroup.mk' (commutator G) (liftVp v) = v.1 := fun v =>
    Function.surjInv_eq (QuotientGroup.mk'_surjective (commutator G)) v.1
  have hliftVp_mem : ∀ v : Vp, liftVp v ∈ G1 := fun v => by
    change QuotientGroup.mk' (commutator G) (liftVp v) ∈ Vp
    rw [hliftVp_mk v]; exact v.2
  let powD : Vp → D := fun v => ⟨liftVp v ^ W.n, hG1_xn _ (hliftVp_mem v)⟩
  have hpowD_eq : ∀ x : G1, powD ⟨QuotientGroup.mk' (commutator G) x.1, x.2⟩ =
      ⟨x.1 ^ W.n, hG1_xn x.1 x.2⟩ := fun x => by
    let v : Vp := ⟨QuotientGroup.mk' (commutator G) x.1, x.2⟩
    have ha : (liftVp v)⁻¹ * x.1 ∈ commutator G := (QuotientGroup.eq_one_iff _).mp (by
      change QuotientGroup.mk' (commutator G) ((liftVp v)⁻¹ * x.1) = 1
      rw [map_mul, map_inv, hliftVp_mk v, inv_mul_cancel])
    have hx_eq : x.1 = liftVp v * ((⟨_, ha⟩ : commutator G) : G) :=
      (mul_inv_cancel_left (liftVp v) x.1).symm
    refine Subtype.ext ?_
    change liftVp v ^ W.n = x.1 ^ W.n
    rw [hx_eq, hG1_mulA _ (hliftVp_mem v) ⟨_, ha⟩]
  have hpowD_one : powD 1 = 1 := by
    have h := hpowD_eq (1 : G1)
    have h1 : (⟨QuotientGroup.mk' (commutator G) ((1 : G1) : G), (1 : G1).2⟩ : Vp) = 1 :=
      Subtype.ext (map_one _)
    rw [h1] at h
    rw [h]; exact Subtype.ext (one_zpow W.n)
  let cPow : ℤ := ((p * (p ^ 2 - 1) / 2 : ℕ) : ℤ) * qn
  have hpowD_mul : ∀ u v : Vp, powD (u * v) = powD u * powD v * pairD v.1 u.1 ^ cPow := by
    intro u v
    have hxy : liftVp u * liftVp v ∈ G1 := mul_mem (hliftVp_mem u) (hliftVp_mem v)
    have hmk : QuotientGroup.mk' (commutator G) (liftVp u * liftVp v) = (u * v).1 := by
      rw [map_mul, hliftVp_mk, hliftVp_mk]; rfl
    have heq : powD (u * v) = ⟨(liftVp u * liftVp v) ^ W.n, hG1_xn _ hxy⟩ := by
      have h := hpowD_eq ⟨liftVp u * liftVp v, hxy⟩
      rwa [show (⟨QuotientGroup.mk' (commutator G) (liftVp u * liftVp v), hxy⟩ : Vp) = u * v
        from Subtype.ext hmk] at h
    rw [heq]
    refine Subtype.ext ?_
    change (liftVp u * liftVp v) ^ W.n =
      liftVp u ^ W.n * liftVp v ^ W.n * (pairD v.1 u.1 : G) ^ cPow
    have hD1 := hG1_xp2 _ (hliftVp_mem u)
    have hD2 := hG1_xp2 _ (hliftVp_mem v)
    have hbr_eq : ⁅liftVp v, liftVp u⁆ ^ (p * (p * (p ^ 2 - 1) / 2)) =
        (pairD v.1 u.1 : G) ^ (p * (p ^ 2 - 1) / 2) := by
      rw [← hliftVp_mk u, ← hliftVp_mk v, hpairD_coe, pow_one, ← pow_mul]
    have hD3 : (pairD v.1 u.1 : G) ^ (p * (p ^ 2 - 1) / 2) ∈ D := pow_mem (pairD v.1 u.1).2 _
    have hcomm12 : Commute (liftVp u ^ (p ^ 2)) (liftVp v ^ (p ^ 2)) :=
      (Subgroup.mem_center_iff.mp (h3 hD1) _).symm
    have hcomm31 : Commute ((pairD v.1 u.1 : G) ^ (p * (p ^ 2 - 1) / 2)) (liftVp u ^ (p ^ 2)) :=
      (Subgroup.mem_center_iff.mp (h3 hD3) _).symm
    have hcomm32 : Commute ((pairD v.1 u.1 : G) ^ (p * (p ^ 2 - 1) / 2)) (liftVp v ^ (p ^ 2)) :=
      (Subgroup.mem_center_iff.mp (h3 hD3) _).symm
    rw [hqn, zpow_mul, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, zpow_natCast,
      mul_pow_sq_class3 h3 eD (liftVp u) (liftVp v), hbr_eq, mul_assoc,
      (hcomm31.mul_right hcomm32).mul_zpow, hcomm12.mul_zpow]
    have hcomm_z : Commute (((pairD v.1 u.1 : G) ^ (p * (p ^ 2 - 1) / 2)) ^ qn)
        ((liftVp u ^ (p ^ 2)) ^ qn * (liftVp v ^ (p ^ 2)) ^ qn) :=
      ((hcomm31.zpow_left qn).zpow_right qn).mul_right ((hcomm32.zpow_left qn).zpow_right qn)
    rw [hcomm_z.eq]
    congr 1
    rw [← zpow_natCast (pairD v.1 u.1 : G), ← zpow_mul]
  -- Assemble the `D`-valued map on `Vp × V ^ mW`.
  let f : Fin q → ℤ := fun k => diag k / ((p ^ 1 : ℕ) : ℤ)
  have hf : ∀ k, diag k = ((p ^ 1 : ℕ) : ℤ) * f k := fun k =>
    (Int.mul_ediv_cancel' (dvd_diag_of_smith hsmith hq_pos ⟨u, he⟩ k)).symm
  let b' : Fin mW → ℤ := fun i => W.b i / (p : ℤ)
  have hb' : ∀ i, W.b i = (p : ℤ) * b' i := fun i => (Int.mul_ediv_cancel' (hdiv i)).symm
  let consV : Vp × (Fin mW → V) →* (Fin (mW + 1) → V) :=
    MonoidHom.mk' (fun xv => Fin.cons xv.1.1 xv.2) fun a b => funext fun i => by
      cases i using Fin.cases <;> rfl
  let valG1 : Vp × (Fin mW → V) → D := fun xv =>
    powD xv.1 * (∏ i : Fin mW, pairD xv.1.1 (xv.2 i) ^ b' i) *
      (∏ k : Fin q,
        pairD (xv.2 ⟨2 * k.val, by omega⟩) (xv.2 ⟨2 * k.val + 1, by omega⟩) ^ f k) *
      cubicTail h3 (fun a b c => W.c (a, b, c)) (consV xv) (consV xv) (consV xv)
  have hval_eq : ∀ (x : G1) (y : Fin mW → G), W.eval h3 (x : G) y =
      (valG1 (⟨QuotientGroup.mk' (commutator G) x.1, x.2⟩,
        fun i => QuotientGroup.mk' (commutator G) (y i)) : G) := fun x y => by
    let xv : Vp × (Fin mW → V) :=
      (⟨QuotientGroup.mk' (commutator G) x.1, x.2⟩,
        fun i => QuotientGroup.mk' (commutator G) (y i))
    let tup : Fin (mW + 1) → G := Fin.cons x.1 y
    let ιD : D →* commutator G := Subgroup.inclusion thirdLayer_le_commutator
    have hB : ((∏ i : Fin mW, pairOf x.1 (y i) ^ W.b i : commutator G) : G) =
        ((∏ i : Fin mW, pairD xv.1.1 (xv.2 i) ^ b' i : D) : G) := by
      change ((∏ i : Fin mW, pairOf x.1 (y i) ^ W.b i : commutator G) : G) =
        ((ιD (∏ i : Fin mW, pairD xv.1.1 (xv.2 i) ^ b' i) : commutator G) : G)
      refine congrArg (Subtype.val : commutator G → G) ?_
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => Subtype.ext ?_
      change ((pairOf x.1 (y i) ^ W.b i : commutator G) : G) =
        ((pairD xv.1.1 (xv.2 i) ^ b' i : D) : G)
      rw [Subgroup.coe_zpow, Subgroup.coe_zpow, coe_pairOf, hb' i, zpow_mul, zpow_natCast,
        hpairD_coe, pow_one]
    have hP : ((pairProd h3 W.e y : commutator G) : G) =
        ((∏ k : Fin q, pairD (xv.2 ⟨2 * k.val, by omega⟩)
          (xv.2 ⟨2 * k.val + 1, by omega⟩) ^ f k : D) : G) := by
      change ((pairProd h3 W.e y : commutator G) : G) =
        ((ιD (∏ k : Fin q, pairD (xv.2 ⟨2 * k.val, by omega⟩)
          (xv.2 ⟨2 * k.val + 1, by omega⟩) ^ f k) : commutator G) : G)
      refine congrArg (Subtype.val : commutator G → G) ?_
      rw [pairProd_of_smith h3 hsmith, map_prod]
      refine Finset.prod_congr rfl fun k _ => Subtype.ext ?_
      change ((pairOf _ _ ^ diag k : commutator G) : G) = ((pairD _ _ ^ f k : D) : G)
      rw [Subgroup.coe_zpow, Subgroup.coe_zpow, coe_pairOf, hf k, zpow_mul, zpow_natCast,
        hpairD_coe]
    have hT : ((∏ t : Fin (mW + 1) × Fin (mW + 1) × Fin (mW + 1),
          tripleOf (tup t.1) (tup t.2.1) (tup t.2.2) ^ W.c t : commutator G) : G) =
        ((cubicTail h3 (fun a b c => W.c (a, b, c)) (consV xv) (consV xv) (consV xv) : D) : G) := by
      change ((∏ t : Fin (mW + 1) × Fin (mW + 1) × Fin (mW + 1),
          tripleOf (tup t.1) (tup t.2.1) (tup t.2.2) ^ W.c t : commutator G) : G) =
        ((ιD (∏ a : Fin (mW + 1), ∏ b : Fin (mW + 1), ∏ c : Fin (mW + 1),
          tripleV h3 (consV xv a) (consV xv b) (consV xv c) ^ W.c (a, b, c)) : commutator G) : G)
      refine congrArg (Subtype.val : commutator G → G) ?_
      rw [Fintype.prod_prod_type]
      simp only [Fintype.prod_prod_type, map_prod]
      refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ =>
        Finset.prod_congr rfl fun c _ => Subtype.ext ?_
      have hmk : ∀ j : Fin (mW + 1), consV xv j = QuotientGroup.mk' (commutator G) (tup j) :=
        fun j => by cases j using Fin.cases <;> rfl
      change ((tripleOf (tup a) (tup b) (tup c) ^ W.c (a, b, c) : commutator G) : G) =
        ((tripleV h3 (consV xv a) (consV xv b) (consV xv c) ^ W.c (a, b, c) : D) : G)
      rw [hmk a, hmk b, hmk c, Subgroup.coe_zpow, Subgroup.coe_zpow, coe_tripleOf, coe_tripleV]
    change x.1 ^ W.n * (((∏ i : Fin mW, pairOf x.1 (y i) ^ W.b i) * pairProd h3 W.e y *
      ∏ t : Fin (mW + 1) × Fin (mW + 1) × Fin (mW + 1),
        tripleOf (tup t.1) (tup t.2.1) (tup t.2.2) ^ W.c t : commutator G) : G) = _
    simp only [Subgroup.coe_mul]
    rw [hB, hP, hT, ← (show (powD xv.1 : G) = x.1 ^ W.n from congrArg Subtype.val (hpowD_eq x))]
    simp only [valG1, Subgroup.coe_mul, mul_assoc]
    rfl
  -- Two polynomial maps of degree `≤ 3` on `Vp × (Fin mW → V)`.
  let κ : Fin 2 → D →* Multiplicative (ZMod p) := fun j =>
    if j = 0 then (MonoidHom.fst _ _).comp eD.toMonoidHom
    else (MonoidHom.snd _ _).comp eD.toMonoidHom
  have hκ_inj : ∀ d : D, (∀ j, toAdd (κ j d) = 0) → d = 1 := fun d hd =>
    eD.injective (by
      rw [map_one]
      exact Prod.ext (toAdd.injective (hd 0)) (toAdd.injective (hd 1)))
  have hpoly : ∀ j : Fin 2,
      IsPolyMap p 3 fun xv : Vp × (Fin mW → V) => toAdd (κ j (valG1 xv)) := by
    intro j
    let Bpow : Vp →* Vp →* Multiplicative (ZMod p) :=
      { toFun := fun u =>
          { toFun := fun v => κ j (pairD v.1 u.1 ^ cPow)
            map_one' := by
              change κ j (pairD (1 : V) u.1 ^ cPow) = 1
              rw [map_one pairD, MonoidHom.one_apply, one_zpow, map_one]
            map_mul' := fun v₁ v₂ => by
              change κ j (pairD (v₁.1 * v₂.1) u.1 ^ cPow) =
                κ j (pairD v₁.1 u.1 ^ cPow) * κ j (pairD v₂.1 u.1 ^ cPow)
              rw [map_mul pairD, MonoidHom.mul_apply, mul_zpow, map_mul] }
        map_one' := MonoidHom.ext fun v => by
          change κ j (pairD v.1 (1 : V) ^ cPow) = 1
          rw [map_one, one_zpow, map_one]
        map_mul' := fun u₁ u₂ => MonoidHom.ext fun v => by
          change κ j (pairD v.1 (u₁.1 * u₂.1) ^ cPow) =
            κ j (pairD v.1 u₁.1 ^ cPow) * κ j (pairD v.1 u₂.1 ^ cPow)
          rw [map_mul (pairD v.1), mul_zpow, map_mul] }
    have h1 : IsPolyMap p 3 fun xv : Vp × (Fin mW → V) => toAdd (κ j (powD xv.1)) :=
      ((isPolyMap_of_alt_bilin_coboundary (fun v : Vp => toAdd (κ j (powD v)))
        (by rw [hpowD_one, map_one, toAdd_one]) Bpow
        (fun v => by change κ j (pairD v.1 v.1 ^ cPow) = 1; rw [hpairD_self, one_zpow, map_one])
        (fun u v => by
          rw [hpowD_mul u v, map_mul (κ j), map_mul (κ j), toAdd_mul, toAdd_mul]; rfl)).comp
        (MonoidHom.fst Vp (Fin mW → V))).mono (l := 3) (by norm_num)
    have h2 : IsPolyMap p 3 fun xv : Vp × (Fin mW → V) =>
        toAdd (κ j (∏ i : Fin mW, pairD xv.1.1 (xv.2 i) ^ b' i)) := by
      have hsum : (fun xv : Vp × (Fin mW → V) =>
            toAdd (κ j (∏ i : Fin mW, pairD xv.1.1 (xv.2 i) ^ b' i))) =
          fun xv => ∑ i : Fin mW, toAdd (κ j (pairD xv.1.1 (xv.2 i) ^ b' i)) :=
        funext fun xv => by rw [map_prod, toAdd_prod]
      rw [hsum]
      refine IsPolyMap.sum Finset.univ fun i _ => ?_
      let ev1 : Vp × (Fin mW → V) →* V := Vp.subtype.comp (MonoidHom.fst _ _)
      let ev2 : Vp × (Fin mW → V) →* V :=
        (Pi.evalMonoidHom (fun _ : Fin mW => V) i).comp (MonoidHom.snd _ _)
      exact (isPolyMap_bilin_zpow pairD (κ j) (b' i) ev1 ev2).mono (by norm_num)
    have h3' : IsPolyMap p 3 fun xv : Vp × (Fin mW → V) =>
        toAdd (κ j (∏ k : Fin q, pairD (xv.2 ⟨2 * k.val, by omega⟩)
          (xv.2 ⟨2 * k.val + 1, by omega⟩) ^ f k)) := by
      have hsum : (fun xv : Vp × (Fin mW → V) =>
            toAdd (κ j (∏ k : Fin q, pairD (xv.2 ⟨2 * k.val, by omega⟩)
              (xv.2 ⟨2 * k.val + 1, by omega⟩) ^ f k))) =
          fun xv => ∑ k : Fin q, toAdd (κ j (pairD (xv.2 ⟨2 * k.val, by omega⟩)
            (xv.2 ⟨2 * k.val + 1, by omega⟩) ^ f k)) := funext fun xv => by
        rw [map_prod, toAdd_prod]
      rw [hsum]
      refine IsPolyMap.sum Finset.univ fun k _ => ?_
      let ev1 : Vp × (Fin mW → V) →* V :=
        (Pi.evalMonoidHom (fun _ : Fin mW => V) ⟨2 * k.val, by omega⟩).comp (MonoidHom.snd _ _)
      let ev2 : Vp × (Fin mW → V) →* V :=
        (Pi.evalMonoidHom (fun _ : Fin mW => V) ⟨2 * k.val + 1, by omega⟩).comp
          (MonoidHom.snd _ _)
      exact (isPolyMap_bilin_zpow pairD (κ j) (f k) ev1 ev2).mono (by norm_num)
    have h4 : IsPolyMap p 3 fun xv : Vp × (Fin mW → V) =>
        toAdd (κ j (cubicTail h3 (fun a b c => W.c (a, b, c)) (consV xv) (consV xv) (consV xv))) :=
      isPolyMap_trilin_comp (cubicTail h3 (fun a b c => W.c (a, b, c))) (κ j) consV
    have hsplit : (fun xv : Vp × (Fin mW → V) => toAdd (κ j (valG1 xv))) = fun xv =>
        toAdd (κ j (powD xv.1)) +
        toAdd (κ j (∏ i : Fin mW, pairD xv.1.1 (xv.2 i) ^ b' i)) +
        toAdd (κ j (∏ k : Fin q, pairD (xv.2 ⟨2 * k.val, by omega⟩)
          (xv.2 ⟨2 * k.val + 1, by omega⟩) ^ f k)) +
        toAdd (κ j (cubicTail h3 (fun a b c => W.c (a, b, c))
          (consV xv) (consV xv) (consV xv))) := funext fun xv => by
      dsimp only [valG1]
      rw [map_mul (κ j), map_mul (κ j), map_mul (κ j), toAdd_mul, toAdd_mul, toAdd_mul]
    rw [hsplit]
    exact ((h1.add h2).add h3').add h4
  have hval1 : valG1 1 = 1 := by
    dsimp only [valG1]
    rw [show (1 : Vp × (Fin mW → V)).1 = 1 from rfl, hpowD_one, map_one consV, map_one]
    have hp1 : (∏ i : Fin mW, pairD (1 : V) ((1 : Fin mW → V) i) ^ b' i) = 1 :=
      Finset.prod_eq_one fun i _ => by rw [map_one pairD, MonoidHom.one_apply, one_zpow]
    have hp2 : (∏ k : Fin q, pairD ((1 : Fin mW → V) ⟨2 * k.val, by omega⟩)
        ((1 : Fin mW → V) ⟨2 * k.val + 1, by omega⟩) ^ f k) = 1 :=
      Finset.prod_eq_one fun k _ => by
        change pairD 1 1 ^ f k = 1; rw [map_one pairD, MonoidHom.one_apply, one_zpow]
    change 1 * (∏ i : Fin mW, pairD (1 : V) ((1 : Fin mW → V) i) ^ b' i) *
      (∏ k : Fin q, pairD ((1 : Fin mW → V) ⟨2 * k.val, by omega⟩)
        ((1 : Fin mW → V) ⟨2 * k.val + 1, by omega⟩) ^ f k) * 1 = 1
    rw [hp1, hp2]; simp
  have hP_dom : IsPGroup p (Vp × (Fin mW → V)) :=
    isPGroup_prod ((hP.to_quotient (commutator G)).to_subgroup Vp)
      (isPGroup_tuple (hP.to_quotient (commutator G)))
  have hcnt := card_zeros_system_ge (k := fun _ : Fin 2 => 3) hP_dom hpoly 1 fun j => by
    rw [hval1, map_one, toAdd_one]
  rw [show (∑ _ : Fin 2, (3 : ℕ)) = 6 by simp] at hcnt
  have hcnt_val : Nat.card (Vp × (Fin mW → V)) ≤ p ^ 6 * Nat.card {xv // valG1 xv = 1} :=
    hcnt.trans (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective
      (fun z => ⟨z.1, hκ_inj _ z.2⟩) fun _ _ h => Subtype.ext (by
        have h' := congrArg Subtype.val h; exact h')))
  -- Pull back to `G1 × (Fin mW → G)`.
  let πG1 : G1 →* Vp := ((QuotientGroup.mk' (commutator G)).comp G1.subtype).codRestrict Vp
    fun x => x.2
  have hπG1_surj : Function.Surjective πG1 := fun v => by
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (commutator G) v.1
    exact ⟨⟨g, by change QuotientGroup.mk' (commutator G) g ∈ Vp; rw [hg]; exact v.2⟩,
      Subtype.ext hg⟩
  let Ψ : G1 × (Fin mW → G) →* Vp × (Fin mW → V) :=
    MonoidHom.prodMap πG1 ((QuotientGroup.mk' (commutator G)).compLeft (Fin mW))
  have hΨ_surj : Function.Surjective Ψ := by
    rintro ⟨v, w⟩
    obtain ⟨x, rfl⟩ := hπG1_surj v
    choose y hy using fun i => QuotientGroup.mk'_surjective (commutator G) (w i)
    exact ⟨(x, y), Prod.ext rfl (funext hy)⟩
  have hG1_cnt := (density_of_pullback Ψ hΨ_surj (fun xv => valG1 xv = 1) (p ^ 6)).mpr hcnt_val
  have hcard_G1 : Nat.card G1 = p ^ (Module.finrank (ZMod p) (V1Space p G) + mI p h3 1 + 2) := by
    have hidx : G1.index = Vp.index :=
      Subgroup.index_comap_of_surjective Vp (QuotientGroup.mk'_surjective _)
    have hne : Vp.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have hVp : Nat.card Vp = p ^ Module.finrank (ZMod p) (V1Space p G) := by
      rw [← ModPVec.card_eq_card_ker p V, ModPVec.card_eq_pow_finrank (p := p) V]
    have hG : Nat.card G = Nat.card V * Nat.card (commutator G) :=
      Subgroup.card_eq_card_quotient_mul_card_subgroup _
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hne)
    rw [← hidx, G1.card_mul_index, hidx, hG, ← Vp.card_mul_index, hVp,
      card_commutator_of_pRW_bot hP h3 eD h0]
    ring
  have hd3 : 3 ≤ Module.finrank (ZMod p) (V1Space p G) :=
    three_le_finrank_V1_of_two_le_W1 h3 (hweff.trans (weff_le_finrank_W1Space h3 eD))
  have hm2 : 2 ≤ mI p h3 1 :=
    hweff.trans ((weff_le_finrank_W1Space h3 eD).trans (finrank_W1Space_le_mI hP h3 le_rfl))
  have hG1_ge : p ^ 6 ≤ Nat.card G1 := by
    rw [hcard_G1]
    exact Nat.pow_le_pow_right hp.pos (by omega)
  have hsol_eq : Nat.card {z : G1 × (Fin mW → G) // valG1 (Ψ z) = 1} ≤
      Nat.card {z : G × (Fin mW → G) // W.eval h3 z.1 z.2 = 1} := by
    refine Nat.card_le_card_of_injective (fun z => ⟨((z.1.1 : G), z.1.2), ?_⟩) ?_
    · rw [hval_eq z.1.1 z.1.2]
      have hz : valG1 (⟨QuotientGroup.mk' (commutator G) z.1.1.1, z.1.1.2⟩,
          fun i => QuotientGroup.mk' (commutator G) (z.1.2 i)) = 1 := z.2
      rw [hz, Subgroup.coe_one]
    · rintro ⟨⟨x, y⟩, _⟩ ⟨⟨x', y'⟩, _⟩ h
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
      exact Subtype.ext (Prod.ext (Subtype.ext h.1) h.2)
  unfold FibreBoundWF
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos hp.pos 6)
  calc p ^ 6 * Nat.card G ^ mW
      ≤ Nat.card G1 * Nat.card G ^ mW := Nat.mul_le_mul_right _ hG1_ge
    _ = Nat.card (G1 × (Fin mW → G)) := by
          rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin mW),
            Fintype.card_fin]
    _ ≤ p ^ 6 * Nat.card {z : G1 × (Fin mW → G) // valG1 (Ψ z) = 1} := hG1_cnt
    _ ≤ p ^ 6 * Nat.card {z : G × (Fin mW → G) // W.eval h3 z.1 z.2 = 1} :=
        Nat.mul_le_mul_left _ hsol_eq

/-- Subcase 3b of Theorem 23.3: `r = 2`, `dim W₁ = 2`, `pRW 2 = ⊥`, divisible `x`-row gives
density `p ^ (-4)` on `A × V ^ mW` via `exists_full_bilinear_2split_of_finrank_two`. -/
private theorem density_wplus_zero_r2_div {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    (hweff : 2 ≤ weff (p := p) h3 eD) (hW1_eq2 : Module.finrank (ZMod p) (W1Space p h3) = 2)
    {mW q : ℕ} (hq : 2 * q ≤ mW) (W : WordForm mW) (f : Fin q → ℤ)
    (hdiv : ∀ j : Fin mW, (p : ℤ) ∣ W.b j) (h0 : pRW p h3 2 = ⊥)
    (pairD : let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
      (G ⧸ commutator G) →* (G ⧸ commutator G) →* thirdLayer (⊤ : Subgroup G))
    (hpairD_coe : ∀ x y : G,
      (pairD (QuotientGroup.mk' (commutator G) x) (QuotientGroup.mk' (commutator G) y) : G) =
        ⁅x, y⁆ ^ (p ^ 2)) :
    let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
    Nat.card (commutator G × (Fin mW → G ⧸ commutator G)) ≤ p ^ 4 *
      Nat.card {xv : commutator G × (Fin mW → G ⧸ commutator G) //
        (∏ k : Fin q, pairD (xv.2 ⟨2 * k.val, by omega⟩)
          (xv.2 ⟨2 * k.val + 1, by omega⟩) ^ f k) *
        linTail h3 W.b xv.1 xv.2 *
        cubicTail h3 (fun a b c => W.c (a.succ, b.succ, c.succ)) xv.2 xv.2 xv.2 = 1} := by
  classical
  let := commutatorQuotientCommGroup G
  let := derivedCommGroup h3
  let := thirdLayerCommGroup h3
  let := derivedThirdQuotCommGroup h3
  let V := G ⧸ commutator G
  let D := thirdLayer (⊤ : Subgroup G)
  let A := commutator G
  let valA : A × (Fin mW → V) → D := fun xv =>
    (∏ k : Fin q,
      pairD (xv.2 ⟨2 * k.val, by omega⟩) (xv.2 ⟨2 * k.val + 1, by omega⟩) ^ f k) *
      linTail h3 W.b xv.1 xv.2 *
      cubicTail h3 (fun a b c => W.c (a.succ, b.succ, c.succ)) xv.2 xv.2 xv.2
  have hweff_eq2 : weff (p := p) h3 eD = 2 :=
    le_antisymm ((weff_le_finrank_W1Space h3 eD).trans hW1_eq2.le) hweff
  have hRW_bot : weffSubspace (p := p) h3 eD = ⊥ := by
    have hadd := Submodule.finrank_quotient_add_finrank (weffSubspace (p := p) h3 eD)
    have h0' : Module.finrank (ZMod p) (weffSubspace (p := p) h3 eD) = 0 := by
      change weff (p := p) h3 eD + Module.finrank (ZMod p) (weffSubspace (p := p) h3 eD) =
        Module.finrank (ZMod p) (W1Space p h3) at hadd
      omega
    exact Submodule.finrank_eq_zero.mp h0'
  have : Finite (W1Space p h3 ⧸ weffSubspace (p := p) h3 eD) :=
    Finite.of_surjective _ (Submodule.mkQ_surjective _)
  obtain ⟨T₀, S₀, hcompl, hT0_alg, hS0_alg⟩ :=
    exists_full_bilinear_2split_of_finrank_two (groupAbsorbAlg (p := p) h3 eD) hweff_eq2
  have hT0 : ∀ a ∈ T₀, ∀ b ∈ T₀, beta1Lin (p := p) h3 a b = 0 := fun a ha b hb => by
    have hq0 : Submodule.Quotient.mk (p := weffSubspace (p := p) h3 eD)
        (beta1Lin (p := p) h3 a b) = 0 := hT0_alg a ha b hb
    have hmem := (Submodule.Quotient.mk_eq_zero _).mp hq0
    rw [hRW_bot] at hmem
    exact (Submodule.mem_bot _).mp hmem
  have hS0 : ∀ a ∈ S₀, ∀ b ∈ S₀, beta1Lin (p := p) h3 a b = 0 := fun a ha b hb => by
    have hq0 : Submodule.Quotient.mk (p := weffSubspace (p := p) h3 eD)
        (beta1Lin (p := p) h3 a b) = 0 := hS0_alg a ha b hb
    have hmem := (Submodule.Quotient.mk_eq_zero _).mp hq0
    rw [hRW_bot] at hmem
    exact (Submodule.mem_bot _).mp hmem
  -- Descend `a ↦ eDToVec (a ^ p^2)` to a linear map `θ : W1Space →ₗ ZMod p × ZMod p`.
  let powAD : A →* D :=
    MonoidHom.mk'
      (fun a => ⟨((a ^ (p ^ 2) : A) : G), pow_pr_mem_thirdLayer_of_pRW_bot h3 h0 a⟩)
      fun a b => Subtype.ext (by
        change (((a * b) ^ (p ^ 2) : A) : G) = ((a ^ (p ^ 2) : A) : G) * ((b ^ (p ^ 2) : A) : G)
        rw [mul_pow, Subgroup.coe_mul])
  let θW : (A ⧸ derivedThirdLayer G) →* Multiplicative (ZMod p × ZMod p) :=
    QuotientGroup.lift (derivedThirdLayer G) ((eDToVec eD).comp powAD) fun d hd => by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
      have h1 : powAD d = 1 := Subtype.ext (by
        change ((d ^ (p ^ 2) : A) : G) = 1
        have h := congrArg Subtype.val
          (thirdLayer_pow_eq_one eD (r := 2) (by omega) ⟨d.1, Subgroup.mem_subgroupOf.mp hd⟩)
        rwa [Subgroup.coe_pow, Subgroup.coe_one, ← Subgroup.coe_pow] at h)
      rw [h1, map_one]
  let θ : W1Space p h3 →ₗ[ZMod p] (ZMod p × ZMod p) := ModPVec.liftLinear θW
  have hθ_pair : ∀ x y : V,
      toAdd (eDToVec eD (pairD x y)) =
        θ (beta1Lin (p := p) h3 (ModPVec.mk p x) (ModPVec.mk p y)) := fun x y => by
    obtain ⟨gx, rfl⟩ := QuotientGroup.mk'_surjective A x
    obtain ⟨gy, rfl⟩ := QuotientGroup.mk'_surjective A y
    rw [beta1Lin_mk, pairW_mk]
    change toAdd (eDToVec eD (pairD _ _)) = toAdd (eDToVec eD (powAD (pairOf gx gy)))
    congr 2
    refine Subtype.ext ?_
    rw [hpairD_coe]
    change ⁅gx, gy⁆ ^ (p ^ 2) = ((pairOf gx gy ^ (p ^ 2) : A) : G)
    rw [Subgroup.coe_pow, coe_pairOf]
  let F : (Fin mW → V1Space p G) → ZMod p × ZMod p := fun v =>
    (∑ k : Fin q, (f k : ZMod p) •
      θ (beta1Lin (p := p) h3 (v ⟨2 * k.val, by omega⟩) (v ⟨2 * k.val + 1, by omega⟩))) +
    ∑ a : Fin mW, ∑ b : Fin mW, ∑ c : Fin mW,
      (W.c (a.succ, b.succ, c.succ) : ZMod p) •
        gamma1Lin (p := p) h3 eD (v c) (beta1Lin (p := p) h3 (v a) (v b))
  have hvalA_F : ∀ xv : A × (Fin mW → V),
      toAdd (eDToVec eD (valA xv)) = F (fun i => ModPVec.mk p (xv.2 i)) := by
    rintro ⟨x, v⟩
    have hlin1 : linTail h3 W.b x v = 1 := by
      change ∏ i : Fin mW, bracketAV h3 x (v i) ^ W.b i = 1
      refine Finset.prod_eq_one fun i _ => ?_
      obtain ⟨t, ht⟩ := hdiv i
      rw [ht, zpow_mul, zpow_natCast, elemThirdLayer_pow_p eD, one_zpow]
    dsimp only [valA, F]
    rw [hlin1, mul_one, map_mul, toAdd_mul]
    congr 1
    · rw [map_prod, toAdd_prod]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_zpow, toAdd_zpow, ← Int.cast_smul_eq_zsmul (ZMod p), hθ_pair]
    · change toAdd (eDToVec eD (∏ a : Fin mW, ∏ b : Fin mW, ∏ c : Fin mW,
        tripleV h3 (v a) (v b) (v c) ^ W.c (a.succ, b.succ, c.succ))) = _
      rw [map_prod, toAdd_prod]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_prod, toAdd_prod]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_prod, toAdd_prod]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_zpow, toAdd_zpow, ← Int.cast_smul_eq_zsmul (ZMod p),
        ← gamma1Lin_beta1Lin_mk h3 eD (v a) (v b) (v c)]
  -- Decompose `V1Space p G ≃ T₀ × S₀` and bound degree `≤ 2` in `S₀`.
  have hsum_bij : Function.Bijective (fun ts : T₀ × S₀ => ts.1.1 + ts.2.1) := by
    constructor
    · rintro ⟨t₁, s₁⟩ ⟨t₂, s₂⟩ heq
      have hdiff : t₁.1 - t₂.1 = s₂.1 - s₁.1 := by
        have h1 := congrArg (· - t₂.1 - s₁.1) heq
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h1
      have hmem : t₁.1 - t₂.1 ∈ T₀ ⊓ S₀ :=
        ⟨T₀.sub_mem t₁.2 t₂.2, hdiff ▸ S₀.sub_mem s₂.2 s₁.2⟩
      rw [hcompl.disjoint.eq_bot] at hmem
      have ht0 : t₁.1 - t₂.1 = 0 := (Submodule.mem_bot _).mp hmem
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp ht0))
        (Subtype.ext (sub_eq_zero.mp (hdiff ▸ ht0)).symm)
    · intro v
      have hv : v ∈ T₀ ⊔ S₀ := by rw [hcompl.codisjoint.eq_top]; trivial
      obtain ⟨t, ht, s, hs, rfl⟩ := Submodule.mem_sup.mp hv
      exact ⟨(⟨t, ht⟩, ⟨s, hs⟩), rfl⟩
  let e0 : T₀ × S₀ ≃ V1Space p G := Equiv.ofBijective _ hsum_bij
  let eTS : (Fin mW → T₀) × (Fin mW → S₀) ≃ (Fin mW → V1Space p G) :=
    { toFun := fun ts i => e0 (ts.1 i, ts.2 i)
      invFun := fun v => (fun i => (e0.symm (v i)).1, fun i => (e0.symm (v i)).2)
      left_inv := fun ⟨t, s⟩ => Prod.ext
        (funext fun i => by change (e0.symm (e0 (t i, s i))).1 = t i; rw [e0.symm_apply_apply])
        (funext fun i => by change (e0.symm (e0 (t i, s i))).2 = s i; rw [e0.symm_apply_apply])
      right_inv := fun v => funext fun i => e0.apply_symm_apply (v i) }
  have hβ_exp : ∀ (t : Fin mW → T₀) (s : Fin mW → S₀) (i j : Fin mW),
      beta1Lin (p := p) h3 ((t i).1 + (s i).1) ((t j).1 + (s j).1) =
        beta1Lin (p := p) h3 (t i).1 (s j).1 + beta1Lin (p := p) h3 (s i).1 (t j).1 :=
    fun t s i j => by
      rw [map_add (beta1Lin (p := p) h3), LinearMap.add_apply, map_add, map_add,
        hT0 _ (t i).2 _ (t j).2, hS0 _ (s i).2 _ (s j).2, zero_add, add_zero]
  have hfib : ∀ t : Fin mW → T₀,
      Nat.card (Fin mW → S₀) ≤ p ^ 4 *
        Nat.card {s : Fin mW → S₀ // F (fun i => (t i).1 + (s i).1) = 0} := by
    intro t
    let projS : Fin mW → (Fin mW → S₀) →ₗ[ZMod p] V1Space p G := fun i =>
      S₀.subtype.comp (LinearMap.proj i)
    let χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p := fun j =>
      if j = 0 then LinearMap.fst _ _ _ else LinearMap.snd _ _ _
    have hpoly2 : ∀ j : Fin 2, IsPolyMap p 2 (fun s : Multiplicative (Fin mW → S₀) =>
        χ j (F (fun i => (t i).1 + (toAdd s i).1))) := fun j => by
      have hP : IsPolyMap p 2 (fun s : Multiplicative (Fin mW → S₀) =>
          ∑ k : Fin q, (f k : ZMod p) *
            χ j (θ (beta1Lin (p := p) h3 ((t ⟨2 * k.val, by omega⟩).1 +
              (toAdd s ⟨2 * k.val, by omega⟩).1)
              ((t ⟨2 * k.val + 1, by omega⟩).1 +
              (toAdd s ⟨2 * k.val + 1, by omega⟩).1)))) := by
        refine IsPolyMap.sum Finset.univ fun k _ => ?_
        let i1 : Fin mW := ⟨2 * k.val, by omega⟩
        let i2 : Fin mW := ⟨2 * k.val + 1, by omega⟩
        let ℓ1 : (Fin mW → S₀) →ₗ[ZMod p] ZMod p :=
          (f k : ZMod p) •
            (((χ j).comp θ).comp ((beta1Lin (p := p) h3 (t i1).1).comp (projS i2)))
        let ℓ2 : (Fin mW → S₀) →ₗ[ZMod p] ZMod p :=
          (f k : ZMod p) • (((χ j).comp θ).comp
            (((beta1Lin (p := p) h3).flip (t i2).1).comp (projS i1)))
        have heq : (fun s : Multiplicative (Fin mW → S₀) =>
              (f k : ZMod p) * χ j (θ (beta1Lin (p := p) h3 ((t i1).1 + (toAdd s i1).1)
                ((t i2).1 + (toAdd s i2).1)))) =
            fun s => (ℓ1 + ℓ2) (toAdd s) := funext fun s => by
          rw [hβ_exp t (toAdd s) i1 i2, map_add θ, map_add (χ j), mul_add]
          rfl
        rw [heq]
        exact (isPolyMap_linearMap (ℓ1 + ℓ2)).mono (by norm_num)
      have hT : IsPolyMap p 2 (fun s : Multiplicative (Fin mW → S₀) =>
          ∑ a : Fin mW, ∑ b : Fin mW, ∑ c : Fin mW,
            (W.c (a.succ, b.succ, c.succ) : ZMod p) *
              χ j (gamma1Lin (p := p) h3 eD ((t c).1 + (toAdd s c).1)
                (beta1Lin (p := p) h3 ((t a).1 + (toAdd s a).1)
                  ((t b).1 + (toAdd s b).1)))) := by
        refine IsPolyMap.sum Finset.univ fun a _ => IsPolyMap.sum Finset.univ fun b _ =>
          IsPolyMap.sum Finset.univ fun c _ => ?_
        let c0 : ZMod p := (W.c (a.succ, b.succ, c.succ) : ZMod p)
        let lB : (Fin mW → S₀) →ₗ[ZMod p] W1Space p h3 :=
          (beta1Lin (p := p) h3 (t a).1).comp (projS b) +
            ((beta1Lin (p := p) h3).flip (t b).1).comp (projS a)
        let ℓT : (Fin mW → S₀) →ₗ[ZMod p] ZMod p :=
          c0 • (((χ j).comp (gamma1Lin (p := p) h3 eD (t c).1)).comp lB)
        let Bil : V1Space p G →ₗ[ZMod p] W1Space p h3 →ₗ[ZMod p] ZMod p :=
          c0 • ((LinearMap.llcomp (ZMod p) (W1Space p h3) (ZMod p × ZMod p) (ZMod p) (χ j)).comp
            (gamma1Lin (p := p) h3 eD))
        have heq : (fun s : Multiplicative (Fin mW → S₀) =>
              c0 * χ j (gamma1Lin (p := p) h3 eD ((t c).1 + (toAdd s c).1)
                (beta1Lin (p := p) h3 ((t a).1 + (toAdd s a).1)
                  ((t b).1 + (toAdd s b).1)))) =
            fun s => ℓT (toAdd s) + Bil (projS c (toAdd s)) (lB (toAdd s)) := funext fun s => by
          rw [hβ_exp t (toAdd s) a b, map_add (gamma1Lin (p := p) h3 eD), LinearMap.add_apply,
            map_add (χ j), mul_add]
          rfl
        rw [heq]
        exact ((isPolyMap_linearMap ℓT).mono (by norm_num)).add
          (isPolyMap_bilinear Bil (projS c) lB)
      have hF_split : (fun s : Multiplicative (Fin mW → S₀) =>
            χ j (F (fun i => (t i).1 + (toAdd s i).1))) = fun s =>
          (∑ k : Fin q, (f k : ZMod p) *
            χ j (θ (beta1Lin (p := p) h3 ((t ⟨2 * k.val, by omega⟩).1 +
              (toAdd s ⟨2 * k.val, by omega⟩).1)
              ((t ⟨2 * k.val + 1, by omega⟩).1 +
              (toAdd s ⟨2 * k.val + 1, by omega⟩).1)))) +
          (∑ a : Fin mW, ∑ b : Fin mW, ∑ c : Fin mW,
            (W.c (a.succ, b.succ, c.succ) : ZMod p) *
              χ j (gamma1Lin (p := p) h3 eD ((t c).1 + (toAdd s c).1)
                (beta1Lin (p := p) h3 ((t a).1 + (toAdd s a).1)
                  ((t b).1 + (toAdd s b).1)))) := funext fun s => by
        dsimp only [F]
        simp only [map_add, map_sum, map_smul, smul_eq_mul]
      rw [hF_split]
      exact hP.add hT
    have hF0 : F (fun i => (t i).1 + (toAdd (1 : Multiplicative (Fin mW → S₀)) i).1) = 0 := by
      have hsub : (fun i : Fin mW => (t i).1 + (toAdd (1 : Multiplicative (Fin mW → S₀)) i).1) =
          fun i => (t i).1 := funext fun i => by
        rw [toAdd_one]; change (t i).1 + 0 = (t i).1; exact add_zero _
      rw [hsub]
      dsimp only [F]
      have hzero : ∀ i j : Fin mW, beta1Lin (p := p) h3 (t i).1 (t j).1 = 0 :=
        fun i j => hT0 _ (t i).2 _ (t j).2
      simp [hzero]
    have hcnt := card_zeros_system_ge (k := fun _ : Fin 2 => 2)
      (isPGroup_multiplicative_zmod (p := p) (U := Fin mW → S₀)) hpoly2 1 fun j => by
        rw [hF0, map_zero]
    rw [show (∑ _ : Fin 2, (2 : ℕ)) = 4 by simp, Nat.card_congr toAdd] at hcnt
    refine hcnt.trans (Nat.mul_le_mul_left _ (le_of_eq (Nat.card_congr
      { toFun := fun z => ⟨toAdd z.1, Prod.ext (z.2 0) (z.2 1)⟩
        invFun := fun z => ⟨ofAdd z.1, fun j => by
          fin_cases j
          · exact congrArg Prod.fst z.2
          · exact congrArg Prod.snd z.2⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl })))
  have hV1_cnt : Nat.card (Fin mW → V1Space p G) ≤
      p ^ 4 * Nat.card {v : Fin mW → V1Space p G // F v = 0} := by
    have h1 := card_le_mul_card_of_fiberwise
      (fun (t : Fin mW → T₀) (s : Fin mW → S₀) => F (fun i => (t i).1 + (s i).1) = 0)
      (p ^ 4) hfib
    rw [Nat.card_congr eTS] at h1
    refine h1.trans (Nat.mul_le_mul_left _ (le_of_eq (Nat.card_congr
      (Equiv.subtypeEquiv eTS fun ts => Iff.rfl))))
  let π1 : A × (Fin mW → V) →* Multiplicative (Fin mW → V1Space p G) :=
    (MonoidHom.mk' (fun v : Fin mW → V => ofAdd fun i => ModPVec.mk p (v i)) fun v₁ v₂ => by
      apply toAdd.injective; funext i; exact ModPVec.mk_mul p (v₁ i) (v₂ i)).comp
      (MonoidHom.snd A (Fin mW → V))
  have hπ1_surj : Function.Surjective π1 := fun w => by
    choose v hv using fun i => ModPVec.mk_surjective p (M := V) (toAdd w i)
    exact ⟨(1, v), toAdd.injective (funext hv)⟩
  have hpull := (density_of_pullback π1 hπ1_surj (fun w => F (toAdd w) = 0) (p ^ 4)).mpr
    (by
      rw [Nat.card_congr toAdd]
      refine hV1_cnt.trans (Nat.mul_le_mul_left _ (le_of_eq (Nat.card_congr
        { toFun := fun z => ⟨ofAdd z.1, z.2⟩
          invFun := fun z => ⟨toAdd z.1, z.2⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => Subtype.ext rfl }))))
  refine hpull.trans (Nat.mul_le_mul_left _ (le_of_eq (Nat.card_congr
    (Equiv.subtypeEquivRight fun xv => ?_))))
  change F (fun i => ModPVec.mk p (xv.2 i)) = 0 ↔ valA xv = 1
  rw [← hvalA_F xv]
  exact ⟨fun h => (eDToVec_bijective eD).1
      (toAdd.injective (by rw [map_one, toAdd_one]; exact h)),
    fun h => by rw [h, map_one, toAdd_one]⟩

/-- **Theorem 23.3 (All arities at `w_+ = 0`, `D ≅ C_p × C_p`, `2 ≤ w_eff`).**
When `pʳW = ⊥` with `1 ≤ r`, `diag 0 = pʳ u` (`p ∤ u`), `pʳ⁺¹ ∣ W.n`, `pʳ⁺¹ ∣ exp A`,
and `2 ≤ w_eff`, the word obeys the Amit fibre bound `|G| ^ mW ≤ N_{W, G}(1)`. -/
theorem fibreBoundWF_interm_wplus_zero {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag)
    (hweff : 2 ≤ weff (p := p) h3 eD) (hq_pos : 0 < q)
    {r : ℕ} (hr : 1 ≤ r) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u)
    (he : diag ⟨0, hq_pos⟩ = ((p ^ r : ℕ) : ℤ) * u)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (hexpA : p ^ (r + 1) ∣ Monoid.exponent (commutator G))
    (h0 : pRW p h3 r = ⊥) :
    FibreBoundWF G h3 W := by
  have _ := hu
  let := commutatorQuotientCommGroup G
  let := derivedCommGroup h3
  let := thirdLayerCommGroup h3
  let V := G ⧸ commutator G
  let D := thirdLayer (⊤ : Subgroup G)
  let A := commutator G
  obtain ⟨pairD, hpairD_coe, _⟩ := exists_pairD_of_pRW_bot h3 eD hr h0
  let f : Fin q → ℤ := fun k => diag k / ((p ^ r : ℕ) : ℤ)
  have hf : ∀ k, diag k = ((p ^ r : ℕ) : ℤ) * f k := fun k =>
    (Int.mul_ediv_cancel' (dvd_diag_of_smith hsmith hq_pos ⟨u, he⟩ k)).symm
  let valA : A × (Fin mW → V) → D := fun xv =>
    (∏ k : Fin q,
      pairD (xv.2 ⟨2 * k.val, by omega⟩) (xv.2 ⟨2 * k.val + 1, by omega⟩) ^ f k) *
      linTail h3 W.b xv.1 xv.2 *
      cubicTail h3 (fun a b c => W.c (a.succ, b.succ, c.succ)) xv.2 xv.2 xv.2
  have hvalA_eq : ∀ (x : A) (y : Fin mW → G),
      W.eval h3 (x : G) y = (valA (x, fun i => QuotientGroup.mk' (commutator G) (y i)) : G) := by
    intro x y
    rw [eval_of_mem_commutator h3 W x y, zpow_n_eq_one_of_pRW_bot h3 eD h0 hpr1_n x, one_mul,
      Subgroup.coe_mul]
    let ιD : D →* A := Subgroup.inclusion thirdLayer_le_commutator
    have hP_eq : ((pairProd h3 W.e y : A) : G) =
        ((∏ k : Fin q, pairD (QuotientGroup.mk' (commutator G) (y ⟨2 * k.val, by omega⟩))
          (QuotientGroup.mk' (commutator G) (y ⟨2 * k.val + 1, by omega⟩)) ^ f k : D) : G) := by
      change ((pairProd h3 W.e y : A) : G) =
        ((ιD (∏ k : Fin q, pairD (QuotientGroup.mk' (commutator G) (y ⟨2 * k.val, by omega⟩))
          (QuotientGroup.mk' (commutator G) (y ⟨2 * k.val + 1, by omega⟩)) ^ f k) : A) : G)
      refine congrArg (Subtype.val : A → G) ?_
      rw [pairProd_of_smith h3 hsmith, map_prod]
      refine Finset.prod_congr rfl fun k _ => Subtype.ext ?_
      change ((pairOf _ _ ^ diag k : A) : G) = ((pairD _ _ ^ f k : D) : G)
      rw [Subgroup.coe_zpow, Subgroup.coe_zpow, coe_pairOf, hf k, zpow_mul, zpow_natCast,
        hpairD_coe]
    rw [hP_eq]
    simp only [valA, Subgroup.coe_mul, Subgroup.coe_inclusion, mul_assoc]
  have htransfer : ∀ c : ℕ, c ≤ mI p h3 r + 2 →
      Nat.card (A × (Fin mW → V)) ≤
        p ^ c * Nat.card {xv : A × (Fin mW → V) // valA xv = 1} →
      FibreBoundWF G h3 W := fun c hc hcnt => by
    let Ψ : A × (Fin mW → G) →* A × (Fin mW → V) :=
      MonoidHom.prodMap (MonoidHom.id A) ((QuotientGroup.mk' (commutator G)).compLeft (Fin mW))
    have hΨ : Function.Surjective Ψ := by
      rintro ⟨x, v⟩
      choose y hy using fun i => QuotientGroup.mk'_surjective (commutator G) (v i)
      exact ⟨(x, y), Prod.ext rfl (funext hy)⟩
    have hpull := (density_of_pullback Ψ hΨ (fun xv => valA xv = 1) (p ^ c)).mpr hcnt
    refine fibreBoundWF_of_commutator_slice_pRW_bot hP h3 eD h0 hc ?_
    have hcard : Nat.card (A × (Fin mW → G)) = Nat.card A * Nat.card G ^ mW := by
      rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin mW), Fintype.card_fin]
    rw [← hcard]
    refine hpull.trans (Nat.mul_le_mul_left _ (le_of_eq (Nat.card_congr
      (Equiv.subtypeEquivRight fun z => ?_))))
    change valA (z.1, fun i => QuotientGroup.mk' (commutator G) (z.2 i)) = 1 ↔
      W.eval h3 (z.1 : G) z.2 = 1
    rw [hvalA_eq z.1 z.2]
    exact ⟨fun h => by rw [h, Subgroup.coe_one], fun h => Subtype.ext h⟩
  by_cases hm4 : 4 ≤ mI p h3 r
  · exact htransfer 6 (by omega) (density_wplus_zero_mI_ge4 hP h3 eD hq W f pairD)
  · have hm_le3 : mI p h3 r ≤ 3 := by omega
    have hm_ge2 : 2 ≤ mI p h3 r :=
      hweff.trans ((weff_le_finrank_W1Space h3 eD).trans (finrank_W1Space_le_mI hP h3 hr))
    by_cases hunit : ∃ j : Fin mW, ¬ (p : ℤ) ∣ W.b j
    · obtain ⟨j₀, hj₀⟩ := hunit
      exact htransfer 4 (by omega)
        (density_wplus_zero_unit_row hP h3 eD hweff hq W f hj₀ pairD)
    · push Not at hunit
      have hW1_ge2 : 2 ≤ Module.finrank (ZMod p) (W1Space p h3) :=
        hweff.trans (weff_le_finrank_W1Space h3 eD)
      have hdich := finrank_W1_add_r_sub_one_le_mI hP h3 eD hr hexpA h0
      have hr_cases : r = 1 ∨
          (r = 2 ∧ mI p h3 r = 3 ∧ Module.finrank (ZMod p) (W1Space p h3) = 2) := by omega
      rcases hr_cases with rfl | ⟨rfl, hm3, hW1_eq2⟩
      · exact fibreBoundWF_wplus_zero_r1_div hP h3 eD hsmith hweff hq_pos he hpr1_n hunit h0
      · exact htransfer 4 (by omega)
          (density_wplus_zero_r2_div h3 eD hweff hW1_eq2 hq W f hunit h0 pairD hpairD_coe)

end WplusZero

/-! ### 4. Theorem 23.4(1): plain enlarged-slice joint count -/

section JointPlain

/-- Per-good-`u₁` fiber bound for `cost_joint_plain`: fixing `u₁` with `β₊(u₁, L) = P`,
solving the `t` quadratic + `δ` cubic equations in `E ⧸ pE` and filling `pE` via the partner
shift costs at most `|pʳW| · p ^ (t + 2δ + 2)`. -/
private theorem cost_joint_plain_fiber {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    {r : ℕ} (hr : 1 ≤ r) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    {f : Fin q → ℤ} (hf0 : f ⟨0, hq_pos⟩ = u)
    (u₁ : G ⧸ commutator G) (hu₁ : (betaPlus p h3 r (lspaceMk p r u₁)).range = ⊤) :
    Nat.card (Hab p G r × (Fin mW → G ⧸ commutator G)) ≤
      Nat.card (pRW p h3 r) * p ^ (tI p h3 r + 2 * deltaI p h3 r + 2) *
        Nat.card {xw : Hab p G r × (Fin mW → G ⧸ commutator G) //
          sliceValueHabE h3 eD hr hq W hpr1_n f xw.1
            (Function.update xw.2 ⟨0, by omega⟩ u₁) = 1} := by
  classical
  let := commutatorQuotientCommGroup G
  let := commutatorQuotientCommGroup (HSub p G r)
  let := derivedCommGroup h3
  let := thirdLayerCommGroup h3
  let := ESubCommGroup p h3 r
  let V := G ⧸ commutator G
  let X := Hab p G r
  let i0 : Fin mW := ⟨0, by omega⟩
  let KE : Submodule (ZMod p) (Espace p h3 r) := LinearMap.ker (EspaceToPspace p h3 r)
  have hfin_KE : Module.finrank (ZMod p) KE = deltaI p h3 r := by
    have hadd := Submodule.finrank_quotient_add_finrank KE
    have hq_eq : Module.finrank (ZMod p) (Espace p h3 r ⧸ KE) = tI p h3 r :=
      LinearEquiv.finrank_eq (LinearMap.quotKerEquivOfSurjective (EspaceToPspace p h3 r)
        (EspaceToPspace_surjective p h3 r))
    rw [hq_eq, finrank_Espace h3 eD r] at hadd
    omega
  obtain ⟨CE, hCE⟩ := Submodule.exists_isCompl KE
  let projK : Espace p h3 r →ₗ[ZMod p] KE := Submodule.projectionOnto KE CE hCE
  let bP := Module.finBasis (ZMod p) (Pspace p h3 r)
  let bK := (Module.finBasis (ZMod p) KE).reindex (finCongr hfin_KE)
  let χP : Fin (tI p h3 r) → Espace p h3 r →ₗ[ZMod p] ZMod p := fun j =>
    (bP.coord j).comp (EspaceToPspace p h3 r)
  let χK : Fin (deltaI p h3 r) → Espace p h3 r →ₗ[ZMod p] ZMod p := fun j =>
    (bK.coord j).comp projK
  have hχ_sep : ∀ x : Espace p h3 r,
      (∀ j, χP j x = 0) → (∀ j, χK j x = 0) → x = 0 := fun x h1 h2 => by
    have hP0 : EspaceToPspace p h3 r x = 0 :=
      bP.ext_elem_iff.mpr fun j => by rw [map_zero, Finsupp.zero_apply]; exact h1 j
    have hxK : x ∈ KE := LinearMap.mem_ker.mpr hP0
    have hproj : projK x = ⟨x, hxK⟩ := Submodule.projectionOnto_apply_left hCE ⟨x, hxK⟩
    have hK0 : (⟨x, hxK⟩ : KE) = 0 := bK.ext_elem_iff.mpr fun j => by
      rw [map_zero, Finsupp.zero_apply, ← hproj]; exact h2 j
    exact congrArg Subtype.val hK0
  let mask0 : (Fin mW → V) →* (Fin mW → V) := maskHom V (fun i => i ≠ i0)
  have hupd_eq : ∀ w : Fin mW → V, firstLetter mW u₁ * mask0 w = Function.update w i0 u₁ :=
    fun w => funext fun i => by
      change (if i.val = 0 then u₁ else 1) * (if i ≠ i0 then w i else 1) =
        Function.update w i0 u₁ i
      by_cases hi : i = i0
      · subst hi; simp [i0]
      · have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp [hi, hne]
  have hR_card : Nat.card (powMonoidHom p : ESub p h3 r →* ESub p h3 r).range =
      Nat.card (pESub p h3 r) := Nat.card_congr
    { toFun := fun ⟨e, he⟩ =>
        ⟨e.1, by obtain ⟨y, hy⟩ := he; exact ⟨y.1, y.2, congrArg Subtype.val hy⟩⟩
      invFun := fun ⟨a, ha⟩ =>
        ⟨⟨a, by obtain ⟨y, hy, rfl⟩ := ha; exact pow_mem hy p⟩,
         by obtain ⟨y, hy, rfl⟩ := ha; exact ⟨⟨y, hy⟩, rfl⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let v0 : Fin mW → V := firstLetter mW u₁
  let F : X × (Fin mW → V) → ESub p h3 r := fun xw =>
    sliceValueHabE h3 eD hr hq W hpr1_n f xw.1 (v0 * mask0 xw.2)
  have hF1 : F 1 = 1 := by
    dsimp only [F, sliceValueHabE, slicePoly]
    have hmask1 : v0 * mask0 1 = v0 := by rw [map_one, mul_one]
    change powNHomHab h3 eD hr hpr1_n 1 *
        linPart (bracketHabE h3 eD hr) W.b 1 (v0 * mask0 1) *
        (cubicTailDInE p h3 r (fun a b c => W.c (a.succ, b.succ, c.succ))
          (v0 * mask0 1) (v0 * mask0 1) (v0 * mask0 1) : ESub p h3 r) *
        pairPart hq (pairPowE p h3 eD hr) f (v0 * mask0 1) (v0 * mask0 1) = 1
    rw [hmask1, map_one, map_one, MonoidHom.one_apply, mul_one]
    have hP1 : pairPart hq (pairPowE p h3 eD hr) f v0 v0 = 1 := by
      change ∏ k : Fin q, pairPowE p h3 eD hr (v0 ⟨2 * k.val, by omega⟩)
        (v0 ⟨2 * k.val + 1, by omega⟩) ^ f k = 1
      refine Finset.prod_eq_one fun k _ => ?_
      have hodd : v0 ⟨2 * k.val + 1, by omega⟩ = 1 := by
        change (if (2 * k.val + 1) = 0 then u₁ else 1) = 1; simp
      rw [hodd, map_one, one_zpow]
    have hT1 : cubicTailDInE p h3 r (fun a b c => W.c (a.succ, b.succ, c.succ)) v0 v0 v0 = 1 := by
      refine (DInE_equiv_thirdLayer p h3 r).injective ?_
      rw [map_one]
      change ∏ a : Fin mW, ∏ b : Fin mW, ∏ c : Fin mW,
        tripleV h3 (v0 a) (v0 b) (v0 c) ^ W.c (a.succ, b.succ, c.succ) = 1
      refine Finset.prod_eq_one fun a _ => Finset.prod_eq_one fun b _ =>
        Finset.prod_eq_one fun c _ => ?_
      by_cases ha : a.val = 0
      · by_cases hb : b.val = 0
        · have hab : v0 a = v0 b := by simp [v0, firstLetter, ha, hb]
          rw [hab, tripleV_self, one_zpow]
        · simp [v0, firstLetter, hb]
      · simp [v0, firstLetter, ha]
    rw [hP1, hT1, Subgroup.coe_one, mul_one, mul_one]
  let deg : Fin (tI p h3 r) ⊕ Fin (deltaI p h3 r) → ℕ := Sum.elim (fun _ => 2) (fun _ => 3)
  let sys : Fin (tI p h3 r) ⊕ Fin (deltaI p h3 r) → X × (Fin mW → V) → ZMod p :=
    Sum.elim (fun j xw => χP j (espaceMk p h3 r (F xw)))
      (fun j xw => χK j (espaceMk p h3 r (F xw)))
  have hsys_poly : ∀ j, IsPolyMap p (deg j) (sys j) := by
    rintro (j | j)
    · have hq0 := isPolyMap_sliceValueHabE_quad h3 eD hr hq W hpr1_n f (χP j)
        (fun d => by
          change bP.coord j (EspaceToPspace p h3 r (espaceMk p h3 r (d : ESub p h3 r))) = 0
          rw [LinearMap.mem_ker.mp ((mem_ker_EspaceToPspace_iff p h3 r _).mpr ⟨d, rfl⟩),
            map_zero])
        (1 : X) v0 (MonoidHom.fst X (Fin mW → V)) (mask0.comp (MonoidHom.snd X (Fin mW → V)))
      have heq : sys (Sum.inl j) = fun z : X × (Fin mW → V) =>
          χP j (espaceMk p h3 r (sliceValueHabE h3 eD hr hq W hpr1_n f (1 * z.1)
            (v0 * mask0 z.2))) := funext fun z => by rw [one_mul]; rfl
      rw [heq]; exact hq0
    · have hc0 := isPolyMap_sliceValueHabE_cubic h3 eD hr hq W hpr1_n f (χK j)
        (1 : X) v0 (MonoidHom.fst X (Fin mW → V)) (mask0.comp (MonoidHom.snd X (Fin mW → V)))
      have heq : sys (Sum.inr j) = fun z : X × (Fin mW → V) =>
          χK j (espaceMk p h3 r (sliceValueHabE h3 eD hr hq W hpr1_n f (1 * z.1)
            (v0 * mask0 z.2))) := funext fun z => by rw [one_mul]; rfl
      rw [heq]; exact hc0
  have hP_dom : IsPGroup p (X × (Fin mW → V)) :=
    isPGroup_prod ((hP.to_subgroup (HSub p G r)).to_quotient _)
      (isPGroup_tuple (hP.to_quotient (commutator G)))
  have hzeros := card_zeros_system_ge hP_dom hsys_poly 1 fun j => by
    cases j with
    | inl j => change χP j (espaceMk p h3 r (F 1)) = 0; rw [hF1]; exact map_zero _
    | inr j => change χK j (espaceMk p h3 r (F 1)) = 0; rw [hF1]; exact map_zero _
  have hsum_deg : ∑ j, deg j = 2 * tI p h3 r + 3 * deltaI p h3 r := by
    rw [Fintype.sum_sum_type]
    simp only [deg, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  rw [hsum_deg] at hzeros
  have hzeros_pE : Nat.card {z : X × (Fin mW → V) // ∀ j, sys j z = 0} ≤
      Nat.card {z : X × (Fin mW → V) //
        F z ∈ (powMonoidHom p : ESub p h3 r →* ESub p h3 r).range} := by
    refine Nat.card_le_card_of_injective
      (fun z => ⟨z.1, (ModPVec.mk_eq_zero_iff p (F z.1)).mp
        (hχ_sep _ (fun j => z.2 (Sum.inl j)) (fun j => z.2 (Sum.inr j)))⟩)
      fun _ _ h => Subtype.ext (by have h' := congrArg Subtype.val h; exact h')
  have hfill : Nat.card {z : X × (Fin mW → V) //
        F z ∈ (powMonoidHom p : ESub p h3 r →* ESub p h3 r).range} ≤
      Nat.card (pESub p h3 r) * Nat.card {z : X × (Fin mW → V) // F z = 1} := by
    rw [← hR_card]
    refine card_pow_values_le F fun e => ?_
    obtain ⟨g, hg⟩ := exists_pow_pairPowE_eq_pow hP h3 eD hr hu u₁
      (LinearMap.range_eq_top.mp hu₁) e
    let sh : Fin mW → V := fun i => if i.val = 1 then g ^ p else 1
    have hmask_s : mask0 sh = sh := funext fun i => by
      rw [maskHom_apply]
      by_cases h1 : i.val = 1
      · have hne : i ≠ i0 := fun h => by subst h; simp [i0] at h1
        simp [hne]
      · simp [sh, h1]
    refine ⟨(1, sh), fun ⟨x, w⟩ => ?_⟩
    change sliceValueHabE h3 eD hr hq W hpr1_n f (x * 1) (v0 * mask0 (w * sh)) = _
    rw [mul_one, map_mul mask0, hmask_s, ← mul_assoc,
      sliceValueHabE_shift_second h3 eD hr hsmith hq_pos hpr1_n f x (v0 * mask0 w) g, hf0]
    have h0_eq : (v0 * mask0 w) ⟨0, by omega⟩ = u₁ := by
      change v0 i0 * mask0 w i0 = u₁
      simp [v0, firstLetter, mask0, maskHom_apply, i0]
    rw [h0_eq, hg]
  have hcoeff : p ^ (2 * tI p h3 r + 3 * deltaI p h3 r) * Nat.card (pESub p h3 r) =
      Nat.card (pRW p h3 r) * p ^ (tI p h3 r + 2 * deltaI p h3 r + 2) := by
    calc p ^ (2 * tI p h3 r + 3 * deltaI p h3 r) * Nat.card (pESub p h3 r)
        = Nat.card (pESub p h3 r) * (p ^ (tI p h3 r + deltaI p h3 r) *
            p ^ (tI p h3 r + 2 * deltaI p h3 r)) := by
          rw [mul_comm, ← pow_add]; congr 2; ring
      _ = (Nat.card (pESub p h3 r) * p ^ (tI p h3 r + deltaI p h3 r)) *
            p ^ (tI p h3 r + 2 * deltaI p h3 r) := (mul_assoc _ _ _).symm
      _ = (Nat.card (pRW p h3 r) * p ^ 2) * p ^ (tI p h3 r + 2 * deltaI p h3 r) := by
          rw [card_pESub_mul h3 eD r]
      _ = Nat.card (pRW p h3 r) * p ^ (tI p h3 r + 2 * deltaI p h3 r + 2) := by
          rw [mul_assoc, ← pow_add]; congr 2; ring
  have hF_eq : Nat.card {z : X × (Fin mW → V) // F z = 1} =
      Nat.card {xw : X × (Fin mW → V) //
        sliceValueHabE h3 eD hr hq W hpr1_n f xw.1 (Function.update xw.2 i0 u₁) = 1} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun xw => by dsimp only [F]; rw [hupd_eq])
  calc Nat.card (X × (Fin mW → V))
      ≤ p ^ (2 * tI p h3 r + 3 * deltaI p h3 r) *
          (Nat.card (pESub p h3 r) * Nat.card {z : X × (Fin mW → V) // F z = 1}) :=
        hzeros.trans (Nat.mul_le_mul_left _ (hzeros_pE.trans hfill))
    _ = _ := by rw [← mul_assoc, hcoeff, hF_eq]

/-- **Theorem 23.4(1) (Plain Enlarged-Slice Joint Count, all `p ≥ 2`).**
Fixing `u₁ = v 0` with `β₊(u₁, L) = P`, the `t` equations in `P` have degree `≤ 2`, the
`δ` other equations in `E ⧸ pE` have degree `≤ 3`, and shifting `v₁ ↦ v₁ g^p` fills `pE`
uniformly via `exists_pow_pairPowE_eq_pow`, yielding total cost `|pʳW| · p ^ (t + 2δ + 2)`
weighted by the surjectivity density `|{y ∈ L | β₊(y, L) = P}| / |L|`. -/
theorem cost_joint_plain {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    {r : ℕ} (hr : 1 ≤ r) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u)
    (he : diag ⟨0, hq_pos⟩ = ((p ^ r : ℕ) : ℤ) * u)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) :
    Nat.card G ^ mW * Nat.card (HSub p G r) *
      Nat.card {y : Lspace p G r // (betaPlus p h3 r y).range = ⊤} ≤
    Nat.card (Lspace p G r) * Nat.card (pRW p h3 r) *
      p ^ (tI p h3 r + 2 * deltaI p h3 r + 2) *
      Nat.card {z : HSub p G r × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1} := by
  let := commutatorQuotientCommGroup G
  let := commutatorQuotientCommGroup (HSub p G r)
  have hp : p.Prime := Fact.out
  let V := G ⧸ commutator G
  let X := Hab p G r
  let f : Fin q → ℤ := fun k => diag k / ((p ^ r : ℕ) : ℤ)
  have hf : ∀ k, diag k = ((p ^ r : ℕ) : ℤ) * f k := fun k =>
    (Int.mul_ediv_cancel' (dvd_diag_of_smith hsmith hq_pos ⟨u, he⟩ k)).symm
  have hf0 : f ⟨0, hq_pos⟩ = u := by
    have hpr_ne : ((p ^ r : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero r hp.ne_zero)
    dsimp only [f]
    rw [he, Int.mul_ediv_cancel_left _ hpr_ne]
  let i0 : Fin mW := ⟨0, by omega⟩
  let goodV : V → Prop := fun v => (betaPlus p h3 r (lspaceMk p r v)).range = ⊤
  let C : ℕ := Nat.card (pRW p h3 r) * p ^ (tI p h3 r + 2 * deltaI p h3 r + 2)
  have hsum := card_le_mul_card_of_fiberwise
    (fun (u₁ : {v : V // goodV v}) (xw : X × (Fin mW → V)) =>
      sliceValueHabE h3 eD hr hq W hpr1_n f xw.1 (Function.update xw.2 i0 u₁.1) = 1)
    C fun u₁ => cost_joint_plain_fiber hP h3 eD hsmith hq_pos hr hu hpr1_n hf0 u₁.1 u₁.2
  have hinj : Nat.card {z : {v : V // goodV v} × (X × (Fin mW → V)) //
        sliceValueHabE h3 eD hr hq W hpr1_n f z.2.1 (Function.update z.2.2 i0 z.1.1) = 1} ≤
      Nat.card (V × {xw : X × (Fin mW → V) //
        sliceValueHabE h3 eD hr hq W hpr1_n f xw.1 xw.2 = 1}) := by
    refine Nat.card_le_card_of_injective
      (fun s => (s.1.2.2 i0, ⟨(s.1.2.1, Function.update s.1.2.2 i0 s.1.1.1), s.2⟩)) ?_
    rintro ⟨⟨⟨u₁, _⟩, x, w⟩, _⟩ ⟨⟨⟨u₁', _⟩, x', w'⟩, _⟩ h
    have e0 : w i0 = w' i0 := congrArg Prod.fst h
    have e1 : (x, Function.update w i0 u₁) = (x', Function.update w' i0 u₁') :=
      congrArg (fun a => a.2.1) h
    have ex : x = x' := congrArg Prod.fst e1
    have ew : Function.update w i0 u₁ = Function.update w' i0 u₁' := congrArg Prod.snd e1
    have eu : u₁ = u₁' := by
      have h' := congrFun ew i0
      rwa [Function.update_self, Function.update_self] at h'
    have ew' : w = w' := funext fun i => by
      by_cases hi : i = i0
      · subst hi; exact e0
      · have h' := congrFun ew i
        rwa [Function.update_of_ne hi, Function.update_of_ne hi] at h'
    exact Subtype.ext (Prod.ext (Subtype.ext eu) (Prod.ext ex ew'))
  have hXV_V : Nat.card {v : V // goodV v} * Nat.card (X × (Fin mW → V)) ≤
      Nat.card V * C *
        Nat.card {xw : X × (Fin mW → V) //
          sliceValueHabE h3 eD hr hq W hpr1_n f xw.1 xw.2 = 1} := by
    rw [← Nat.card_prod]
    calc Nat.card ({v : V // goodV v} × (X × (Fin mW → V)))
        ≤ C * Nat.card (V × {xw : X × (Fin mW → V) //
            sliceValueHabE h3 eD hr hq W hpr1_n f xw.1 xw.2 = 1}) :=
          hsum.trans (Nat.mul_le_mul_left _ hinj)
      _ = _ := by rw [Nat.card_prod]; ring
  let lmkHom : V →* Multiplicative (Lspace p G r) :=
    (ModPVec.mkHom p (V ⧸ torsV p G r)).comp (QuotientGroup.mk' (torsV p G r))
  have hlmk_surj : Function.Surjective lmkHom := fun y => by
    obtain ⟨v, hv⟩ := lspaceMk_surjective p r (toAdd y)
    exact ⟨v, toAdd.injective hv⟩
  have hL_pull := card_pullback_mul lmkHom hlmk_surj
    (fun y : Multiplicative (Lspace p G r) => (betaPlus p h3 r (toAdd y)).range = ⊤)
  have hcard_good :
      Nat.card {y : Multiplicative (Lspace p G r) // (betaPlus p h3 r (toAdd y)).range = ⊤} =
        Nat.card {y : Lspace p G r // (betaPlus p h3 r y).range = ⊤} :=
    Nat.card_congr
      { toFun := fun z => ⟨toAdd z.1, z.2⟩
        invFun := fun z => ⟨ofAdd z.1, z.2⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
  rw [Nat.card_congr toAdd, hcard_good] at hL_pull
  change Nat.card (Lspace p G r) * Nat.card {v : V // goodV v} =
    Nat.card V * Nat.card {y : Lspace p G r // (betaPlus p h3 r y).range = ⊤} at hL_pull
  have hXV_L : Nat.card (X × (Fin mW → V)) *
        Nat.card {y : Lspace p G r // (betaPlus p h3 r y).range = ⊤} ≤
      Nat.card (Lspace p G r) * C *
        Nat.card {xw : X × (Fin mW → V) //
          sliceValueHabE h3 eD hr hq W hpr1_n f xw.1 xw.2 = 1} := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.card_pos (α := V))
    calc Nat.card V * (Nat.card (X × (Fin mW → V)) *
            Nat.card {y : Lspace p G r // (betaPlus p h3 r y).range = ⊤})
        = Nat.card (X × (Fin mW → V)) *
            (Nat.card V * Nat.card {y : Lspace p G r // (betaPlus p h3 r y).range = ⊤}) := by ring
      _ = Nat.card (Lspace p G r) *
            (Nat.card {v : V // goodV v} * Nat.card (X × (Fin mW → V))) := by
          rw [← hL_pull]; ring
      _ ≤ Nat.card (Lspace p G r) * (Nat.card V * C *
            Nat.card {xw : X × (Fin mW → V) //
              sliceValueHabE h3 eD hr hq W hpr1_n f xw.1 xw.2 = 1}) :=
          Nat.mul_le_mul_left _ hXV_V
      _ = _ := by ring
  let Ψ : HSub p G r × (Fin mW → G) →* X × (Fin mW → V) :=
    MonoidHom.prodMap (habMk p r) ((QuotientGroup.mk' (commutator G)).compLeft (Fin mW))
  have hΨ_surj : Function.Surjective Ψ := by
    rintro ⟨x, v⟩
    obtain ⟨x₀, rfl⟩ := QuotientGroup.mk'_surjective (commutator (HSub p G r)) x
    choose y hy using fun i => QuotientGroup.mk'_surjective (commutator G) (v i)
    exact ⟨(x₀, y), Prod.ext rfl (funext hy)⟩
  have hpull := card_pullback_mul Ψ hΨ_surj
    (fun z : X × (Fin mW → V) => sliceValueHabE h3 eD hr hq W hpr1_n f z.1 z.2 = 1)
  have hsol_eq : Nat.card {z : HSub p G r × (Fin mW → G) //
        sliceValueHabE h3 eD hr hq W hpr1_n f (Ψ z).1 (Ψ z).2 = 1} =
      Nat.card {z : HSub p G r × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun z => ?_)
    rw [eval_HSub_eq_sliceValueHabE h3 eD hr hsmith hpr1_n hf z.1 z.2]
    exact ⟨fun h => congrArg (fun e : ESub p h3 r => (e : G)) h,
      fun h => Subtype.ext (Subtype.ext h)⟩
  rw [hsol_eq] at hpull
  have hcard_HG : Nat.card (HSub p G r × (Fin mW → G)) =
      Nat.card G ^ mW * Nat.card (HSub p G r) := by
    rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin mW), Fintype.card_fin,
      mul_comm]
  rw [hcard_HG] at hpull
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.card_pos (α := X × (Fin mW → V)))
  calc Nat.card (X × (Fin mW → V)) * (Nat.card G ^ mW * Nat.card (HSub p G r) *
          Nat.card {y : Lspace p G r // (betaPlus p h3 r y).range = ⊤})
      = (Nat.card G ^ mW * Nat.card (HSub p G r)) *
          (Nat.card (X × (Fin mW → V)) *
            Nat.card {y : Lspace p G r // (betaPlus p h3 r y).range = ⊤}) := by ring
    _ ≤ (Nat.card G ^ mW * Nat.card (HSub p G r)) *
          (Nat.card (Lspace p G r) * C *
            Nat.card {xw : X × (Fin mW → V) //
              sliceValueHabE h3 eD hr hq W hpr1_n f xw.1 xw.2 = 1}) :=
        Nat.mul_le_mul_left _ hXV_L
    _ = Nat.card (Lspace p G r) * C *
          (Nat.card G ^ mW * Nat.card (HSub p G r) *
            Nat.card {xw : X × (Fin mW → V) //
              sliceValueHabE h3 eD hr hq W hpr1_n f xw.1 xw.2 = 1}) := by ring
    _ = Nat.card (Lspace p G r) * C *
          (Nat.card (X × (Fin mW → V)) *
            Nat.card {z : HSub p G r × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1}) := by
        rw [← hpull]
    _ = Nat.card (X × (Fin mW → V)) *
          (Nat.card (Lspace p G r) * Nat.card (pRW p h3 r) *
            p ^ (tI p h3 r + 2 * deltaI p h3 r + 2) *
            Nat.card {z : HSub p G r × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1}) := by
        dsimp only [C]; ring

end JointPlain

/-! ### 5. Alternating-form radical codimension and Corollaries 23.4a(1)–(2) -/

section Corollaries234a

/-- Every alternating bilinear form `B : U × U → K` on a finite-dimensional `K`-space has even
rank `dim (U ⧸ ker B)` (in every characteristic, including characteristic `2`). -/
theorem even_codim_ker_of_alt {K U : Type*} [Field K] [AddCommGroup U] [Module K U]
    [Module.Finite K U] (B : U →ₗ[K] U →ₗ[K] K) (hself : ∀ u, B u u = 0) :
    Even (Module.finrank K (U ⧸ LinearMap.ker B)) := by
  induction hn : Module.finrank K U using Nat.strong_induction_on generalizing U with
  | _ n ih =>
    have hskew : ∀ x y : U, B x y = -B y x := fun x y => by
      have h := hself (x + y)
      rw [map_add B, LinearMap.add_apply, map_add, map_add, hself, hself, zero_add, add_zero] at h
      exact eq_neg_of_add_eq_zero_left h
    by_cases htop : LinearMap.ker B = ⊤
    · rw [htop]
      have hsub : Subsingleton (U ⧸ (⊤ : Submodule K U)) :=
        Submodule.Quotient.subsingleton_iff.mpr rfl
      rw [Module.finrank_zero_of_subsingleton]
      exact ⟨0, rfl⟩
    · have hex : ∃ u v : U, B u v ≠ 0 := by
        by_contra hall
        push Not at hall
        apply htop
        rw [eq_top_iff]
        intro u _
        exact LinearMap.mem_ker.mpr (LinearMap.ext fun v => hall u v)
      obtain ⟨u, v, huv⟩ := hex
      have hvu : B v u ≠ 0 := by rw [hskew v u]; exact neg_ne_zero.mpr huv
      let H : Submodule K U := Submodule.span K ({u, v} : Set U)
      let S : Submodule K U := LinearMap.ker (B u) ⊓ LinearMap.ker (B v)
      have hdisj : Disjoint H S := by
        rw [Submodule.disjoint_def]
        intro x hxH hxS
        rw [Submodule.mem_span_pair] at hxH
        obtain ⟨a, b, rfl⟩ := hxH
        have hu0 : B u (a • u + b • v) = 0 := LinearMap.mem_ker.mp hxS.1
        have hv0 : B v (a • u + b • v) = 0 := LinearMap.mem_ker.mp hxS.2
        rw [map_add, map_smul, map_smul, hself u, smul_zero, zero_add, smul_eq_mul] at hu0
        rw [map_add, map_smul, map_smul, hself v, smul_zero, add_zero, smul_eq_mul] at hv0
        have ha : a = 0 := (mul_eq_zero.mp hv0).resolve_right hvu
        have hb : b = 0 := (mul_eq_zero.mp hu0).resolve_right huv
        simp [ha, hb]
      have hcodisj : Codisjoint H S := by
        rw [codisjoint_iff, eq_top_iff]
        intro x _
        let a : K := B v x * (B v u)⁻¹
        let b : K := B u x * (B u v)⁻¹
        have hmemH : a • u + b • v ∈ H :=
          Submodule.mem_span_pair.mpr ⟨a, b, rfl⟩
        have hmemS : x - (a • u + b • v) ∈ S := by
          refine ⟨LinearMap.mem_ker.mpr ?_, LinearMap.mem_ker.mpr ?_⟩
          · rw [map_sub, map_add, map_smul, map_smul, hself u, smul_zero, zero_add, smul_eq_mul]
            dsimp only [b]; rw [mul_assoc, inv_mul_cancel₀ huv, mul_one, sub_self]
          · rw [map_sub, map_add, map_smul, map_smul, hself v, smul_zero, add_zero, smul_eq_mul]
            dsimp only [a]; rw [mul_assoc, inv_mul_cancel₀ hvu, mul_one, sub_self]
        have hx_eq : x = (a • u + b • v) + (x - (a • u + b • v)) := by abel
        rw [hx_eq]
        exact Submodule.add_mem_sup hmemH hmemS
      have hfinH : Module.finrank K H = 2 := by
        let e2 : (K × K) →ₗ[K] H :=
          { toFun := fun ab =>
              ⟨ab.1 • u + ab.2 • v, Submodule.mem_span_pair.mpr ⟨ab.1, ab.2, rfl⟩⟩
            map_add' := fun x y => Subtype.ext (by
              change (x.1 + y.1) • u + (x.2 + y.2) • v =
                (x.1 • u + x.2 • v) + (y.1 • u + y.2 • v)
              rw [add_smul, add_smul]; abel)
            map_smul' := fun r x => Subtype.ext (by
              change (r * x.1) • u + (r * x.2) • v = r • (x.1 • u + x.2 • v)
              rw [smul_add, mul_smul, mul_smul]) }
        have hbij : Function.Bijective e2 := by
          refine ⟨(injective_iff_map_eq_zero e2).mpr fun ab hab => ?_, fun ⟨x, hx⟩ => ?_⟩
          · have h0 : ab.1 • u + ab.2 • v = 0 := congrArg Subtype.val hab
            have hu0 : B u (ab.1 • u + ab.2 • v) = 0 := by rw [h0, map_zero]
            have hv0 : B v (ab.1 • u + ab.2 • v) = 0 := by rw [h0, map_zero]
            rw [map_add, map_smul, map_smul, hself u, smul_zero, zero_add, smul_eq_mul] at hu0
            rw [map_add, map_smul, map_smul, hself v, smul_zero, add_zero, smul_eq_mul] at hv0
            exact Prod.ext ((mul_eq_zero.mp hv0).resolve_right hvu)
              ((mul_eq_zero.mp hu0).resolve_right huv)
          · obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
            exact ⟨(a, b), rfl⟩
        rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective e2 hbij), Module.finrank_prod,
          Module.finrank_self]
      have hfin_add : Module.finrank K H + Module.finrank K S = Module.finrank K U := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq H S
        rw [hcodisj.eq_top, hdisj.eq_bot, finrank_top, finrank_bot, add_zero] at h
        exact h.symm
      have hS_lt : Module.finrank K S < n := by omega
      let BS : S →ₗ[K] S →ₗ[K] K :=
        { toFun := fun s => (B s.1).comp S.subtype
          map_add' := fun s₁ s₂ => LinearMap.ext fun t => by
            change B (s₁.1 + s₂.1) t.1 = B s₁.1 t.1 + B s₂.1 t.1
            rw [map_add, LinearMap.add_apply]
          map_smul' := fun r s => LinearMap.ext fun t => by
            change B (r • s.1) t.1 = r * B s.1 t.1
            rw [map_smul, LinearMap.smul_apply, smul_eq_mul] }
      have hBS_self : ∀ s : S, BS s s = 0 := fun s => hself s.1
      have hker_eq : LinearMap.ker B = (LinearMap.ker BS).map S.subtype := by
        ext x
        constructor
        · intro hx
          have hBx : ∀ y, B x y = 0 := fun y =>
            LinearMap.congr_fun (LinearMap.mem_ker.mp hx) y
          have hxS : x ∈ S := ⟨LinearMap.mem_ker.mpr (by rw [hskew u x, hBx u, neg_zero]),
            LinearMap.mem_ker.mpr (by rw [hskew v x, hBx v, neg_zero])⟩
          refine Submodule.mem_map.mpr
            ⟨⟨x, hxS⟩, LinearMap.mem_ker.mpr (LinearMap.ext fun y => hBx y.1), rfl⟩
        · intro hx
          obtain ⟨s, hs, rfl⟩ := Submodule.mem_map.mp hx
          refine LinearMap.mem_ker.mpr (LinearMap.ext fun y => ?_)
          have hy : y ∈ H ⊔ S := by rw [hcodisj.eq_top]; trivial
          obtain ⟨h, hh, s', hs', rfl⟩ := Submodule.mem_sup.mp hy
          rw [map_add]
          have hsh : B s.1 h = 0 := by
            obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hh
            rw [map_add, map_smul, map_smul, hskew s.1 u, hskew s.1 v,
              LinearMap.mem_ker.mp s.2.1, LinearMap.mem_ker.mp s.2.2, neg_zero, smul_zero,
              smul_zero, add_zero]
          have hss' : B s.1 s' = 0 :=
            LinearMap.congr_fun (LinearMap.mem_ker.mp hs) ⟨s', hs'⟩
          change B s.1 h + B s.1 s' = 0
          rw [hsh, hss', add_zero]
      have hker_fin : Module.finrank K (LinearMap.ker B) = Module.finrank K (LinearMap.ker BS) := by
        let g : LinearMap.ker BS →ₗ[K] LinearMap.ker B :=
          (S.subtype.comp (LinearMap.ker BS).subtype).codRestrict (LinearMap.ker B) fun s => by
            rw [hker_eq]; exact Submodule.mem_map_of_mem s.2
        have hbij : Function.Bijective g :=
          ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker B => z.1) h)),
           fun ⟨x, hx⟩ => by
             obtain ⟨s, hs, rfl⟩ := Submodule.mem_map.mp (hker_eq ▸ hx)
             exact ⟨⟨s, hs⟩, Subtype.ext rfl⟩⟩
        exact (LinearEquiv.finrank_eq (LinearEquiv.ofBijective g hbij)).symm
      have hqU := Submodule.finrank_quotient_add_finrank (LinearMap.ker B)
      have hqS := Submodule.finrank_quotient_add_finrank (LinearMap.ker BS)
      have hcodim : Module.finrank K (U ⧸ LinearMap.ker B) =
          Module.finrank K (S ⧸ LinearMap.ker BS) + 2 := by omega
      rw [hcodim]
      exact (ih _ hS_lt BS hBS_self rfl).add even_two

/-- When `tI p h3 r = 1`, at least `1 / p` of `y ∈ Lspace` satisfy `(betaPlus y).range = ⊤`. -/
theorem card_Lspace_le_p_mul_surj_of_tI_one {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    {r : ℕ} (ht1 : tI p h3 r = 1) :
    Nat.card (Lspace p G r) ≤
      p * Nat.card {y : Lspace p G r // (betaPlus p h3 r y).range = ⊤} := by
  classical
  have := Fintype.ofFinite (Lspace p G r)
  have hp : p.Prime := Fact.out
  let bP := (Module.finBasis (ZMod p) (Pspace p h3 r)).reindex (finCongr ht1)
  let eP : Pspace p h3 r ≃ₗ[ZMod p] ZMod p :=
    (bP.repr.trans (Finsupp.linearEquivFunOnFinite (ZMod p) (ZMod p) (Fin 1))).trans
      (LinearEquiv.funUnique (Fin 1) (ZMod p) (ZMod p))
  let B : Lspace p G r →ₗ[ZMod p] Lspace p G r →ₗ[ZMod p] ZMod p :=
    (LinearMap.llcomp (ZMod p) (Lspace p G r) (Pspace p h3 r) (ZMod p) eP.toLinearMap).comp
      (betaPlus p h3 r)
  have hB_self : ∀ y, B y y = 0 := fun y => by
    change eP (betaPlus p h3 r y y) = 0; rw [betaPlus_self, map_zero]
  have hB_ne : LinearMap.ker B ≠ ⊤ := by
    intro htop
    have hall : ∀ u v, betaPlus p h3 r u v = 0 := fun u v => eP.injective (by
      rw [map_zero]
      have hu : u ∈ LinearMap.ker B := htop ▸ Submodule.mem_top
      exact LinearMap.congr_fun (LinearMap.mem_ker.mp hu) v)
    have hsp := betaPlus_span_eq_top p h3 r
    have hbot : Submodule.span (ZMod p) {w | ∃ u v, betaPlus p h3 r u v = w} = ⊥ := by
      rw [Submodule.span_eq_bot]; rintro w ⟨u, v, rfl⟩; exact hall u v
    rw [hbot] at hsp
    have h0 : Module.finrank (ZMod p) (Pspace p h3 r) = 0 := by
      rw [← finrank_top (ZMod p) (Pspace p h3 r), ← hsp, finrank_bot]
    exact absurd (ht1.symm.trans h0) (by decide)
  have hcodim_pos : 1 ≤ Module.finrank (ZMod p) (Lspace p G r ⧸ LinearMap.ker B) := by
    by_contra hlt
    have h0 : Module.finrank (ZMod p) (Lspace p G r ⧸ LinearMap.ker B) = 0 := by omega
    have hsub := Module.finrank_zero_iff.mp h0
    exact hB_ne (Submodule.Quotient.subsingleton_iff.mp hsub)
  have hcodim_ge2 : 2 ≤ Module.finrank (ZMod p) (Lspace p G r ⧸ LinearMap.ker B) := by
    obtain ⟨k, hk⟩ := even_codim_ker_of_alt B hB_self
    omega
  have hker_card : p ^ 2 * Nat.card (LinearMap.ker B) ≤ Nat.card (Lspace p G r) := by
    have hq := Submodule.finrank_quotient_add_finrank (LinearMap.ker B)
    have hcardL : Nat.card (Lspace p G r) = p ^ Module.finrank (ZMod p) (Lspace p G r) := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    have hcardK : Nat.card (LinearMap.ker B) = p ^ Module.finrank (ZMod p) (LinearMap.ker B) := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    rw [hcardL, hcardK, ← pow_add]
    exact Nat.pow_le_pow_right hp.pos (by omega)
  have hgood_iff : ∀ y : Lspace p G r,
      (betaPlus p h3 r y).range = ⊤ ↔ y ∉ LinearMap.ker B := fun y => by
    constructor
    · intro htop hmem
      obtain ⟨z, hz⟩ := LinearMap.range_eq_top.mp htop (eP.symm 1)
      have h0 : eP (betaPlus p h3 r y z) = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hmem) z
      rw [hz, eP.apply_symm_apply] at h0
      exact one_ne_zero h0
    · intro hnot
      have hex : ∃ z, B y z ≠ 0 := by
        by_contra hall; push Not at hall
        exact hnot (LinearMap.mem_ker.mpr (LinearMap.ext hall))
      obtain ⟨z, hz⟩ := hex
      refine LinearMap.range_eq_top.mpr fun w => ?_
      refine ⟨(eP w * (B y z)⁻¹) • z, eP.injective ?_⟩
      change B y ((eP w * (B y z)⁻¹) • z) = eP w
      rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hz, mul_one]
  have hsplit : Nat.card (LinearMap.ker B) +
      Nat.card {y : Lspace p G r // (betaPlus p h3 r y).range = ⊤} = Nat.card (Lspace p G r) := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight hgood_iff)]
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact Finset.card_filter_add_card_filter_not (s := Finset.univ) (· ∈ LinearMap.ker B)
  have hp2_ge : p + 1 ≤ p ^ 2 := by have := hp.two_le; nlinarith
  have hmul : p * Nat.card (Lspace p G r) ≤
      p ^ 2 * Nat.card {y : Lspace p G r // (betaPlus p h3 r y).range = ⊤} := by
    nlinarith
  exact Nat.le_of_mul_le_mul_left (by rw [sq] at hmul; linarith) hp.pos

/-- Bound the union of three radicals in the binary alternating case using codimensions
`2`, `2` and at least `2` for `χa`, `χb` and `χc = χa + χb`, respectively. -/
private theorem binary_two_codim2_union_le {L : Type*} [AddCommGroup L] [Module (ZMod 2) L]
    [Finite L] (B : L →ₗ[ZMod 2] L →ₗ[ZMod 2] (ZMod 2 × ZMod 2)) (hself : ∀ u, B u u = 0)
    (χa χb χc : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] ZMod 2) (hsum : χa + χb = χc)
    (hca : Module.finrank (ZMod 2) (L ⧸ LinearMap.ker
      ((LinearMap.llcomp (ZMod 2) L (ZMod 2 × ZMod 2) (ZMod 2) χa).comp B)) = 2)
    (hcb : Module.finrank (ZMod 2) (L ⧸ LinearMap.ker
      ((LinearMap.llcomp (ZMod 2) L (ZMod 2 × ZMod 2) (ZMod 2) χb).comp B)) = 2)
    (hcc_ge2 : 2 ≤ Module.finrank (ZMod 2) (L ⧸ LinearMap.ker
      ((LinearMap.llcomp (ZMod 2) L (ZMod 2 × ZMod 2) (ZMod 2) χc).comp B))) :
    2 * Nat.card {y : L //
      y ∈ LinearMap.ker ((LinearMap.llcomp (ZMod 2) L (ZMod 2 × ZMod 2) (ZMod 2) χa).comp B) ∨
      y ∈ LinearMap.ker ((LinearMap.llcomp (ZMod 2) L (ZMod 2 × ZMod 2) (ZMod 2) χb).comp B) ∨
      y ∈ LinearMap.ker ((LinearMap.llcomp (ZMod 2) L (ZMod 2 × ZMod 2) (ZMod 2) χc).comp B)}
      ≤ Nat.card L := by
  classical
  have := Fintype.ofFinite L
  let Ra := LinearMap.ker ((LinearMap.llcomp (ZMod 2) L (ZMod 2 × ZMod 2) (ZMod 2) χa).comp B)
  let Rb := LinearMap.ker ((LinearMap.llcomp (ZMod 2) L (ZMod 2 × ZMod 2) (ZMod 2) χb).comp B)
  let Rc := LinearMap.ker ((LinearMap.llcomp (ZMod 2) L (ZMod 2 × ZMod 2) (ZMod 2) χc).comp B)
  let R := Ra ⊓ Rb
  have hmem_iff : ∀ (χ : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] ZMod 2) (y : L),
      y ∈ LinearMap.ker ((LinearMap.llcomp (ZMod 2) L (ZMod 2 × ZMod 2) (ZMod 2) χ).comp B) ↔
        ∀ z, χ (B y z) = 0 := fun χ y => by
    constructor
    · intro h z; exact LinearMap.congr_fun (LinearMap.mem_ker.mp h) z
    · intro h; exact LinearMap.mem_ker.mpr (LinearMap.ext h)
  have hskew : ∀ x y : L, B x y = -B y x := fun x y => by
    have h := hself (x + y)
    rw [map_add B, LinearMap.add_apply, map_add, map_add, hself, hself, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hR_ac : Ra ⊓ Rc = R := by
    ext y
    simp only [Submodule.mem_inf, R, Ra, Rb, Rc, hmem_iff]
    constructor
    · rintro ⟨ha, hc⟩
      refine ⟨ha, fun z => ?_⟩
      have h := hc z; rw [← hsum, LinearMap.add_apply, ha z, zero_add] at h; exact h
    · rintro ⟨ha, hb⟩
      refine ⟨ha, fun z => ?_⟩
      rw [← hsum, LinearMap.add_apply, ha z, hb z, add_zero]
  have hR_bc : Rb ⊓ Rc = R := by
    ext y
    simp only [Submodule.mem_inf, R, Ra, Rb, Rc, hmem_iff]
    constructor
    · rintro ⟨hb, hc⟩
      refine ⟨fun z => ?_, hb⟩
      have h := hc z; rw [← hsum, LinearMap.add_apply, hb z, add_zero] at h; exact h
    · rintro ⟨ha, hb⟩
      refine ⟨hb, fun z => ?_⟩
      rw [← hsum, LinearMap.add_apply, ha z, hb z, add_zero]
  have hcard_sub : ∀ S : Submodule (ZMod 2) L,
      2 ^ Module.finrank (ZMod 2) (L ⧸ S) * Nat.card S = Nat.card L := fun S => by
    have h1 : Nat.card L = 2 ^ Module.finrank (ZMod 2) L := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
    have h2 : Nat.card S = 2 ^ Module.finrank (ZMod 2) S := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
    rw [h1, h2, ← pow_add, Submodule.finrank_quotient_add_finrank S]
  have h4a : 4 * Nat.card Ra = Nat.card L := by
    have h := hcard_sub Ra; rw [hca] at h; exact h
  have h4b : 4 * Nat.card Rb = Nat.card L := by
    have h := hcard_sub Rb; rw [hcb] at h; exact h
  have h4c : 4 * Nat.card Rc ≤ Nat.card L := by
    have h := hcard_sub Rc
    calc 4 * Nat.card Rc = 2 ^ 2 * Nat.card Rc := rfl
      _ ≤ 2 ^ Module.finrank (ZMod 2) (L ⧸ Rc) * Nat.card Rc :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hcc_ge2)
      _ = Nat.card L := h
  let φ : L →ₗ[ZMod 2] (L ⧸ Ra) × (L ⧸ Rb) := (Submodule.mkQ Ra).prod (Submodule.mkQ Rb)
  have hker_φ : LinearMap.ker φ = R := by
    ext y
    change (Submodule.mkQ Ra y, Submodule.mkQ Rb y) = (0, 0) ↔ y ∈ Ra ∧ y ∈ Rb
    rw [Prod.mk.injEq, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
  have hcR_le4 : Module.finrank (ZMod 2) (L ⧸ R) ≤ 4 := by
    rw [← hker_φ, LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange φ)]
    calc Module.finrank (ZMod 2) (LinearMap.range φ)
        ≤ Module.finrank (ZMod 2) ((L ⧸ Ra) × (L ⧸ Rb)) := Submodule.finrank_le _
      _ = 4 := by rw [Module.finrank_prod, hca, hcb]
  let Sa : Finset L := Finset.univ.filter (· ∈ Ra)
  let Sb : Finset L := Finset.univ.filter (· ∈ Rb)
  let Sc : Finset L := Finset.univ.filter (· ∈ Rc)
  let SR : Finset L := Finset.univ.filter (· ∈ R)
  have hcard_eq : ∀ S : Submodule (ZMod 2) L, (Finset.univ.filter (· ∈ S)).card = Nat.card S :=
    fun S => by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hU_eq :
      Nat.card {y : L // y ∈ Ra ∨ y ∈ Rb ∨ y ∈ Rc} = (Sa ∪ Sb ∪ Sc).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext y; simp [Sa, Sb, Sc]
  have hSab : Sa ∩ Sb = SR := by ext y; simp [Sa, Sb, SR, R]
  have hSac : Sa ∩ Sc = SR := by
    ext y; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Sa, Sc, SR]
    rw [← hR_ac, Submodule.mem_inf]
  have hSbc : Sb ∩ Sc = SR := by
    ext y; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Sb, Sc, SR]
    rw [← hR_bc, Submodule.mem_inf]
  rw [hU_eq]
  by_cases hcR3 : Module.finrank (ZMod 2) (L ⧸ R) ≤ 3
  · have h8R : Nat.card L ≤ 8 * Nat.card R := by
      have h := hcard_sub R
      calc Nat.card L = 2 ^ Module.finrank (ZMod 2) (L ⧸ R) * Nat.card R := h.symm
        _ ≤ 2 ^ 3 * Nat.card R := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hcR3)
        _ = 8 * Nat.card R := rfl
    have hinc1 := Finset.card_union_add_card_inter Sa Sb
    have hinc2 := Finset.card_union_add_card_inter (Sa ∪ Sb) Sc
    have hinter : (Sa ∪ Sb) ∩ Sc = SR := by
      rw [Finset.union_inter_distrib_right, hSac, hSbc, Finset.union_idempotent]
    rw [hSab] at hinc1
    rw [hinter] at hinc2
    have hSa : Sa.card = Nat.card Ra := hcard_eq Ra
    have hSb : Sb.card = Nat.card Rb := hcard_eq Rb
    have hSc : Sc.card = Nat.card Rc := hcard_eq Rc
    have hSR : SR.card = Nat.card R := hcard_eq R
    omega
  · have hcR4 : Module.finrank (ZMod 2) (L ⧸ R) = 4 := by omega
    have hφ_surj : Function.Surjective φ := by
      apply LinearMap.range_eq_top.mp
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [← LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange φ), hker_φ, hcR4,
        Module.finrank_prod, hca, hcb]
    have hsup_top : Ra ⊔ Rb = ⊤ := by
      rw [eq_top_iff]
      intro x _
      obtain ⟨y, hy⟩ := hφ_surj (Submodule.mkQ Ra x, 0)
      have hyb : y ∈ Rb := (Submodule.Quotient.mk_eq_zero Rb).mp (congrArg Prod.snd hy)
      have hxa : x - y ∈ Ra := (Submodule.Quotient.mk_eq_zero Ra).mp (by
        change Submodule.mkQ Ra (x - y) = 0
        rw [map_sub, sub_eq_zero]
        exact (congrArg Prod.fst hy).symm)
      rw [show x = (x - y) + y by abel]
      exact Submodule.add_mem_sup hxa hyb
    have hRc_le_Ra : Rc ≤ Ra := by
      intro x hx
      have hx_mem : x ∈ Ra ⊔ Rb := hsup_top ▸ Submodule.mem_top
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx_mem
      refine Ra.add_mem ha ((hmem_iff χa b).mpr fun z => ?_)
      have hz_mem : z ∈ Ra ⊔ Rb := hsup_top ▸ Submodule.mem_top
      obtain ⟨za, hza, zb, hzb, rfl⟩ := Submodule.mem_sup.mp hz_mem
      rw [map_add (B b), map_add χa]
      have h1 : χa (B b za) = 0 := by
        rw [hskew b za, map_neg, (hmem_iff χa za).mp hza b, neg_zero]
      have h2 : χa (B b zb) = 0 := by
        have hxc := (hmem_iff χc (a + b)).mp hx zb
        rw [← hsum, LinearMap.add_apply, map_add B, LinearMap.add_apply, map_add χa, map_add χb,
          (hmem_iff χa a).mp ha zb, (hmem_iff χb b).mp hb zb, zero_add, add_zero] at hxc
        have habz : χb (B a zb) = 0 := by
          rw [hskew a zb, map_neg, (hmem_iff χb zb).mp hzb a, neg_zero]
        rwa [habz, add_zero] at hxc
      rw [h1, h2, add_zero]
    have hSc_sub : Sc ⊆ Sa := fun y hy =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRc_le_Ra (Finset.mem_filter.mp hy).2⟩
    have hunion : Sa ∪ Sb ∪ Sc = Sa ∪ Sb := by
      ext y; simp only [Finset.mem_union]
      exact ⟨fun h => h.elim id (fun hc => Or.inl (hSc_sub hc)), Or.inl⟩
    rw [hunion]
    have hinc := Finset.card_union_add_card_inter Sa Sb
    rw [hSab] at hinc
    have h16R : 16 * Nat.card R = Nat.card L := by
      have h := hcard_sub R; rw [hcR4] at h; exact h
    have hSa : Sa.card = Nat.card Ra := hcard_eq Ra
    have hSb : Sb.card = Nat.card Rb := hcard_eq Rb
    have hSR : SR.card = Nat.card R := hcard_eq R
    omega

/-- Binary (`p = 2`) radical triple-union bound: the three radicals of a spanning alternating
pencil `L × L → 𝔽_2²` cover at most half of `L`. -/
private theorem binary_three_radicals_union_le {L : Type*} [AddCommGroup L] [Module (ZMod 2) L]
    [Finite L] (B : L →ₗ[ZMod 2] L →ₗ[ZMod 2] (ZMod 2 × ZMod 2)) (hself : ∀ u, B u u = 0)
    (hrad : ∀ χ : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] ZMod 2, χ ≠ 0 →
      Even (Module.finrank (ZMod 2)
        (L ⧸ LinearMap.ker
          ((LinearMap.llcomp (ZMod 2) L (ZMod 2 × ZMod 2) (ZMod 2) χ).comp B))) ∧
      2 ≤ Module.finrank (ZMod 2)
        (L ⧸ LinearMap.ker
          ((LinearMap.llcomp (ZMod 2) L (ZMod 2 × ZMod 2) (ZMod 2) χ).comp B))) :
    let χ1 : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.fst _ _ _
    let χ2 : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.snd _ _ _
    let χ3 : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] ZMod 2 := χ1 + χ2
    2 * Nat.card {y : L //
      y ∈ LinearMap.ker ((LinearMap.llcomp (ZMod 2) L (ZMod 2 × ZMod 2) (ZMod 2) χ1).comp B) ∨
      y ∈ LinearMap.ker ((LinearMap.llcomp (ZMod 2) L (ZMod 2 × ZMod 2) (ZMod 2) χ2).comp B) ∨
      y ∈ LinearMap.ker ((LinearMap.llcomp (ZMod 2) L (ZMod 2 × ZMod 2) (ZMod 2) χ3).comp B)}
      ≤ Nat.card L := by
  classical
  have := Fintype.ofFinite L
  let χ1 : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.fst _ _ _
  let χ2 : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.snd _ _ _
  let χ3 : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] ZMod 2 := χ1 + χ2
  have h1ne : χ1 ≠ 0 := fun h => one_ne_zero (LinearMap.congr_fun h (1, 0))
  have h2ne : χ2 ≠ 0 := fun h => one_ne_zero (LinearMap.congr_fun h (0, 1))
  have h3ne : χ3 ≠ 0 := fun h => by
    have h0 := LinearMap.congr_fun h (1, 0)
    simp [χ3, χ1, χ2] at h0
  have h12 : χ1 + χ2 = χ3 := rfl
  have h13 : χ1 + χ3 = χ2 := LinearMap.ext fun d => by
    change d.1 + (d.1 + d.2) = d.2
    have h2 : d.1 + d.1 = 0 := CharTwo.add_self_eq_zero d.1
    calc d.1 + (d.1 + d.2) = (d.1 + d.1) + d.2 := by ring
      _ = d.2 := by rw [h2, zero_add]
  have h23 : χ2 + χ3 = χ1 := LinearMap.ext fun d => by
    change d.2 + (d.1 + d.2) = d.1
    have h2 : d.2 + d.2 = 0 := CharTwo.add_self_eq_zero d.2
    calc d.2 + (d.1 + d.2) = d.1 + (d.2 + d.2) := by ring
      _ = d.1 := by rw [h2, add_zero]
  obtain ⟨hev1, hge1⟩ := hrad χ1 h1ne
  obtain ⟨hev2, hge2⟩ := hrad χ2 h2ne
  obtain ⟨hev3, hge3⟩ := hrad χ3 h3ne
  let R1 := LinearMap.ker ((LinearMap.llcomp (ZMod 2) L (ZMod 2 × ZMod 2) (ZMod 2) χ1).comp B)
  let R2 := LinearMap.ker ((LinearMap.llcomp (ZMod 2) L (ZMod 2 × ZMod 2) (ZMod 2) χ2).comp B)
  let R3 := LinearMap.ker ((LinearMap.llcomp (ZMod 2) L (ZMod 2 × ZMod 2) (ZMod 2) χ3).comp B)
  set c1 := Module.finrank (ZMod 2) (L ⧸ R1)
  set c2 := Module.finrank (ZMod 2) (L ⧸ R2)
  set c3 := Module.finrank (ZMod 2) (L ⧸ R3)
  by_cases h12_eq : c1 = 2 ∧ c2 = 2
  · exact binary_two_codim2_union_le B hself χ1 χ2 χ3 h12 h12_eq.1 h12_eq.2 hge3
  · by_cases h13_eq : c1 = 2 ∧ c3 = 2
    · have h := binary_two_codim2_union_le B hself χ1 χ3 χ2 h13 h13_eq.1 h13_eq.2 hge2
      refine le_trans (Nat.mul_le_mul_left 2 (le_of_eq (Nat.card_congr
        (Equiv.subtypeEquivRight fun y => ?_)))) h
      exact ⟨fun h => h.elim Or.inl (fun h' => h'.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl)),
        fun h => h.elim Or.inl (fun h' => h'.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl))⟩
    · by_cases h23_eq : c2 = 2 ∧ c3 = 2
      · have h := binary_two_codim2_union_le B hself χ2 χ3 χ1 h23 h23_eq.1 h23_eq.2 hge1
        refine le_trans (Nat.mul_le_mul_left 2 (le_of_eq (Nat.card_congr
          (Equiv.subtypeEquivRight fun y => ?_)))) h
        exact ⟨fun h => h.elim (Or.inr ∘ Or.inr) (fun h' => h'.elim Or.inl (Or.inr ∘ Or.inl)),
          fun h => h.elim (Or.inr ∘ Or.inl) (fun h' => h'.elim (Or.inr ∘ Or.inr) Or.inl)⟩
      · change 2 * Nat.card {y : L // y ∈ R1 ∨ y ∈ R2 ∨ y ∈ R3} ≤ Nat.card L
        have hge4 : ∀ c : ℕ, Even c → 2 ≤ c → c ≠ 2 → 4 ≤ c := by
          rintro c ⟨k, hk⟩ h2 hne; omega
        have hbound_le : ∀ (S : Submodule (ZMod 2) L) (k : ℕ),
            k ≤ Module.finrank (ZMod 2) (L ⧸ S) →
            2 ^ k * Nat.card S ≤ Nat.card L := fun S k hk => by
          have h1 : Nat.card L = 2 ^ Module.finrank (ZMod 2) L := by
            rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
          have h2 : Nat.card S = 2 ^ Module.finrank (ZMod 2) S := by
            rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
          rw [h1, h2, ← pow_add, ← Submodule.finrank_quotient_add_finrank S]
          exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hk _)
        have hunion_le : Nat.card {y : L // y ∈ R1 ∨ y ∈ R2 ∨ y ∈ R3} ≤
            Nat.card R1 + Nat.card R2 + Nat.card R3 := by
          simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
          have hsub : (Finset.univ.filter fun y : L => y ∈ R1 ∨ y ∈ R2 ∨ y ∈ R3) ⊆
              (Finset.univ.filter (· ∈ R1)) ∪ (Finset.univ.filter (· ∈ R2)) ∪
                (Finset.univ.filter (· ∈ R3)) := by
            intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hy ⊢
            tauto
          exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
            (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        have hb1_2 : 4 * Nat.card R1 ≤ Nat.card L := hbound_le R1 2 hge1
        have hb2_2 : 4 * Nat.card R2 ≤ Nat.card L := hbound_le R2 2 hge2
        have hb3_2 : 4 * Nat.card R3 ≤ Nat.card L := hbound_le R3 2 hge3
        by_cases hc1 : c1 = 2
        · have hc2 : 4 ≤ c2 := hge4 c2 hev2 hge2 fun h => h12_eq ⟨hc1, h⟩
          have hc3 : 4 ≤ c3 := hge4 c3 hev3 hge3 fun h => h13_eq ⟨hc1, h⟩
          have hb2 : 16 * Nat.card R2 ≤ Nat.card L := hbound_le R2 4 hc2
          have hb3 : 16 * Nat.card R3 ≤ Nat.card L := hbound_le R3 4 hc3
          omega
        · have hc1' : 4 ≤ c1 := hge4 c1 hev1 hge1 hc1
          have hb1 : 16 * Nat.card R1 ≤ Nat.card L := hbound_le R1 4 hc1'
          by_cases hc2 : c2 = 2
          · have hc3 : 4 ≤ c3 := hge4 c3 hev3 hge3 fun h => h23_eq ⟨hc2, h⟩
            have hb3 : 16 * Nat.card R3 ≤ Nat.card L := hbound_le R3 4 hc3
            omega
          · have hc2' : 4 ≤ c2 := hge4 c2 hev2 hge2 hc2
            have hb2 : 16 * Nat.card R2 ≤ Nat.card L := hbound_le R2 4 hc2'
            omega

/-- When `tI p h3 r = 2`, at least `1 / p` of `y ∈ Lspace` satisfy `(betaPlus y).range = ⊤`
(for all primes `p ≥ 2`, including the exact radical union bound at `p = 2`). -/
theorem card_Lspace_le_p_mul_surj_of_tI_two {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    {r : ℕ} (ht2 : tI p h3 r = 2) :
    Nat.card (Lspace p G r) ≤
      p * Nat.card {y : Lspace p G r // (betaPlus p h3 r y).range = ⊤} := by
  classical
  have := Fintype.ofFinite (Lspace p G r)
  have hp : p.Prime := Fact.out
  let L := Lspace p G r
  let bP := (Module.finBasis (ZMod p) (Pspace p h3 r)).reindex (finCongr ht2)
  let eP : Pspace p h3 r ≃ₗ[ZMod p] (ZMod p × ZMod p) :=
    { toFun := fun w => (bP.repr w 0, bP.repr w 1)
      invFun := fun ab => ab.1 • bP 0 + ab.2 • bP 1
      left_inv := fun w => by
        have h := bP.sum_repr w
        rw [Fin.sum_univ_two] at h
        exact h
      right_inv := fun ab => by
        ext <;> simp [map_add, map_smul, bP.repr_self]
      map_add' := fun _ _ => Prod.ext (by simp) (by simp)
      map_smul' := fun _ _ => Prod.ext (by simp) (by simp) }
  let B : L →ₗ[ZMod p] L →ₗ[ZMod p] (ZMod p × ZMod p) :=
    (LinearMap.llcomp (ZMod p) L (Pspace p h3 r) (ZMod p × ZMod p) eP.toLinearMap).comp
      (betaPlus p h3 r)
  have hB_self : ∀ y, B y y = 0 := fun y => by
    change eP (betaPlus p h3 r y y) = 0; rw [betaPlus_self, map_zero]
  let rad : ((ZMod p × ZMod p) →ₗ[ZMod p] ZMod p) → Submodule (ZMod p) L := fun χ =>
    LinearMap.ker ((LinearMap.llcomp (ZMod p) L (ZMod p × ZMod p) (ZMod p) χ).comp B)
  have hrad_even_ge2 : ∀ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 →
      Even (Module.finrank (ZMod p) (L ⧸ rad χ)) ∧
        2 ≤ Module.finrank (ZMod p) (L ⧸ rad χ) := by
    intro χ hχ
    let Bχ : L →ₗ[ZMod p] L →ₗ[ZMod p] ZMod p :=
      (LinearMap.llcomp (ZMod p) L (ZMod p × ZMod p) (ZMod p) χ).comp B
    have hev : Even (Module.finrank (ZMod p) (L ⧸ rad χ)) :=
      even_codim_ker_of_alt Bχ fun y => by change χ (B y y) = 0; rw [hB_self, map_zero]
    refine ⟨hev, ?_⟩
    have hne : LinearMap.ker Bχ ≠ ⊤ := by
      intro htop
      apply hχ
      have hker_top : LinearMap.ker χ = ⊤ := by
        rw [eq_top_iff]
        intro d _
        have hd_mem : eP.symm d ∈ Submodule.span (ZMod p)
            {w : Pspace p h3 r | ∃ u v, betaPlus p h3 r u v = w} := by
          rw [betaPlus_span_eq_top]; trivial
        have hkill : χ (eP (eP.symm d)) = 0 := by
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hd_mem
          · rintro _ ⟨u, v, rfl⟩
            exact LinearMap.congr_fun
              (LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top : u ∈ LinearMap.ker Bχ)) v
          · simp
          · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy, add_zero]
          · intro c x _ hx; rw [map_smul, map_smul, hx, smul_zero]
        rw [eP.apply_symm_apply] at hkill
        exact LinearMap.mem_ker.mpr hkill
      exact LinearMap.ker_eq_top.mp hker_top
    have hpos : 1 ≤ Module.finrank (ZMod p) (L ⧸ rad χ) := by
      by_contra hlt
      have h0 : Module.finrank (ZMod p) (L ⧸ rad χ) = 0 := by omega
      exact hne (Submodule.Quotient.subsingleton_iff.mp (Module.finrank_zero_iff.mp h0))
    obtain ⟨k, hk⟩ := hev
    omega
  let func : ZMod p → ZMod p → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p := fun a b =>
    a • LinearMap.fst _ _ _ + b • LinearMap.snd _ _ _
  have hfunc_ne : ∀ a b : ZMod p, (a ≠ 0 ∨ b ≠ 0) → func a b ≠ 0 := fun a b hab h0 => by
    rcases hab with ha | hb
    · have h := LinearMap.congr_fun h0 (1, 0)
      simp [func] at h; exact ha h
    · have h := LinearMap.congr_fun h0 (0, 1)
      simp [func] at h; exact hb h
  have hbad_iff : ∀ y : L,
      (betaPlus p h3 r y).range ≠ ⊤ ↔
        y ∈ rad (func 0 1) ∨ ∃ t : ZMod p, y ∈ rad (func 1 t) := fun y => by
    constructor
    · intro hne
      have hneB : LinearMap.range (B y) ≠ ⊤ := fun htop => hne (by
        refine LinearMap.range_eq_top.mpr fun w => ?_
        obtain ⟨z, hz⟩ := LinearMap.range_eq_top.mp htop (eP w)
        exact ⟨z, eP.injective hz⟩)
      obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range (B y))
      have hC_ne : C ≠ ⊥ := fun hbot => hneB (by
        have h := hC.codisjoint.eq_top; rwa [hbot, sup_bot_eq] at h)
      obtain ⟨c, hcC, hc0⟩ : ∃ c ∈ C, c ≠ 0 := by
        by_contra hall; push Not at hall
        exact hC_ne (eq_bot_iff.mpr fun x hx => (Submodule.mem_bot (ZMod p)).mpr (hall x hx))
      have hfinC : 1 ≤ Module.finrank (ZMod p) C := by
        by_contra hlt
        have h0 : Module.finrank (ZMod p) C = 0 := by omega
        exact hc0 (congrArg Subtype.val
          ((Module.finrank_zero_iff.mp h0).elim (⟨c, hcC⟩ : C) 0))
      let bC := Module.finBasis (ZMod p) C
      let projC : (ZMod p × ZMod p) →ₗ[ZMod p] C :=
        Submodule.projectionOnto C (LinearMap.range (B y)) hC.symm
      let χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p := (bC.coord ⟨0, hfinC⟩).comp projC
      have hχ_ne : χ ≠ 0 := fun h0 => by
        have h := LinearMap.congr_fun h0 (bC ⟨0, hfinC⟩).1
        change bC.coord ⟨0, hfinC⟩ (projC (bC ⟨0, hfinC⟩).1) = 0 at h
        rw [Submodule.projectionOnto_apply_left hC.symm (bC ⟨0, hfinC⟩),
          Module.Basis.coord_apply, bC.repr_self, Finsupp.single_eq_same] at h
        exact one_ne_zero h
      have hχ_kill : ∀ z, χ (B y z) = 0 := fun z => by
        change bC.coord ⟨0, hfinC⟩
          (projC (⟨B y z, ⟨z, rfl⟩⟩ : LinearMap.range (B y)).1) = 0
        rw [Submodule.projectionOnto_apply_right hC.symm ⟨B y z, ⟨z, rfl⟩⟩, map_zero]
      have hχ_form : χ = func (χ (1, 0)) (χ (0, 1)) := LinearMap.ext fun d => by
        have hd : d = d.1 • ((1 : ZMod p), (0 : ZMod p)) + d.2 • ((0 : ZMod p), (1 : ZMod p)) :=
          Prod.ext (by simp) (by simp)
        conv_lhs => rw [hd]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        simp [func, mul_comm]
      by_cases h10 : χ (1, 0) = 0
      · have h01 : χ (0, 1) ≠ 0 := fun h01' =>
          hχ_ne (by rw [hχ_form, h10, h01']; simp [func])
        left
        refine LinearMap.mem_ker.mpr (LinearMap.ext fun z => ?_)
        change func 0 1 (B y z) = 0
        have hk := hχ_kill z
        rw [hχ_form, h10] at hk
        simp only [func, zero_smul, zero_add, LinearMap.smul_apply,
          LinearMap.snd_apply, smul_eq_mul, one_mul] at hk ⊢
        exact (mul_eq_zero.mp hk).resolve_left h01
      · right
        refine ⟨χ (0, 1) * (χ (1, 0))⁻¹, LinearMap.mem_ker.mpr (LinearMap.ext fun z => ?_)⟩
        change func 1 (χ (0, 1) * (χ (1, 0))⁻¹) (B y z) = 0
        have hk := hχ_kill z
        rw [hχ_form] at hk
        simp only [func, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply,
          LinearMap.snd_apply, smul_eq_mul, one_mul] at hk ⊢
        have hmul : χ (1, 0) * ((B y z).1 + χ (0, 1) * (χ (1, 0))⁻¹ * (B y z).2) = 0 := by
          calc χ (1, 0) * ((B y z).1 + χ (0, 1) * (χ (1, 0))⁻¹ * (B y z).2)
              = χ (1, 0) * (B y z).1 +
                  (χ (1, 0) * (χ (1, 0))⁻¹) * χ (0, 1) * (B y z).2 := by ring
            _ = χ (1, 0) * (B y z).1 + χ (0, 1) * (B y z).2 := by
                rw [mul_inv_cancel₀ h10, one_mul]
            _ = 0 := hk
        exact (mul_eq_zero.mp hmul).resolve_left h10
    · intro hor htop
      have hsurj : Function.Surjective (B y) := fun d => by
        obtain ⟨z, hz⟩ := LinearMap.range_eq_top.mp htop (eP.symm d)
        exact ⟨z, by change eP (betaPlus p h3 r y z) = d; rw [hz, eP.apply_symm_apply]⟩
      rcases hor with hinf | ⟨t, ht⟩
      · obtain ⟨z, hz⟩ := hsurj (0, 1)
        have h0 : func 0 1 (B y z) = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hinf) z
        rw [hz] at h0; simp [func] at h0
      · obtain ⟨z, hz⟩ := hsurj (1, 0)
        have h0 : func 1 t (B y z) = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp ht) z
        rw [hz] at h0; simp [func] at h0
  have hsplit : Nat.card {y : L // (betaPlus p h3 r y).range ≠ ⊤} +
      Nat.card {y : L // (betaPlus p h3 r y).range = ⊤} = Nat.card L := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [add_comm]
    exact Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun y : L => (betaPlus p h3 r y).range = ⊤)
  by_cases hp2 : p = 2
  · subst hp2
    have hf1 : func 1 0 = LinearMap.fst _ _ _ := by simp [func]
    have hf2 : func 0 1 = LinearMap.snd _ _ _ := by simp [func]
    have hf3 : func 1 1 = LinearMap.fst _ _ _ + LinearMap.snd _ _ _ := by simp [func]
    have hbad_eq : Nat.card {y : L // (betaPlus 2 h3 r y).range ≠ ⊤} =
        Nat.card {y : L //
          y ∈ rad (LinearMap.fst _ _ _) ∨ y ∈ rad (LinearMap.snd _ _ _) ∨
            y ∈ rad (LinearMap.fst _ _ _ + LinearMap.snd _ _ _)} := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun y => (hbad_iff y).trans ?_)
      rw [hf2]
      constructor
      · rintro (h | ⟨t, ht⟩)
        · exact Or.inr (Or.inl h)
        · fin_cases t
          · change y ∈ rad (func 1 0) at ht; rw [hf1] at ht; exact Or.inl ht
          · change y ∈ rad (func 1 1) at ht; rw [hf3] at ht; exact Or.inr (Or.inr ht)
      · rintro (h0 | hinf | h1)
        · exact Or.inr ⟨0, hf1.symm ▸ h0⟩
        · exact Or.inl hinf
        · exact Or.inr ⟨1, hf3.symm ▸ h1⟩
    have hbad_le : 2 * Nat.card {y : L //
        y ∈ rad (LinearMap.fst _ _ _) ∨ y ∈ rad (LinearMap.snd _ _ _) ∨
          y ∈ rad (LinearMap.fst _ _ _ + LinearMap.snd _ _ _)} ≤ Nat.card L :=
      binary_three_radicals_union_le B hB_self hrad_even_ge2
    rw [← hbad_eq] at hbad_le
    change Nat.card L ≤ 2 * Nat.card {y : L // (betaPlus 2 h3 r y).range = ⊤}
    omega
  · -- Odd prime `p ≥ 3`: union bound over `p + 1` projective lines.
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hcard_rad_le : ∀ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 →
        p ^ 2 * Nat.card (rad χ) ≤ Nat.card L := fun χ hχ => by
      have h1 : Nat.card L = p ^ Module.finrank (ZMod p) L := by
        rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
      have h2 : Nat.card (rad χ) = p ^ Module.finrank (ZMod p) (rad χ) := by
        rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
      rw [h1, h2, ← pow_add, ← Submodule.finrank_quotient_add_finrank (rad χ)]
      exact Nat.pow_le_pow_right hp.pos
        (Nat.add_le_add_right (hrad_even_ge2 χ hχ).2 _)
    have hbad_le_sum : Nat.card {y : L // (betaPlus p h3 r y).range ≠ ⊤} ≤
        Nat.card (rad (func 0 1)) + ∑ t : ZMod p, Nat.card (rad (func 1 t)) := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight hbad_iff)]
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hsub : (Finset.univ.filter fun y : L =>
            y ∈ rad (func 0 1) ∨ ∃ t : ZMod p, y ∈ rad (func 1 t)) ⊆
          (Finset.univ.filter (· ∈ rad (func 0 1))) ∪
            Finset.univ.biUnion (fun t : ZMod p => Finset.univ.filter (· ∈ rad (func 1 t))) := by
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_biUnion] at hy ⊢
        rcases hy with h | ⟨t, ht⟩
        · exact Or.inl h
        · exact Or.inr ⟨t, ht⟩
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left Finset.card_biUnion_le _))
    have hp2_bad : p ^ 2 * Nat.card {y : L // (betaPlus p h3 r y).range ≠ ⊤} ≤
        (p + 1) * Nat.card L := by
      calc p ^ 2 * Nat.card {y : L // (betaPlus p h3 r y).range ≠ ⊤}
          ≤ p ^ 2 * (Nat.card (rad (func 0 1)) + ∑ t : ZMod p, Nat.card (rad (func 1 t))) :=
            Nat.mul_le_mul_left _ hbad_le_sum
        _ = p ^ 2 * Nat.card (rad (func 0 1)) +
              ∑ t : ZMod p, p ^ 2 * Nat.card (rad (func 1 t)) := by
            rw [mul_add, Finset.mul_sum]
        _ ≤ Nat.card L + ∑ _t : ZMod p, Nat.card L :=
            Nat.add_le_add (hcard_rad_le _ (hfunc_ne 0 1 (Or.inr one_ne_zero)))
              (Finset.sum_le_sum fun t _ => hcard_rad_le _ (hfunc_ne 1 t (Or.inl one_ne_zero)))
        _ = (p + 1) * Nat.card L := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card]; ring
    have h2p1 : p + (p + 1) ≤ p ^ 2 := by nlinarith
    have hmul : p * Nat.card L ≤
        p ^ 2 * Nat.card {y : L // (betaPlus p h3 r y).range = ⊤} := by
      nlinarith
    exact Nat.le_of_mul_le_mul_left (by rw [sq] at hmul; linarith) hp.pos

/-- **Corollary 23.4a(1):** `tI = 1` and `6 ≤ mI + sI` closes `FibreBoundWF` for all `p ≥ 2`. -/
theorem fibreBoundWF_interm_t_one_ge6 {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    {r : ℕ} (hr : 1 ≤ r) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u)
    (he : diag ⟨0, hq_pos⟩ = ((p ^ r : ℕ) : ℤ) * u)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (ht1 : tI p h3 r = 1) (h6 : 6 ≤ mI p h3 r + sI p G r) :
    FibreBoundWF G h3 W := by
  have hdens := card_Lspace_le_p_mul_surj_of_tI_one h3 ht1
  have hgood_pos : 0 < Nat.card {y : Lspace p G r // (betaPlus p h3 r y).range = ⊤} := by
    by_contra h0
    have hzero : Nat.card {y : Lspace p G r // (betaPlus p h3 r y).range = ⊤} = 0 := by omega
    rw [hzero, mul_zero] at hdens
    exact absurd (Nat.lt_of_lt_of_le (Nat.card_pos (α := Lspace p G r)) hdens) (lt_irrefl 0)
  have hjoint := cost_joint_plain hP h3 eD hsmith hq_pos hr hu he hpr1_n
  have hδ := deltaI_le_two h3 eD r
  refine fibreBoundWF_of_HSub_cost hP h3 eD W r (tI p h3 r + 2 * deltaI p h3 r + 2 + 1)
    (by omega) ?_
  refine Nat.le_of_mul_le_mul_right ?_ hgood_pos
  calc Nat.card G ^ mW * Nat.card (HSub p G r) *
          Nat.card {y : Lspace p G r // (betaPlus p h3 r y).range = ⊤}
      ≤ Nat.card (Lspace p G r) * Nat.card (pRW p h3 r) *
          p ^ (tI p h3 r + 2 * deltaI p h3 r + 2) *
          Nat.card {z : HSub p G r × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1} := hjoint
    _ ≤ (p * Nat.card {y : Lspace p G r // (betaPlus p h3 r y).range = ⊤}) *
          Nat.card (pRW p h3 r) * p ^ (tI p h3 r + 2 * deltaI p h3 r + 2) *
          Nat.card {z : HSub p G r × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1} :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hdens))
    _ = Nat.card (pRW p h3 r) * p ^ (tI p h3 r + 2 * deltaI p h3 r + 2 + 1) *
          Nat.card {z : HSub p G r × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1} *
          Nat.card {y : Lspace p G r // (betaPlus p h3 r y).range = ⊤} := by
        rw [pow_succ]; ring

/-- **Corollary 23.4a(2):** `tI = 2` and `7 ≤ mI + sI` closes `FibreBoundWF` for all `p ≥ 2`. -/
theorem fibreBoundWF_interm_t_two_ge7 {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    {r : ℕ} (hr : 1 ≤ r) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u)
    (he : diag ⟨0, hq_pos⟩ = ((p ^ r : ℕ) : ℤ) * u)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (ht2 : tI p h3 r = 2) (h7 : 7 ≤ mI p h3 r + sI p G r) :
    FibreBoundWF G h3 W := by
  have hdens := card_Lspace_le_p_mul_surj_of_tI_two h3 ht2
  have hgood_pos : 0 < Nat.card {y : Lspace p G r // (betaPlus p h3 r y).range = ⊤} := by
    by_contra h0
    have hzero : Nat.card {y : Lspace p G r // (betaPlus p h3 r y).range = ⊤} = 0 := by omega
    rw [hzero, mul_zero] at hdens
    exact absurd (Nat.lt_of_lt_of_le (Nat.card_pos (α := Lspace p G r)) hdens) (lt_irrefl 0)
  have hjoint := cost_joint_plain hP h3 eD hsmith hq_pos hr hu he hpr1_n
  have hδ := deltaI_le_two h3 eD r
  refine fibreBoundWF_of_HSub_cost hP h3 eD W r (tI p h3 r + 2 * deltaI p h3 r + 2 + 1)
    (by omega) ?_
  refine Nat.le_of_mul_le_mul_right ?_ hgood_pos
  calc Nat.card G ^ mW * Nat.card (HSub p G r) *
          Nat.card {y : Lspace p G r // (betaPlus p h3 r y).range = ⊤}
      ≤ Nat.card (Lspace p G r) * Nat.card (pRW p h3 r) *
          p ^ (tI p h3 r + 2 * deltaI p h3 r + 2) *
          Nat.card {z : HSub p G r × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1} := hjoint
    _ ≤ (p * Nat.card {y : Lspace p G r // (betaPlus p h3 r y).range = ⊤}) *
          Nat.card (pRW p h3 r) * p ^ (tI p h3 r + 2 * deltaI p h3 r + 2) *
          Nat.card {z : HSub p G r × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1} :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hdens))
    _ = Nat.card (pRW p h3 r) * p ^ (tI p h3 r + 2 * deltaI p h3 r + 2 + 1) *
          Nat.card {z : HSub p G r × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1} *
          Nat.card {y : Lspace p G r // (betaPlus p h3 r y).range = ⊤} := by
        rw [pow_succ]; ring

end Corollaries234a

end AmitClass3Rank2
