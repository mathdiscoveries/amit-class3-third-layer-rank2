/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.IntermAveraging
public import AmitClass3Rank2.IntermBilinear
public import AmitClass3Rank2.IntermCommon
public import AmitClass3Rank2.IntermThreeFour
public import AmitClass3Rank2.IntermUnitRow

import Mathlib.Tactic.IntervalCases

/-!
# Branch 3, §27.5: Complete intermediate-regime assembly (`fibreBoundWF_interm_all`)

Dispatches every noncyclic `p`-group word in the intermediate regime (`D ≅ C_p × C_p`,
`2 ≤ w_eff`, `diag 0 = p^r * u` with `1 ≤ r`, `¬ p ∣ u`, `p^(r+1) ∣ W.n`, `p^(r+1) ∣ exp A`)
across all `(tI, sI, mI)` and all primes `p ≥ 2`:

1. `pRW = ⊥` → `fibreBoundWF_interm_wplus_zero`.
2. Unit `x`-row (`∃ j, ¬ p ∣ W.b j`) → `fibreBoundWF_interm_unit_row`.
3. `10 ≤ mI + sI` → `fibreBoundWF_of_uniform_two_cubic`.
4. `finrank W1Space = 2` → `fibreBoundWF_interm_w1_two_div`.
5. `tI = 1`: `6 ≤ mI + sI` → `fibreBoundWF_interm_t_one_ge6`, else `(3, 2)` →
   `fibreBoundWF_interm_t1_s2_div`.
6. `tI = 2`: `7 ≤ mI + sI` → `fibreBoundWF_interm_t_two_ge7`, else `(3, 3)` →
   `fibreBoundWF_interm_t2_s3_div`.
7. Residual seven `(tI, sI)` pairs with `3 ≤ tI ≤ mI`, `mI + sI ≤ 9`, `tI ≤ sI(sI-1)/2`:
   * `(3, 3)` → `fibreBoundWF_interm_s3_t3`;
   * `(4, 4)` → `fibreBoundWF_interm_s4_t4`;
   * `(5, 4)` → `fibreBoundWF_interm_s4_t5`;
   * `(3, 4), (3, 5), (3, 6)` → `exists_validWeight_betaPlus_t3` +
     `fibreBoundWF_of_contraction_average`;
   * `(4, 5)` → `exists_validWeight_betaPlus_t4_s5` + `fibreBoundWF_of_contraction_average`.
-/

public section

namespace AmitClass3Rank2

/-- **Branch 3 complete theorem (§27.5):** every Smith-form word in the intermediate regime
(`1 ≤ r`, `2 ≤ w_eff`, `p^(r+1) ∣ W.n`, `p^(r+1) ∣ exp A`) satisfies `FibreBoundWF G h3 W`
for all primes `p ≥ 2`. -/
theorem fibreBoundWF_interm_all {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag)
    (hweff : 2 ≤ weff (p := p) h3 eD) (hq_pos : 0 < q)
    {r : ℕ} (hr : 1 ≤ r) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u)
    (he : diag ⟨0, hq_pos⟩ = ((p ^ r : ℕ) : ℤ) * u)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (hexpA : p ^ (r + 1) ∣ Monoid.exponent (commutator G)) :
    FibreBoundWF G h3 W := by
  by_cases hbot : pRW p h3 r = ⊥
  · exact fibreBoundWF_interm_wplus_zero hP h3 eD hsmith hweff hq_pos hr hu he hpr1_n hexpA hbot
  have ht1 : 1 ≤ tI p h3 r := (one_le_tI_or_pRW_bot hP h3 r).resolve_right hbot
  have h4 : 4 ≤ mI p h3 r + sI p G r := four_le_mI_add_sI hP h3 eD hweff hr hbot
  by_cases hrow : ∃ j : Fin mW, ¬ (p : ℤ) ∣ W.b j
  · exact fibreBoundWF_interm_unit_row hP h3 eD hsmith hweff hq_pos hr hu he hpr1_n hexpA h4 hrow
  push Not at hrow
  by_cases h10 : 10 ≤ mI p h3 r + sI p G r
  · exact fibreBoundWF_of_uniform_two_cubic hP h3 eD hsmith hr hpr1_n
      (dvd_diag_of_smith hsmith hq_pos ⟨u, he⟩) h10
  have hw1_ge : 2 ≤ Module.finrank (ZMod p) (W1Space p h3) :=
    hweff.trans (weff_le_finrank_W1Space h3 eD)
  by_cases hw1_eq : Module.finrank (ZMod p) (W1Space p h3) = 2
  · exact fibreBoundWF_interm_w1_two_div hP h3 eD hsmith hweff hq_pos hr hu he hpr1_n hrow ht1
      hw1_eq
  have hm3 : 3 ≤ mI p h3 r :=
    (by omega : 3 ≤ Module.finrank (ZMod p) (W1Space p h3)).trans (finrank_W1Space_le_mI hP h3 hr)
  have ht_le_m : tI p h3 r ≤ mI p h3 r := tI_le_mI hP h3 hr
  have ht_ch : tI p h3 r ≤ sI p G r * (sI p G r - 1) / 2 := tI_le_choose p h3 r
  by_cases ht_eq1 : tI p h3 r = 1
  · by_cases h6 : 6 ≤ mI p h3 r + sI p G r
    · exact fibreBoundWF_interm_t_one_ge6 hP h3 eD hsmith hq_pos hr hu he hpr1_n ht_eq1 h6
    · have hs2 : sI p G r = 2 := by
        have hs_ge2 : 2 ≤ sI p G r := by
          by_contra hlt
          have hs1 : sI p G r ≤ 1 := by omega
          interval_cases (sI p G r) <;> omega
        omega
      exact fibreBoundWF_interm_t1_s2_div hP h3 eD hsmith hq_pos hr hu he hpr1_n hrow hm3 hs2
  by_cases ht_eq2 : tI p h3 r = 2
  · by_cases h7 : 7 ≤ mI p h3 r + sI p G r
    · exact fibreBoundWF_interm_t_two_ge7 hP h3 eD hsmith hq_pos hr hu he hpr1_n ht_eq2 h7
    · have hs3 : sI p G r = 3 := by
        have hs_ge3 : 3 ≤ sI p G r := by
          by_contra hlt
          have hs2 : sI p G r ≤ 2 := by omega
          interval_cases (sI p G r) <;> omega
        omega
      exact fibreBoundWF_interm_t2_s3_div hP h3 eD hsmith hq_pos hr hu he hpr1_n hrow hm3 hs3
        ht_eq2
  -- Remaining cases: `3 ≤ tI ≤ mI`, `mI + sI ≤ 9`, `tI ≤ sI * (sI - 1) / 2`.
  have ht_ge3 : 3 ≤ tI p h3 r := by omega
  have hs_ge3 : 3 ≤ sI p G r := by
    by_contra hlt
    have hs2 : sI p G r ≤ 2 := by omega
    interval_cases (sI p G r) <;> omega
  have hs_le6 : sI p G r ≤ 6 := by omega
  interval_cases hs : sI p G r
  · have ht3 : tI p h3 r = 3 := by omega
    exact fibreBoundWF_interm_s3_t3 hP h3 eD hsmith hq_pos hr hu he hpr1_n hrow hm3 hs ht3
  · have ht_le5 : tI p h3 r ≤ 5 := by omega
    interval_cases ht : tI p h3 r
    · obtain ⟨wt, hwt, hsum⟩ := exists_validWeight_betaPlus_t3 h3 r ht (by omega) hm3
      exact fibreBoundWF_of_contraction_average hP h3 eD hsmith hq_pos hr hu he hpr1_n hrow
        wt hwt hsum
    · exact fibreBoundWF_interm_s4_t4 hP h3 eD hsmith hq_pos hr hu he hpr1_n hrow
        (by omega) hs ht
    · exact fibreBoundWF_interm_s4_t5 hP h3 eD hsmith hq_pos hr hu he hpr1_n hrow
        (by omega) hs ht
  · have ht_le4 : tI p h3 r ≤ 4 := by omega
    interval_cases ht : tI p h3 r
    · obtain ⟨wt, hwt, hsum⟩ := exists_validWeight_betaPlus_t3 h3 r ht (by omega) hm3
      exact fibreBoundWF_of_contraction_average hP h3 eD hsmith hq_pos hr hu he hpr1_n hrow
        wt hwt hsum
    · obtain ⟨wt, hwt, hsum⟩ := exists_validWeight_betaPlus_t4_s5 h3 r ht hs (by omega)
      exact fibreBoundWF_of_contraction_average hP h3 eD hsmith hq_pos hr hu he hpr1_n hrow
        wt hwt hsum
  · have ht3 : tI p h3 r = 3 := by omega
    obtain ⟨wt, hwt, hsum⟩ := exists_validWeight_betaPlus_t3 h3 r ht3 (by omega) hm3
    exact fibreBoundWF_of_contraction_average hP h3 eD hsmith hq_pos hr hu he hpr1_n hrow
      wt hwt hsum

end AmitClass3Rank2
