/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.CyclicComplete
public import AmitClass3Rank2.IntermAssembly
public import AmitClass3Rank2.NoncyclicAbsorbN17
public import AmitClass3Rank2.NoncyclicUnitPair
public import AmitClass3Rank2.NoncyclicWeffOne

import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complete Rank-Two Third-Layer Theorem

Assembles the noncyclic `p`-group theorem `fibreBoundWF_of_noncyclic_pgroup` (`D ≅ C_p × C_p`)
from:
1. `fibreBoundWF_of_weff_le_one` (`w_eff ≤ 1`),
2. `fibreBoundWF_of_noncyclic_absorb` (`q = 0` or `gcd(W.n, exp A) ∣ diag 0`),
3. `fibreBoundWF_of_noncyclic_unit_pair` (`r = 0`, `¬ p ∣ diag 0`), and
4. `fibreBoundWF_interm_all` (`1 ≤ r`, `p^(r+1) ∣ W.n`, `p^(r+1) ∣ exp A`),

and proves the headline compared theorem `amit_class_three_rank_two_third_layer` for all finite
nilpotent groups of class at most three whose Sylow `p`-subgroups have third lower central layer
cyclic or isomorphic to `C_p × C_p`.
-/

public section

namespace AmitClass3Rank2

private theorem exists_pow_mul_not_dvd {p : ℕ} [Fact p.Prime] {e : ℤ} (he : e ≠ 0) :
    ∃ (r : ℕ) (u : ℤ), e = ((p ^ r : ℕ) : ℤ) * u ∧ ¬ (p : ℤ) ∣ u := by
  have hp : p.Prime := Fact.out
  have hn : ∀ n : ℕ, n ≠ 0 → ∃ r k : ℕ, n = p ^ r * k ∧ ¬ p ∣ k := fun n => by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn0
      by_cases hd : p ∣ n
      · obtain ⟨m, rfl⟩ := hd
        have hm0 : m ≠ 0 := fun h => hn0 (by simp [h])
        have hlt : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt
        obtain ⟨r, k, hmk, hk⟩ := ih m hlt hm0
        exact ⟨r + 1, k, by rw [pow_succ', mul_assoc, ← hmk], hk⟩
      · exact ⟨0, n, by simp, hd⟩
  obtain ⟨r, k, hnk, hk⟩ := hn e.natAbs (Int.natAbs_ne_zero.mpr he)
  rcases Int.natAbs_eq e with hpos | hneg
  · refine ⟨r, (k : ℤ), ?_, fun hd => hk (Int.ofNat_dvd.mp hd)⟩
    rw [hpos, hnk]; push_cast; ring
  · refine ⟨r, -(k : ℤ), ?_, fun hd => hk (Int.ofNat_dvd.mp (dvd_neg.mp hd))⟩
    have he' : e = -((e.natAbs : ℕ) : ℤ) := by linarith
    rw [he', hnk]; push_cast; ring

/-- **Complete noncyclic `p`-group theorem (`D ≅ C_p × C_p`):** every Smith-form word on a
finite `p`-group of class at most three with `[[G, G], G] ≅ C_p × C_p` satisfies `FibreBoundWF`. -/
theorem fibreBoundWF_of_noncyclic_pgroup {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) :
    FibreBoundWF G h3 W := by
  have hp : p.Prime := Fact.out
  by_cases hweff : weff (p := p) h3 eD ≤ 1
  · exact fibreBoundWF_of_weff_le_one hP h3 eD hsmith hweff
  have hweff2 : 2 ≤ weff (p := p) h3 eD := by omega
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · refine fibreBoundWF_of_noncyclic_absorb hP h3 eD hsmith fun i j hij => ⟨0, fun a => ?_⟩
    have h0 : W.e i j = 0 := by
      rw [hsmith.2.2.1 i j hij, dite_eq_right (by intro h; exact Nat.not_lt_zero _ h.2.2)]
    rw [h0, mul_zero]
  set e : ℤ := diag ⟨0, hq_pos⟩ with he_def
  let EA : ℕ := Monoid.exponent (commutator G)
  by_cases habs : (Int.gcd W.n (EA : ℤ) : ℤ) ∣ e
  · refine fibreBoundWF_of_noncyclic_absorb hP h3 eD hsmith fun i j hij => ?_
    have hdvd_eij : (Int.gcd W.n (EA : ℤ) : ℤ) ∣ W.e i j := by
      rw [hsmith.2.2.1 i j hij]
      split_ifs with h
      · exact dvd_trans habs (hsmith.2.1 ⟨0, hq_pos⟩ ⟨i.val / 2, h.2.2⟩
          (Fin.mk_le_of_le_val (Nat.zero_le _)))
      · exact dvd_zero _
    obtain ⟨t, ht⟩ := hdvd_eij
    have hbez := Int.gcd_eq_gcd_ab W.n (EA : ℤ)
    refine ⟨Int.gcdA W.n (EA : ℤ) * t, fun a => ?_⟩
    have hsplit : W.e i j = W.n * (Int.gcdA W.n (EA : ℤ) * t) +
        (EA : ℤ) * (Int.gcdB W.n (EA : ℤ) * t) := by
      rw [ht, hbez]; ring
    have hEA1 : a ^ EA = 1 := Monoid.pow_exponent_eq_one a
    rw [hsplit, zpow_add, zpow_mul a W.n, zpow_mul a (EA : ℤ), zpow_natCast, hEA1, one_zpow,
      mul_one]
  obtain ⟨r, u, he_fac, hu⟩ :=
    exists_pow_mul_not_dvd (p := p) (hsmith.1 ⟨0, hq_pos⟩).ne'
  have he_fac' : diag ⟨0, hq_pos⟩ = ((p ^ r : ℕ) : ℤ) * u := he_fac
  obtain ⟨E_A_ord, hEA_ord⟩ := IsPGroup.iff_card.mp (hP.to_subgroup (commutator G))
  have hexp_dvd : EA ∣ p ^ E_A_ord := by
    rw [← hEA_ord]
    exact Monoid.exponent_dvd_of_forall_pow_eq_one fun a => pow_card_eq_one'
  obtain ⟨E_A, -, hEA⟩ := (Nat.dvd_prime_pow hp).mp hexp_dvd
  have hgcd_dvd : Int.gcd W.n (EA : ℤ) ∣ p ^ E_A := by
    rw [← hEA]
    exact Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right W.n (EA : ℤ))
  obtain ⟨s, -, hs⟩ := (Nat.dvd_prime_pow hp).mp hgcd_dvd
  have hrs : r < s := by
    by_contra hge
    apply habs
    rw [hs, he_def, he_fac']
    exact dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (pow_dvd_pow p (by omega))) u
  have hps_n : ((p ^ s : ℕ) : ℤ) ∣ W.n := by
    rw [← hs]; exact Int.gcd_dvd_left W.n (EA : ℤ)
  have hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n :=
    dvd_trans (Int.ofNat_dvd.mpr (pow_dvd_pow p (by omega))) hps_n
  have hexpA : p ^ (r + 1) ∣ EA := by
    have hps_EA : p ^ s ∣ EA := by
      rw [← hs]; exact Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right W.n (EA : ℤ))
    exact dvd_trans (pow_dvd_pow p (by omega)) hps_EA
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have hpn : (p : ℤ) ∣ W.n := by simpa only [zero_add, pow_one] using hpr1_n
    have hunit : ¬ (p : ℤ) ∣ diag ⟨0, hq_pos⟩ := by
      rw [he_fac', pow_zero, Nat.cast_one, one_mul]; exact hu
    exact fibreBoundWF_of_noncyclic_unit_pair hP h3 eD hsmith hq_pos hpn hunit hweff2
  · exact fibreBoundWF_interm_all hP h3 eD hsmith hweff2 hq_pos hr_pos hu he_fac' hpr1_n hexpA

/-- Let `G` be a finite nilpotent group of class at most three. Suppose that for every prime
`p` and every Sylow `p`-subgroup `P`, the subgroup `[[P, P], P]` is cyclic or isomorphic to
`C_p × C_p`. Then every word `w` in `k ≥ 1` letters has at least `|G| ^ (k - 1)` solutions
of `w = 1` in `G ^ k`. -/
theorem amit_class_three_rank_two_third_layer
    (G : Type*) [Group G] [Finite G] [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 3)
    (hlayer : ∀ p : ℕ, p.Prime → ∀ P : Sylow p G,
      CyclicOrElementaryRankTwo p (thirdLayer (P : Subgroup G)))
    (k : ℕ) (hk : 1 ≤ k) (w : FreeGroup (Fin k)) :
    Nat.card G ^ (k - 1) ≤ Nat.card (identityFibre G w) := by
  change FibreBound G w
  refine fibreBound_of_pgroup_case (fun p _ P _ _ _ hP hclassP hlayerP k' hk' w' => ?_)
    G hclass hlayer k hk w
  cases k' with
  | zero => omega
  | succ m =>
    refine fibreBound_of_zpow_mul (fun n v hv => ?_) w'
    have h3 : thirdLayer (⊤ : Subgroup P) ≤ Subgroup.center P :=
      thirdLayer_top_le_center hclassP
    obtain ⟨W, -, hiff⟩ := exists_wordForm_of_commutator h3 n hv
    rw [hiff]
    obtain ⟨W', q, hq, diag, hsf, hsmith⟩ := exists_smith_wordForm h3 W
    unfold FibreBoundWF
    rw [hsf.2]
    rcases hlayerP with hcyc | hD
    · exact fibreBoundWF_of_cyclic_pgroup hP h3 hcyc hsmith
    · obtain ⟨eD⟩ := hD
      exact fibreBoundWF_of_noncyclic_pgroup hP h3 eD hsmith

end AmitClass3Rank2
