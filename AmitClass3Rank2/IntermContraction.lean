/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.IntermContractionCore
import AmitClass3Rank2.IntermContractionSocle
import AmitClass3Rank2.IntermContractionCases

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Branch 3, §27.2: One Unfilled Cyclic Coordinate (Estimate `(27.2)`) & §27.3 Dichotomy

Completes §27.2 ("one unfilled cyclic coordinate") and the §27.3 no-decomposable box dichotomy
on top of `AmitClass3Rank2.IntermContractionCore`, `IntermContractionSocle`, and
`IntermContractionCases`:

- `cost_contraction_full`: full-rank (`ρ = t`) contraction bound `R(y) ≥ p^(m + s - 4 - d)`;
- `cost_contraction_corank`: corank-1 (`ρ = t - 1`) bound
  `R(y) ≥ (1 - p⁻²) p^(m + s - 5 - d)`;
- `fibreBoundWF_of_contraction_average`: weighted averaging criterion matching `IntermAveraging`;
- `contraction_box_s4_t4_dichotomy`, `contraction_s4_t4_alpha_lift_of_box`, and
  `contraction_corank_s4_t4_dichotomy`: §27.3 no-decomposable (`s = 4, t = 4, m ≥ 4`) dichotomy.
-/

namespace AmitClass3Rank2

open scoped BigOperators
open Multiplicative

/-! ### 4. Unified corank-1 box bound and public headline theorems -/

section PublicTheorems

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

private lemma finrank_compl_line [Finite G] {r : ℕ} {yL : Lspace p G r} (hy : yL ≠ 0)
    (S : Submodule (ZMod p) (Lspace p G r)) (hS : IsCompl (ZMod p ∙ yL) S) :
    Module.finrank (ZMod p) S = sI p G r - 1 := by
  have hadd := Submodule.finrank_add_eq_of_isCompl hS
  have h1 : Module.finrank (ZMod p) (ZMod p ∙ yL) = 1 := finrank_span_singleton hy
  have hL : Module.finrank (ZMod p) (Lspace p G r) = sI p G r := rfl
  omega

/-- **Unified corank-1 box theorem on an ARBITRARY `ContractionCover`:**
Handles `pF = ⊥`, `a = N - 1`, and `a < N - 1` (via `GL`-base change to a symplectic basis),
returning BOTH the universal corank-1 bound `(p^2 - 1) |ℬ| ≤ p^(d + 7) |F| #{}` AND the
`(p + 1)` vs. `δ = 2, N ≥ 2, a = 0, j₀ ≤ 1` dichotomy for any nonzero `lamC_ext` killing
`range (betaPlus ȳ)`! -/
private theorem corank_box_complete [Finite G] (hP : IsPGroup p G)
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    {r : ℕ} (hr : 1 ≤ r) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u)
    (he : diag ⟨0, hq_pos⟩ = ((p ^ r : ℕ) : ℤ) * u)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i)
    (y : G) (hy : lspaceMk p r (QuotientGroup.mk' (commutator G) y) ≠ 0)
    (S : Submodule (ZMod p) (Lspace p G r))
    (hS : IsCompl (ZMod p ∙ lspaceMk p r (QuotientGroup.mk' (commutator G) y)) S)
    (hρ : rhoI p h3 r (lspaceMk p r (QuotientGroup.mk' (commutator G) y)) + 1 = tI p h3 r)
    (cov : ContractionCover p r y S) (lam1 : YRow cov mW (by omega))
    (lamC_ext : Pspace p h3 r →ₗ[ZMod p] ZMod p)
    (hlamC_ext_ne : lamC_ext ≠ 0)
    (hlamC_ext_ker : ∀ z, lamC_ext (betaPlus p h3 r
      (lspaceMk p r (QuotientGroup.mk' (commutator G) y)) z) = 0) :
    letI := ESubCommGroup p h3 r
    let yV := QuotientGroup.mk' (commutator G) y
    let f : Fin q → ℤ := fun k => diag k / ((p ^ r : ℕ) : ℤ)
    let F := ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
    ((p ^ 2 - 1) * Nat.card (BoxDomain cov mW (by omega)) ≤
      p ^ (dI p h3 r S + 7) * Nat.card F *
        Nat.card {b : BoxDomain cov mW (by omega) //
          evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1}) ∧
    (((p + 1) * Nat.card (BoxDomain cov mW (by omega)) ≤
      p ^ (dI p h3 r S + 6) * Nat.card F *
        Nat.card {b : BoxDomain cov mW (by omega) //
          evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1}) ∨
     (deltaI p h3 r = 2 ∧
      (∃ N : ℕ, 2 ≤ N ∧
        Nat.card (powMonoidHom p : F →* F).range = p ^ (N - 1) ∧
        Nat.card F = p ^ (N + tI p h3 r + 1)) ∧
      (∃ k : Fin q, 0 < k.val ∧ ¬ (p : ℤ) ∣ f k) ∧
      ∃ aL ∈ S, (∃ bL ∈ S, lamC_ext (betaPlus p h3 r aL bL) ≠ 0) ∧
        ∀ b : BoxDomain cov mW (by omega),
          evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1 →
          (∀ k : Fin q, ∀ hk : 0 < k.val, ¬ (p : ℤ) ∣ f k →
            (∃ c : ZMod p, ∀ w ∈ S, lamC_ext (betaPlus p h3 r
              (boxSlotS cov (by omega) b ⟨⟨2 * k.val, by omega⟩, by
                intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ - c • aL) w) = 0) ∧
            (∃ c : ZMod p, ∀ w ∈ S, lamC_ext (betaPlus p h3 r
              (boxSlotS cov (by omega) b ⟨⟨2 * k.val + 1, by omega⟩, by
                intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ -
                c • aL) w) = 0)) →
          ∀ k : Fin q, ∀ hk : 0 < k.val, ¬ (p : ℤ) ∣ f k →
            (∀ w ∈ S, lamC_ext (betaPlus p h3 r
              (boxSlotS cov (by omega) b ⟨⟨2 * k.val, by omega⟩, by
                intro h; have := congrArg Fin.val h; dsimp at this; omega⟩) w) = 0) ∧
            (∀ w ∈ S, lamC_ext (betaPlus p h3 r
              (boxSlotS cov (by omega) b ⟨⟨2 * k.val + 1, by omega⟩, by
                intro h; have := congrArg Fin.val h; dsimp at this; omega⟩) w) = 0))) := by
  classical
  let := commutatorQuotientCommGroup G
  let := ESubCommGroup p h3 r
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hm : 0 < mW := by omega
  have hδ_le : deltaI p h3 r ≤ 2 := deltaI_le_two h3 eD r
  have hp1_le : p + 1 ≤ p ^ 2 := by clear * - hp2; nlinarith
  let yV := QuotientGroup.mk' (commutator G) y
  let f : Fin q → ℤ := fun k => diag k / ((p ^ r : ℕ) : ℤ)
  obtain ⟨hf_eq, hf_pos, hf0_eq⟩ := smith_div_pr (p := p) hsmith hq_pos he
  have hfu : ¬ (p : ℤ) ∣ f ⟨0, hq_pos⟩ := by
    rw [show f ⟨0, hq_pos⟩ = u from hf0_eq]; exact hu
  let F := ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
  -- Case 1: `pF = ⊥` (elementary `F`).
  by_cases hpF : (powMonoidHom p : F →* F).range = ⊥
  · have hbox := box_bound_of_pF_bot h3 eD hr hq hq_pos W hpr1_n f hdiv cov lam1 hpF
    have h4 : Nat.card (BoxDomain cov mW hm) ≤ p ^ (dI p h3 r S + 4) * Nat.card F *
        Nat.card {b : BoxDomain cov mW hm //
          evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1} :=
      hbox.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hp.pos (by omega))))
    constructor
    · calc (p ^ 2 - 1) * Nat.card (BoxDomain cov mW hm)
          ≤ p ^ 2 * (p ^ (dI p h3 r S + 4) * Nat.card F * _) :=
            Nat.mul_le_mul (Nat.sub_le _ _) h4
        _ = p ^ (dI p h3 r S + 6) * Nat.card F * _ := by
            rw [← mul_assoc, ← mul_assoc, ← pow_add]; congr 3; omega
        _ ≤ p ^ (dI p h3 r S + 7) * Nat.card F * _ :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.pow_le_pow_right hp.pos (by omega)))
    · left
      calc (p + 1) * Nat.card (BoxDomain cov mW hm)
          ≤ p ^ 2 * (p ^ (dI p h3 r S + 4) * Nat.card F * _) := Nat.mul_le_mul hp1_le h4
        _ = p ^ (dI p h3 r S + 6) * Nat.card F * _ := by
            rw [← mul_assoc, ← mul_assoc, ← pow_add]; congr 3; omega
  -- Case 2: `pF ≠ ⊥`! Split `F ≃* Multiplicative (ZMod (p^N)) × F₀` with `δ = 2` adjust.
  · obtain ⟨N, hN2, F₀, eF, lamC, hF₀_pow, hpF_card, hF_card, hlamC_ne, hlamC_ker, hlamC_F,
        hδ2_kill⟩ := corank_split_and_adjust hP h3 eD hr hpr1_n hfu yV hρ hpF
    have hlamC_S : ∃ u ∈ S, ∃ v ∈ S, lamC (betaPlus p h3 r u v) ≠ 0 :=
      corank_nonzero_on_S h3 r hS lamC hlamC_ne hlamC_ker
    -- `N ≤ cov.M` because `p ^ cov.M` kills `ESub`, hence kills `F`, hence kills `ZMod (p ^ N)`!
    have hNM : N ≤ cov.M := by
      have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.ne_zero⟩
      have hE_exp : ∀ e : ESub p h3 r, e ^ (p ^ cov.M) = 1 :=
        pow_eq_one_ESub_of_V h3 eD hr (by have := cov.hM2; omega) cov.hV_exp
      have hF_exp : ∀ z : F, z ^ (p ^ cov.M) = 1 := fun z => by
        obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective _ z
        rw [← map_pow, hE_exp e, map_one]
      let z₁ : F := eF.symm (ofAdd 1, 1)
      have hz1 : (eF (z₁ ^ (p ^ cov.M))).1 = 1 := by rw [hF_exp z₁, map_one]; rfl
      rw [map_pow] at hz1
      have h1 : (ofAdd (1 : ZMod (p ^ N))) ^ (p ^ cov.M) = 1 := by
        simpa [z₁, eF.apply_symm_apply] using hz1
      have h0 : ((p ^ cov.M : ℕ) : ZMod (p ^ N)) = 0 := by
        simpa [toAdd_pow, nsmul_eq_mul] using congrArg toAdd h1
      have hdvd : p ^ N ∣ p ^ cov.M := (ZMod.natCast_eq_zero_iff _ _).mp h0
      exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
    -- Compute `a = min ({N - 1} ∪ {v_p(f k) | 0 < k.val})`.
    let S_val : Finset ℕ :=
      insert (N - 1) (((Finset.univ : Finset (Fin q)).filter fun k : Fin q => 0 < k.val).image
        fun k => (f k).toNat.factorization p)
    let a := S_val.min' (Finset.insert_nonempty _ _)
    have ha_le_N1 : a ≤ N - 1 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    have ha_le_fk : ∀ k : Fin q, 0 < k.val → a ≤ (f k).toNat.factorization p := fun k hk =>
      Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩))
    have hf_dvd_a : ∀ k : Fin q, 0 < k.val → ((p ^ a : ℕ) : ℤ) ∣ f k := fun k hk => by
      have hpos := hf_pos k
      have hnat : p ^ a ∣ (f k).toNat :=
        (Nat.pow_dvd_pow p (ha_le_fk k hk)).trans (Nat.ordProj_dvd (f k).toNat p)
      have hint : ((p ^ a : ℕ) : ℤ) ∣ ((f k).toNat : ℤ) := Int.natCast_dvd_natCast.mpr hnat
      rwa [Int.toNat_of_nonneg hpos.le] at hint
    -- Subcase 2a: `a = N - 1`.
    by_cases ha_eq : a = N - 1
    · have hhigh : ∀ k : Fin q, 0 < k.val → ((p ^ (N - 1) : ℕ) : ℤ) ∣ f k :=
        fun k hk => by
        rw [← ha_eq]; exact hf_dvd_a k hk
      have hbox := box_bound_a_eq_N_sub_one h3 eD hr hq hq_pos W hpr1_n f hdiv cov lam1
        hN2 eF hF₀_pow hF_card lamC hlamC_S hlamC_F hδ2_kill hhigh
      let ε := if deltaI p h3 r = 2 then 0 else 1
      have h2de : 2 * deltaI p h3 r + ε ≤ 4 := by dsimp only [ε]; split_ifs <;> omega
      have h3_bound : Nat.card (BoxDomain cov mW hm) ≤ p ^ (dI p h3 r S + 3) * Nat.card F *
          Nat.card {b : BoxDomain cov mW hm //
            evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1} := by
        have hp_dvd : p * Nat.card (BoxDomain cov mW hm) ≤
            p * (p ^ (dI p h3 r S + 3) * Nat.card F *
              Nat.card {b : BoxDomain cov mW hm //
                evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1}) := by
          calc p * Nat.card (BoxDomain cov mW hm)
              ≤ p ^ (N - 1) * Nat.card (BoxDomain cov mW hm) := Nat.mul_le_mul_right _ (by
                  calc p = p ^ 1 := (pow_one p).symm
                    _ ≤ p ^ (N - 1) := Nat.pow_le_pow_right hp.pos (by omega))
            _ ≤ p ^ (dI p h3 r S + 2 * deltaI p h3 r + ε) * Nat.card F * _ := hbox
            _ ≤ p ^ (dI p h3 r S + 4) * Nat.card F * _ :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
                  (Nat.pow_le_pow_right hp.pos (by omega)))
            _ = p * (p ^ (dI p h3 r S + 3) * Nat.card F * _) := by
                rw [show dI p h3 r S + 4 = (dI p h3 r S + 3) + 1 by omega, pow_succ]; ring
        exact Nat.le_of_mul_le_mul_left hp_dvd hp.pos
      constructor
      · calc (p ^ 2 - 1) * Nat.card (BoxDomain cov mW hm)
            ≤ p ^ 2 * (p ^ (dI p h3 r S + 3) * Nat.card F * _) :=
              Nat.mul_le_mul (Nat.sub_le _ _) h3_bound
          _ = p ^ (dI p h3 r S + 5) * Nat.card F * _ := by
              rw [← mul_assoc, ← mul_assoc, ← pow_add]; congr 3; omega
          _ ≤ p ^ (dI p h3 r S + 7) * Nat.card F * _ :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
                (Nat.pow_le_pow_right hp.pos (by omega)))
      · left
        calc (p + 1) * Nat.card (BoxDomain cov mW hm)
            ≤ p ^ 2 * (p ^ (dI p h3 r S + 3) * Nat.card F * _) := Nat.mul_le_mul hp1_le h3_bound
          _ = p ^ (dI p h3 r S + 5) * Nat.card F * _ := by
              rw [← mul_assoc, ← mul_assoc, ← pow_add]; congr 3; omega
          _ ≤ p ^ (dI p h3 r S + 6) * Nat.card F * _ :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
                (Nat.pow_le_pow_right hp.pos (by omega)))
    -- Subcase 2b: `a < N - 1`, so `M₀` is nonempty!
    · have ha_lt : a + 1 < N := by omega
      have hM₀_ne : ((Finset.univ : Finset (Fin q)).filter fun k : Fin q =>
          0 < k.val ∧ ¬ (p : ℤ) ∣ (f k / ((p ^ a : ℕ) : ℤ))).Nonempty := by
        have ha_mem : a ∈ S_val := Finset.min'_mem S_val (Finset.insert_nonempty _ _)
        rw [Finset.mem_insert] at ha_mem
        rcases ha_mem with hN1 | himg
        · exact absurd hN1 ha_eq
        · obtain ⟨k, hk_filt, hk_eq⟩ := Finset.mem_image.mp himg
          have hk_pos : 0 < k.val := (Finset.mem_filter.mp hk_filt).2
          have hpos := hf_pos k
          have hfk_ne0 : (f k).toNat ≠ 0 := by
            intro h0
            have h1 := Int.toNat_of_nonneg hpos.le
            rw [h0] at h1
            norm_cast at h1; omega
          have hndvd_nat : ¬ p ∣ (f k).toNat / p ^ a := by
            rw [← hk_eq]
            exact Nat.not_dvd_ordCompl hp hfk_ne0
          have hdiv_eq : f k / ((p ^ a : ℕ) : ℤ) = (((f k).toNat / p ^ a : ℕ) : ℤ) := by
            have h1 : f k = ((f k).toNat : ℤ) := (Int.toNat_of_nonneg hpos.le).symm
            conv_lhs => rw [h1]
            exact (Int.natCast_ediv (f k).toNat (p ^ a)).symm
          refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_pos, ?_⟩⟩
          rw [hdiv_eq]
          exact fun h => hndvd_nat (Int.natCast_dvd_natCast.mp h)
      -- Pick a symplectic-adapted basis `bS'` of `S` for `ωC := lamC ∘ betaPlus`!
      let ωC : Lspace p G r →ₗ[ZMod p] Lspace p G r →ₗ[ZMod p] ZMod p :=
        LinearMap.mk₂ (ZMod p) (fun u v => lamC (betaPlus p h3 r u v))
          (fun a b c => by simp) (fun c a b => by simp)
          (fun a b c => by simp) (fun c a b => by simp)
      have hdimS : Module.finrank (ZMod p) S = sI p G r - 1 := finrank_compl_line hy S hS
      obtain ⟨rS, hrS2, hrS_le, bS', h01, hrad, hnondeg⟩ :=
        exists_symplectic_adapted_basis S (sI p G r - 1) hdimS ωC
          (fun u => by simp [ωC, betaPlus_self]) hlamC_S
      -- Base-change `cov` to `cov'` using `exists_box_base_change cov bS'`!
      obtain ⟨eS', heS', e_box, hfst, htoV, hslot⟩ := exists_box_base_change cov bS'
      let cov' : ContractionCover p r y S :=
        { M := cov.M, hM2 := cov.hM2, hrM := cov.hrM, hV_exp := cov.hV_exp,
          bS := bS', eS := eS', heS := heS', s' := cov.s', σ := cov.σ, hσ_span := cov.hσ_span }
      have hbox_res := corank_box_analysis_of_a_lt h3 eD hr hq hq_pos W hpr1_n f hdiv hS cov'
        lam1 hN2 hNM eF hF₀_pow hF_card lamC hlamC_ker hlamC_S hlamC_F hδ2_kill hrS2 hrS_le
        (h01 (by omega) (by omega)) hrad hnondeg ha_lt hf_dvd_a hM₀_ne
      -- Transfer cardinalities & `boxSlotS` back from `cov'` to `cov` via `e_box hm`!
      have heval_eq : ∀ b : BoxDomain cov mW hm,
          evalBox h3 eD hr hq hq_pos W hpr1_n f cov' lam1 (e_box hm b) =
            evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b := fun b => by
        unfold evalBox
        rw [hfst hm b, htoV hm lam1 b]
      have hcard_dom : Nat.card (BoxDomain cov mW hm) = Nat.card (BoxDomain cov' mW hm) :=
        Nat.card_congr (e_box hm)
      have hcard_sol : Nat.card {b : BoxDomain cov mW hm //
            evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1} =
          Nat.card {b : BoxDomain cov' mW hm //
            evalBox h3 eD hr hq hq_pos W hpr1_n f cov' lam1 b = 1} :=
        Nat.card_congr (Equiv.subtypeEquiv (e_box hm) fun b => by rw [heval_eq b])
      dsimp only
      rw [hcard_dom, hcard_sol]
      refine ⟨hbox_res.1, ?_⟩
      rcases hbox_res.2 with hleft | ⟨hδ2, ha0, aL, haLS, haL_nr, haL_zero⟩
      · exact Or.inl hleft
      · right
        obtain ⟨c_prop, hc_ne, hprop⟩ :=
          corank_lamC_proportional h3 r hρ lamC lamC_ext hlamC_ne hlamC_ker hlamC_ext_ne
            hlamC_ext_ker
        have hiff_lam : ∀ w : Pspace p h3 r, lamC_ext w = 0 ↔ lamC w = 0 := fun w => by
          rw [hprop, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero]
          exact ⟨fun h => h.resolve_left hc_ne, Or.inr⟩
        have hF_card_d2 : Nat.card F = p ^ (N + tI p h3 r + 1) := by
          rw [hF_card, hδ2]; rfl
        have hM₀_a0 : ∃ k : Fin q, 0 < k.val ∧ ¬ (p : ℤ) ∣ f k := by
          obtain ⟨k, hk⟩ := hM₀_ne
          have h1 := (Finset.mem_filter.mp hk).2
          refine ⟨k, h1.1, ?_⟩
          simpa [ha0] using h1.2
        refine ⟨hδ2, ⟨N, hN2, hpF_card, hF_card_d2⟩, hM₀_a0, aL, haLS, ?_, ?_⟩
        · obtain ⟨bL, hbLS, hbL_ne⟩ := haL_nr
          exact ⟨bL, hbLS, fun h0 => hbL_ne ((hiff_lam _).mp h0)⟩
        · intro b hb1 halign k hk_pos hfk_nd
          have hb1' : evalBox h3 eD hr hq hq_pos W hpr1_n f cov' lam1 (e_box hm b) = 1 := by
            rwa [heval_eq b]
          have halign' : ∀ k' : Fin q, ∀ hk' : 0 < k'.val, ¬ (p : ℤ) ∣ f k' →
              (∃ c : ZMod p, ∀ w ∈ S, lamC (betaPlus p h3 r
                (boxSlotS cov' hm (e_box hm b) ⟨⟨2 * k'.val, by omega⟩, by
                  intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ -
                  c • aL) w) = 0) ∧
              (∃ c : ZMod p, ∀ w ∈ S, lamC (betaPlus p h3 r
                (boxSlotS cov' hm (e_box hm b) ⟨⟨2 * k'.val + 1, by omega⟩, by
                  intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ -
                  c • aL) w) = 0) :=
            fun k' hk' hfk' => by
              obtain ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ := halign k' hk' hfk'
              exact ⟨⟨c₁, fun w hw => by
                  rw [hslot hm b]; exact (hiff_lam _).mp (hc₁ w hw)⟩,
                ⟨c₂, fun w hw => by rw [hslot hm b]; exact (hiff_lam _).mp (hc₂ w hw)⟩⟩
          obtain ⟨h1, h2⟩ := haL_zero (e_box hm b) hb1' halign' k hk_pos hfk_nd
          exact ⟨fun w hw => (hiff_lam _).mpr (by rw [← hslot hm b]; exact h1 w hw),
            fun w hw => (hiff_lam _).mpr (by rw [← hslot hm b]; exact h2 w hw)⟩

/-- **Full-rank contraction estimate (`ρ(ȳ) = t`, Estimate `(27.2)` full-rank case):**
`p ^ (m + s + 3 - d) * |G| ^ (mW - 1) ≤ p ^ 7 * N(y)`. -/
public theorem cost_contraction_full {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    {r : ℕ} (hr : 1 ≤ r) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u)
    (he : diag ⟨0, hq_pos⟩ = ((p ^ r : ℕ) : ℤ) * u)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i)
    (y : G) (hy : lspaceMk p r (QuotientGroup.mk' (commutator G) y) ≠ 0)
    (S : Submodule (ZMod p) (Lspace p G r))
    (hS : IsCompl (ZMod p ∙ lspaceMk p r (QuotientGroup.mk' (commutator G) y)) S)
    (hρ : rhoI p h3 r (lspaceMk p r (QuotientGroup.mk' (commutator G) y)) = tI p h3 r) :
    p ^ (mI p h3 r + sI p G r + 3 - dI p h3 r S) * Nat.card G ^ (mW - 1) ≤
      p ^ 7 * Nat.card {z : HSub p G r × (Fin mW → G) //
        z.2 ⟨0, by omega⟩ = y ∧ W.eval h3 (z.1 : G) z.2 = 1} := by
  have hp : p.Prime := Fact.out
  let yV := QuotientGroup.mk' (commutator G) y
  let f : Fin q → ℤ := fun k => diag k / ((p ^ r : ℕ) : ℤ)
  obtain ⟨hf_eq, _, hf0_eq⟩ := smith_div_pr (p := p) hsmith hq_pos he
  have hfu : ¬ (p : ℤ) ∣ f ⟨0, hq_pos⟩ := by
    rw [show f ⟨0, hq_pos⟩ = u from hf0_eq]; exact hu
  have hpF : (letI := ESubCommGroup p h3 r
      (powMonoidHom p : ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV →* _).range = ⊥) :=
    pF_bot_of_rho_eq_t hP h3 eD hr hpr1_n hfu yV hρ
  have hdimS : Module.finrank (ZMod p) S = sI p G r - 1 := finrank_compl_line hy S hS
  let bS := (Module.finBasis (ZMod p) S).reindex (finCongr hdimS)
  obtain ⟨_, cov, _⟩ := exists_contractionCover_of_basis hP hr hy S bS
  have hδ_le : deltaI p h3 r ≤ 2 := deltaI_le_two h3 eD r
  have hforall : ∀ lam1 : YRow cov mW (by omega),
      1 * Nat.card (BoxDomain cov mW (by omega)) ≤
        p ^ (dI p h3 r S + 4) *
          (letI := ESubCommGroup p h3 r
           Nat.card (ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV)) *
          Nat.card {b : BoxDomain cov mW (by omega) //
            evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1} := fun lam1 => by
    rw [one_mul]
    exact (box_bound_of_pF_bot h3 eD hr hq hq_pos W hpr1_n f hdiv cov lam1 hpF).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hp.pos (by omega))))
  have hbox_avg := card_HSub_fixedY_of_forall_box hP h3 eD hr hsmith hq_pos hpr1_n hf_eq hdiv
    hS cov 1 (p ^ (dI p h3 r S + 4)) hforall
  rw [one_mul] at hbox_avg
  have hd_le : dI p h3 r S ≤ mI p h3 r := (dI_le_tI h3 r S).trans (tI_le_mI hP h3 hr)
  have hpos_d : 0 < p ^ dI p h3 r S := pow_pos hp.pos _
  refine Nat.le_of_mul_le_mul_left ?_ hpos_d
  calc p ^ dI p h3 r S * (p ^ (mI p h3 r + sI p G r + 3 - dI p h3 r S) * Nat.card G ^ (mW - 1))
      = p ^ 3 * (p ^ (mI p h3 r + sI p G r) * Nat.card G ^ (mW - 1)) := by
        rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]; congr 2; omega
    _ ≤ p ^ 3 * (p ^ (dI p h3 r S + 4) * Nat.card {z : HSub p G r × (Fin mW → G) //
          z.2 ⟨0, by omega⟩ = y ∧ W.eval h3 (z.1 : G) z.2 = 1}) :=
        Nat.mul_le_mul_left _ hbox_avg
    _ = p ^ dI p h3 r S * (p ^ 7 * Nat.card {z : HSub p G r × (Fin mW → G) //
          z.2 ⟨0, by omega⟩ = y ∧ W.eval h3 (z.1 : G) z.2 = 1}) := by
        rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]; congr 2; omega

/-- **Corank-1 contraction estimate (`ρ(ȳ) + 1 = t`, Estimate `(27.2)` corank-1 case):**
`(p ^ 2 - 1) * p ^ (m + s - d) * |G| ^ (mW - 1) ≤ p ^ 7 * N(y)`. -/
public theorem cost_contraction_corank {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    {r : ℕ} (hr : 1 ≤ r) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u)
    (he : diag ⟨0, hq_pos⟩ = ((p ^ r : ℕ) : ℤ) * u)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i)
    (y : G) (hy : lspaceMk p r (QuotientGroup.mk' (commutator G) y) ≠ 0)
    (S : Submodule (ZMod p) (Lspace p G r))
    (hS : IsCompl (ZMod p ∙ lspaceMk p r (QuotientGroup.mk' (commutator G) y)) S)
    (hρ : rhoI p h3 r (lspaceMk p r (QuotientGroup.mk' (commutator G) y)) + 1 = tI p h3 r) :
    (p ^ 2 - 1) * p ^ (mI p h3 r + sI p G r - dI p h3 r S) * Nat.card G ^ (mW - 1) ≤
      p ^ 7 * Nat.card {z : HSub p G r × (Fin mW → G) //
        z.2 ⟨0, by omega⟩ = y ∧ W.eval h3 (z.1 : G) z.2 = 1} := by
  have hp : p.Prime := Fact.out
  let yV := QuotientGroup.mk' (commutator G) y
  let f : Fin q → ℤ := fun k => diag k / ((p ^ r : ℕ) : ℤ)
  obtain ⟨hf_eq, _, _⟩ := smith_div_pr (p := p) hsmith hq_pos he
  -- Pick any nonzero `lamC_ext : Pspace →ₗ ZMod p` killing `range (betaPlus ȳ)`.
  let R := LinearMap.range (betaPlus p h3 r (lspaceMk p r yV))
  obtain ⟨R₁, hR₁⟩ := Submodule.exists_isCompl R
  have hdimR1 : Module.finrank (ZMod p) R₁ = 1 := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hR₁
    have hP_dim : Module.finrank (ZMod p) (Pspace p h3 r) = tI p h3 r := rfl
    have hR_dim : Module.finrank (ZMod p) R = rhoI p h3 r (lspaceMk p r yV) := rfl
    change rhoI p h3 r (lspaceMk p r yV) + 1 = tI p h3 r at hρ
    omega
  let bR1 := (Module.finBasis (ZMod p) R₁).reindex (finCongr hdimR1)
  let lamC_ext : Pspace p h3 r →ₗ[ZMod p] ZMod p :=
    (bR1.coord 0).comp (Submodule.projectionOnto R₁ R hR₁.symm)
  have hlamC_ne : lamC_ext ≠ 0 := by
    intro h0
    have hv := congrArg (fun f : Pspace p h3 r →ₗ[ZMod p] ZMod p => f (bR1 0).1) h0
    dsimp only [lamC_ext, LinearMap.comp_apply, LinearMap.zero_apply] at hv
    rw [Submodule.projectionOnto_apply_left hR₁.symm (bR1 0),
      bR1.coord_apply, bR1.repr_self] at hv
    simp at hv
  have hlamC_ker : ∀ z, lamC_ext (betaPlus p h3 r (lspaceMk p r yV) z) = 0 := fun z => by
    dsimp only [lamC_ext, LinearMap.comp_apply]
    rw [Submodule.projectionOnto_apply_right hR₁.symm ⟨_, ⟨z, rfl⟩⟩, map_zero]
  have hdimS : Module.finrank (ZMod p) S = sI p G r - 1 := finrank_compl_line hy S hS
  let bS := (Module.finBasis (ZMod p) S).reindex (finCongr hdimS)
  obtain ⟨_, cov, _⟩ := exists_contractionCover_of_basis hP hr hy S bS
  have hforall : ∀ lam1 : YRow cov mW (by omega),
      (p ^ 2 - 1) * Nat.card (BoxDomain cov mW (by omega)) ≤
        p ^ (dI p h3 r S + 7) *
          (letI := ESubCommGroup p h3 r
           Nat.card (ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV)) *
          Nat.card {b : BoxDomain cov mW (by omega) //
            evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1} := fun lam1 =>
    (corank_box_complete hP h3 eD hsmith hq_pos hr hu he hpr1_n hdiv y hy S hS hρ cov lam1
      lamC_ext hlamC_ne hlamC_ker).1
  have hbox_avg := card_HSub_fixedY_of_forall_box hP h3 eD hr hsmith hq_pos hpr1_n hf_eq hdiv
    hS cov (p ^ 2 - 1) (p ^ (dI p h3 r S + 7)) hforall
  have hd_le : dI p h3 r S ≤ mI p h3 r := (dI_le_tI h3 r S).trans (tI_le_mI hP h3 hr)
  have hpos_d : 0 < p ^ dI p h3 r S := pow_pos hp.pos _
  refine Nat.le_of_mul_le_mul_left ?_ hpos_d
  calc p ^ dI p h3 r S * ((p ^ 2 - 1) * p ^ (mI p h3 r + sI p G r - dI p h3 r S) *
        Nat.card G ^ (mW - 1))
      = (p ^ 2 - 1) * p ^ (mI p h3 r + sI p G r) * Nat.card G ^ (mW - 1) := by
        have h1 : p ^ dI p h3 r S * p ^ (mI p h3 r + sI p G r - dI p h3 r S) =
            p ^ (mI p h3 r + sI p G r) := by rw [← pow_add]; congr 1; omega
        calc p ^ dI p h3 r S * ((p ^ 2 - 1) * p ^ (mI p h3 r + sI p G r - dI p h3 r S) *
              Nat.card G ^ (mW - 1))
            = (p ^ 2 - 1) * (p ^ dI p h3 r S * p ^ (mI p h3 r + sI p G r - dI p h3 r S)) *
              Nat.card G ^ (mW - 1) := by ring
          _ = _ := by rw [h1]
    _ ≤ p ^ (dI p h3 r S + 7) * Nat.card {z : HSub p G r × (Fin mW → G) //
          z.2 ⟨0, by omega⟩ = y ∧ W.eval h3 (z.1 : G) z.2 = 1} := hbox_avg
    _ = p ^ dI p h3 r S * (p ^ 7 * Nat.card {z : HSub p G r × (Fin mW → G) //
          z.2 ⟨0, by omega⟩ = y ∧ W.eval h3 (z.1 : G) z.2 = 1}) := by rw [pow_add]; ring

/-- **Averaging `(27.2)` over `y ∈ L` yields `FibreBoundWF G h3 W`:**
Matches `IntermAveraging.validWeight` definitionally without circular imports! -/
public theorem fibreBoundWF_of_contraction_average {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (hP : IsPGroup p G)
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    {r : ℕ} (hr : 1 ≤ r) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u)
    (he : diag ⟨0, hq_pos⟩ = ((p ^ r : ℕ) : ℤ) * u)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i)
    (wt : Lspace p G r → ℕ)
    (hwt : ∀ y : Lspace p G r, wt y = 0 ∨ (y ≠ 0 ∧
      ∃ S : Submodule (ZMod p) (Lspace p G r), IsCompl (ZMod p ∙ y) S ∧
        ((rhoI p h3 r y = tI p h3 r ∧
            wt y ≤ p ^ (mI p h3 r + sI p G r + 3 - dI p h3 r S)) ∨
         (rhoI p h3 r y + 1 = tI p h3 r ∧
            wt y ≤ (p ^ 2 - 1) * p ^ (mI p h3 r + sI p G r - dI p h3 r S)))))
    (hsum : letI := Fintype.ofFinite (Lspace p G r)
      p ^ (sI p G r + 7) ≤ ∑ y : Lspace p G r, wt y) :
    FibreBoundWF G h3 W := by
  classical
  let := commutatorQuotientCommGroup G
  have hp : p.Prime := Fact.out
  have hm_pos : 0 < mW := by omega
  let := Fintype.ofFinite G
  let := Fintype.ofFinite (Lspace p G r)
  -- Surjective homomorphism `π : G →* Multiplicative (Lspace p G r)` with constant fibre size!
  let π : G →* Multiplicative (Lspace p G r) :=
    ((ModPVec.mkHom p _).comp (QuotientGroup.mk' (torsV p G r))).comp
      (QuotientGroup.mk' (commutator G))
  have hπ_surj : Function.Surjective π := fun z => by
    obtain ⟨v, hv⟩ := lspaceMk_surjective p r (toAdd z)
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
    exact ⟨g, toAdd.injective (by simpa [π, lspaceMk, ModPVec.mkHom] using hv)⟩
  have hπ_apply : ∀ g : G, toAdd (π g) = lspaceMk p r (QuotientGroup.mk' (commutator G) g) :=
    fun _ => rfl
  -- Fibre bound at every `g : G`: `wt (π g) * |G|^(mW - 1) ≤ p^7 * N(g)`.
  have hper_g : ∀ g : G,
      wt (lspaceMk p r (QuotientGroup.mk' (commutator G) g)) * Nat.card G ^ (mW - 1) ≤
        p ^ 7 * Nat.card {z : HSub p G r × (Fin mW → G) //
          z.2 ⟨0, hm_pos⟩ = g ∧ W.eval h3 (z.1 : G) z.2 = 1} := fun g => by
    rcases hwt (lspaceMk p r (QuotientGroup.mk' (commutator G) g)) with h0 | ⟨hne, S, hS, hcase⟩
    · rw [h0, zero_mul]; exact Nat.zero_le _
    · rcases hcase with ⟨hρ, hle⟩ | ⟨hρ, hle⟩
      · exact (Nat.mul_le_mul_right _ hle).trans
          (cost_contraction_full hP h3 eD hsmith hq_pos hr hu he hpr1_n hdiv g hne S hS hρ)
      · exact (Nat.mul_le_mul_right _ hle).trans
          (cost_contraction_corank hP h3 eD hsmith hq_pos hr hu he hpr1_n hdiv g hne S hS hρ)
  -- Sum over all `g : G`.
  have hfib_card : ∀ y : Lspace p G r,
      (Finset.univ.filter fun g : G =>
        lspaceMk p r (QuotientGroup.mk' (commutator G) g) = y).card = Nat.card π.ker := by
    intro y
    obtain ⟨g₀, hg₀⟩ := hπ_surj (ofAdd y)
    have hiff : ∀ g : G, lspaceMk p r (QuotientGroup.mk' (commutator G) g) = y ↔
        g * g₀⁻¹ ∈ π.ker := fun g => by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hg₀, mul_inv_eq_one]
      exact ⟨fun h => toAdd.injective (by simpa [hπ_apply] using h),
        fun h => by simpa [hπ_apply] using congrArg toAdd h⟩
    have hc := Fintype.card_congr
      { toFun := fun (g : {g : G // lspaceMk p r (QuotientGroup.mk' (commutator G) g) = y}) =>
          (⟨g.1 * g₀⁻¹, (hiff g.1).mp g.2⟩ : π.ker)
        invFun := fun (k : π.ker) =>
          (⟨k.1 * g₀, (hiff (k.1 * g₀)).mpr (by simp)⟩ :
            {g : G // lspaceMk p r (QuotientGroup.mk' (commutator G) g) = y})
        left_inv := fun g => Subtype.ext (inv_mul_cancel_right g.1 g₀)
        right_inv := fun k => Subtype.ext (mul_inv_cancel_right k.1 g₀) }
    rw [Nat.card_eq_fintype_card, ← hc, Fintype.card_subtype]
  have hsum_G : (∑ g : G, wt (lspaceMk p r (QuotientGroup.mk' (commutator G) g))) =
      Nat.card π.ker * ∑ y : Lspace p G r, wt y := by
    have hpart : (∑ g : G, wt (lspaceMk p r (QuotientGroup.mk' (commutator G) g))) =
        ∑ y : Lspace p G r, ∑ g ∈ Finset.univ.filter (fun g : G =>
          lspaceMk p r (QuotientGroup.mk' (commutator G) g) = y),
          wt (lspaceMk p r (QuotientGroup.mk' (commutator G) g)) :=
      (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
    rw [hpart, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hcongr : (∑ g ∈ Finset.univ.filter (fun g : G =>
        lspaceMk p r (QuotientGroup.mk' (commutator G) g) = y),
        wt (lspaceMk p r (QuotientGroup.mk' (commutator G) g))) =
        ∑ _g ∈ Finset.univ.filter (fun g : G =>
          lspaceMk p r (QuotientGroup.mk' (commutator G) g) = y), wt y :=
      Finset.sum_congr rfl fun g hg => congrArg wt (Finset.mem_filter.mp hg).2
    rw [hcongr, Finset.sum_const, smul_eq_mul, hfib_card y]
  have hcard_G : p ^ sI p G r * Nat.card π.ker = Nat.card G := by
    have hq_card : Nat.card (G ⧸ π.ker) = p ^ sI p G r := by
      calc Nat.card (G ⧸ π.ker)
          = Nat.card (Multiplicative (Lspace p G r)) :=
            Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hπ_surj).toEquiv
        _ = Nat.card (Lspace p G r) := Nat.card_congr Multiplicative.toAdd
        _ = p ^ sI p G r := card_Lspace p G r
    rw [← hq_card, ← Subgroup.index_eq_card]
    exact Subgroup.index_mul_card π.ker
  have hsum_N : (∑ g : G, Nat.card {z : HSub p G r × (Fin mW → G) //
        z.2 ⟨0, hm_pos⟩ = g ∧ W.eval h3 (z.1 : G) z.2 = 1}) ≤
      Nat.card {z : G × (Fin mW → G) // W.eval h3 z.1 z.2 = 1} := by
    have := Fintype.ofFinite (HSub p G r × (Fin mW → G))
    have hEqH : (∑ g : G, Nat.card {z : HSub p G r × (Fin mW → G) //
          z.2 ⟨0, hm_pos⟩ = g ∧ W.eval h3 (z.1 : G) z.2 = 1}) =
        Nat.card {z : HSub p G r × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1} := by
      simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hpart := (Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter fun z : HSub p G r × (Fin mW → G) =>
          W.eval h3 (z.1 : G) z.2 = 1)
        (t := (Finset.univ : Finset G))
        (g := fun z : HSub p G r × (Fin mW → G) => z.2 ⟨0, hm_pos⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ => (1 : ℕ)))
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hpart
      rw [← hpart]
      refine Finset.sum_congr rfl fun g _ => congrArg Finset.card (by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto)
    rw [hEqH]
    exact Nat.card_le_card_of_injective (fun z => ⟨(z.1.1.1, z.1.2), z.2⟩) fun a b h => by
      have h1 := congrArg (fun u : {z : G × (Fin mW → G) // W.eval h3 z.1 z.2 = 1} => u.1) h
      dsimp only at h1
      exact Subtype.ext (Prod.ext (Subtype.ext (congrArg (Prod.fst : G × _ → G) h1))
        (congrArg (Prod.snd : G × _ → _) h1))
  have hsum_le : (∑ g : G, wt (lspaceMk p r (QuotientGroup.mk' (commutator G) g))) *
      Nat.card G ^ (mW - 1) ≤
      p ^ 7 * ∑ g : G, Nat.card {z : HSub p G r × (Fin mW → G) //
        z.2 ⟨0, hm_pos⟩ = g ∧ W.eval h3 (z.1 : G) z.2 = 1} := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun g _ => hper_g g
  have hpos7 : 0 < p ^ 7 := pow_pos hp.pos 7
  refine Nat.le_of_mul_le_mul_left ?_ hpos7
  calc p ^ 7 * Nat.card G ^ mW
      = p ^ 7 * (Nat.card G * Nat.card G ^ (mW - 1)) := by
        rw [← pow_succ', Nat.sub_add_cancel hm_pos]
    _ = Nat.card π.ker * p ^ (sI p G r + 7) * Nat.card G ^ (mW - 1) := by
        rw [← hcard_G, pow_add]; ring
    _ ≤ Nat.card π.ker * (∑ y : Lspace p G r, wt y) * Nat.card G ^ (mW - 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsum)
    _ = (∑ g : G, wt (lspaceMk p r (QuotientGroup.mk' (commutator G) g))) *
          Nat.card G ^ (mW - 1) := by rw [← hsum_G]
    _ ≤ p ^ 7 * ∑ g : G, Nat.card {z : HSub p G r × (Fin mW → G) //
          z.2 ⟨0, hm_pos⟩ = g ∧ W.eval h3 (z.1 : G) z.2 = 1} := hsum_le
    _ ≤ p ^ 7 * Nat.card {z : G × (Fin mW → G) // W.eval h3 z.1 z.2 = 1} :=
        Nat.mul_le_mul_left _ hsum_N

/-- **§27.3 no-decomposable (`s = 4, t = 4, ρ = 3`) box dichotomy:**
For any `y` with `lspaceMk y ≠ 0`, `rhoI = 3`, complement `S`, `ContractionCover` `cov`,
`y`-row `lam1`, and any nonzero `lamC : Pspace →ₗ ZMod p` killing `range (betaPlus ȳ)`,
EITHER the box already achieves `(p + 1) * |ℬ| ≤ p ^ (d + 6) * |F| * #{evalBox = 1}`,
OR `δ = 2 ∧ 2 ≤ N ∧ a = 0` AND there exists a non-radical `aL ∈ S` such that every box-zero
whose `M₀`-slots lie in `span(aL) + R_S` has all `M₀`-slots in `R_S`! -/
public theorem contraction_box_s4_t4_dichotomy {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    {r : ℕ} (hr : 1 ≤ r) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u)
    (he : diag ⟨0, hq_pos⟩ = ((p ^ r : ℕ) : ℤ) * u)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i)
    (ht4 : tI p h3 r = 4)
    (y : G) (hy : lspaceMk p r (QuotientGroup.mk' (commutator G) y) ≠ 0)
    (S : Submodule (ZMod p) (Lspace p G r))
    (hS : IsCompl (ZMod p ∙ lspaceMk p r (QuotientGroup.mk' (commutator G) y)) S)
    (hρ : rhoI p h3 r (lspaceMk p r (QuotientGroup.mk' (commutator G) y)) = 3)
    (cov : ContractionCover p r y S) (lam1 : YRow cov mW (by omega))
    (lamC : Pspace p h3 r →ₗ[ZMod p] ZMod p) (hlamC_ne : lamC ≠ 0)
    (hlamC_ker : ∀ z, lamC (betaPlus p h3 r
      (lspaceMk p r (QuotientGroup.mk' (commutator G) y)) z) = 0) :
    letI := ESubCommGroup p h3 r
    let yV := QuotientGroup.mk' (commutator G) y
    let f : Fin q → ℤ := fun k => diag k / ((p ^ r : ℕ) : ℤ)
    let F := ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
    ((p + 1) * Nat.card (BoxDomain cov mW (by omega)) ≤
      p ^ (dI p h3 r S + 6) * Nat.card F *
        Nat.card {b : BoxDomain cov mW (by omega) //
          evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1}) ∨
    (deltaI p h3 r = 2 ∧
     (∃ N : ℕ, 2 ≤ N ∧
       Nat.card (powMonoidHom p : F →* F).range = p ^ (N - 1) ∧
       Nat.card F = p ^ (N + 5)) ∧
     (∃ k : Fin q, 0 < k.val ∧ ¬ (p : ℤ) ∣ f k) ∧
     ∃ aL ∈ S, (∃ bL ∈ S, lamC (betaPlus p h3 r aL bL) ≠ 0) ∧
       ∀ b : BoxDomain cov mW (by omega),
         evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1 →
         (∀ k : Fin q, ∀ hk : 0 < k.val, ¬ (p : ℤ) ∣ f k →
           (∃ c : ZMod p, ∀ w ∈ S, lamC (betaPlus p h3 r
             (boxSlotS cov (by omega) b ⟨⟨2 * k.val, by omega⟩, by
               intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ - c • aL) w) = 0) ∧
           (∃ c : ZMod p, ∀ w ∈ S, lamC (betaPlus p h3 r
             (boxSlotS cov (by omega) b ⟨⟨2 * k.val + 1, by omega⟩, by
               intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ - c • aL) w) = 0)) →
         ∀ k : Fin q, ∀ hk : 0 < k.val, ¬ (p : ℤ) ∣ f k →
           (∀ w ∈ S, lamC (betaPlus p h3 r
             (boxSlotS cov (by omega) b ⟨⟨2 * k.val, by omega⟩, by
               intro h; have := congrArg Fin.val h; dsimp at this; omega⟩) w) = 0) ∧
           (∀ w ∈ S, lamC (betaPlus p h3 r
             (boxSlotS cov (by omega) b ⟨⟨2 * k.val + 1, by omega⟩, by
               intro h; have := congrArg Fin.val h; dsimp at this; omega⟩) w) = 0)) := by
  have hρ1 : rhoI p h3 r (lspaceMk p r (QuotientGroup.mk' (commutator G) y)) + 1 = tI p h3 r := by
    omega
  have hres := (corank_box_complete hP h3 eD hsmith hq_pos hr hu he hpr1_n hdiv y hy S hS hρ1
    cov lam1 lamC hlamC_ne hlamC_ker).2
  rcases hres with hleft | ⟨hδ2, ⟨N, hN2, hpF, hF⟩, hk0, hα⟩
  · exact Or.inl hleft
  · exact Or.inr ⟨hδ2, ⟨N, hN2, hpF, by rw [hF, ht4]⟩, hk0, hα⟩

/-- **Direct §27.3 `α`-lift helper for `IntermThreeFourS4.cost_four_row_s4_box`:**
Given `aL ∈ S` from the exceptional branch of `contraction_box_s4_t4_dichotomy`, lifts `aL` to
`α = ∏ a, cov.eS a ^ (c a).val ∈ G ⧸ commutator G` (`lspaceMk α = aL`) such that for EVERY
`t : {i // i ≠ 0} → ZMod (p ^ cov.M)`, if `sliceValueContrF ... 1 (yV ^ lam1 * α ^ t) = 1`,
then for EVERY `k : Fin q` with `0 < k.val` and `¬ p ∣ f k`, BOTH `p ∣ (t (2k)).val` and
`p ∣ (t (2k+1)).val`! -/
public theorem contraction_s4_t4_alpha_lift_of_box {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} (hq : 2 * q ≤ mW) (hq_pos : 0 < q) (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ)
    {y : G} {S : Submodule (ZMod p) (Lspace p G r)}
    (cov : ContractionCover p r y S) (lam1 : YRow cov mW (by omega))
    (lamC : Pspace p h3 r →ₗ[ZMod p] ZMod p)
    {aL : Lspace p G r} (haLS : aL ∈ S)
    (haL_nr : ∃ bL ∈ S, lamC (betaPlus p h3 r aL bL) ≠ 0)
    (haL_zero : ∀ b : BoxDomain cov mW (by omega),
      evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1 →
      (∀ k : Fin q, ∀ hk : 0 < k.val, ¬ (p : ℤ) ∣ f k →
        (∃ c : ZMod p, ∀ w ∈ S, lamC (betaPlus p h3 r
          (boxSlotS cov (by omega) b ⟨⟨2 * k.val, by omega⟩, by
            intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ - c • aL) w) = 0) ∧
        (∃ c : ZMod p, ∀ w ∈ S, lamC (betaPlus p h3 r
          (boxSlotS cov (by omega) b ⟨⟨2 * k.val + 1, by omega⟩, by
            intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ - c • aL) w) = 0)) →
      ∀ k : Fin q, ∀ hk : 0 < k.val, ¬ (p : ℤ) ∣ f k →
        (∀ w ∈ S, lamC (betaPlus p h3 r
          (boxSlotS cov (by omega) b ⟨⟨2 * k.val, by omega⟩, by
            intro h; have := congrArg Fin.val h; dsimp at this; omega⟩) w) = 0) ∧
        (∀ w ∈ S, lamC (betaPlus p h3 r
          (boxSlotS cov (by omega) b ⟨⟨2 * k.val + 1, by omega⟩, by
            intro h; have := congrArg Fin.val h; dsimp at this; omega⟩) w) = 0)) :
    letI := commutatorQuotientCommGroup G
    letI := ESubCommGroup p h3 r
    let yV := QuotientGroup.mk' (commutator G) y
    ∃ α : G ⧸ commutator G, lspaceMk p r α = aL ∧
      ∀ (t : {i : Fin mW // i ≠ ⟨0, by omega⟩} → ZMod (p ^ cov.M)),
        sliceValueContrF h3 eD hr hq hq_pos W hpr1_n f yV 1
          (fun i => yV ^ (toAdd (lam1 i)).val * α ^ (t i).val) = 1 →
        ∀ k : Fin q, ∀ hk : 0 < k.val, ¬ (p : ℤ) ∣ f k →
          p ∣ (t ⟨⟨2 * k.val, by omega⟩, by
            intro h; have := congrArg Fin.val h; dsimp at this; omega⟩).val ∧
          p ∣ (t ⟨⟨2 * k.val + 1, by omega⟩, by
            intro h; have := congrArg Fin.val h; dsimp at this; omega⟩).val := by
  let := commutatorQuotientCommGroup G
  let := ESubCommGroup p h3 r
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ cov.M) := ⟨pow_ne_zero cov.M hp.ne_zero⟩
  have hm : 0 < mW := by omega
  let yV := QuotientGroup.mk' (commutator G) y
  let cα : Fin (sI p G r - 1) → ZMod p := fun a => cov.bS.repr ⟨aL, haLS⟩ a
  let α : G ⧸ commutator G := ∏ a : Fin (sI p G r - 1), cov.eS a ^ (cα a).val
  have hα_mk : lspaceMk p r α = aL := by
    have hsum := cov.bS.sum_repr ⟨aL, haLS⟩
    have hval : (∑ a : Fin (sI p G r - 1), cα a • (cov.bS a : Lspace p G r)) = aL := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val hsum
    rw [← hval]
    dsimp only [α]
    rw [lspaceMk_finset_prod]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [lspaceMk_pow, cov.heS, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  refine ⟨α, hα_mk, fun t ht k hk_pos hfk_nd => ?_⟩
  let b : BoxDomain cov mW hm :=
    (1, fun i => (fun a => ofAdd (t i * ((cα a).val : ZMod (p ^ cov.M))), fun _ => 1))
  have hboxToV : ∀ i : {i : Fin mW // i ≠ ⟨0, hm⟩},
      boxToV cov hm lam1 b i = yV ^ (toAdd (lam1 i)).val * α ^ (t i).val := fun i => by
    change zmodPowHom yV (cov.hV_exp yV) (lam1 i) *
      ((∏ a : Fin (sI p G r - 1), zmodPowHom (cov.eS a) (cov.hV_exp (cov.eS a))
          (ofAdd (t i * ((cα a).val : ZMod (p ^ cov.M))))) *
       (∏ c' : Fin cov.s', zmodPowHom (cov.σ c').1 (cov.hV_exp (cov.σ c').1) 1)) = _
    have hK1 : (∏ c' : Fin cov.s', zmodPowHom (cov.σ c').1 (cov.hV_exp (cov.σ c').1) 1) = 1 :=
      Finset.prod_eq_one fun _ _ => map_one _
    dsimp only [α]
    rw [hK1, mul_one, ← Finset.prod_pow]
    change yV ^ (toAdd (lam1 i)).val * _ = _
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    have hmul : ofAdd (t i * ((cα a).val : ZMod (p ^ cov.M))) =
        (ofAdd ((cα a).val : ZMod (p ^ cov.M))) ^ (t i).val := by
      apply toAdd.injective
      rw [toAdd_ofAdd, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, ZMod.natCast_zmod_val]
    have hlt : (cα a).val < p ^ cov.M := lt_of_lt_of_le (cα a).val_lt (by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ cov.M := Nat.pow_le_pow_right hp.pos (by have := cov.hM2; omega))
    rw [hmul, map_pow, zmodPowHom_ofAdd, ZMod.val_natCast_of_lt hlt]
  have hb1 : evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1 := by
    unfold evalBox
    have hfun : boxToV cov hm lam1 b = fun i => yV ^ (toAdd (lam1 i)).val * α ^ (t i).val :=
      funext hboxToV
    rw [hfun]; exact ht
  have hslot_b : ∀ i : {i : Fin mW // i ≠ ⟨0, hm⟩},
      boxSlotS cov hm b i =
        ZMod.castHom (dvd_pow_self p (by have := cov.hM2; omega)) (ZMod p) (t i) • aL :=
      fun i => by
    dsimp only [boxSlotS, b]
    have hsum := cov.bS.sum_repr ⟨aL, haLS⟩
    have hval : (∑ a : Fin (sI p G r - 1), cα a • (cov.bS a : Lspace p G r)) = aL := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val hsum
    rw [← hval, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [toAdd_ofAdd, map_mul, map_natCast, ZMod.natCast_zmod_val, mul_smul]
  have halign : ∀ k' : Fin q, ∀ hk' : 0 < k'.val, ¬ (p : ℤ) ∣ f k' →
      (∃ c : ZMod p, ∀ w ∈ S, lamC (betaPlus p h3 r
        (boxSlotS cov hm b ⟨⟨2 * k'.val, by omega⟩, by
          intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ - c • aL) w) = 0) ∧
      (∃ c : ZMod p, ∀ w ∈ S, lamC (betaPlus p h3 r
        (boxSlotS cov hm b ⟨⟨2 * k'.val + 1, by omega⟩, by
          intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ - c • aL) w) = 0) :=
    fun k' _ _ =>
      ⟨⟨_, fun w _ => by rw [hslot_b, sub_self, map_zero, LinearMap.zero_apply, map_zero]⟩,
       ⟨_, fun w _ => by rw [hslot_b, sub_self, map_zero, LinearMap.zero_apply, map_zero]⟩⟩
  obtain ⟨h0_rad, h1_rad⟩ := haL_zero b hb1 halign k hk_pos hfk_nd
  obtain ⟨bL, hbLS, hbL_ne⟩ := haL_nr
  have hdvd_of_rad : ∀ i : {i : Fin mW // i ≠ ⟨0, hm⟩},
      (∀ w ∈ S, lamC (betaPlus p h3 r (boxSlotS cov hm b i) w) = 0) → p ∣ (t i).val := by
    intro i hi
    have h1 := hi bL hbLS
    rw [hslot_b i, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, mul_eq_zero] at h1
    have hc0 : ZMod.castHom (dvd_pow_self p (by have := cov.hM2; omega)) (ZMod p) (t i) = 0 :=
      h1.resolve_right hbL_ne
    exact (cast_zmod_p_eq_zero_iff_dvd (by have := cov.hM2; omega) (t i)).mp hc0
  exact ⟨hdvd_of_rad _ h0_rad, hdvd_of_rad _ h1_rad⟩

/-- **§27.3 no-decomposable (`s = 4, t = 4, m ≥ 4`) fixed-`y` bound:**
Given a box-level helper discharging the exceptional (`δ = 2, N ≥ 2, a = 0, j₀ ≤ 1`) boxes
(e.g. via `IntermThreeFourS4.cost_four_row_s4_box` + `contraction_s4_t4_alpha_lift_of_box`),
concludes `(p + 1) * |G| ^ (mW - 1) ≤ p * N(y)`! -/
public theorem contraction_corank_s4_t4_dichotomy {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    {r : ℕ} (hr : 1 ≤ r) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u)
    (he : diag ⟨0, hq_pos⟩ = ((p ^ r : ℕ) : ℤ) * u)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i)
    (hs4 : sI p G r = 4) (ht4 : tI p h3 r = 4) (hm4 : 4 ≤ mI p h3 r)
    (y : G) (hy : lspaceMk p r (QuotientGroup.mk' (commutator G) y) ≠ 0)
    (S : Submodule (ZMod p) (Lspace p G r))
    (hS : IsCompl (ZMod p ∙ lspaceMk p r (QuotientGroup.mk' (commutator G) y)) S)
    (hρ : rhoI p h3 r (lspaceMk p r (QuotientGroup.mk' (commutator G) y)) = 3)
    (lamC : Pspace p h3 r →ₗ[ZMod p] ZMod p) (hlamC_ne : lamC ≠ 0)
    (hlamC_ker : ∀ z, lamC (betaPlus p h3 r
      (lspaceMk p r (QuotientGroup.mk' (commutator G) y)) z) = 0)
    (hbox_exc : ∀ (cov : ContractionCover p r y S) (lam1 : YRow cov mW (by omega)),
      letI := ESubCommGroup p h3 r
      let yV := QuotientGroup.mk' (commutator G) y
      let f : Fin q → ℤ := fun k => diag k / ((p ^ r : ℕ) : ℤ)
      let F := ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
      deltaI p h3 r = 2 →
      (∃ N : ℕ, 2 ≤ N ∧
        Nat.card (powMonoidHom p : F →* F).range = p ^ (N - 1) ∧
        Nat.card F = p ^ (N + 5)) →
      (∃ k : Fin q, 0 < k.val ∧ ¬ (p : ℤ) ∣ f k) →
      (∃ aL ∈ S, (∃ bL ∈ S, lamC (betaPlus p h3 r aL bL) ≠ 0) ∧
        ∀ b : BoxDomain cov mW (by omega),
          evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1 →
          (∀ k : Fin q, ∀ hk : 0 < k.val, ¬ (p : ℤ) ∣ f k →
            (∃ c : ZMod p, ∀ w ∈ S, lamC (betaPlus p h3 r
              (boxSlotS cov (by omega) b ⟨⟨2 * k.val, by omega⟩, by
                intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ - c • aL) w) = 0) ∧
            (∃ c : ZMod p, ∀ w ∈ S, lamC (betaPlus p h3 r
              (boxSlotS cov (by omega) b ⟨⟨2 * k.val + 1, by omega⟩, by
                intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ -
                c • aL) w) = 0)) →
          ∀ k : Fin q, ∀ hk : 0 < k.val, ¬ (p : ℤ) ∣ f k →
            (∀ w ∈ S, lamC (betaPlus p h3 r
              (boxSlotS cov (by omega) b ⟨⟨2 * k.val, by omega⟩, by
                intro h; have := congrArg Fin.val h; dsimp at this; omega⟩) w) = 0) ∧
            (∀ w ∈ S, lamC (betaPlus p h3 r
              (boxSlotS cov (by omega) b ⟨⟨2 * k.val + 1, by omega⟩, by
                intro h; have := congrArg Fin.val h; dsimp at this; omega⟩) w) = 0)) →
      (p + 1) * Nat.card (BoxDomain cov mW (by omega)) ≤
        p ^ (dI p h3 r S + 6) * Nat.card F *
          Nat.card {b : BoxDomain cov mW (by omega) //
            evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1}) :
    (p + 1) * Nat.card G ^ (mW - 1) ≤
      p * Nat.card {z : HSub p G r × (Fin mW → G) //
        z.2 ⟨0, by omega⟩ = y ∧ W.eval h3 (z.1 : G) z.2 = 1} := by
  have hp : p.Prime := Fact.out
  let yV := QuotientGroup.mk' (commutator G) y
  let f : Fin q → ℤ := fun k => diag k / ((p ^ r : ℕ) : ℤ)
  obtain ⟨hf_eq, _, _⟩ := smith_div_pr (p := p) hsmith hq_pos he
  have hdimS : Module.finrank (ZMod p) S = sI p G r - 1 := finrank_compl_line hy S hS
  let bS := (Module.finBasis (ZMod p) S).reindex (finCongr hdimS)
  obtain ⟨_, cov, _⟩ := exists_contractionCover_of_basis hP hr hy S bS
  have hforall : ∀ lam1 : YRow cov mW (by omega),
      (p + 1) * Nat.card (BoxDomain cov mW (by omega)) ≤
        p ^ (dI p h3 r S + 6) *
          (letI := ESubCommGroup p h3 r
           Nat.card (ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV)) *
          Nat.card {b : BoxDomain cov mW (by omega) //
            evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1} := fun lam1 => by
    rcases contraction_box_s4_t4_dichotomy hP h3 eD hsmith hq_pos hr hu he hpr1_n hdiv ht4 y hy
        S hS hρ cov lam1 lamC hlamC_ne hlamC_ker with hleft | ⟨hδ2, hN, hk0, hα⟩
    · exact hleft
    · exact hbox_exc cov lam1 hδ2 hN hk0 hα
  have hbox_avg := card_HSub_fixedY_of_forall_box hP h3 eD hr hsmith hq_pos hpr1_n hf_eq hdiv
    hS cov (p + 1) (p ^ (dI p h3 r S + 6)) hforall
  have hd3 : dI p h3 r S ≤ 3 := dI_le_three_of_sI_four h3 r hy S hS hs4
  have hpos_ms : 0 < p ^ (mI p h3 r + sI p G r) := pow_pos hp.pos _
  refine Nat.le_of_mul_le_mul_left ?_ hpos_ms
  calc p ^ (mI p h3 r + sI p G r) * ((p + 1) * Nat.card G ^ (mW - 1))
      = (p + 1) * p ^ (mI p h3 r + sI p G r) * Nat.card G ^ (mW - 1) := by ring
    _ ≤ p ^ (dI p h3 r S + 6) * Nat.card {z : HSub p G r × (Fin mW → G) //
          z.2 ⟨0, by omega⟩ = y ∧ W.eval h3 (z.1 : G) z.2 = 1} := hbox_avg
    _ ≤ p ^ (mI p h3 r + sI p G r + 1) * Nat.card {z : HSub p G r × (Fin mW → G) //
          z.2 ⟨0, by omega⟩ = y ∧ W.eval h3 (z.1 : G) z.2 = 1} :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos (by omega))
    _ = p ^ (mI p h3 r + sI p G r) * (p * Nat.card {z : HSub p G r × (Fin mW → G) //
          z.2 ⟨0, by omega⟩ = y ∧ W.eval h3 (z.1 : G) z.2 = 1}) := by rw [pow_succ]; ring

end PublicTheorems

end AmitClass3Rank2
