/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.IntermContraction
public import AmitClass3Rank2.IntermThreeFourS4

import AmitClass3Rank2.IntermContractionSocle
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Branch 3, §27.3 assembly: `(s = 3, t = 3)`, `(s = 4, t = 4)`, and `(s = 4, t = 5)`

Assembles the three remaining divisible `x`-row intermediate cases of §27.3:
* `fibreBoundWF_interm_s3_t3`: dispatches `m = 3` to `fibreBoundWF_interm_s3_t3_m3` and
  `4 ≤ m` to constant-weight corank-1 contraction averaging via
  `fibreBoundWF_of_contraction_average`.
* `fibreBoundWF_interm_s4_t4`: dispatches via `dim4_t4_decomp_or_all_rho3`; the decomposable
  branch closes via `fibreBoundWF_interm_s4_t4_decomp`, and the no-decomposable branch closes via
  `contraction_corank_s4_t4_dichotomy` coupled with `cost_four_row_s4_box` using `Q_target = pQ`.
* `fibreBoundWF_interm_s4_t5`: re-exported via `AmitClass3Rank2.IntermThreeFourS4`.
-/

public section

namespace AmitClass3Rank2

open Multiplicative
open scoped BigOperators

/-! ### 1. `(s = 3, t = 3, 3 ≤ m)` -/

/-- When `s = 3, t = 3`, every nonzero `y : Lspace` has `ρ(y) = 2` and every complement `S` of
`ZMod p ∙ y` has `d(S) = 1`. -/
private theorem rho_and_dI_of_s3_t3 {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ)
    (hs3 : sI p G r = 3) (ht3 : tI p h3 r = 3)
    {y : Lspace p G r} (hy : y ≠ 0) (S : Submodule (ZMod p) (Lspace p G r))
    (hS : IsCompl (ZMod p ∙ y) S) :
    rhoI p h3 r y = 2 ∧ dI p h3 r S = 1 := by
  have hdimS : Module.finrank (ZMod p) S = 2 := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hS
    rw [finrank_span_singleton hy] at h1
    change 1 + Module.finrank (ZMod p) S = sI p G r at h1; omega
  let bS := (Module.finBasis (ZMod p) S).reindex (finCongr hdimS)
  let WS := Submodule.span (ZMod p)
    {w : Pspace p h3 r | ∃ u ∈ S, ∃ v ∈ S, betaPlus p h3 r u v = w}
  have hd_le1 : dI p h3 r S ≤ 1 := by
    let B_S : S →ₗ[ZMod p] S →ₗ[ZMod p] WS :=
      LinearMap.mk₂ (ZMod p) (fun u v => ⟨betaPlus p h3 r u.1 v.1,
        Submodule.subset_span ⟨u.1, u.2, v.1, v.2, rfl⟩⟩)
        (fun _ _ _ => Subtype.ext (by simp)) (fun _ _ _ => Subtype.ext (by simp))
        (fun _ _ _ => Subtype.ext (by simp)) (fun _ _ _ => Subtype.ext (by simp))
    have hsp : Submodule.span (ZMod p) {w : WS | ∃ u v : S, B_S u v = w} = ⊤ := by
      rw [eq_top_iff]; rintro ⟨w, hw⟩ _
      have hw' : w ∈ Submodule.map WS.subtype
          (Submodule.span (ZMod p) {z : WS | ∃ u v : S, B_S u v = z}) := by
        refine Submodule.span_induction ?_ (Submodule.zero_mem _)
          (fun _ _ _ _ => Submodule.add_mem _) (fun c _ _ => Submodule.smul_mem _ c) hw
        rintro _ ⟨u, hu, v, hv, rfl⟩
        exact ⟨B_S ⟨u, hu⟩ ⟨v, hv⟩, Submodule.subset_span ⟨⟨u, hu⟩, ⟨v, hv⟩, rfl⟩, rfl⟩
      rcases hw' with ⟨z, hz, hz_eq⟩
      have hzeq : z = ⟨w, hw⟩ := Subtype.ext hz_eq
      rwa [← hzeq]
    have h1 := finrank_le_choose_of_alt_basis bS B_S
      (fun u => Subtype.ext (betaPlus_self p h3 r u.1)) hsp
    simpa only [dI] using h1
  have hrho_le2 : rhoI p h3 r y ≤ 2 := by
    have hker : (ZMod p ∙ y) ≤ LinearMap.ker (betaPlus p h3 r y) := by
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]; exact betaPlus_self p h3 r y
    have h1 := Submodule.finrank_mono hker
    rw [finrank_span_singleton hy] at h1
    have h2 := LinearMap.finrank_range_add_finrank_ker (betaPlus p h3 r y)
    change rhoI p h3 r y + _ = sI p G r at h2; omega
  have hsup : LinearMap.range (betaPlus p h3 r y) ⊔ WS = ⊤ := by
    rw [eq_top_iff, ← betaPlus_span_eq_top p h3 r, Submodule.span_le]
    rintro _ ⟨u, v, rfl⟩
    have hu : u ∈ (ZMod p ∙ y) ⊔ S := by rw [hS.codisjoint.eq_top]; trivial
    have hv : v ∈ (ZMod p ∙ y) ⊔ S := by rw [hS.codisjoint.eq_top]; trivial
    obtain ⟨_, hu1, s₁, hs₁, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨_, hv1, s₂, hs₂, rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hu1
    obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hv1
    have hskew : betaPlus p h3 r s₁ y = -betaPlus p h3 r y s₁ := by
      have h := betaPlus_self p h3 r (s₁ + y)
      rw [map_add (betaPlus p h3 r), LinearMap.add_apply, map_add, map_add,
        betaPlus_self, betaPlus_self, zero_add, add_zero] at h
      exact eq_neg_of_add_eq_zero_left h
    rw [map_add (betaPlus p h3 r), LinearMap.add_apply, map_add, map_add,
      map_smul (betaPlus p h3 r), LinearMap.smul_apply, LinearMap.smul_apply,
      map_smul, map_smul, betaPlus_self, smul_zero, smul_zero, zero_add, hskew, smul_neg]
    refine Submodule.add_mem _ ?_ (Submodule.add_mem _ (Submodule.neg_mem _ ?_) ?_)
    · exact Submodule.mem_sup_left ⟨c₁ • s₂, by rw [map_smul]⟩
    · exact Submodule.mem_sup_left ⟨c₂ • s₁, by rw [map_smul]⟩
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨s₁, hs₁, s₂, hs₂, rfl⟩)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (betaPlus p h3 r y)) WS
  rw [hsup, finrank_top] at hsum
  change tI p h3 r + _ = rhoI p h3 r y + dI p h3 r S at hsum
  omega

/-- **§27.3 (`s = 3, t = 3, 3 ≤ m`, divisible `x`-row):**
`m = 3` uses `fibreBoundWF_interm_s3_t3_m3`; `4 ≤ m` uses uniform corank-1 contraction averaging
with `(p^3 - 1)(p^2 - 1) p^(m + 2) ≥ p^10` for all primes `p ≥ 2`. -/
theorem fibreBoundWF_interm_s3_t3 {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    {r : ℕ} (hr : 1 ≤ r) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u)
    (he : diag ⟨0, hq_pos⟩ = ((p ^ r : ℕ) : ℤ) * u)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i)
    (hm3 : 3 ≤ mI p h3 r) (hs3 : sI p G r = 3) (ht3 : tI p h3 r = 3) :
    FibreBoundWF G h3 W := by
  classical
  have hp : p.Prime := Fact.out
  by_cases hm_eq : mI p h3 r = 3
  · exact fibreBoundWF_interm_s3_t3_m3 hP h3 eD hsmith hq_pos hr hu he hpr1_n hdiv hm_eq hs3 ht3
  have hm4 : 4 ≤ mI p h3 r := by omega
  let wt : Lspace p G r → ℕ := fun y =>
    if y = 0 then 0 else (p ^ 2 - 1) * p ^ (mI p h3 r + 2)
  refine fibreBoundWF_of_contraction_average hP h3 eD hsmith hq_pos hr hu he hpr1_n hdiv wt
    (fun y => ?_) ?_
  · by_cases hy : y = 0
    · exact Or.inl (ite_eq_left hy)
    · right
      obtain ⟨S, hS⟩ := Submodule.exists_isCompl (ZMod p ∙ y)
      obtain ⟨hρ, hd⟩ := rho_and_dI_of_s3_t3 h3 r hs3 ht3 hy S hS
      refine ⟨hy, S, hS, Or.inr ⟨by omega, ?_⟩⟩
      rw [show wt y = (p ^ 2 - 1) * p ^ (mI p h3 r + 2) from ite_eq_right hy, hs3, hd]
      exact le_rfl
  · let := Fintype.ofFinite (Lspace p G r)
    have hcardL : Fintype.card (Lspace p G r) = p ^ 3 := by
      rw [← Nat.card_eq_fintype_card, card_Lspace, hs3]
    have hsum : ∑ y : Lspace p G r, wt y =
        (p ^ 3 - 1) * ((p ^ 2 - 1) * p ^ (mI p h3 r + 2)) := by
      have h0 : (0 : Lspace p G r) ∈ (Finset.univ : Finset (Lspace p G r)) := Finset.mem_univ 0
      rw [← Finset.add_sum_erase _ _ h0]
      have hwt0 : wt 0 = 0 := ite_eq_left rfl
      rw [hwt0, zero_add]
      have hcongr : ∑ y ∈ Finset.univ.erase (0 : Lspace p G r), wt y =
          ∑ _y ∈ Finset.univ.erase (0 : Lspace p G r), (p ^ 2 - 1) * p ^ (mI p h3 r + 2) :=
        Finset.sum_congr rfl fun y hy => ite_eq_right (Finset.ne_of_mem_erase hy)
      rw [hcongr, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem h0, Finset.card_univ,
        hcardL]
    rw [hsum, hs3]
    have hp2 : 2 ≤ p := hp.two_le
    have hprod : p ^ 4 ≤ (p ^ 3 - 1) * (p ^ 2 - 1) := by
      have h1 : 1 ≤ p ^ 3 := one_le_pow₀ hp.pos
      have h2 : 1 ≤ p ^ 2 := one_le_pow₀ hp.pos
      zify [h1, h2]
      have hp2' : (2 : ℤ) ≤ p := Int.ofNat_le.mpr hp2
      nlinarith [sq_nonneg ((p : ℤ) - 2)]
    have hpow : p ^ 6 ≤ p ^ (mI p h3 r + 2) := Nat.pow_le_pow_right hp.pos (by omega)
    calc p ^ (3 + 7) = p ^ 4 * p ^ 6 := by rw [← pow_add]
      _ ≤ ((p ^ 3 - 1) * (p ^ 2 - 1)) * p ^ (mI p h3 r + 2) := Nat.mul_le_mul hprod hpow
      _ = (p ^ 3 - 1) * ((p ^ 2 - 1) * p ^ (mI p h3 r + 2)) := by ring

/-! ### 2. `(s = 4, t = 4, 4 ≤ m)` helpers -/

/-- In the `s = 4` no-decomposable case (`∀ y ≠ 0, ρ(y) = 3`), every 3-dimensional complement `S`
has `dI p h3 r S = 3` (since every bivector in `∧² S` is decomposable). -/
private theorem dI_eq_three_of_all_rho3 {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ)
    (hs4 : sI p G r = 4) (hall : ∀ y : Lspace p G r, y ≠ 0 → rhoI p h3 r y = 3)
    {y : Lspace p G r} (hy : y ≠ 0) (S : Submodule (ZMod p) (Lspace p G r))
    (hS : IsCompl (ZMod p ∙ y) S) : dI p h3 r S = 3 := by
  have hd_le : dI p h3 r S ≤ 3 := dI_le_three_of_sI_four h3 r hy S hS hs4
  have hdimS : Module.finrank (ZMod p) S = 3 := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hS
    rw [finrank_span_singleton hy] at h1
    change 1 + Module.finrank (ZMod p) S = sI p G r at h1; omega
  let bS := (Module.finBasis (ZMod p) S).reindex (finCongr hdimS)
  have hskew : ∀ u v : Lspace p G r, betaPlus p h3 r v u = -betaPlus p h3 r u v := fun u v => by
    have h := betaPlus_self p h3 r (v + u)
    rw [map_add (betaPlus p h3 r), LinearMap.add_apply, map_add, map_add,
      betaPlus_self, betaPlus_self, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hno_decomp : ∀ u v : Lspace p G r,
      LinearIndependent (ZMod p) ![u, v] → betaPlus p h3 r u v ≠ 0 := by
    intro u v hli h0
    have hu_ne : u ≠ 0 := hli.ne_zero 0
    have hspan_le : Submodule.span (ZMod p) ({u, v} : Set (Lspace p G r)) ≤
        LinearMap.ker (betaPlus p h3 r u) := by
      rw [Submodule.span_le]
      rintro x (hx | hx)
      · rw [hx]; exact betaPlus_self p h3 r u
      · rw [hx]; exact h0
    have hdim2 : Module.finrank (ZMod p)
        (Submodule.span (ZMod p) ({u, v} : Set (Lspace p G r))) = 2 := by
      have hr' : Set.range ![u, v] = ({u, v} : Set (Lspace p G r)) := by
        ext z; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        · rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
      rw [← hr', finrank_span_eq_card hli, Fintype.card_fin]
    have hker_ge : 2 ≤ Module.finrank (ZMod p) (LinearMap.ker (betaPlus p h3 r u)) :=
      hdim2 ▸ Submodule.finrank_mono hspan_le
    have hadd := LinearMap.finrank_range_add_finrank_ker (betaPlus p h3 r u)
    change rhoI p h3 r u + _ = sI p G r at hadd
    have := hall u hu_ne; omega
  let WS := Submodule.span (ZMod p)
    {w : Pspace p h3 r | ∃ u ∈ S, ∃ v ∈ S, betaPlus p h3 r u v = w}
  let w : Fin 3 → WS :=
    ![⟨betaPlus p h3 r (bS 1).1 (bS 2).1, Submodule.subset_span ⟨_, (bS 1).2, _, (bS 2).2, rfl⟩⟩,
      ⟨betaPlus p h3 r (bS 2).1 (bS 0).1, Submodule.subset_span ⟨_, (bS 2).2, _, (bS 0).2, rfl⟩⟩,
      ⟨betaPlus p h3 r (bS 0).1 (bS 1).1, Submodule.subset_span ⟨_, (bS 0).2, _, (bS 1).2, rfl⟩⟩]
  have hli_w : LinearIndependent (ZMod p) w := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hval : c 0 • betaPlus p h3 r (bS 1).1 (bS 2).1 +
        c 1 • betaPlus p h3 r (bS 2).1 (bS 0).1 +
        c 2 • betaPlus p h3 r (bS 0).1 (bS 1).1 = 0 := by
      have h1 := congrArg Subtype.val hc
      rw [Fin.sum_univ_three] at h1
      simpa [w, add_assoc] using h1
    by_cases hc0 : c 0 = 0
    · rw [hc0, zero_smul, zero_add] at hval
      have hcomb : betaPlus p h3 r (bS 0).1 ((-c 1) • (bS 2).1 + c 2 • (bS 1).1) = 0 := by
        rw [map_add, map_smul, map_smul, neg_smul, hskew (bS 2).1 (bS 0).1, smul_neg, neg_neg]
        exact hval
      have hdep : ¬ LinearIndependent (ZMod p) ![(bS 0).1, (-c 1) • (bS 2).1 + c 2 • (bS 1).1] :=
        fun hli => hno_decomp _ _ hli hcomb
      have hc12 : c 1 = 0 ∧ c 2 = 0 := by
        by_contra hne; apply hdep
        rw [Fintype.linearIndependent_iff]; intro a ha
        have hS0 : a 0 • bS 0 + a 1 • ((-c 1) • bS 2 + c 2 • bS 1) = 0 := by
          apply Subtype.ext; rw [Fin.sum_univ_two] at ha; simpa using ha
        have hr0 := congrArg (fun x => bS.repr x 0) hS0
        have hr1 := congrArg (fun x => bS.repr x 1) hS0
        have hr2 := congrArg (fun x => bS.repr x 2) hS0
        simp only [map_add, map_smul, map_zero, Finsupp.add_apply, Finsupp.smul_apply,
          Finsupp.zero_apply, bS.repr_self, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
          Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
          smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hr0 hr1 hr2
        have ha1 : a 1 = 0 := by
          by_cases h1 : c 1 = 0
          · have h2 : c 2 ≠ 0 := fun h2 => hne ⟨h1, h2⟩
            exact (mul_eq_zero.mp hr1).resolve_right h2
          · exact (mul_eq_zero.mp hr2).resolve_right (neg_ne_zero.mpr h1)
        intro i; fin_cases i
        · exact hr0
        · exact ha1
      intro i; fin_cases i
      · exact hc0
      · exact hc12.1
      · exact hc12.2
    · exfalso
      let u := c 0 • (bS 1).1 - c 1 • (bS 0).1
      let v := (bS 2).1 - ((c 0)⁻¹ * c 2) • (bS 0).1
      have huv0 : betaPlus p h3 r u v = 0 := by
        dsimp only [u, v]
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, betaPlus_self,
          smul_zero, sub_zero, hskew (bS 0).1 (bS 1).1, hskew (bS 2).1 (bS 0).1, smul_neg,
          sub_neg_eq_add, smul_smul]
        rw [show (c 0)⁻¹ * c 2 * c 0 = c 2 by
          rw [mul_comm _ (c 0), ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]]
        exact hval
      apply hno_decomp u v _ huv0
      rw [Fintype.linearIndependent_iff]; intro a ha
      have hS0 : a 0 • (c 0 • bS 1 - c 1 • bS 0) +
          a 1 • (bS 2 - ((c 0)⁻¹ * c 2) • bS 0) = 0 := by
        apply Subtype.ext; rw [Fin.sum_univ_two] at ha; simpa [u, v] using ha
      have hr1 := congrArg (fun x => bS.repr x 1) hS0
      have hr2 := congrArg (fun x => bS.repr x 2) hS0
      simp only [map_add, map_sub, map_smul, map_zero, Finsupp.add_apply, Finsupp.sub_apply,
        Finsupp.smul_apply, Finsupp.zero_apply, bS.repr_self, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
        Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
        smul_eq_mul, mul_one, mul_zero, sub_zero, add_zero, zero_add] at hr1 hr2
      intro i; fin_cases i
      · exact (mul_eq_zero.mp hr1).resolve_right hc0
      · exact hr2
  have hge3 : 3 ≤ dI p h3 r S := by
    have hcard := hli_w.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard; exact hcard
  omega

/-- The contraction denominator `contrKer` equals `KSub` when `¬ p ∣ u` on a finite `p`-group. -/
private theorem contrKer_eq_KSub {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n)
    {u : ℤ} (hu : ¬ (p : ℤ) ∣ u) (yV : G ⧸ commutator G) :
    contrKer h3 eD hr hn u yV = KSub h3 eD hr hn yV := by
  let := commutatorQuotientCommGroup G
  let := derivedCommGroup h3
  let := ESubCommGroup p h3 r
  have hV_pg : IsPGroup p (G ⧸ commutator G) := hP.to_quotient _
  have hnA : nASubE h3 eD hr hn = nAInE h3 hn := by
    ext e; constructor
    · rintro ⟨a, rfl⟩
      refine ⟨a, Subtype.ext (Subtype.ext ?_)⟩
      change (a.1 : G) ^ n = ((a ^ n : commutator G) : G)
      simp
    · rintro ⟨a, rfl⟩
      refine ⟨a, Subtype.ext (Subtype.ext ?_)⟩
      change (a.1 : G) ^ n = ((a ^ n : commutator G) : G)
      simp
  have hpJ : pJtildeSubE h3 eD hr u yV = pJInE p h3 eD hr yV := by
    ext e; constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      refine ⟨v ^ u, ?_⟩
      change (pairPowE p h3 eD hr yV (v ^ u)) ^ p = (pairPowE p h3 eD hr yV v ^ u) ^ p
      rw [map_zpow]
    · rintro ⟨v, rfl⟩
      obtain ⟨w, hw⟩ := isPGroup_surjective_zpow hV_pg hu v
      refine ⟨pairPowE p h3 eD hr yV w ^ u, ⟨w, rfl⟩, ?_⟩
      change (pairPowE p h3 eD hr yV w ^ u) ^ p = (pairPowE p h3 eD hr yV v) ^ p
      rw [← map_zpow, hw]
  unfold contrKer KSub
  rw [hnA, hpJ]

/-- The natural surjective homomorphism `Hab p G r →* OmegaSub p G r` induced by `hSubToOmega`. -/
private noncomputable def habToOmega (p : ℕ) (G : Type*) [Group G] (r : ℕ) :
    Hab p G r →* OmegaSub p G r :=
  letI := commutatorQuotientCommGroup G
  QuotientGroup.lift (commutator (HSub p G r)) (hSubToOmega p G r) (by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul,
      map_inv, map_inv]
    rw [mul_comm (hSubToOmega p G r a) (hSubToOmega p G r b), mul_inv_cancel_right,
      mul_inv_cancel])

private theorem habToOmega_surjective (p : ℕ) (G : Type*) [Group G] (r : ℕ) :
    Function.Surjective (habToOmega p G r) := fun ω => by
  obtain ⟨h, rfl⟩ := hSubToOmega_surjective p G r ω
  exact ⟨habMk p r h, rfl⟩

/-- `|JmodpJ y| ≤ p ^ 3` when `sI = 4` and `lspaceMk y ≠ 0`. -/
private theorem card_JmodpJ_le_pow3 {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n)
    (hs4 : sI p G r = 4) {y : G}
    (_hy : lspaceMk p r (QuotientGroup.mk' (commutator G) y) ≠ 0)
    (S : Submodule (ZMod p) (Lspace p G r))
    (hS : IsCompl (ZMod p ∙ lspaceMk p r (QuotientGroup.mk' (commutator G) y)) S)
    (cov : ContractionCover p r y S) :
    Nat.card (JmodpJ h3 eD hr hn (QuotientGroup.mk' (commutator G) y)) ≤ p ^ 3 := by
  let := commutatorQuotientCommGroup G
  let := ESubCommGroup p h3 r
  have hp : p.Prime := Fact.out
  let yV := QuotientGroup.mk' (commutator G) y
  let πK : ESub p h3 r →* EModK h3 eD hr hn yV := QuotientGroup.mk' (KSub h3 eD hr hn yV)
  let πJ : QJSub h3 eD hr hn yV →* JmodpJ h3 eD hr hn yV :=
    QuotientGroup.mk' ((DPrimePrime h3 eD hr hn yV).subgroupOf (QJSub h3 eD hr hn yV))
  have hm1 : ∀ q : JmodpJ h3 eD hr hn yV, q * 1 = q := fun q => by convert mul_one q
  have h1m : ∀ q : JmodpJ h3 eD hr hn yV, 1 * q = q := fun q => by convert one_mul q
  let toJ : G ⧸ commutator G →* JmodpJ h3 eD hr hn yV :=
    MonoidHom.mk' (fun v => πJ ⟨πK (pairPowE p h3 eD hr yV v),
      ⟨pairPowE p h3 eD hr yV v, Subgroup.mem_sup_left (Subgroup.mem_sup_left ⟨v, rfl⟩), rfl⟩⟩)
      fun a b => by
        rw [← map_mul πJ]; congr 1; apply Subtype.ext
        change πK (pairPowE p h3 eD hr yV (a * b)) =
          πK (pairPowE p h3 eD hr yV a) * πK (pairPowE p h3 eD hr yV b)
        rw [map_mul, map_mul]
  have htoJ_pow_p : ∀ v : G ⧸ commutator G, toJ v ^ p = 1 := fun v => by
    have h := QJSub_pow_p h3 eD hr hn yV ⟨πK (pairPowE p h3 eD hr yV v),
      ⟨pairPowE p h3 eD hr yV v, Subgroup.mem_sup_left (Subgroup.mem_sup_left ⟨v, rfl⟩), rfl⟩⟩
    change πJ _ ^ p = 1; rw [← map_pow πJ, h, map_one]
  have htoJ_surj : Function.Surjective toJ := fun z => by
    obtain ⟨⟨q, ⟨e, he, rfl⟩⟩, rfl⟩ := QuotientGroup.mk'_surjective _ z
    obtain ⟨jd, hjd, a, ha, rfl⟩ := Subgroup.mem_sup.mp he
    obtain ⟨j, ⟨v, rfl⟩, d, hd, rfl⟩ := Subgroup.mem_sup.mp hjd
    refine ⟨v, ?_⟩
    have ha1 : πK a = 1 := (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_left ha)
    have hd1 : πJ ⟨πK d, ⟨d, Subgroup.mem_sup_left (Subgroup.mem_sup_right hd), rfl⟩⟩ = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨d, hd, rfl⟩
    have heq : (⟨πK (pairPowE p h3 eD hr yV v * d * a), ⟨_, he, rfl⟩⟩ :
          QJSub h3 eD hr hn yV) =
        ⟨πK (pairPowE p h3 eD hr yV v), ⟨_, Subgroup.mem_sup_left (Subgroup.mem_sup_left ⟨v, rfl⟩),
          rfl⟩⟩ *
        ⟨πK d, ⟨d, Subgroup.mem_sup_left (Subgroup.mem_sup_right hd), rfl⟩⟩ := by
      apply Subtype.ext; change πK (pairPowE p h3 eD hr yV v * d * a) = _
      rw [map_mul πK, map_mul πK, ha1, mul_one]; rfl
    change πJ _ = πJ _; rw [heq, map_mul πJ, hd1, hm1]
  let φ : Multiplicative (Fin (sI p G r - 1) → ZMod p) →* JmodpJ h3 eD hr hn yV :=
    MonoidHom.mk' (fun c => ∏ a : Fin (sI p G r - 1), toJ (cov.eS a) ^ (toAdd c a).val)
      fun c₁ c₂ => by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [toAdd_mul, Pi.add_apply, ← pow_add, ZMod.val_add]
        have hdiv := (Nat.mod_add_div ((toAdd c₁ a).val + (toAdd c₂ a).val) p).symm
        conv_rhs => rw [hdiv, pow_add, pow_mul, htoJ_pow_p, one_pow, hm1]
  have hφ_surj : Function.Surjective φ := fun z => by
    obtain ⟨v, rfl⟩ := htoJ_surj z
    have hL : lspaceMk p r v ∈ (ZMod p ∙ lspaceMk p r yV) ⊔ S := by
      rw [hS.codisjoint.eq_top]; trivial
    obtain ⟨_, hv1, s, hs, hv12⟩ := Submodule.mem_sup.mp hL
    obtain ⟨c0, rfl⟩ := Submodule.mem_span_singleton.mp hv1
    let cS : Fin (sI p G r - 1) → ZMod p := fun a => cov.bS.repr ⟨s, hs⟩ a
    let w := yV ^ c0.val * ∏ a : Fin (sI p G r - 1), cov.eS a ^ (cS a).val
    have hlspace_mul : ∀ u₁ u₂ : G ⧸ commutator G,
        lspaceMk p r (u₁ * u₂) = lspaceMk p r u₁ + lspaceMk p r u₂ := fun u₁ u₂ => by
      change ModPVec.mk p (QuotientGroup.mk' (torsV p G r) (u₁ * u₂)) = _
      rw [map_mul, ModPVec.mk_mul]; rfl
    have hlspace_inv : ∀ u : G ⧸ commutator G,
        lspaceMk p r u⁻¹ = -lspaceMk p r u := fun u => by
      change ModPVec.mk p (QuotientGroup.mk' (torsV p G r) u⁻¹) = _
      rw [map_inv, ModPVec.mk_inv]; rfl
    have hw_L : lspaceMk p r w = lspaceMk p r v := by
      rw [← hv12]; dsimp only [w]
      rw [hlspace_mul, lspaceMk_pow, lspaceMk_finset_prod,
        ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
      congr 1
      have hsum : ∑ a, cS a • (cov.bS a : Lspace p G r) = s := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using
          congrArg Subtype.val (cov.bS.sum_repr ⟨s, hs⟩)
      rw [← hsum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [lspaceMk_pow, cov.heS, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
    have hdiff0 : lspaceMk p r (v * w⁻¹) = 0 := by
      rw [hlspace_mul, hlspace_inv, hw_L, add_neg_cancel]
    obtain ⟨q, hq⟩ := (ModPVec.mk_eq_zero_iff p (QuotientGroup.mk' (torsV p G r) (v * w⁻¹))).mp
      hdiff0
    obtain ⟨u0, rfl⟩ := QuotientGroup.mk'_surjective (torsV p G r) q
    have ht : v * w⁻¹ * (u0 ^ p)⁻¹ ∈ torsV p G r := by
      refine (QuotientGroup.eq_one_iff _).mp ?_
      change QuotientGroup.mk' (torsV p G r) (v * w⁻¹ * (u0 ^ p)⁻¹) = 1
      rw [map_mul, map_inv, map_pow, hq, mul_inv_cancel]
    have htoJ_t : toJ (v * w⁻¹ * (u0 ^ p)⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr
        ⟨pairPowE p h3 eD hr yV (v * w⁻¹ * (u0 ^ p)⁻¹),
         (pairPowE_mem_DInE_of_torsV h3 eD hr ht yV).2, rfl⟩
    have htoJ_p : toJ (u0 ^ p) = 1 := by rw [map_pow, htoJ_pow_p]
    have htoJ_y : toJ yV = 1 := by
      have h1 : (⟨πK (pairPowE p h3 eD hr yV yV),
          ⟨pairPowE p h3 eD hr yV yV,
           Subgroup.mem_sup_left (Subgroup.mem_sup_left ⟨yV, rfl⟩), rfl⟩⟩ :
          QJSub h3 eD hr hn yV) = 1 := by
        apply Subtype.ext; change πK (pairPowE p h3 eD hr yV yV) = 1
        rw [pairPowE_self, map_one]
      change πJ _ = 1; rw [h1, map_one]
    have hvw : toJ v = toJ w := by
      have h1 : toJ (v * w⁻¹ * (u0 ^ p)⁻¹) = toJ v * (toJ w)⁻¹ * (toJ (u0 ^ p))⁻¹ := by
        rw [map_mul, map_mul, map_inv, map_inv]
      rw [htoJ_t, htoJ_p, inv_one, hm1] at h1
      convert eq_of_mul_inv_eq_one h1.symm
    refine ⟨ofAdd cS, ?_⟩
    rw [hvw]; dsimp only [φ, w]; rw [MonoidHom.mk'_apply]
    rw [map_mul, map_pow, htoJ_y, one_pow, h1m, map_prod]
    refine Finset.prod_congr rfl fun a _ => by rw [map_pow, toAdd_ofAdd]
  have hle := Nat.card_le_card_of_surjective φ hφ_surj
  have hcard_dom : Nat.card (Multiplicative (Fin (sI p G r - 1) → ZMod p)) = p ^ 3 := by
    rw [Nat.card_congr toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod, hs4]
  exact hcard_dom ▸ hle

/-- In a finite cyclic `p`-group `Q` of order `≥ p ^ 2`, every element of order dividing `p` is a
`p`-th power (`Q[p] ≤ p Q`). -/
private theorem pTors_le_pow_range_of_cyclic {p : ℕ} [Fact p.Prime] {Q : Type*} [CommGroup Q]
    [Finite Q] (hQ : IsPGroup p Q) {g : Q} (hgen : Subgroup.zpowers g = ⊤)
    (hge : p ^ 2 ≤ Nat.card Q) :
    (powMonoidHom p : Q →* Q).ker ≤ (powMonoidHom p : Q →* Q).range := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hQ
  have hord : orderOf g = p ^ k := by
    rw [← Nat.card_zpowers, hgen, Nat.card_congr Subgroup.topEquiv.toEquiv, hk]
  have hk2 : 2 ≤ k := by
    rw [hk] at hge
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hge
  intro x hx
  have hxp : x ^ p = 1 := MonoidHom.mem_ker.mp hx
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hgen ▸ Subgroup.mem_top x)
  have hpm : g ^ ((p : ℤ) * m) = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm] at hxp
    exact hxp
  have hdvd : ((p ^ k : ℕ) : ℤ) ∣ (p : ℤ) * m := by
    rw [← hord]; exact orderOf_dvd_iff_zpow_eq_one.mpr hpm
  have hpk1 : ((p ^ (k - 1) : ℕ) : ℤ) ∣ m := by
    have hsplit : ((p ^ k : ℕ) : ℤ) = (p : ℤ) * ((p ^ (k - 1) : ℕ) : ℤ) := by
      push_cast; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hsplit] at hdvd
    exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hp.ne_zero)).mp hdvd
  have hpm_dvd : (p : ℤ) ∣ m :=
    dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_pow_self p (by omega : k - 1 ≠ 0))) hpk1
  obtain ⟨t, rfl⟩ := hpm_dvd
  refine ⟨g ^ t, ?_⟩
  rw [powMonoidHom_apply, ← zpow_natCast, ← zpow_mul, mul_comm]

/-- Lifting three linearly independent `S`-vectors via `cov.eS` and shearing the third still
generates the full subgroup `H_S := closure (range cov.eS)` in `G ⧸ commutator G`. -/
private lemma interm_s4_t4_closure_HS {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    {r : ℕ} (hs4 : sI p G r = 4) {y : G} {S : Submodule (ZMod p) (Lspace p G r)}
    (cov : ContractionCover p r y S) (aS bS cS : S)
    (hli3 : LinearIndependent (ZMod p) ![aS, bS, cS]) (lam mu : ℤ) :
    letI := commutatorQuotientCommGroup G
    let α : G ⧸ commutator G := ∏ a, cov.eS a ^ (cov.bS.repr aS a).val
    let b₀ : G ⧸ commutator G := ∏ a, cov.eS a ^ (cov.bS.repr bS a).val
    let c₀ : G ⧸ commutator G := ∏ a, cov.eS a ^ (cov.bS.repr cS a).val
    Subgroup.closure ({α, b₀, c₀ * b₀ ^ (-lam) * α ^ mu} : Set (G ⧸ commutator G)) =
      Subgroup.closure (Set.range cov.eS) := by
  let := commutatorQuotientCommGroup G
  have hp : p.Prime := Fact.out
  let V := G ⧸ commutator G
  let H_S : Subgroup V := Subgroup.closure (Set.range cov.eS)
  let cα : Fin (sI p G r - 1) → ZMod p := fun a => cov.bS.repr aS a
  let cb : Fin (sI p G r - 1) → ZMod p := fun a => cov.bS.repr bS a
  let cc : Fin (sI p G r - 1) → ZMod p := fun a => cov.bS.repr cS a
  let α : V := ∏ a, cov.eS a ^ (cα a).val
  let b₀ : V := ∏ a, cov.eS a ^ (cb a).val
  let c₀ : V := ∏ a, cov.eS a ^ (cc a).val
  let c : V := c₀ * b₀ ^ (-lam) * α ^ mu
  apply le_antisymm
  · rw [Subgroup.closure_le]
    have hmem_HS : ∀ x : S, (∏ a, cov.eS a ^ (cov.bS.repr x a).val) ∈ H_S := fun x =>
      Subgroup.prod_mem H_S fun a _ =>
        H_S.pow_mem (Subgroup.subset_closure (k := Set.range cov.eS) (Set.mem_range_self a)) _
    rintro x (rfl | rfl | rfl)
    · exact hmem_HS aS
    · exact hmem_HS bS
    · exact H_S.mul_mem (H_S.mul_mem (hmem_HS cS) (H_S.zpow_mem (hmem_HS bS) _))
        (H_S.zpow_mem (hmem_HS aS) _)
  · rw [Subgroup.closure_le]
    let e3 : Fin 3 ≃ Fin (sI p G r - 1) := finCongr (by omega)
    let A : Matrix (Fin 3) (Fin 3) ℤ := fun a j =>
      match j with
      | 0 => ((cα (e3 a)).val : ℤ)
      | 1 => ((cb (e3 a)).val : ℤ)
      | 2 => ((cc (e3 a)).val : ℤ) - lam * ((cb (e3 a)).val : ℤ) +
          mu * ((cα (e3 a)).val : ℤ)
    let g3 : Fin 3 → V := ![α, b₀, c]
    have hprod_zpow : ∀ (f : Fin 3 → V) (z : ℤ),
        (∏ a : Fin 3, f a) ^ z = ∏ a : Fin 3, f a ^ z := fun f z => by
      rw [Fin.prod_univ_three, Fin.prod_univ_three, mul_zpow, mul_zpow]
    have hg3_eq : ∀ j : Fin 3, g3 j = ∏ a : Fin 3, cov.eS (e3 a) ^ A a j := fun j => by
      have hreind : ∀ (w : Fin (sI p G r - 1) → V),
          ∏ a : Fin (sI p G r - 1), w a = ∏ a : Fin 3, w (e3 a) := fun w =>
        (Equiv.prod_comp e3 w).symm
      fin_cases j
      · change α = ∏ a : Fin 3, cov.eS (e3 a) ^ ((cα (e3 a)).val : ℤ)
        dsimp only [α]; rw [hreind]; simp_rw [zpow_natCast]
      · change b₀ = ∏ a : Fin 3, cov.eS (e3 a) ^ ((cb (e3 a)).val : ℤ)
        dsimp only [b₀]; rw [hreind]; simp_rw [zpow_natCast]
      · change c = ∏ a : Fin 3, cov.eS (e3 a) ^
          (((cc (e3 a)).val : ℤ) - lam * ((cb (e3 a)).val : ℤ) +
            mu * ((cα (e3 a)).val : ℤ))
        simp only [c, c₀, b₀, α, hreind]
        rw [hprod_zpow, hprod_zpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
          ← zpow_add, ← zpow_add]
        congr 1; ring
    have hdet_ne : ((A.det : ℤ) : ZMod p) ≠ 0 := by
      let Ap : Matrix (Fin 3) (Fin 3) (ZMod p) := A.map (Int.cast : ℤ → ZMod p)
      have hdet_map : ((A.det : ℤ) : ZMod p) = Ap.det :=
        RingHom.map_det (Int.castRingHom (ZMod p)) A
      rw [hdet_map]
      intro h0
      obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      have hv_col : ∑ j : Fin 3, v j •
          (![aS, bS, cS - (lam : ZMod p) • bS + (mu : ZMod p) • aS] : Fin 3 → S) j = 0 := by
        apply cov.bS.repr.injective; ext a'
        rw [map_sum, map_zero, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.zero_apply]
        have ha := congrFun hv0 (e3.symm a')
        simp only [Matrix.mulVec, dotProduct, Ap, Matrix.map_apply, Pi.zero_apply] at ha
        rw [← ha, Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_smul, map_add, map_sub,
          Finsupp.add_apply, Finsupp.sub_apply, e3.apply_symm_apply, Int.cast_add,
          Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, cα, cb, cc]
        ring
      rw [Fin.sum_univ_three] at hv_col
      have hlin : (v 0 + v 2 * (mu : ZMod p)) • aS +
          (v 1 - v 2 * (lam : ZMod p)) • bS + v 2 • cS = 0 := by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          add_smul, sub_smul, smul_add, smul_sub, smul_smul] at hv_col ⊢
        rw [← hv_col]; abel
      have hcoeff := Fintype.linearIndependent_iff.mp hli3
        ![v 0 + v 2 * (mu : ZMod p), v 1 - v 2 * (lam : ZMod p), v 2]
        (by rw [Fin.sum_univ_three]; exact hlin)
      have hv2 : v 2 = 0 := hcoeff 2
      have hv1 : v 1 = 0 := by have := hcoeff 1; simpa [hv2] using this
      have hv0' : v 0 = 0 := by have := hcoeff 0; simpa [hv2] using this
      exact hv_ne (funext fun j => by fin_cases j <;> assumption)
    have hcop : Nat.Coprime A.det.natAbs (p ^ cov.M) :=
      (hp.coprime_iff_not_dvd.mpr fun hd => hdet_ne (by
        have hzd : (p : ℤ) ∣ A.det := Int.natCast_dvd.mpr hd
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd A.det p).mpr hzd)).symm.pow_right cov.M
    have hbez := Int.gcd_eq_gcd_ab A.det ((p ^ cov.M : ℕ) : ℤ)
    have hgcd1 : Int.gcd A.det ((p ^ cov.M : ℕ) : ℤ) = 1 := hcop
    rw [hgcd1] at hbez
    let dinv : ℤ := Int.gcdA A.det ((p ^ cov.M : ℕ) : ℤ)
    let B : Matrix (Fin 3) (Fin 3) ℤ := dinv • A.adjugate
    rintro _ ⟨a', rfl⟩
    have hrec : ∏ j : Fin 3, g3 j ^ B j (e3.symm a') = cov.eS a' := by
      simp_rw [hg3_eq, hprod_zpow]
      rw [Finset.prod_comm]
      have hinner : ∀ i : Fin 3,
          ∏ j : Fin 3, (cov.eS (e3 i) ^ A i j) ^ B j (e3.symm a') =
            cov.eS (e3 i) ^ (A * B) i (e3.symm a') := fun i => by
        simp_rw [← zpow_mul]
        rw [Matrix.mul_apply, Fin.prod_univ_three, Fin.sum_univ_three, zpow_add, zpow_add]
      simp_rw [hinner]
      have hAB : ∀ i : Fin 3,
          cov.eS (e3 i) ^ (A * B) i (e3.symm a') =
            if i = e3.symm a' then cov.eS (e3 i) else 1 := fun i => by
        have hentry : (A * B) i (e3.symm a') =
            if i = e3.symm a' then A.det * dinv else 0 := by
          change (A * (dinv • A.adjugate)) i (e3.symm a') = _
          rw [Matrix.mul_smul, Matrix.mul_adjugate, Matrix.smul_apply, Matrix.smul_apply,
            Matrix.one_apply, smul_eq_mul, smul_eq_mul]
          split_ifs <;> ring
        rw [hentry]
        split_ifs with hi
        · have hpowM : cov.eS (e3 i) ^ ((p ^ cov.M : ℕ) : ℤ) = 1 := by
            rw [zpow_natCast]; exact cov.hV_exp _
          have heq1 : A.det * dinv =
              1 - ((p ^ cov.M : ℕ) : ℤ) * Int.gcdB A.det ((p ^ cov.M : ℕ) : ℤ) := by
            dsimp only [dinv]; rw [Nat.cast_one] at hbez; linarith
          rw [heq1, zpow_sub, zpow_one, zpow_mul, hpowM, one_zpow, inv_one, mul_one]
        · exact zpow_zero _
      simp only [hAB, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte, e3.apply_symm_apply]
    rw [SetLike.mem_coe, ← hrec]
    refine Subgroup.prod_mem _ fun j _ => zpow_mem (Subgroup.subset_closure ?_) _
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- Any element in the subgroup generated by a finite family `v : ι → V` of elements of
order dividing `N > 1` in a commutative group is a product of `zmodPowHom` values. -/
private lemma exists_zmodPowHom_prod_eq {V : Type*} [CommGroup V] {N : ℕ} [NeZero N]
    (hN1 : N ≠ 1) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → V) (hv : ∀ j, v j ^ N = 1) (h : V)
    (hh : h ∈ Subgroup.closure (Set.range v)) :
    ∃ c : ι → Multiplicative (ZMod N),
      ∏ j : ι, zmodPowHom (v j) (hv j) (c j) = h := by
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hh
  · rintro _ ⟨j₀, rfl⟩
    refine ⟨fun j => if j = j₀ then ofAdd 1 else 1, ?_⟩
    rw [Finset.prod_eq_single j₀]
    · simp [zmodPowHom_ofAdd, ZMod.val_one'' hN1]
    · intro j _ hj; simp [hj]
    · intro hc; exact absurd (Finset.mem_univ j₀) hc
  · exact ⟨fun _ => 1, Finset.prod_eq_one fun _ _ => map_one _⟩
  · rintro _ _ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    exact ⟨c₁ * c₂, by simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib]⟩
  · rintro _ _ ⟨c₁, rfl⟩
    exact ⟨c₁⁻¹, by simp only [Pi.inv_apply, map_inv, Finset.prod_inv_distrib]⟩

/-- Pulls back a density bound on the shared target `OmegaSub × (I → ↥(H_S ⊔ H_K))`
to the `ContractionCover` box `BoxDomain cov`. -/
private lemma interm_s4_t4_box_surj {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {W : WordForm mW} (hq_pos : 0 < q)
    {r : ℕ} (hr : 1 ≤ r) (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ)
    {y : G} {S : Submodule (ZMod p) (Lspace p G r)}
    (cov : ContractionCover p r y S) (lam1 : YRow cov mW (by omega)) (C_box : ℕ)
    (hbox_T :
      letI := commutatorQuotientCommGroup G
      let H_S : Subgroup (G ⧸ commutator G) := Subgroup.closure (Set.range cov.eS)
      let H_K : Subgroup (G ⧸ commutator G) :=
        Subgroup.closure (Set.range fun c' : Fin cov.s' => (cov.σ c').1)
      let I := {i : Fin mW // i ≠ ⟨0, by omega⟩}
      let Target := OmegaSub p G r × (I → ↥(H_S ⊔ H_K))
      let yV := QuotientGroup.mk' (commutator G) y
      Nat.card Target ≤ C_box * Nat.card {z : Target //
        sliceValueContrF h3 eD hr hq hq_pos W hpr1_n f yV z.1
          (fun i => yV ^ (toAdd (lam1 i)).val * (z.2 i).1) = 1}) :
    Nat.card (BoxDomain cov mW (by omega)) ≤
      C_box * Nat.card {b : BoxDomain cov mW (by omega) //
        evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1} := by
  classical
  have hp : p.Prime := Fact.out
  have hm_pos : 0 < mW := by omega
  let := commutatorQuotientCommGroup G
  let V := G ⧸ commutator G
  let yV : V := QuotientGroup.mk' (commutator G) y
  have : NeZero (p ^ cov.M) := ⟨pow_ne_zero cov.M hp.ne_zero⟩
  let H_S : Subgroup V := Subgroup.closure (Set.range cov.eS)
  let H_K : Subgroup V := Subgroup.closure (Set.range fun c' : Fin cov.s' => (cov.σ c').1)
  let I := {i : Fin mW // i ≠ ⟨0, hm_pos⟩}
  let Target := OmegaSub p G r × (I → ↥(H_S ⊔ H_K))
  let P_target : Target → Prop := fun z =>
    sliceValueContrF h3 eD hr hq hq_pos W hpr1_n f yV z.1
      (fun i => yV ^ (toAdd (lam1 i)).val * (z.2 i).1) = 1
  have hV_exp' : ∀ v : V, v ^ (p ^ cov.M) = 1 := cov.hV_exp
  let phiS : Fin (sI p G r - 1) → Multiplicative (ZMod (p ^ cov.M)) →* V :=
    fun a => zmodPowHom (cov.eS a) (hV_exp' (cov.eS a))
  let phiK : Fin cov.s' → Multiplicative (ZMod (p ^ cov.M)) →* V :=
    fun c' => zmodPowHom (cov.σ c').1 (hV_exp' (cov.σ c').1)
  let Ψ₁ : BoxDomain cov mW hm_pos →* Target :=
    MonoidHom.mk' (fun b =>
      (b.1, fun i =>
        ⟨(∏ a, phiS a ((b.2 i).1 a)) * (∏ c' : Fin cov.s', phiK c' ((b.2 i).2 c')),
         Subgroup.mul_mem _
           (Subgroup.mem_sup_left (Subgroup.prod_mem _ fun a _ =>
             H_S.pow_mem (Subgroup.subset_closure (k := Set.range cov.eS)
               (Set.mem_range_self a)) _))
           (Subgroup.mem_sup_right (Subgroup.prod_mem _ fun c' _ =>
             H_K.pow_mem (Subgroup.subset_closure
               (k := Set.range fun c' : Fin cov.s' => (cov.σ c').1)
               (Set.mem_range_self c')) _))⟩))
      fun b₁ b₂ => Prod.ext rfl (funext fun i => Subtype.ext (by
        change (∏ a, phiS a ((b₁.2 i).1 a * (b₂.2 i).1 a)) *
          (∏ c' : Fin cov.s', phiK c' ((b₁.2 i).2 c' * (b₂.2 i).2 c')) =
          ((∏ a, phiS a ((b₁.2 i).1 a)) * (∏ c' : Fin cov.s', phiK c' ((b₁.2 i).2 c'))) *
          ((∏ a, phiS a ((b₂.2 i).1 a)) * (∏ c' : Fin cov.s', phiK c' ((b₂.2 i).2 c')))
        simp only [map_mul, Finset.prod_mul_distrib]; ac_rfl))
  have h1M : p ^ cov.M ≠ 1 :=
    (Nat.one_lt_pow (by have := cov.hM2; omega) hp.one_lt).ne'
  have hΨ₁_surj : Function.Surjective Ψ₁ := by
    rintro ⟨ω, g⟩
    have hdec : ∀ i : I,
        ∃ u : (Fin (sI p G r - 1) → Multiplicative (ZMod (p ^ cov.M))) ×
          (Fin cov.s' → Multiplicative (ZMod (p ^ cov.M))),
          (∏ a, phiS a (u.1 a)) * (∏ c' : Fin cov.s', phiK c' (u.2 c')) = (g i).1 := by
      intro i
      rcases Subgroup.mem_sup.mp (g i).2 with ⟨hs, hhs, hk, hhk, hmul⟩
      rcases exists_zmodPowHom_prod_eq h1M cov.eS (fun a => hV_exp' (cov.eS a)) hs hhs
        with ⟨u₁, hu₁⟩
      rcases exists_zmodPowHom_prod_eq h1M (fun c' => (cov.σ c').1)
        (fun c' => hV_exp' (cov.σ c').1) hk hhk with ⟨u₂, hu₂⟩
      exact ⟨(u₁, u₂), (congrArg₂ (· * ·) hu₁ hu₂).trans hmul⟩
    choose u hu using hdec
    exact ⟨(ω, u), Prod.ext rfl (funext fun i => Subtype.ext (hu i))⟩
  have hP_Ψ₁ : ∀ b : BoxDomain cov mW hm_pos,
      evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1 ↔ P_target (Ψ₁ b) := fun b => by
    unfold evalBox
    have hvec : boxToV cov hm_pos lam1 b =
        fun i => yV ^ (toAdd (lam1 i)).val * ((Ψ₁ b).2 i).1 := by
      funext i; rfl
    rw [hvec]; rfl
  have h1 := (density_of_pullback Ψ₁ hΨ₁_surj P_target C_box).mpr hbox_T
  exact h1.trans (Nat.mul_le_mul_left _ (le_of_eq (Nat.card_congr
    (Equiv.subtypeEquivRight fun b => (hP_Ψ₁ b).symm))))

/-- Bridges the four-row box density bound on `Row × Z2` to the `ContractionCover` box
`BoxDomain cov` via their shared surjective target `OmegaSub × (I → ↥(H_S ⊔ H_K))`. -/
private lemma interm_s4_t4_bridge {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {W : WordForm mW} (hq_pos : 0 < q)
    {r : ℕ} (hr : 1 ≤ r) (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i) (f : Fin q → ℤ)
    {y : G} {S : Submodule (ZMod p) (Lspace p G r)}
    (cov : ContractionCover p r y S) (lam1 : YRow cov mW (by omega))
    (α b₀ c : G ⧸ commutator G)
    (hHS_eq : letI := commutatorQuotientCommGroup G
      Subgroup.closure ({α, b₀, c} : Set (G ⧸ commutator G)) =
        Subgroup.closure (Set.range cov.eS))
    (hK_eq : contrKer h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) (QuotientGroup.mk' (commutator G) y) =
      KSub h3 eD hr hpr1_n (QuotientGroup.mk' (commutator G) y))
    (c_y : Multiplicative (Fin mW → ZMod (Monoid.exponent (G ⧸ commutator G))))
    (hcy_pow : ∀ (i : Fin mW) (hi : i ≠ ⟨0, by omega⟩),
      (QuotientGroup.mk' (commutator G) y) ^ (toAdd c_y i).val =
        (QuotientGroup.mk' (commutator G) y) ^ (toAdd (lam1 ⟨i, hi⟩)).val)
    (C_box : ℕ)
    (hbox_s4 :
      letI := commutatorQuotientCommGroup G
      let MV := Monoid.exponent (G ⧸ commutator G)
      let Row := Multiplicative (Fin mW → ZMod MV)
      let H_K : Subgroup (G ⧸ commutator G) :=
        Subgroup.closure (Set.range fun c' : Fin cov.s' => (cov.σ c').1)
      let Z2 := Hab p G r × Multiplicative (ZMod MV) × Row × Row × (Fin mW → H_K)
      Nat.card (Row × Z2) ≤
        C_box * Nat.card {w : Row × Z2 //
          sliceValueHabE h3 eD hr hq W hpr1_n f w.2.1
            (fun i => if i.val = 0 then QuotientGroup.mk' (commutator G) y
              else (QuotientGroup.mk' (commutator G) y) ^ (toAdd c_y i).val *
                (if i.val = 1 then α ^ (toAdd w.2.2.1).val else α ^ (toAdd w.1 i).val) *
                b₀ ^ (toAdd w.2.2.2.1 i).val * c ^ (toAdd w.2.2.2.2.1 i).val *
                (w.2.2.2.2.2 i).1) ∈
            KSub h3 eD hr hpr1_n (QuotientGroup.mk' (commutator G) y)}) :
    Nat.card (BoxDomain cov mW (by omega)) ≤
      C_box * Nat.card {b : BoxDomain cov mW (by omega) //
        evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1} := by
  classical
  have hm_pos : 0 < mW := by omega
  let := commutatorQuotientCommGroup G
  let := ESubCommGroup p h3 r
  let V := G ⧸ commutator G
  let yV : V := QuotientGroup.mk' (commutator G) y
  let MV := Monoid.exponent V
  have hMV_pos : 0 < MV := exponent_pos_of_finite'
  have : NeZero MV := ⟨hMV_pos.ne'⟩
  let Row := Multiplicative (Fin mW → ZMod MV)
  let H_S : Subgroup V := Subgroup.closure (Set.range cov.eS)
  let H_K : Subgroup V := Subgroup.closure (Set.range fun c' : Fin cov.s' => (cov.σ c').1)
  have hHS_eq' : Subgroup.closure ({α, b₀, c} : Set V) = H_S := hHS_eq
  let I := {i : Fin mW // i ≠ ⟨0, hm_pos⟩}
  let Target := OmegaSub p G r × (I → ↥(H_S ⊔ H_K))
  let P_target : Target → Prop := fun z =>
    sliceValueContrF h3 eD hr hq hq_pos W hpr1_n f yV z.1
      (fun i => yV ^ (toAdd (lam1 i)).val * (z.2 i).1) = 1
  have hpow_MV : ∀ (g : V) (a₁ a₂ : ZMod MV), g ^ (a₁ + a₂).val = g ^ a₁.val * g ^ a₂.val :=
    fun g a₁ a₂ => by
      rw [← pow_add, ZMod.val_add]
      have hdiv' := (Nat.mod_add_div (a₁.val + a₂.val) MV).symm
      conv_rhs => rw [hdiv', pow_add, pow_mul, Monoid.pow_exponent_eq_one g, one_pow, mul_one]
  have hrow_pow : ∀ (g : V) (r₁ r₂ : Row) (i : Fin mW),
      g ^ (toAdd (r₁ * r₂) i).val = g ^ (toAdd r₁ i).val * g ^ (toAdd r₂ i).val :=
    fun g r₁ r₂ i => by rw [toAdd_mul, Pi.add_apply, hpow_MV]
  let Short := Fin mW → H_K
  let Z2 := Hab p G r × Multiplicative (ZMod MV) × Row × Row × Short
  let Ψ₂ : Row × Z2 →* Target :=
    MonoidHom.mk' (fun w =>
      (habToOmega p G r w.2.1, fun i =>
        ⟨(if i.1.val = 1 then α ^ (toAdd w.2.2.1).val else α ^ (toAdd w.1 i.1).val) *
          b₀ ^ (toAdd w.2.2.2.1 i.1).val * c ^ (toAdd w.2.2.2.2.1 i.1).val *
          (w.2.2.2.2.2 i.1).1, by
          have hαH : α ∈ H_S := hHS_eq' ▸ Subgroup.subset_closure (Or.inl rfl)
          have hbH : b₀ ∈ H_S := hHS_eq' ▸ Subgroup.subset_closure (Or.inr (Or.inl rfl))
          have hcH : c ∈ H_S := hHS_eq' ▸ Subgroup.subset_closure (Or.inr (Or.inr rfl))
          have hS_part : (if i.1.val = 1 then α ^ (toAdd w.2.2.1).val
              else α ^ (toAdd w.1 i.1).val) * b₀ ^ (toAdd w.2.2.2.1 i.1).val *
              c ^ (toAdd w.2.2.2.2.1 i.1).val ∈ H_S :=
            H_S.mul_mem (H_S.mul_mem (by split_ifs <;> exact pow_mem hαH _) (pow_mem hbH _))
              (pow_mem hcH _)
          exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hS_part)
            (Subgroup.mem_sup_right (w.2.2.2.2.2 i.1).2)⟩))
      fun w₁ w₂ => Prod.ext (map_mul _ _ _) (funext fun i => Subtype.ext (by
        change (if i.1.val = 1 then α ^ (toAdd (w₁.2.2.1 * w₂.2.2.1)).val
            else α ^ (toAdd (w₁.1 * w₂.1) i.1).val) *
          b₀ ^ (toAdd (w₁.2.2.2.1 * w₂.2.2.2.1) i.1).val *
          c ^ (toAdd (w₁.2.2.2.2.1 * w₂.2.2.2.2.1) i.1).val *
          ((w₁.2.2.2.2.2 i.1).1 * (w₂.2.2.2.2.2 i.1).1) =
          ((if i.1.val = 1 then α ^ (toAdd w₁.2.2.1).val else α ^ (toAdd w₁.1 i.1).val) *
            b₀ ^ (toAdd w₁.2.2.2.1 i.1).val * c ^ (toAdd w₁.2.2.2.2.1 i.1).val *
            (w₁.2.2.2.2.2 i.1).1) *
          ((if i.1.val = 1 then α ^ (toAdd w₂.2.2.1).val else α ^ (toAdd w₂.1 i.1).val) *
            b₀ ^ (toAdd w₂.2.2.2.1 i.1).val * c ^ (toAdd w₂.2.2.2.2.1 i.1).val *
            (w₂.2.2.2.2.2 i.1).1)
        by_cases h1 : i.1.val = 1
        · simp only [h1, ↓reduceIte, toAdd_mul, hpow_MV, hrow_pow]; ac_rfl
        · simp only [h1, ↓reduceIte, hrow_pow]; ac_rfl))
  have hΨ₂_surj : Function.Surjective Ψ₂ := by
    rintro ⟨ω, g⟩
    obtain ⟨x, hx⟩ := habToOmega_surjective p G r ω
    have hHS_gen : ∀ h ∈ H_S, ∃ a₁ a₂ a₃ : ZMod MV,
        α ^ a₁.val * b₀ ^ a₂.val * c ^ a₃.val = h := by
      have hMV1 : MV = 1 → ∀ v : V, v = 1 := fun h1 v => by
        have h := Monoid.pow_exponent_eq_one v
        rwa [show Monoid.exponent (G ⧸ commutator G) = 1 from h1, pow_one] at h
      intro h hh; rw [← hHS_eq'] at hh
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hh
      · rintro u (hu | hu | hu)
        · refine ⟨1, 0, 0, ?_⟩; rw [hu]
          by_cases h1 : MV = 1
          · simp [hMV1 h1]
          · simp [ZMod.val_one'' h1]
        · refine ⟨0, 1, 0, ?_⟩; rw [hu]
          by_cases h1 : MV = 1
          · simp [hMV1 h1]
          · simp [ZMod.val_one'' h1]
        · refine ⟨0, 0, 1, ?_⟩; rw [hu]
          by_cases h1 : MV = 1
          · simp [hMV1 h1]
          · simp [ZMod.val_one'' h1]
      · exact ⟨0, 0, 0, by simp⟩
      · rintro _ _ _ _ ⟨a₁, a₂, a₃, rfl⟩ ⟨b₁, b₂, b₃, rfl⟩
        refine ⟨a₁ + b₁, a₂ + b₂, a₃ + b₃, ?_⟩
        simp only [hpow_MV]; ac_rfl
      · rintro _ _ ⟨a₁, a₂, a₃, rfl⟩
        refine ⟨-a₁, -a₂, -a₃, ?_⟩
        apply eq_inv_of_mul_eq_one_left
        have h0 : ∀ (u' : V) (z : ZMod MV), u' ^ (-z).val * u' ^ z.val = 1 := fun u' z => by
          rw [← hpow_MV, neg_add_cancel, ZMod.val_zero, pow_zero]
        calc α ^ (-a₁).val * b₀ ^ (-a₂).val * c ^ (-a₃).val *
              (α ^ a₁.val * b₀ ^ a₂.val * c ^ a₃.val)
            = (α ^ (-a₁).val * α ^ a₁.val) * (b₀ ^ (-a₂).val * b₀ ^ a₂.val) *
              (c ^ (-a₃).val * c ^ a₃.val) := by ac_rfl
          _ = 1 := by rw [h0, h0, h0, one_mul, one_mul]
    have hdecomp : ∀ i : I, ∃ a₁ a₂ a₃ : ZMod MV, ∃ k : H_K,
        α ^ a₁.val * b₀ ^ a₂.val * c ^ a₃.val * k.1 = (g i).1 := fun i => by
      obtain ⟨hs, hhs, hk, hhk, hmul⟩ := Subgroup.mem_sup.mp (g i).2
      obtain ⟨a₁, a₂, a₃, ha⟩ := hHS_gen hs hhs
      exact ⟨a₁, a₂, a₃, ⟨hk, hhk⟩, by rw [ha, hmul]⟩
    choose a₁ a₂ a₃ hk hdec using hdecomp
    have h1_ne0 : (⟨1, by omega⟩ : Fin mW) ≠ ⟨0, hm_pos⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    refine ⟨(ofAdd fun j => if h : j = ⟨0, hm_pos⟩ then 0 else a₁ ⟨j, h⟩,
      (x, ofAdd (a₁ ⟨⟨1, by omega⟩, h1_ne0⟩),
       ofAdd fun j => if h : j = ⟨0, hm_pos⟩ then 0 else a₂ ⟨j, h⟩,
       ofAdd fun j => if h : j = ⟨0, hm_pos⟩ then 0 else a₃ ⟨j, h⟩,
       fun j => if h : j = ⟨0, hm_pos⟩ then 1 else hk ⟨j, h⟩)),
      Prod.ext hx (funext fun i => Subtype.ext ?_)⟩
    by_cases h1 : i.1.val = 1
    · have hi1 : i = ⟨⟨1, by omega⟩, h1_ne0⟩ := Subtype.ext (Fin.ext h1)
      rw [hi1]
      simpa [Ψ₂, h1_ne0] using hdec ⟨⟨1, by omega⟩, h1_ne0⟩
    · simpa [Ψ₂, h1, i.2] using hdec i
  have hP_Ψ₂ : ∀ w : Row × Z2,
      (sliceValueHabE h3 eD hr hq W hpr1_n f w.2.1
        (fun i => if i.val = 0 then yV
          else yV ^ (toAdd c_y i).val *
            (if i.val = 1 then α ^ (toAdd w.2.2.1).val else α ^ (toAdd w.1 i).val) *
            b₀ ^ (toAdd w.2.2.2.1 i).val * c ^ (toAdd w.2.2.2.2.1 i).val *
            (w.2.2.2.2.2 i).1) ∈ KSub h3 eD hr hpr1_n yV) ↔ P_target (Ψ₂ w) := by
    intro w
    obtain ⟨h_sub, hh_sub⟩ := QuotientGroup.mk'_surjective (commutator (HSub p G r)) w.2.1
    have hhab_eq : habToOmega p G r (habMk p r h_sub) = hSubToOmega p G r h_sub := rfl
    have hvec : (fun i : Fin mW => if i.val = 0 then yV
        else yV ^ (toAdd c_y i).val *
          (if i.val = 1 then α ^ (toAdd w.2.2.1).val else α ^ (toAdd w.1 i).val) *
          b₀ ^ (toAdd w.2.2.2.1 i).val * c ^ (toAdd w.2.2.2.2.1 i).val *
          (w.2.2.2.2.2 i).1) =
        withFirst hm_pos yV (fun i => yV ^ (toAdd (lam1 i)).val * ((Ψ₂ w).2 i).1) := by
      funext i; unfold withFirst
      by_cases h0 : i = ⟨0, hm_pos⟩
      · subst h0; simp
      · have hi0 : i.val ≠ 0 := fun hv => h0 (Fin.ext hv)
        rw [ite_eq_right hi0, dite_eq_right h0, hcy_pow i h0]
        dsimp only [Ψ₂, yV]; simp [MonoidHom.mk'_apply, mul_assoc]
    rw [hvec]; simp only [P_target, Ψ₂, MonoidHom.mk'_apply]
    rw [show habToOmega p G r w.2.1 = hSubToOmega p G r h_sub by
      rw [← hh_sub]; exact hhab_eq]
    rw [sliceValueContrF_mk h3 eD hr hq hq_pos W hpr1_n f hdiv yV h_sub, ← hK_eq,
      show habMk p r h_sub = w.2.1 from hh_sub]
    exact (QuotientGroup.eq_one_iff _).symm
  have hbox_T : Nat.card Target ≤ C_box * Nat.card {z : Target // P_target z} := by
    refine (density_of_pullback Ψ₂ hΨ₂_surj P_target C_box).mp ?_
    exact hbox_s4.trans (Nat.mul_le_mul_left _ (le_of_eq (Nat.card_congr
      (Equiv.subtypeEquivRight hP_Ψ₂))))
  exact interm_s4_t4_box_surj h3 eD hq_pos hr hpr1_n f cov lam1 C_box hbox_T

/-- Constructs `(α, b₀, c)` generating `H_S` with `BQ b₀ c = 1` and cyclic `QQuot`
generated by `BQ α b₀` in the `s = 4, t = 4` exceptional branch. -/
private lemma interm_s4_t4_triple {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW : ℕ} {W : WordForm mW} {r : ℕ} (hr : 1 ≤ r)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (hs4 : sI p G r = 4) (ht4 : tI p h3 r = 4)
    (y : G) (S : Submodule (ZMod p) (Lspace p G r))
    (hdimS : Module.finrank (ZMod p) S = 3)
    (hρ : rhoI p h3 r (lspaceMk p r (QuotientGroup.mk' (commutator G) y)) = 3)
    (lamC : Pspace p h3 r →ₗ[ZMod p] ZMod p)
    (hlamC_ker : ∀ z : Lspace p G r,
      lamC (betaPlus p h3 r (lspaceMk p r (QuotientGroup.mk' (commutator G) y)) z) = 0)
    (cov : ContractionCover p r y S)
    (aBar : Lspace p G r) (haBarS : aBar ∈ S)
    (bBar : Lspace p G r) (hbBarS : bBar ∈ S)
    (hbBar_ne : lamC (betaPlus p h3 r aBar bBar) ≠ 0) :
    ∃ α b₀ c : G ⧸ commutator G,
      (letI := commutatorQuotientCommGroup G;
        α = ∏ a, cov.eS a ^ (cov.bS.repr ⟨aBar, haBarS⟩ a).val) ∧
      lspaceMk p r α = aBar ∧ lspaceMk p r b₀ = bBar ∧
      pairPowE p h3 eD hr b₀ c ∈
        Jtilde p h3 eD hr (QuotientGroup.mk' (commutator G) y) ⊔
          DInE p h3 r ⊔ nAInE h3 hpr1_n ∧
      (letI := commutatorQuotientCommGroup G;
        Subgroup.closure ({α, b₀, c} : Set (G ⧸ commutator G)) =
          Subgroup.closure (Set.range cov.eS)) ∧
      (letI := ESubCommGroup p h3 r;
        Subgroup.zpowers (QuotientGroup.mk'
          (Jtilde p h3 eD hr (QuotientGroup.mk' (commutator G) y) ⊔
            DInE p h3 r ⊔ nAInE h3 hpr1_n)
          (pairPowE p h3 eD hr α b₀)) = ⊤) := by
  classical
  have hp : p.Prime := Fact.out
  let := commutatorQuotientCommGroup G
  let := derivedCommGroup h3
  let := ESubCommGroup p h3 r
  let V := G ⧸ commutator G
  let yV : V := QuotientGroup.mk' (commutator G) y
  let H_S : Subgroup V := Subgroup.closure (Set.range cov.eS)
  have haBar_ne : aBar ≠ 0 :=
    fun h0 => hbBar_ne (by rw [h0, map_zero, LinearMap.zero_apply, map_zero])
  have hli_αb : LinearIndependent (ZMod p) ![(⟨aBar, haBarS⟩ : S), ⟨bBar, hbBarS⟩] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have h0 : g 0 • aBar + g 1 • bBar = 0 := by
      have h1 := congrArg Subtype.val hg; rw [Fin.sum_univ_two] at h1; simpa using h1
    have hg1 : g 1 = 0 := by
      have h := congrArg (fun z => lamC (betaPlus p h3 r aBar z)) h0
      rw [map_add, map_smul, map_smul, map_zero, betaPlus_self, smul_zero, zero_add,
        map_smul, map_zero, smul_eq_mul, mul_eq_zero] at h
      exact h.resolve_right hbBar_ne
    rw [hg1, zero_smul, add_zero, smul_eq_zero] at h0
    intro i; fin_cases i
    · exact h0.resolve_right haBar_ne
    · exact hg1
  let U2 : Submodule (ZMod p) S := Submodule.span (ZMod p) {⟨aBar, haBarS⟩, ⟨bBar, hbBarS⟩}
  obtain ⟨U1, hU1⟩ := Submodule.exists_isCompl U2
  have hdimU2 : Module.finrank (ZMod p) U2 = 2 := by
    have hr' : Set.range ![(⟨aBar, haBarS⟩ : S), ⟨bBar, hbBarS⟩] =
        {⟨aBar, haBarS⟩, ⟨bBar, hbBarS⟩} := by
      ext z; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
    have heq : U2 = Submodule.span (ZMod p) (Set.range ![(⟨aBar, haBarS⟩ : S), ⟨bBar, hbBarS⟩]) :=
      by dsimp only [U2]; rw [hr']
    exact (LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ heq)).trans
      (by rw [finrank_span_eq_card hli_αb, Fintype.card_fin])
  have hdimU1 : Module.finrank (ZMod p) U1 = 1 := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hU1; omega
  let bU1 := (Module.finBasis (ZMod p) U1).reindex (finCongr hdimU1)
  let cBarS : S := (bU1 0).1
  have hli3_S : LinearIndependent (ZMod p) ![(⟨aBar, haBarS⟩ : S), ⟨bBar, hbBarS⟩, cBarS] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    rw [Fin.sum_univ_three] at hg
    have h2_mem : g 0 • (⟨aBar, haBarS⟩ : S) + g 1 • ⟨bBar, hbBarS⟩ ∈ U2 :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))
    have h1_mem : -(g 2 • cBarS) ∈ U1 := U1.neg_mem (U1.smul_mem _ (bU1 0).2)
    have heq_neg : g 0 • (⟨aBar, haBarS⟩ : S) + g 1 • ⟨bBar, hbBarS⟩ = -(g 2 • cBarS) :=
      eq_neg_of_add_eq_zero_left hg
    have hbot : g 2 • cBarS = 0 := by
      have hm : -(g 2 • cBarS) ∈ U2 ⊓ U1 := ⟨heq_neg ▸ h2_mem, h1_mem⟩
      rw [hU1.disjoint.eq_bot, Submodule.mem_bot, neg_eq_zero] at hm; exact hm
    have hg2 : g 2 = 0 := (smul_eq_zero.mp hbot).resolve_right
      (fun h => (bU1.ne_zero 0) (Subtype.ext h))
    rw [hg2, zero_smul, add_zero] at hg
    have hg01 := Fintype.linearIndependent_iff.mp hli_αb ![g 0, g 1]
      (by rw [Fin.sum_univ_two]; exact hg)
    intro i; fin_cases i
    · exact hg01 0
    · exact hg01 1
    · exact hg2
  let cα : Fin (sI p G r - 1) → ZMod p := fun a => cov.bS.repr ⟨aBar, haBarS⟩ a
  let cb : Fin (sI p G r - 1) → ZMod p := fun a => cov.bS.repr ⟨bBar, hbBarS⟩ a
  let cc : Fin (sI p G r - 1) → ZMod p := fun a => cov.bS.repr cBarS a
  let α : V := ∏ a, cov.eS a ^ (cα a).val
  let b₀ : V := ∏ a, cov.eS a ^ (cb a).val
  let c₀ : V := ∏ a, cov.eS a ^ (cc a).val
  have hmk_lift : ∀ (x : S),
      lspaceMk p r (∏ a, cov.eS a ^ (cov.bS.repr x a).val) = x.1 := fun x => by
    have hsum : ∑ a, (cov.bS.repr x a) • (cov.bS a : Lspace p G r) = x.1 := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (cov.bS.sum_repr x)
    rw [← hsum, lspaceMk_finset_prod]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [lspaceMk_pow, cov.heS, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  have hα_mk : lspaceMk p r α = aBar := hmk_lift ⟨aBar, haBarS⟩
  have hb₀_mk : lspaceMk p r b₀ = bBar := hmk_lift ⟨bBar, hbBarS⟩
  let πQ : ESub p h3 r →* QQuot h3 eD hr hpr1_n yV :=
    QuotientGroup.mk' (Jtilde p h3 eD hr yV ⊔ DInE p h3 r ⊔ nAInE h3 hpr1_n)
  let BQ := (MonoidHom.compHom πQ).comp (pairPowE p h3 eD hr)
  have hBQ_self : ∀ v : V, BQ v v = 1 := fun v => by
    change πQ (pairPowE p h3 eD hr v v) = 1; rw [pairPowE_self, map_one]
  have hE_pg : IsPGroup p (ESub p h3 r) := (hP.to_subgroup (commutator G)).to_subgroup _
  have hQ_pg : IsPGroup p (QQuot h3 eD hr hpr1_n yV) := hE_pg.to_quotient _
  have hQ_pTors : Nat.card (powMonoidHom p : QQuot h3 eD hr hpr1_n yV →* _).ker = p := by
    rw [card_QQuot_pTors h3 eD hr hpr1_n yV, ht4, hρ, pow_one]
  have hQ_dim1 : Module.finrank (ZMod p) (ModPVec p (QQuot h3 eD hr hpr1_n yV)) = 1 := by
    have h1 : p ^ Module.finrank (ZMod p) (ModPVec p (QQuot h3 eD hr hpr1_n yV)) = p ^ 1 := by
      rw [← ModPVec.card_eq_pow_finrank, ModPVec.card_eq_card_ker, hQ_pTors, pow_one]
    exact (Nat.pow_right_injective hp.one_lt) h1
  have hBQ_ne0 : ModPVec.mk p (BQ α b₀) ≠ 0 := by
    intro h0
    obtain ⟨q₀, hq₀⟩ := (ModPVec.mk_eq_zero_iff p (BQ α b₀)).mp h0
    obtain ⟨e₀, rfl⟩ := QuotientGroup.mk'_surjective _ q₀
    have hmem : pairPowE p h3 eD hr α b₀ * (e₀ ^ p)⁻¹ ∈
        Jtilde p h3 eD hr yV ⊔ DInE p h3 r ⊔ nAInE h3 hpr1_n := by
      refine (QuotientGroup.eq_one_iff _).mp ?_
      change BQ α b₀ * (πQ e₀ ^ p)⁻¹ = 1
      rw [hq₀, mul_inv_cancel]
    obtain ⟨jd, hjd, a, ha, heq⟩ := Subgroup.mem_sup.mp hmem
    obtain ⟨j, ⟨vJ, rfl⟩, d, hd, rfl⟩ := Subgroup.mem_sup.mp hjd
    have hP_eq : ModPVec.mk p (ESubToPRW p h3 r (pairPowE p h3 eD hr α b₀ * (e₀ ^ p)⁻¹)) =
        betaPlus p h3 r (lspaceMk p r yV) (lspaceMk p r vJ) := by
      rw [← heq, map_mul, map_mul, ModPVec.mk_mul, ModPVec.mk_mul]
      have hd0 : ESubToPRW p h3 r d = 1 :=
        MonoidHom.mem_ker.mp ((ker_ESubToPRW p h3 r).symm ▸ hd)
      have ha0 : ModPVec.mk p (ESubToPRW p h3 r a) = 0 := by
        let := derivedThirdQuotCommGroup h3
        obtain ⟨x, rfl⟩ := ha
        obtain ⟨k', hk'⟩ := hpr1_n
        refine (ModPVec.mk_eq_zero_iff p _).mpr ⟨⟨QuotientGroup.mk' (derivedThirdLayer G)
          (x ^ ((p ^ r : ℕ) : ℤ)) ^ k', by
            refine ⟨QuotientGroup.mk' (derivedThirdLayer G) (x ^ k'), ?_⟩
            rw [powMonoidHom_apply, ← map_zpow, ← map_pow, ← zpow_natCast,
              ← zpow_mul, ← zpow_mul, mul_comm]⟩, ?_⟩
        apply Subtype.ext
        change (QuotientGroup.mk' (derivedThirdLayer G) (x ^ ((p ^ r : ℕ) : ℤ)) ^ k') ^ p =
          QuotientGroup.mk' (derivedThirdLayer G) (x ^ W.n)
        rw [← map_zpow, ← map_pow, ← zpow_natCast, ← zpow_mul, ← zpow_mul, hk']
        congr 2; push_cast; rw [pow_succ]; ring
      rw [hd0, ModPVec.mk_one, add_zero, ha0, add_zero]
      change pspaceMk p h3 r (ESubToPRW p h3 r (pairPowE p h3 eD hr yV vJ)) = _
      rw [← EspaceToPspace_mk, EspaceToPspace_pairPowE h3 eD hr yV vJ]
    have hLHS : ModPVec.mk p (ESubToPRW p h3 r (pairPowE p h3 eD hr α b₀ * (e₀ ^ p)⁻¹)) =
        betaPlus p h3 r aBar bBar := by
      rw [map_mul, map_inv, map_pow, ModPVec.mk_mul, ModPVec.mk_inv,
        (ModPVec.mk_eq_zero_iff p _).mpr ⟨ESubToPRW p h3 r e₀, rfl⟩, neg_zero, add_zero]
      change pspaceMk p h3 r (ESubToPRW p h3 r (pairPowE p h3 eD hr α b₀)) = _
      rw [← EspaceToPspace_mk, EspaceToPspace_pairPowE h3 eD hr α b₀, hα_mk, hb₀_mk]
    rw [hLHS] at hP_eq
    exact hbBar_ne (by rw [hP_eq]; exact hlamC_ker _)
  have hgenQ : Subgroup.zpowers (BQ α b₀) = ⊤ := by
    refine pgroup_eq_top_of_mod_p hQ_pg (Subgroup.zpowers (BQ α b₀)) fun q => ?_
    have hsp : (ZMod p ∙ ModPVec.mk p (BQ α b₀)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hBQ_ne0, hQ_dim1])
    have hmem : ModPVec.mk p q ∈ ZMod p ∙ ModPVec.mk p (BQ α b₀) := by rw [hsp]; trivial
    obtain ⟨c', hc'⟩ := Submodule.mem_span_singleton.mp hmem
    have hdiff : ModPVec.mk p (q * (BQ α b₀ ^ c'.val)⁻¹) = 0 := by
      rw [ModPVec.mk_mul, ModPVec.mk_inv, ModPVec.mk_pow,
        ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val, hc', add_neg_cancel]
    obtain ⟨w', hw'⟩ := (ModPVec.mk_eq_zero_iff p _).mp hdiff
    refine ⟨w', BQ α b₀ ^ c'.val, pow_mem (Subgroup.mem_zpowers _) _, ?_⟩
    rw [hw', inv_mul_cancel_right]
  obtain ⟨lam, mu, -, -, hbc_1, -⟩ :=
    exists_zero_wedge_of_cyclic_quot (p := p) BQ hBQ_self α b₀ c₀ hgenQ
  let c : V := c₀ * b₀ ^ (-lam) * α ^ mu
  have hbc_Q : pairPowE p h3 eD hr b₀ c ∈
      Jtilde p h3 eD hr yV ⊔ DInE p h3 r ⊔ nAInE h3 hpr1_n :=
    (QuotientGroup.eq_one_iff _).mp hbc_1
  have hHS_eq : Subgroup.closure ({α, b₀, c} : Set V) = H_S :=
    interm_s4_t4_closure_HS hs4 cov ⟨aBar, haBarS⟩ ⟨bBar, hbBarS⟩ cBarS hli3_S lam mu
  exact ⟨α, b₀, c, rfl, hα_mk, hb₀_mk, hbc_Q, hHS_eq, hgenQ⟩

/-- Discharges one exceptional (`δ = 2, N ≥ 2, a = 0, j₀ ≤ 1`) box in the `s = 4, t = 4`
no-decomposable branch via `cost_four_row_s4_box` at `Q_target = p QQuot`. -/
private lemma interm_s4_t4_exc_box {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    {r : ℕ} (hr : 1 ≤ r) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u)
    (he : diag ⟨0, hq_pos⟩ = ((p ^ r : ℕ) : ℤ) * u)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i)
    (hs4 : sI p G r = 4) (ht4 : tI p h3 r = 4)
    (y : G) (hy : lspaceMk p r (QuotientGroup.mk' (commutator G) y) ≠ 0)
    (S : Submodule (ZMod p) (Lspace p G r))
    (hS : IsCompl (ZMod p ∙ lspaceMk p r (QuotientGroup.mk' (commutator G) y)) S)
    (hdimS : Module.finrank (ZMod p) S = 3)
    (hρ : rhoI p h3 r (lspaceMk p r (QuotientGroup.mk' (commutator G) y)) = 3)
    (hd3 : dI p h3 r S = 3)
    (lamC : Pspace p h3 r →ₗ[ZMod p] ZMod p)
    (hlamC_ker : ∀ z, lamC (betaPlus p h3 r
      (lspaceMk p r (QuotientGroup.mk' (commutator G) y)) z) = 0)
    (cov : ContractionCover p r y S) (lam1 : YRow cov mW (by omega))
    (N : ℕ) (hN2 : 2 ≤ N)
    (hcardF_N : Nat.card (ContrF h3 eD hr hpr1_n
      ((fun k => diag k / ((p ^ r : ℕ) : ℤ)) ⟨0, hq_pos⟩)
      (QuotientGroup.mk' (commutator G) y)) = p ^ (N + 5))
    (aBar : Lspace p G r) (haBarS : aBar ∈ S)
    (bBar : Lspace p G r) (hbBarS : bBar ∈ S) (hbBar_ne : lamC (betaPlus p h3 r aBar bBar) ≠ 0)
    (haBar_zero : ∀ b : BoxDomain cov mW (by omega),
      evalBox h3 eD hr hq hq_pos W hpr1_n (fun k => diag k / ((p ^ r : ℕ) : ℤ)) cov lam1 b = 1 →
      (∀ k : Fin q, ∀ hk : 0 < k.val, ¬ (p : ℤ) ∣ (fun k => diag k / ((p ^ r : ℕ) : ℤ)) k →
        (∃ c : ZMod p, ∀ w ∈ S, lamC (betaPlus p h3 r
          (boxSlotS cov (by omega) b ⟨⟨2 * k.val, by omega⟩, by
            intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ - c • aBar) w) = 0) ∧
        (∃ c : ZMod p, ∀ w ∈ S, lamC (betaPlus p h3 r
          (boxSlotS cov (by omega) b ⟨⟨2 * k.val + 1, by omega⟩, by
            intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ - c • aBar) w) = 0)) →
      ∀ k : Fin q, ∀ hk : 0 < k.val, ¬ (p : ℤ) ∣ (fun k => diag k / ((p ^ r : ℕ) : ℤ)) k →
        (∀ w ∈ S, lamC (betaPlus p h3 r
          (boxSlotS cov (by omega) b ⟨⟨2 * k.val, by omega⟩, by
            intro h; have := congrArg Fin.val h; dsimp at this; omega⟩) w) = 0) ∧
        (∀ w ∈ S, lamC (betaPlus p h3 r
          (boxSlotS cov (by omega) b ⟨⟨2 * k.val + 1, by omega⟩, by
            intro h; have := congrArg Fin.val h; dsimp at this; omega⟩) w) = 0)) :
    (p + 1) * Nat.card (BoxDomain cov mW (by omega)) ≤
      p ^ (dI p h3 r S + 6) *
        Nat.card (ContrF h3 eD hr hpr1_n
          ((fun k => diag k / ((p ^ r : ℕ) : ℤ)) ⟨0, hq_pos⟩)
          (QuotientGroup.mk' (commutator G) y)) *
        Nat.card {b : BoxDomain cov mW (by omega) //
          evalBox h3 eD hr hq hq_pos W hpr1_n
            (fun k => diag k / ((p ^ r : ℕ) : ℤ)) cov lam1 b = 1} := by
  classical
  have hp : p.Prime := Fact.out
  have hm_pos : 0 < mW := by omega
  let := commutatorQuotientCommGroup G
  let := derivedCommGroup h3
  let := ESubCommGroup p h3 r
  let := commutatorQuotientCommGroup (HSub p G r)
  let V := G ⧸ commutator G
  let yV : V := QuotientGroup.mk' (commutator G) y
  have hV_pg : IsPGroup p V := hP.to_quotient _
  let MV := Monoid.exponent V
  have hMV_pos : 0 < MV := exponent_pos_of_finite'
  have : NeZero MV := ⟨hMV_pos.ne'⟩
  have : NeZero (p ^ cov.M) := ⟨pow_ne_zero cov.M hp.ne_zero⟩
  let f : Fin q → ℤ := fun k => diag k / ((p ^ r : ℕ) : ℤ)
  obtain ⟨_, _, hf0_eq⟩ := smith_div_pr (p := p) hsmith hq_pos he
  have hfu : ¬ (p : ℤ) ∣ f ⟨0, hq_pos⟩ := by dsimp only at hf0_eq; dsimp only [f]; rwa [hf0_eq]
  -- 1. Build `(α, b₀, c)` inside `H_S := closure (range cov.eS)` via `interm_s4_t4_triple`.
  let H_K : Subgroup V := Subgroup.closure (Set.range fun c' : Fin cov.s' => (cov.σ c').1)
  have hHK_tors : H_K ≤ torsV p G r := by
    rw [Subgroup.closure_le]; rintro _ ⟨c', rfl⟩; exact (cov.σ c').2
  obtain ⟨α, b₀, c, hα_eq, _, _, hbc_Q, hHS_eq, hgenQ⟩ :=
    interm_s4_t4_triple hP h3 eD hr hpr1_n hs4 ht4 y S hdimS hρ lamC hlamC_ker cov aBar haBarS
      bBar hbBarS hbBar_ne
  let cα : Fin (sI p G r - 1) → ZMod p := fun a => cov.bS.repr ⟨aBar, haBarS⟩ a
  let πQ : ESub p h3 r →* QQuot h3 eD hr hpr1_n yV :=
    QuotientGroup.mk' (Jtilde p h3 eD hr yV ⊔ DInE p h3 r ⊔ nAInE h3 hpr1_n)
  have hE_pg : IsPGroup p (ESub p h3 r) := (hP.to_subgroup (commutator G)).to_subgroup _
  have hQ_pg : IsPGroup p (QQuot h3 eD hr hpr1_n yV) := hE_pg.to_quotient _
  have hQ_pTors : Nat.card (powMonoidHom p : QQuot h3 eD hr hpr1_n yV →* _).ker = p := by
    rw [card_QQuot_pTors h3 eD hr hpr1_n yV, ht4, hρ, pow_one]
  -- 2. Apply `cost_four_row_s4_box` with `Q_target = (powMonoidHom p).range`, `T_short = H_K`!
  have hK_eq : contrKer h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV = KSub h3 eD hr hpr1_n yV :=
    contrKer_eq_KSub hP h3 eD hr hpr1_n hfu yV
  have hcard_F_eq : Nat.card (ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV) =
      Nat.card (QQuot h3 eD hr hpr1_n yV) * Nat.card (JmodpJ h3 eD hr hpr1_n yV) *
        Nat.card (DPrimePrime h3 eD hr hpr1_n yV) := by
    have h1 : Nat.card (ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV) =
        Nat.card (EModK h3 eD hr hpr1_n yV) :=
      Nat.card_congr (QuotientGroup.quotientMulEquivOfEq hK_eq).toEquiv
    have h2 := card_ESub_eq_card_KSub_mul_QQuot_JmodpJ_DPrimePrime h3 eD hr hpr1_n yV
    have h3' := Subgroup.card_eq_card_quotient_mul_card_subgroup (KSub h3 eD hr hpr1_n yV)
    have hposK : 0 < Nat.card (KSub h3 eD hr hpr1_n yV) := Nat.card_pos
    rw [h1]
    refine Nat.eq_of_mul_eq_mul_left hposK ?_
    calc Nat.card (KSub h3 eD hr hpr1_n yV) * Nat.card (EModK h3 eD hr hpr1_n yV)
        = Nat.card (EModK h3 eD hr hpr1_n yV) * Nat.card (KSub h3 eD hr hpr1_n yV) :=
          mul_comm _ _
      _ = Nat.card (ESub p h3 r) := h3'.symm
      _ = Nat.card (KSub h3 eD hr hpr1_n yV) *
            (Nat.card (QQuot h3 eD hr hpr1_n yV) * Nat.card (JmodpJ h3 eD hr hpr1_n yV) *
              Nat.card (DPrimePrime h3 eD hr hpr1_n yV)) := by rw [h2]; ring
  obtain ⟨δ', hδ'_le, hcardD'⟩ := card_DPrime h3 eD hpr1_n
  obtain ⟨δ'', hδ''_le, hcardD''⟩ := card_DPrimePrime h3 eD hr hpr1_n yV
  have hJ_le : Nat.card (JmodpJ h3 eD hr hpr1_n yV) ≤ p ^ 3 :=
    card_JmodpJ_le_pow3 h3 eD hr hpr1_n hs4 hy S hS cov
  have hQ_ge_p2 : p ^ 2 ≤ Nat.card (QQuot h3 eD hr hpr1_n yV) := by
    have hpos5 : 0 < p ^ 5 := pow_pos hp.pos 5
    refine Nat.le_of_mul_le_mul_right ?_ hpos5
    have hJD : Nat.card (JmodpJ h3 eD hr hpr1_n yV) *
        Nat.card (DPrimePrime h3 eD hr hpr1_n yV) ≤ p ^ 5 := by
      rw [hcardD'']
      calc Nat.card (JmodpJ h3 eD hr hpr1_n yV) * p ^ δ''
          ≤ p ^ 3 * p ^ 2 := Nat.mul_le_mul hJ_le (Nat.pow_le_pow_right hp.pos hδ''_le)
        _ = p ^ 5 := by rw [← pow_add]
    calc p ^ 2 * p ^ 5 = p ^ (2 + 5) := (pow_add p 2 5).symm
      _ ≤ p ^ (N + 5) := Nat.pow_le_pow_right hp.pos (by omega)
      _ = Nat.card (ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV) := hcardF_N.symm
      _ = Nat.card (QQuot h3 eD hr hpr1_n yV) *
            (Nat.card (JmodpJ h3 eD hr hpr1_n yV) *
              Nat.card (DPrimePrime h3 eD hr hpr1_n yV)) := by rw [hcard_F_eq]; ring
      _ ≤ Nat.card (QQuot h3 eD hr hpr1_n yV) * p ^ 5 := Nat.mul_le_mul_left _ hJD
  let Q_target : Subgroup (QQuot h3 eD hr hpr1_n yV) := (powMonoidHom p).range
  have hQ_card_rel : p * Nat.card Q_target = Nat.card (QQuot h3 eD hr hpr1_n yV) := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup
      (powMonoidHom p : QQuot h3 eD hr hpr1_n yV →* _).ker
    rw [hQ_pTors, Nat.card_congr (QuotientGroup.quotientKerEquivRange
      (powMonoidHom p : QQuot h3 eD hr hpr1_n yV →* _)).toEquiv] at h
    rw [mul_comm] at h; exact h.symm
  have hQ_x : ∀ x : Hab p G r, πQ (powNHomHab h3 eD hr hpr1_n x) ∈ Q_target := fun x => by
    apply pTors_le_pow_range_of_cyclic hQ_pg hgenQ hQ_ge_p2
    rw [MonoidHom.mem_ker, powMonoidHom_apply, ← map_pow πQ]
    exact (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.mem_sup_right (powNHomHab_pow_p_mem_nAInE h3 eD hr hpr1_n x))
  have hMV_le : MV ≤ p ^ cov.M :=
    Nat.le_of_dvd (pow_pos hp.pos _) (Monoid.exponent_dvd_of_forall_pow_eq_one cov.hV_exp)
  let Row := Multiplicative (Fin mW → ZMod MV)
  let c_y : Row := ofAdd fun i : Fin mW =>
    if h : i = ⟨0, hm_pos⟩ then 0 else ((toAdd (lam1 ⟨i, h⟩)).val : ZMod MV)
  have hcy_pow : ∀ (i : Fin mW) (hi : i ≠ ⟨0, hm_pos⟩),
      yV ^ (toAdd c_y i).val = yV ^ (toAdd (lam1 ⟨i, hi⟩)).val := fun i hi => by
    dsimp only [c_y]; rw [toAdd_ofAdd, dite_eq_right hi, ZMod.val_natCast]
    have hdiv' := (Nat.mod_add_div (toAdd (lam1 ⟨i, hi⟩)).val MV).symm
    conv_rhs => rw [hdiv', pow_add, pow_mul, Monoid.pow_exponent_eq_one yV, one_pow, mul_one]
  -- Verify `hQ_pair` using the box-zero property `haBar_zero`!
  have hQ_pair_aux : ∀ (t : {i : Fin mW // i ≠ ⟨0, hm_pos⟩} → ZMod (p ^ cov.M)),
      sliceValueContrF h3 eD hr hq hq_pos W hpr1_n f yV 1
        (fun i => yV ^ (toAdd (lam1 i)).val * α ^ (t i).val) = 1 →
      ∀ (k : Fin q) (hk : 0 < k.val), ¬ (p : ℤ) ∣ f k →
        p ∣ (t ⟨⟨2 * k.val, by omega⟩, by
          intro h; have := congrArg Fin.val h; dsimp at this; omega⟩).val ∧
        p ∣ (t ⟨⟨2 * k.val + 1, by omega⟩, by
          intro h; have := congrArg Fin.val h; dsimp at this; omega⟩).val := by
    intro t ht k hk_pos hfk_nd
    let b : BoxDomain cov mW hm_pos :=
      (1, fun i => (fun a => ofAdd (t i * ((cα a).val : ZMod (p ^ cov.M))), fun _ => 1))
    have hboxToV : ∀ i : {i : Fin mW // i ≠ ⟨0, hm_pos⟩},
        boxToV cov hm_pos lam1 b i = yV ^ (toAdd (lam1 i)).val * α ^ (t i).val := by
      intro i
      change zmodPowHom yV (cov.hV_exp yV) (lam1 i) *
        ((∏ a, zmodPowHom (cov.eS a) (cov.hV_exp (cov.eS a))
            (ofAdd (t i * ((cα a).val : ZMod (p ^ cov.M))))) *
         (∏ c' : Fin cov.s', zmodPowHom (cov.σ c').1 (cov.hV_exp (cov.σ c').1) 1)) = _
      have hK1 : (∏ c' : Fin cov.s', zmodPowHom (cov.σ c').1 (cov.hV_exp (cov.σ c').1) 1) = 1 :=
        Finset.prod_eq_one fun _ _ => map_one _
      rw [hα_eq, hK1, mul_one, ← Finset.prod_pow]
      congr 1
      refine Finset.prod_congr rfl fun a _ => ?_
      have hmul : ofAdd (t i * ((cα a).val : ZMod (p ^ cov.M))) =
          (ofAdd ((cα a).val : ZMod (p ^ cov.M))) ^ (t i).val := by
        apply toAdd.injective
        rw [toAdd_ofAdd, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, ZMod.natCast_zmod_val]
      have hlt : (cα a).val < p ^ cov.M := lt_of_lt_of_le (cα a).val_lt
        (calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ cov.M := Nat.pow_le_pow_right hp.pos (by have := cov.hM2; omega))
      rw [hmul, map_pow, zmodPowHom_ofAdd, ZMod.val_natCast_of_lt hlt]
    have hb1 : evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1 := by
      unfold evalBox; rw [funext hboxToV]; exact ht
    have hslot_b : ∀ i : {i : Fin mW // i ≠ ⟨0, hm_pos⟩},
        boxSlotS cov hm_pos b i =
          ZMod.castHom (dvd_pow_self p (by have := cov.hM2; omega)) (ZMod p) (t i) • aBar := by
      intro i
      dsimp only [boxSlotS, b]
      have hval : (∑ a, cα a • (cov.bS a : Lspace p G r)) = aBar := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using
          congrArg Subtype.val (cov.bS.sum_repr ⟨aBar, haBarS⟩)
      rw [show ZMod.castHom (dvd_pow_self p (by have := cov.hM2; omega)) (ZMod p) (t i) • aBar =
          ZMod.castHom (dvd_pow_self p (by have := cov.hM2; omega)) (ZMod p) (t i) •
            ∑ a, cα a • (cov.bS a : Lspace p G r) from congrArg _ hval.symm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [toAdd_ofAdd, map_mul, map_natCast, ZMod.natCast_zmod_val, mul_smul]
    have halign : ∀ (k' : Fin q) (hk' : 0 < k'.val), ¬ (p : ℤ) ∣ f k' →
        (∃ c' : ZMod p, ∀ w ∈ S, lamC (betaPlus p h3 r
          (boxSlotS cov hm_pos b ⟨⟨2 * k'.val, by omega⟩, by
            intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ - c' • aBar) w) = 0) ∧
        (∃ c' : ZMod p, ∀ w ∈ S, lamC (betaPlus p h3 r
          (boxSlotS cov hm_pos b ⟨⟨2 * k'.val + 1, by omega⟩, by
            intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ - c' • aBar) w) = 0) :=
      fun k' _ _ =>
        ⟨⟨_, fun w _ => by rw [hslot_b, sub_self, map_zero, LinearMap.zero_apply, map_zero]⟩,
         ⟨_, fun w _ => by rw [hslot_b, sub_self, map_zero, LinearMap.zero_apply, map_zero]⟩⟩
    obtain ⟨h0_rad, h1_rad⟩ := haBar_zero b hb1 halign k hk_pos hfk_nd
    have hdvd_of_rad : ∀ i : {i : Fin mW // i ≠ ⟨0, hm_pos⟩},
        (∀ w ∈ S, lamC (betaPlus p h3 r (boxSlotS cov hm_pos b i) w) = 0) →
        p ∣ (t i).val := fun i hi => by
      have h1 := hi bBar hbBarS
      rw [hslot_b i, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, mul_eq_zero] at h1
      exact (cast_zmod_p_eq_zero_iff_dvd (by have := cov.hM2; omega) (t i)).mp
        (h1.resolve_right hbBar_ne)
    exact ⟨hdvd_of_rad _ h0_rad, hdvd_of_rad _ h1_rad⟩
  have hbox_s4 := cost_four_row_s4_box hP h3 eD hsmith hq_pos hr hu he hpr1_n hdiv hs4
    yV α b₀ c hρ hbc_Q δ' δ'' hcardD' hcardD'' Q_target H_K hHK_tors c_y hQ_x (by
      dsimp only
      intro c_α hc_α k hk1 w
      by_cases hfk : (p : ℤ) ∣ f k
      · obtain ⟨m', hm'⟩ := hfk
        have hpow_p : ∀ e : ESub p h3 r, πQ (e ^ f k) ∈ Q_target := fun e =>
          ⟨πQ (e ^ m'), by
            rw [powMonoidHom_apply, ← map_pow πQ, hm']
            congr 1; rw [← zpow_natCast, ← zpow_mul, mul_comm]⟩
        exact ⟨hpow_p _, hpow_p _⟩
      · let qk : Fin q → ℤ := fun k' => diag k' / diag ⟨0, hq_pos⟩
        let cα1 : ZMod MV := - ∑ k' : Fin q, if k'.val = 0 then 0 else
          (qk k' : ZMod MV) *
            (toAdd c_y ⟨2 * k'.val, by omega⟩ * toAdd c_α ⟨2 * k'.val + 1, by omega⟩ -
             toAdd c_α ⟨2 * k'.val, by omega⟩ * toAdd c_y ⟨2 * k'.val + 1, by omega⟩)
        let t : {i : Fin mW // i ≠ ⟨0, hm_pos⟩} → ZMod (p ^ cov.M) := fun i =>
          if i.1.val = 1 then (cα1.val : ZMod (p ^ cov.M))
          else ((toAdd c_α i.1).val : ZMod (p ^ cov.M))
        have ht_val : ∀ i : {i : Fin mW // i ≠ ⟨0, hm_pos⟩},
            (t i).val = if i.1.val = 1 then cα1.val else (toAdd c_α i.1).val := fun i => by
          dsimp only [t]; split_ifs
          · exact ZMod.val_natCast_of_lt (lt_of_lt_of_le cα1.val_lt hMV_le)
          · exact ZMod.val_natCast_of_lt (lt_of_lt_of_le (toAdd c_α i.1).val_lt hMV_le)
        have hvec_eq : withFirst hm_pos yV
            (fun i => yV ^ (toAdd (lam1 i)).val * α ^ (t i).val) =
            fun i => (if i.val = 0 then yV else 1) *
              (if i.val = 0 then 1 else yV ^ (toAdd c_y i).val) *
              (if i.val = 1 then α ^ cα1.val
               else if 2 ≤ i.val then α ^ (toAdd c_α i).val else 1) := by
          funext i; unfold withFirst
          by_cases h0 : i = ⟨0, hm_pos⟩
          · subst h0; simp
          · have hi0 : i.val ≠ 0 := fun hv => h0 (Fin.ext hv)
            rw [dite_eq_right h0]; dsimp only; rw [ht_val ⟨i, h0⟩, ← hcy_pow i h0]
            by_cases h1 : i.val = 1
            · simp [h1]
            · have hge2 : 2 ≤ i.val := by omega
              simp [hi0, h1, hge2]
        have hcontr1 : sliceValueContrF h3 eD hr hq hq_pos W hpr1_n f yV 1
            (fun i => yV ^ (toAdd (lam1 i)).val * α ^ (t i).val) = 1 := by
          change sliceValueContrF h3 eD hr hq hq_pos W hpr1_n f yV (hSubToOmega p G r 1) _ = 1
          rw [sliceValueContrF_mk h3 eD hr hq hq_pos W hpr1_n f hdiv yV 1, hvec_eq]
          refine (QuotientGroup.eq_one_iff _).mpr ?_
          rw [hK_eq]
          exact Subgroup.mem_sup_left (by simpa only [map_one] using hc_α)
        obtain ⟨hd0, hd1⟩ := hQ_pair_aux t hcontr1 k (by omega) hfk
        have h2k_ne1 : (⟨2 * k.val, by omega⟩ : Fin mW).val ≠ 1 := by dsimp; omega
        have h2k1_ne1 : (⟨2 * k.val + 1, by omega⟩ : Fin mW).val ≠ 1 := by dsimp; omega
        have hd0' : p ∣ (toAdd c_α ⟨2 * k.val, by omega⟩).val := by
          have := ht_val ⟨⟨2 * k.val, by omega⟩, by
            intro h; have := congrArg Fin.val h; dsimp at this; omega⟩
          rw [ite_eq_right h2k_ne1] at this; rwa [← this]
        have hd1' : p ∣ (toAdd c_α ⟨2 * k.val + 1, by omega⟩).val := by
          have := ht_val ⟨⟨2 * k.val + 1, by omega⟩, by
            intro h; have := congrArg Fin.val h; dsimp at this; omega⟩
          rw [ite_eq_right h2k1_ne1] at this; rwa [← this]
        obtain ⟨m0, hm0⟩ := hd0'; obtain ⟨m1, hm1⟩ := hd1'
        have h2k_ge2 : 2 ≤ (⟨2 * k.val, by omega⟩ : Fin mW).val := by dsimp; omega
        have h2k1_ge2 : 2 ≤ (⟨2 * k.val + 1, by omega⟩ : Fin mW).val := by dsimp; omega
        have h2k_ne0 : (⟨2 * k.val, by omega⟩ : Fin mW).val ≠ 0 := by omega
        have h2k1_ne0 : (⟨2 * k.val + 1, by omega⟩ : Fin mW).val ≠ 0 := by omega
        have hπQy : ∀ v : V, πQ (pairPowE p h3 eD hr yV v) = 1 := fun v =>
          (QuotientGroup.eq_one_iff _).mpr
            (Subgroup.mem_sup_left (Subgroup.mem_sup_left ⟨v, rfl⟩))
        have hπQy' : ∀ v : V, πQ (pairPowE p h3 eD hr v yV) = 1 := fun v => by
          have hsk : pairPowE p h3 eD hr v yV = (pairPowE p h3 eD hr yV v)⁻¹ := by
            have h := pairPowE_self h3 eD hr (yV * v)
            rw [map_mul (pairPowE p h3 eD hr), MonoidHom.mul_apply, map_mul, map_mul,
              pairPowE_self, pairPowE_self, one_mul, mul_one] at h
            exact eq_inv_of_mul_eq_one_right h
          rw [hsk, map_inv, hπQy, inv_one]
        constructor
        · have harg0 : πQ (pairPowE p h3 eD hr (yV ^ (toAdd c_y ⟨2 * k.val, by omega⟩).val *
              α ^ (p * m0)) w ^ f k) =
              πQ ((pairPowE p h3 eD hr α w ^ m0) ^ f k) ^ p := by
            rw [map_mul (pairPowE p h3 eD hr), MonoidHom.mul_apply, mul_zpow, map_mul πQ,
              map_zpow πQ, map_pow (pairPowE p h3 eD hr) yV, MonoidHom.pow_apply, map_pow πQ,
              hπQy, one_pow, one_zpow, one_mul, ← map_pow πQ]
            congr 1
            rw [pow_mul, map_pow (pairPowE p h3 eD hr), MonoidHom.pow_apply,
              map_pow (pairPowE p h3 eD hr), MonoidHom.pow_apply,
              ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
              ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
            congr 1; ring
          exact ⟨πQ ((pairPowE p h3 eD hr α w ^ m0) ^ f k), by
            rw [powMonoidHom_apply, ← harg0]
            simp only [h2k_ne0, h2k_ne1, h2k_ge2, ↓reduceIte, one_mul, hm0]; rfl⟩
        · have harg1 : πQ (pairPowE p h3 eD hr w
              (yV ^ (toAdd c_y ⟨2 * k.val + 1, by omega⟩).val * α ^ (p * m1)) ^ f k) =
              πQ ((pairPowE p h3 eD hr w α ^ m1) ^ f k) ^ p := by
            rw [map_mul (pairPowE p h3 eD hr w), mul_zpow, map_mul πQ, map_zpow πQ,
              map_pow (pairPowE p h3 eD hr w) yV, map_pow πQ, hπQy', one_pow, one_zpow, one_mul,
              ← map_pow πQ]
            congr 1
            rw [pow_mul, map_pow (pairPowE p h3 eD hr w), map_pow (pairPowE p h3 eD hr w),
              ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
              ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
            congr 1; ring
          exact ⟨πQ ((pairPowE p h3 eD hr w α ^ m1) ^ f k), by
            rw [powMonoidHom_apply, ← harg1]
            simp only [h2k1_ne0, h2k1_ne1, h2k1_ge2, ↓reduceIte, one_mul, hm1]; rfl⟩)
  -- 3. Bridge `Row × Z2` to `BoxDomain cov` via `interm_s4_t4_bridge`!
  let := Classical.decEq (Pspace p h3 r)
  let q_loss := if betaPlus p h3 r (lspaceMk p r b₀) (lspaceMk p r c) = 0 then 0 else 1
  let C_box := Nat.card Q_target * Nat.card (JmodpJ h3 eD hr hpr1_n yV) *
    p ^ (δ' + 1 + q_loss + 3 * δ'')
  have hbox_B : Nat.card (BoxDomain cov mW hm_pos) ≤
      C_box * Nat.card {b : BoxDomain cov mW hm_pos //
        evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1} :=
    interm_s4_t4_bridge h3 eD hq_pos hr hpr1_n hdiv f cov lam1 α b₀ c hHS_eq hK_eq c_y hcy_pow
      C_box hbox_s4
  -- 4. Finish the arithmetic: `(p + 1) * C_box ≤ p^(dI S + 6) * |ContrF|`!
  have hql : q_loss ≤ 1 := by dsimp only [q_loss]; split_ifs <;> omega
  have hcoeff : (p + 1) * C_box ≤
      p ^ (dI p h3 r S + 6) * Nat.card (ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV) := by
    have hpos : 0 < p * p ^ δ'' := Nat.mul_pos hp.pos (pow_pos hp.pos _)
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    have hp1_le : p + 1 ≤ p ^ 2 := by
      rw [sq]; have h2 := hp.two_le
      exact le_trans (by omega : p + 1 ≤ 2 * p) (Nat.mul_le_mul_right p h2)
    have hpow_le : (p + 1) * p ^ (δ' + 1 + q_loss + 3 * δ'') ≤
        p ^ (dI p h3 r S + 6) * (p * p ^ δ'') := by
      have hexp : p ^ (2 + (δ' + 1 + q_loss + 3 * δ'')) ≤
          p ^ ((dI p h3 r S + 6) + (1 + δ'')) :=
        Nat.pow_le_pow_right hp.pos (by omega)
      calc (p + 1) * p ^ (δ' + 1 + q_loss + 3 * δ'')
          ≤ p ^ 2 * p ^ (δ' + 1 + q_loss + 3 * δ'') := Nat.mul_le_mul_right _ hp1_le
        _ = p ^ (2 + (δ' + 1 + q_loss + 3 * δ'')) := (pow_add _ _ _).symm
        _ ≤ p ^ ((dI p h3 r S + 6) + (1 + δ'')) := hexp
        _ = p ^ (dI p h3 r S + 6) * (p * p ^ δ'') := by rw [pow_add, pow_add, pow_add, pow_one]
    calc p * p ^ δ'' * ((p + 1) * C_box)
        = (p * Nat.card Q_target * Nat.card (JmodpJ h3 eD hr hpr1_n yV) * p ^ δ'') *
            ((p + 1) * p ^ (δ' + 1 + q_loss + 3 * δ'')) := by dsimp only [C_box]; ring
      _ = Nat.card (ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV) *
            ((p + 1) * p ^ (δ' + 1 + q_loss + 3 * δ'')) := by
          rw [hQ_card_rel, ← hcardD'', ← hcard_F_eq]
      _ ≤ Nat.card (ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV) *
            (p ^ (dI p h3 r S + 6) * (p * p ^ δ'')) := Nat.mul_le_mul_left _ hpow_le
      _ = p * p ^ δ'' * (p ^ (dI p h3 r S + 6) *
            Nat.card (ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV)) := by ring
  calc (p + 1) * Nat.card (BoxDomain cov mW hm_pos)
      ≤ (p + 1) * (C_box * Nat.card {b : BoxDomain cov mW hm_pos //
          evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1}) :=
        Nat.mul_le_mul_left _ hbox_B
    _ = ((p + 1) * C_box) * Nat.card {b : BoxDomain cov mW hm_pos //
          evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1} := by ring
    _ ≤ p ^ (dI p h3 r S + 6) * Nat.card (ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV) *
          Nat.card {b : BoxDomain cov mW hm_pos //
            evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1} :=
        Nat.mul_le_mul_right _ hcoeff

/-- **§27.3 (`s = 4, t = 4, 4 ≤ m`, divisible `x`-row):**
Dispatches via `dim4_t4_decomp_or_all_rho3`: the decomposable branch closes directly via
`fibreBoundWF_interm_s4_t4_decomp`; the no-decomposable branch combines
`contraction_corank_s4_t4_dichotomy` with `cost_four_row_s4_box` at `Q_target = pQ`. -/
theorem fibreBoundWF_interm_s4_t4 {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    {r : ℕ} (hr : 1 ≤ r) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u)
    (he : diag ⟨0, hq_pos⟩ = ((p ^ r : ℕ) : ℤ) * u)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i)
    (hm4 : 4 ≤ mI p h3 r) (hs4 : sI p G r = 4) (ht4 : tI p h3 r = 4) :
    FibreBoundWF G h3 W := by
  classical
  have hp : p.Prime := Fact.out
  let := commutatorQuotientCommGroup G
  rcases dim4_t4_decomp_or_all_rho3 (betaPlus p h3 r) (betaPlus_self p h3 r)
      (betaPlus_span_eq_top p h3 r) hs4 ht4 with hall_rho3 | ⟨b₀, c₀, hli, hβ0, hgood⟩
  swap
  · exact fibreBoundWF_interm_s4_t4_decomp hP h3 eD hsmith hq_pos hr hu he hpr1_n hdiv
      hm4 hs4 ht4 b₀ c₀ hli hβ0 hgood
  have hm_pos : 0 < mW := by omega
  have hper_g : ∀ y : G, lspaceMk p r (QuotientGroup.mk' (commutator G) y) ≠ 0 →
      (p + 1) * Nat.card G ^ (mW - 1) ≤
        p * Nat.card {z : HSub p G r × (Fin mW → G) //
          z.2 ⟨0, hm_pos⟩ = y ∧ W.eval h3 (z.1 : G) z.2 = 1} := by
    intro y hy
    let yV := QuotientGroup.mk' (commutator G) y
    have hρ : rhoI p h3 r (lspaceMk p r yV) = 3 := hall_rho3 (lspaceMk p r yV) hy
    obtain ⟨S, hS⟩ := Submodule.exists_isCompl (ZMod p ∙ lspaceMk p r yV)
    have hdimS : Module.finrank (ZMod p) S = 3 := by
      have h1 := Submodule.finrank_add_eq_of_isCompl hS
      rw [finrank_span_singleton hy] at h1
      change 1 + Module.finrank (ZMod p) S = sI p G r at h1; omega
    have hd3 : dI p h3 r S = 3 := dI_eq_three_of_all_rho3 h3 r hs4 hall_rho3 hy S hS
    let R := LinearMap.range (betaPlus p h3 r (lspaceMk p r yV))
    obtain ⟨R₁, hR₁⟩ := Submodule.exists_isCompl R
    have hdimR1 : Module.finrank (ZMod p) R₁ = 1 := by
      have hadd := Submodule.finrank_add_eq_of_isCompl hR₁
      change rhoI p h3 r (lspaceMk p r yV) + Module.finrank (ZMod p) R₁ = tI p h3 r at hadd
      omega
    let bR1 := (Module.finBasis (ZMod p) R₁).reindex (finCongr hdimR1)
    let lamC : Pspace p h3 r →ₗ[ZMod p] ZMod p :=
      (bR1.coord 0).comp (Submodule.projectionOnto R₁ R hR₁.symm)
    have hlamC_ne : lamC ≠ 0 := by
      intro h0
      have hv := congrArg (fun φ : Pspace p h3 r →ₗ[ZMod p] ZMod p => φ (bR1 0).1) h0
      dsimp only [lamC, LinearMap.comp_apply, LinearMap.zero_apply] at hv
      rw [Submodule.projectionOnto_apply_left hR₁.symm (bR1 0), bR1.coord_apply,
        bR1.repr_self] at hv
      simp at hv
    have hlamC_ker : ∀ z, lamC (betaPlus p h3 r (lspaceMk p r yV) z) = 0 := fun z => by
      dsimp only [lamC, LinearMap.comp_apply]
      rw [Submodule.projectionOnto_apply_right hR₁.symm ⟨_, ⟨z, rfl⟩⟩, map_zero]
    refine contraction_corank_s4_t4_dichotomy hP h3 eD hsmith hq_pos hr hu he hpr1_n hdiv
      hs4 ht4 hm4 y hy S hS hρ lamC hlamC_ne hlamC_ker fun cov lam1 _ hN _ hα => ?_
    obtain ⟨N, hN2, _, hcardF_N⟩ := hN
    obtain ⟨aBar, haBarS, ⟨bBar, hbBarS, hbBar_ne⟩, haBar_zero⟩ := hα
    exact interm_s4_t4_exc_box hP h3 eD hsmith hq_pos hr hu he hpr1_n hdiv hs4 ht4
      y hy S hS hdimS hρ hd3 lamC hlamC_ker cov lam1 N hN2 hcardF_N
      aBar haBarS bBar hbBarS hbBar_ne haBar_zero
  -- Sum `hper_g` over all `g : G` with `lspaceMk (mk g) ≠ 0`!
  let := Fintype.ofFinite G
  let := Fintype.ofFinite (Lspace p G r)
  let π : G →* Multiplicative (Lspace p G r) :=
    ((ModPVec.mkHom p _).comp (QuotientGroup.mk' (torsV p G r))).comp
      (QuotientGroup.mk' (commutator G))
  have hπ_surj : Function.Surjective π := fun z => by
    obtain ⟨v, hv⟩ := lspaceMk_surjective p r (toAdd z)
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
    exact ⟨g, toAdd.injective (by simpa [π, lspaceMk, ModPVec.mkHom] using hv)⟩
  have hcard_G : p ^ 4 * Nat.card π.ker = Nat.card G := by
    have hq_card : Nat.card (G ⧸ π.ker) = p ^ 4 := by
      calc Nat.card (G ⧸ π.ker)
          = Nat.card (Multiplicative (Lspace p G r)) :=
            Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hπ_surj).toEquiv
        _ = Nat.card (Lspace p G r) := Nat.card_congr Multiplicative.toAdd
        _ = p ^ 4 := by rw [card_Lspace, hs4]
    rw [← hq_card, ← Subgroup.index_eq_card]
    exact Subgroup.index_mul_card π.ker
  let GoodG : Finset G := Finset.univ.filter fun g : G =>
    lspaceMk p r (QuotientGroup.mk' (commutator G) g) ≠ 0
  have hcard_GoodG : GoodG.card = (p ^ 4 - 1) * Nat.card π.ker := by
    have hcompl : (Finset.univ.filter fun g : G =>
        lspaceMk p r (QuotientGroup.mk' (commutator G) g) = 0).card = Nat.card π.ker := by
      have hiff : ∀ g : G, lspaceMk p r (QuotientGroup.mk' (commutator G) g) = 0 ↔
          g ∈ π.ker := fun g => by
        rw [MonoidHom.mem_ker]
        exact ⟨fun h => toAdd.injective (by simpa [π, lspaceMk, ModPVec.mkHom] using h),
          fun h => by simpa [π, lspaceMk, ModPVec.mkHom] using congrArg toAdd h⟩
      rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquivRight hiff)
    have htot : (Finset.univ.filter fun g : G =>
        lspaceMk p r (QuotientGroup.mk' (commutator G) g) = 0).card + GoodG.card =
        (Finset.univ : Finset G).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext g
        simp only [GoodG, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact em _
      · rw [Finset.disjoint_left]; intro g hg1 hg2
        exact (Finset.mem_filter.mp hg2).2 (Finset.mem_filter.mp hg1).2
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, ← hcard_G, hcompl] at htot
    have h1 : 1 ≤ p ^ 4 := one_le_pow₀ hp.pos
    have hmul : (p ^ 4 - 1) * Nat.card π.ker + Nat.card π.ker = p ^ 4 * Nat.card π.ker := by
      have := Nat.sub_add_cancel h1
      calc (p ^ 4 - 1) * Nat.card π.ker + Nat.card π.ker
          = (p ^ 4 - 1 + 1) * Nat.card π.ker := by ring
        _ = p ^ 4 * Nat.card π.ker := by rw [this]
    omega
  have hsum_le : ∑ g ∈ GoodG, (p + 1) * Nat.card G ^ (mW - 1) ≤
      ∑ g ∈ GoodG, p * Nat.card {z : HSub p G r × (Fin mW → G) //
        z.2 ⟨0, hm_pos⟩ = g ∧ W.eval h3 (z.1 : G) z.2 = 1} :=
    Finset.sum_le_sum fun g hg => hper_g g (Finset.mem_filter.mp hg).2
  rw [Finset.sum_const, smul_eq_mul, hcard_GoodG, ← Finset.mul_sum] at hsum_le
  have hsum_N : (∑ g ∈ GoodG, Nat.card {z : HSub p G r × (Fin mW → G) //
        z.2 ⟨0, hm_pos⟩ = g ∧ W.eval h3 (z.1 : G) z.2 = 1}) ≤
      Nat.card {z : G × (Fin mW → G) // W.eval h3 z.1 z.2 = 1} := by
    have hsub := Finset.sum_le_univ_sum_of_nonneg (s := GoodG)
      (f := fun g : G => Nat.card {z : HSub p G r × (Fin mW → G) //
        z.2 ⟨0, hm_pos⟩ = g ∧ W.eval h3 (z.1 : G) z.2 = 1}) (fun _ => Nat.zero_le _)
    refine hsub.trans ?_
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
      rcases Prod.mk.inj (congrArg Subtype.val h) with ⟨h11, h12⟩
      exact Subtype.ext (Prod.ext (Subtype.ext h11) h12)
  have hp5 : p ^ 5 ≤ (p ^ 4 - 1) * (p + 1) := by
    have h1 : 1 ≤ p ^ 4 := one_le_pow₀ hp.pos
    zify [h1]
    have hp2' : (2 : ℤ) ≤ p := Int.ofNat_le.mpr hp.two_le
    nlinarith [sq_nonneg ((p : ℤ) - 2)]
  refine Nat.le_of_mul_le_mul_left ?_ hp.pos
  calc p * Nat.card G ^ mW
      = p * (Nat.card G * Nat.card G ^ (mW - 1)) := by
        rw [← pow_succ', Nat.sub_add_cancel hm_pos]
    _ = p ^ 5 * Nat.card π.ker * Nat.card G ^ (mW - 1) := by
        rw [← hcard_G]; ring
    _ ≤ (p ^ 4 - 1) * (p + 1) * Nat.card π.ker * Nat.card G ^ (mW - 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp5)
    _ = (p ^ 4 - 1) * Nat.card π.ker * ((p + 1) * Nat.card G ^ (mW - 1)) := by ring
    _ ≤ p * ∑ g ∈ GoodG, Nat.card {z : HSub p G r × (Fin mW → G) //
          z.2 ⟨0, hm_pos⟩ = g ∧ W.eval h3 (z.1 : G) z.2 = 1} := hsum_le
    _ ≤ p * Nat.card {z : G × (Fin mW → G) // W.eval h3 z.1 z.2 = 1} :=
        Nat.mul_le_mul_left _ hsum_N

end AmitClass3Rank2
