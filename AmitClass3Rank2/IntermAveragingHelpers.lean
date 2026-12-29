/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.IntermAveragingCore

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Branch 3, appendix §27.4 helpers: binary `3 × 3` rank bounds and dual-subspace bases

Pure finite-field linear algebra helpers shared by the three- and four-forms averaging proofs:

1. `dot3`, `det3`, `alt3`, `zmod2_*`: explicit `𝔽₂³` vector/determinant/alternating primitives.
2. `det3_ne_zero_linearIndependent`, `alt3_low_rank_card_le_two`, `card_det3_alt3_ge_two`,
   `alt3_det_zero_all_eq_alt`: determinant and rank counting for `C + alt3 z` over `𝔽₂`.
3. `two_var_row_counts_zmod2`, `two_var_row_u_score_zmod2`, `exists_basis_two_alt_dim3_zmod2`:
   two-variable row-rank scoring and canonical basis for 2-dimensional alternating spaces on `𝔽₂³`.
4. `finrank_span_covec_eq_coords`, `exists_dual_subspace_compl_basis`:
   coordinate-space rank preservation and dual-subspace basis completion.
-/

public section

namespace AmitClass3Rank2

open scoped BigOperators

/-! ### Auxiliary `ZMod 2` `3 × 3` matrix lemmas (for `t = 4, s = 5, p = 2`) -/

@[expose] def dot3 (a v : Fin 3 → ZMod 2) : ZMod 2 :=
  a 0 * v 0 + a 1 * v 1 + a 2 * v 2

@[expose] def det3 (M : Fin 3 → Fin 3 → ZMod 2) : ZMod 2 :=
  M 0 0 * (M 1 1 * M 2 2 + M 1 2 * M 2 1) +
  M 0 1 * (M 1 0 * M 2 2 + M 1 2 * M 2 0) +
  M 0 2 * (M 1 0 * M 2 1 + M 1 1 * M 2 0)

@[expose] def alt3 (z : Fin 3 → ZMod 2) : Fin 3 → Fin 3 → ZMod 2 :=
  ![![0, z 2, z 1], ![z 2, 0, z 0], ![z 1, z 0, 0]]

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

theorem zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rfl

theorem zmod2_neg_eq (a : ZMod 2) : -a = a := by
  fin_cases a <;> rfl

theorem zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl ha
  · rfl

theorem det3_ne_zero_linearIndependent (M : Fin 3 → Fin 3 → ZMod 2)
    (hdet : det3 M ≠ 0) : LinearIndependent (ZMod 2) M := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 : g 0 * M 0 0 + g 1 * M 1 0 + g 2 * M 2 0 = 0 := by
    have := congrFun hg 0; simpa [Fin.sum_univ_three] using this
  have h1 : g 0 * M 0 1 + g 1 * M 1 1 + g 2 * M 2 1 = 0 := by
    have := congrFun hg 1; simpa [Fin.sum_univ_three] using this
  have h2 : g 0 * M 0 2 + g 1 * M 1 2 + g 2 * M 2 2 = 0 := by
    have := congrFun hg 2; simpa [Fin.sum_univ_three] using this
  have htwo : (2 : ZMod 2) = 0 := rfl
  have hg0 : g 0 * det3 M = 0 := by
    have hc : g 0 * det3 M =
        (M 1 1 * M 2 2 + M 1 2 * M 2 1) * (g 0 * M 0 0 + g 1 * M 1 0 + g 2 * M 2 0) +
        (M 1 0 * M 2 2 + M 1 2 * M 2 0) * (g 0 * M 0 1 + g 1 * M 1 1 + g 2 * M 2 1) +
        (M 1 0 * M 2 1 + M 1 1 * M 2 0) * (g 0 * M 0 2 + g 1 * M 1 2 + g 2 * M 2 2) := by
      dsimp only [det3]; ring_nf; simp [htwo]
    rw [hc, h0, h1, h2]; ring
  have hg1 : g 1 * det3 M = 0 := by
    have hc : g 1 * det3 M =
        (M 0 1 * M 2 2 + M 0 2 * M 2 1) * (g 0 * M 0 0 + g 1 * M 1 0 + g 2 * M 2 0) +
        (M 0 0 * M 2 2 + M 0 2 * M 2 0) * (g 0 * M 0 1 + g 1 * M 1 1 + g 2 * M 2 1) +
        (M 0 0 * M 2 1 + M 0 1 * M 2 0) * (g 0 * M 0 2 + g 1 * M 1 2 + g 2 * M 2 2) := by
      dsimp only [det3]; ring_nf; simp [htwo]
    rw [hc, h0, h1, h2]; ring
  have hg2 : g 2 * det3 M = 0 := by
    have hc : g 2 * det3 M =
        (M 0 1 * M 1 2 + M 0 2 * M 1 1) * (g 0 * M 0 0 + g 1 * M 1 0 + g 2 * M 2 0) +
        (M 0 0 * M 1 2 + M 0 2 * M 1 0) * (g 0 * M 0 1 + g 1 * M 1 1 + g 2 * M 2 1) +
        (M 0 0 * M 1 1 + M 0 1 * M 1 0) * (g 0 * M 0 2 + g 1 * M 1 2 + g 2 * M 2 2) := by
      dsimp only [det3]; ring_nf; simp [htwo]
    rw [hc, h0, h1, h2]; ring
  intro i
  fin_cases i
  · exact (mul_eq_zero.mp hg0).resolve_right hdet
  · exact (mul_eq_zero.mp hg1).resolve_right hdet
  · exact (mul_eq_zero.mp hg2).resolve_right hdet

theorem finrank_span_le_one_outer (M : Fin 3 → Fin 3 → ZMod 2)
    (hrk : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range M)) ≤ 1) :
    ∃ r c : Fin 3 → ZMod 2, ∀ i j, M i j = r i * c j := by
  let S := Submodule.span (ZMod 2) (Set.range M)
  by_cases h0 : Module.finrank (ZMod 2) S = 0
  · refine ⟨0, 0, fun i j => ?_⟩
    have hbot : S = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hm : M i ∈ (⊥ : Submodule (ZMod 2) _) := hbot ▸ Submodule.subset_span ⟨i, rfl⟩
    have hMi : M i = 0 := (Submodule.mem_bot _).mp hm
    simp [hMi]
  · have h1 : Module.finrank (ZMod 2) S = 1 := by dsimp only [S] at h0 ⊢; omega
    have hne : S ≠ ⊥ := fun hb => h0 (by rw [hb, finrank_bot])
    obtain ⟨c, hcS, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have heq : (ZMod 2 ∙ c) = S :=
      Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hcS)
        (by rw [finrank_span_singleton hc0, h1])
    have hmem : ∀ i : Fin 3, ∃ t : ZMod 2, t • c = M i := fun i =>
      Submodule.mem_span_singleton.mp (heq.symm ▸ Submodule.subset_span ⟨i, rfl⟩)
    choose r hr using hmem
    exact ⟨r, c, fun i j => by have := congrFun (hr i) j; simpa using this.symm⟩

theorem dot3_mul_eq_zero (a b : Fin 3 → ZMod 2)
    (h : ∀ v : Fin 3 → ZMod 2, dot3 a v * dot3 b v = 0) : a = 0 ∨ b = 0 := by
  by_contra hboth
  push Not at hboth
  obtain ⟨ha, hb⟩ := hboth
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, a i ≠ 0 := by
    by_contra hall; push Not at hall; exact ha (funext hall)
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, b j ≠ 0 := by
    by_contra hall; push Not at hall; exact hb (funext hall)
  have hdot_single : ∀ (u : Fin 3 → ZMod 2) (k : Fin 3), dot3 u (Pi.single k 1) = u k := by
    intro u k; fin_cases k <;> simp [dot3]
  by_cases haj : a j ≠ 0
  · have := h (Pi.single j 1)
    rw [hdot_single, hdot_single] at this
    exact mul_ne_zero haj hj this
  · by_cases hbi : b i ≠ 0
    · have := h (Pi.single i 1)
      rw [hdot_single, hdot_single] at this
      exact mul_ne_zero hi hbi this
    · push Not at haj hbi
      have hdot_add : ∀ u : Fin 3 → ZMod 2,
          dot3 u (Pi.single i 1 + Pi.single j 1) = u i + u j := fun u => by
        have hlin : dot3 u (Pi.single i 1 + Pi.single j 1) =
            dot3 u (Pi.single i 1) + dot3 u (Pi.single j 1) := by
          simp only [dot3, Pi.add_apply]; ring
        rw [hlin, hdot_single, hdot_single]
      have := h (Pi.single i 1 + Pi.single j 1)
      rw [hdot_add, hdot_add, haj, hbi, add_zero, zero_add] at this
      exact mul_ne_zero hi hj this

theorem dot3_ker_subset_union (a b c : Fin 3 → ZMod 2)
    (h : ∀ v : Fin 3 → ZMod 2, dot3 a v = 0 → dot3 b v * dot3 c v = 0) :
    a = 0 ∨ b = 0 ∨ c = 0 ∨ b = a ∨ c = a := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨ha, hb, hc, hba, hca⟩ := hnot
  let mkL : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2 := fun u =>
    { toFun := dot3 u
      map_add' := fun x y => by simp only [dot3, Pi.add_apply]; ring
      map_smul' := fun r x => by
        simp only [dot3, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hmk_ne : ∀ u : Fin 3 → ZMod 2, u ≠ 0 → mkL u ≠ 0 := fun u hu h0 => by
    apply hu; funext k
    have := LinearMap.congr_fun h0 (Pi.single k 1)
    fin_cases k <;> simpa [mkL, dot3] using this
  have hker_dim2 : ∀ u : Fin 3 → ZMod 2, u ≠ 0 →
      Module.finrank (ZMod 2) (LinearMap.ker (mkL u)) = 2 := fun u hu => by
    have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker (mkL u))
    rw [LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange (mkL u)),
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Module.finrank_self, smul_eq_mul, mul_one] at h1
    have hrg : Module.finrank (ZMod 2) (LinearMap.range (mkL u)) = 1 := by
      have hle : Module.finrank (ZMod 2) (LinearMap.range (mkL u)) ≤ 1 :=
        (Submodule.finrank_le _).trans (by simp)
      have hpos : 0 < Module.finrank (ZMod 2) (LinearMap.range (mkL u)) := by
        by_contra h0; push Not at h0
        have hbot : LinearMap.range (mkL u) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
        apply hmk_ne u hu; refine LinearMap.ext fun v =>
          (Submodule.mem_bot _).mp (hbot ▸ LinearMap.mem_range_self _ v)
      omega
    omega
  have hker_inf_dim : ∀ u : Fin 3 → ZMod 2, u ≠ 0 → u ≠ a →
      Module.finrank (ZMod 2) ↥(LinearMap.ker (mkL a) ⊓ LinearMap.ker (mkL u)) = 1 := by
    intro u hu hua
    have hneq : LinearMap.ker (mkL a) ≠ LinearMap.ker (mkL u) := by
      intro heq
      have hsub : LinearMap.ker (mkL a) ≤ LinearMap.ker (mkL u) := le_of_eq heq
      obtain ⟨v₀, hv₀⟩ : ∃ v₀, dot3 a v₀ ≠ 0 := by
        by_contra hall; push Not at hall
        exact hmk_ne a ha (LinearMap.ext hall)
      have hv01 : dot3 a v₀ = 1 := zmod2_eq_one_of_ne_zero hv₀
      have hu0 : dot3 u v₀ ≠ 0 := by
        intro h0
        apply hmk_ne u hu; refine LinearMap.ext fun v => ?_
        have hdiff : v - dot3 a v • v₀ ∈ LinearMap.ker (mkL a) := by
          change dot3 a (v - dot3 a v • v₀) = 0
          have hlin : dot3 a (v - dot3 a v • v₀) = dot3 a v - dot3 a v * dot3 a v₀ := by
            simp only [dot3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [hlin, hv01, mul_one, sub_self]
        have hu' := LinearMap.mem_ker.mp (hsub hdiff)
        change dot3 u (v - dot3 a v • v₀) = 0 at hu'
        have hlin : dot3 u (v - dot3 a v • v₀) = dot3 u v - dot3 a v * dot3 u v₀ := by
          simp only [dot3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hlin, h0, mul_zero, sub_zero] at hu'; exact hu'
      have hu01 : dot3 u v₀ = 1 := zmod2_eq_one_of_ne_zero hu0
      apply hua; funext k
      have hdiff : Pi.single k 1 - dot3 a (Pi.single k 1) • v₀ ∈ LinearMap.ker (mkL a) := by
        change dot3 a (Pi.single k 1 - dot3 a (Pi.single k 1) • v₀) = 0
        have hlin : dot3 a (Pi.single k 1 - dot3 a (Pi.single k 1) • v₀) =
            dot3 a (Pi.single k 1) - dot3 a (Pi.single k 1) * dot3 a v₀ := by
          simp only [dot3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hlin, hv01, mul_one, sub_self]
      have hu' := LinearMap.mem_ker.mp (hsub hdiff)
      change dot3 u (Pi.single k 1 - dot3 a (Pi.single k 1) • v₀) = 0 at hu'
      have hlin : dot3 u (Pi.single k 1 - dot3 a (Pi.single k 1) • v₀) =
          dot3 u (Pi.single k 1) - dot3 a (Pi.single k 1) * dot3 u v₀ := by
        simp only [dot3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hlin, hu01, mul_one, sub_eq_zero] at hu'
      fin_cases k <;> simpa [dot3] using hu'
    have hsup : LinearMap.ker (mkL a) ⊔ LinearMap.ker (mkL u) = ⊤ := by
      have hlt : LinearMap.ker (mkL a) < LinearMap.ker (mkL a) ⊔ LinearMap.ker (mkL u) := by
        refine lt_of_le_of_ne le_sup_left fun heq => hneq ?_
        have hle : LinearMap.ker (mkL u) ≤ LinearMap.ker (mkL a) :=
          le_sup_right.trans (le_of_eq heq.symm)
        exact (Submodule.eq_of_le_of_finrank_eq hle
          (by rw [hker_dim2 u hu, hker_dim2 a ha])).symm
      have hgt := Submodule.finrank_lt_finrank_of_lt hlt
      rw [hker_dim2 a ha] at hgt
      have hdim3 : Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 := by
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          Module.finrank_self, smul_eq_mul, mul_one]
      have hle3 : Module.finrank (ZMod 2)
          ↥(LinearMap.ker (mkL a) ⊔ LinearMap.ker (mkL u)) ≤ 3 :=
        (Submodule.finrank_le _).trans (le_of_eq hdim3)
      exact Submodule.eq_top_of_finrank_eq (by omega)
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.ker (mkL a)) (LinearMap.ker (mkL u))
    rw [hsup, finrank_top, hker_dim2 a ha, hker_dim2 u hu] at hsum
    have hdim3 : Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Module.finrank_self, smul_eq_mul, mul_one]
    omega
  let Fa := Finset.univ.filter fun v : Fin 3 → ZMod 2 => dot3 a v = 0
  let Fab := Finset.univ.filter fun v : Fin 3 → ZMod 2 => dot3 a v = 0 ∧ dot3 b v = 0
  let Fac := Finset.univ.filter fun v : Fin 3 → ZMod 2 => dot3 a v = 0 ∧ dot3 c v = 0
  have hFa : Fa.card = 4 := by
    have hEq : Fa.card = Nat.card (LinearMap.ker (mkL a)) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext v; simp [Fa, mkL]
    rw [hEq, natCard_eq_pow_finrank (p := 2), hker_dim2 a ha]; norm_num
  have hFab : Fab.card = 2 := by
    have hEq : Fab.card =
        Nat.card ↥(LinearMap.ker (mkL a) ⊓ LinearMap.ker (mkL b)) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext v; simp [Fab, mkL]
    rw [hEq, natCard_eq_pow_finrank (p := 2), hker_inf_dim b hb hba]; rfl
  have hFac : Fac.card = 2 := by
    have hEq : Fac.card =
        Nat.card ↥(LinearMap.ker (mkL a) ⊓ LinearMap.ker (mkL c)) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext v; simp [Fac, mkL]
    rw [hEq, natCard_eq_pow_finrank (p := 2), hker_inf_dim c hc hca]; rfl
  have h0in : (0 : Fin 3 → ZMod 2) ∈ Fab ∩ Fac :=
    Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [dot3], by simp [dot3]⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [dot3], by simp [dot3]⟩⟩
  have hinter : 1 ≤ (Fab ∩ Fac).card := Finset.one_le_card.mpr ⟨0, h0in⟩
  have hunion : (Fab ∪ Fac).card ≤ 3 := by
    have := Finset.card_union_add_card_inter Fab Fac; omega
  have hsub : Fa ⊆ Fab ∪ Fac := by
    intro v hv
    have hav : dot3 a v = 0 := (Finset.mem_filter.mp hv).2
    rcases mul_eq_zero.mp (h v hav) with hbv | hcv
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hav, hbv⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hav, hcv⟩)
  have := Finset.card_le_card hsub
  omega

theorem outer_eq_or_transpose_of_quad_eq (r₁ c₁ r₂ c₂ : Fin 3 → ZMod 2)
    (h : ∀ v : Fin 3 → ZMod 2, dot3 r₁ v * dot3 c₁ v = dot3 r₂ v * dot3 c₂ v) :
    (∀ i j, r₁ i * c₁ j = r₂ i * c₂ j) ∨ (∀ i j, r₁ i * c₁ j = r₂ j * c₂ i) := by
  by_cases h10 : r₁ = 0 ∨ c₁ = 0
  · have h20 : r₂ = 0 ∨ c₂ = 0 := dot3_mul_eq_zero r₂ c₂ fun v => by
      rw [← h v]; rcases h10 with rfl | rfl <;> simp [dot3]
    left; intro i j
    rcases h10 with rfl | rfl <;> rcases h20 with rfl | rfl <;> simp
  · push Not at h10
    obtain ⟨hr1, hc1⟩ := h10
    have h20 : r₂ ≠ 0 ∧ c₂ ≠ 0 := by
      constructor <;> intro h0
      · rcases dot3_mul_eq_zero r₁ c₁ (fun v => by rw [h v, h0]; simp [dot3]) with h' | h'
        · exact hr1 h'
        · exact hc1 h'
      · rcases dot3_mul_eq_zero r₁ c₁ (fun v => by rw [h v, h0]; simp [dot3]) with h' | h'
        · exact hr1 h'
        · exact hc1 h'
    have hker : ∀ v, dot3 r₁ v = 0 → dot3 r₂ v * dot3 c₂ v = 0 := fun v hv => by
      rw [← h v, hv, zero_mul]
    rcases dot3_ker_subset_union r₁ r₂ c₂ hker with h0 | h0 | h0 | hr2 | hc2
    · exact absurd h0 hr1
    · exact absurd h0 h20.1
    · exact absurd h0 h20.2
    · left
      have hdiff : ∀ v, dot3 r₁ v * dot3 (c₁ + c₂) v = 0 := fun v => by
        have hlin : dot3 (c₁ + c₂) v = dot3 c₁ v + dot3 c₂ v := by
          simp only [dot3, Pi.add_apply]; ring
        rw [hlin, mul_add, h v, hr2, zmod2_add_self]
      have hc_eq : c₁ + c₂ = 0 := (dot3_mul_eq_zero r₁ (c₁ + c₂) hdiff).resolve_left hr1
      have hc12 : c₁ = c₂ := funext fun j => zmod2_eq_of_add_eq_zero (congrFun hc_eq j)
      rw [hr2, hc12]; intro _ _; rfl
    · right
      have hdiff : ∀ v, dot3 r₁ v * dot3 (c₁ + r₂) v = 0 := fun v => by
        have hlin : dot3 (c₁ + r₂) v = dot3 c₁ v + dot3 r₂ v := by
          simp only [dot3, Pi.add_apply]; ring
        rw [hlin, mul_add, mul_comm (dot3 r₁ v) (dot3 r₂ v), ← hc2, ← h v, hc2, zmod2_add_self]
      have hcr : c₁ + r₂ = 0 := (dot3_mul_eq_zero r₁ (c₁ + r₂) hdiff).resolve_left hr1
      have hcr' : c₁ = r₂ := funext fun j => zmod2_eq_of_add_eq_zero (congrFun hcr j)
      rw [hc2, hcr']; intro _ _; exact mul_comm _ _

theorem alt3_low_rank_card_le_two (C : Fin 3 → Fin 3 → ZMod 2) :
    let M : (Fin 3 → ZMod 2) → Fin 3 → Fin 3 → ZMod 2 := fun z i j => C i j + alt3 z i j
    (Finset.univ.filter fun z : Fin 3 → ZMod 2 =>
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (M z))) ≤ 1).card ≤ 2 := by
  classical
  intro M
  let S := Finset.univ.filter fun z : Fin 3 → ZMod 2 =>
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (M z))) ≤ 1
  by_cases hemp : S = ∅
  · change S.card ≤ 2; rw [hemp]; simp
  · obtain ⟨z₀, hz₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have hM_inj : Function.Injective M := by
      intro z₁ z₂ heq
      have h0 : ∀ i j, alt3 z₁ i j = alt3 z₂ i j := fun i j => by
        have hij : C i j + alt3 z₁ i j = C i j + alt3 z₂ i j := congrFun (congrFun heq i) j
        exact add_left_cancel hij
      funext k; fin_cases k
      · exact h0 1 2
      · exact h0 0 2
      · exact h0 0 1
    have hquad : ∀ z v : Fin 3 → ZMod 2,
        (∑ i : Fin 3, ∑ j : Fin 3, v i * M z i j * v j) =
        (∑ i : Fin 3, ∑ j : Fin 3, v i * C i j * v j) := fun z v => by
      simp only [M, Fin.sum_univ_three, alt3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      have h2 : (2 : ZMod 2) = 0 := rfl
      have hlin : (v 0 * (C 0 0 + 0) * v 0 + v 0 * (C 0 1 + z 2) * v 1 +
            v 0 * (C 0 2 + z 1) * v 2) +
          (v 1 * (C 1 0 + z 2) * v 0 + v 1 * (C 1 1 + 0) * v 1 +
            v 1 * (C 1 2 + z 0) * v 2) +
          (v 2 * (C 2 0 + z 1) * v 0 + v 2 * (C 2 1 + z 0) * v 1 +
            v 2 * (C 2 2 + 0) * v 2) =
          (v 0 * C 0 0 * v 0 + v 0 * C 0 1 * v 1 + v 0 * C 0 2 * v 2) +
          (v 1 * C 1 0 * v 0 + v 1 * C 1 1 * v 1 + v 1 * C 1 2 * v 2) +
          (v 2 * C 2 0 * v 0 + v 2 * C 2 1 * v 1 + v 2 * C 2 2 * v 2) +
          (2 : ZMod 2) * (v 0 * v 1 * z 2 + v 0 * v 2 * z 1 + v 1 * v 2 * z 0) := by ring
      rw [hlin, h2, zero_mul, add_zero]
    obtain ⟨r₀, c₀, hM0⟩ := finrank_span_le_one_outer (M z₀) (Finset.mem_filter.mp hz₀).2
    let M0T : Fin 3 → Fin 3 → ZMod 2 := fun i j => M z₀ j i
    have hsub : S.image M ⊆ {M z₀, M0T} := by
      intro A hA
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨r, c, hMz⟩ := finrank_span_le_one_outer (M z) (Finset.mem_filter.mp hz).2
      have hq : ∀ v : Fin 3 → ZMod 2, dot3 r v * dot3 c v = dot3 r₀ v * dot3 c₀ v := fun v => by
        have h1 : dot3 r v * dot3 c v = ∑ i : Fin 3, ∑ j : Fin 3, v i * M z i j * v j := by
          simp only [dot3, Fin.sum_univ_three, hMz]; ring
        have h2 : dot3 r₀ v * dot3 c₀ v = ∑ i : Fin 3, ∑ j : Fin 3, v i * M z₀ i j * v j := by
          simp only [dot3, Fin.sum_univ_three, hM0]; ring
        rw [h1, h2, hquad z v, hquad z₀ v]
      rcases outer_eq_or_transpose_of_quad_eq r c r₀ c₀ hq with heq | htr
      · exact Finset.mem_insert_self _ _ |> fun h => by
          have : M z = M z₀ := funext fun i => funext fun j => by rw [hMz, hM0, heq]
          rwa [this]
      · refine Finset.mem_insert_of_mem (Finset.mem_singleton.mpr ?_)
        exact funext fun i => funext fun j => by dsimp only [M0T]; rw [hMz, hM0, htr]
    calc S.card = (S.image M).card := (Finset.card_image_of_injective S hM_inj).symm
      _ ≤ ({M z₀, M0T} : Finset _).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two

theorem sum_fin3_zmod2 {α : Type*} [AddCommMonoid α] (f : (Fin 3 → ZMod 2) → α) :
    ∑ z : Fin 3 → ZMod 2, f z =
      f ![0, 0, 0] + f ![0, 0, 1] + f ![0, 1, 0] + f ![0, 1, 1] +
      f ![1, 0, 0] + f ![1, 0, 1] + f ![1, 1, 0] + f ![1, 1, 1] := by
  let e : (ZMod 2 × ZMod 2 × ZMod 2) ≃ (Fin 3 → ZMod 2) :=
    { toFun := fun t => ![t.1, t.2.1, t.2.2]
      invFun := fun z => (z 0, z 1, z 2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun z => funext fun i => by fin_cases i <;> rfl }
  have hsum2 : ∀ g : ZMod 2 → α, ∑ x : ZMod 2, g x = g 0 + g 1 := fun g => Fin.sum_univ_two g
  rw [← Fintype.sum_equiv e (fun t => f (e t)) f fun _ => rfl]
  simp only [Fintype.sum_prod_type, hsum2, e, Equiv.coe_fn_mk]
  abel

theorem sum_det3_alt3_eq_zero (C : Fin 3 → Fin 3 → ZMod 2) :
    ∑ z : Fin 3 → ZMod 2, det3 (fun i j => C i j + alt3 z i j) = 0 := by
  rw [sum_fin3_zmod2]
  simp only [det3, alt3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h2 : (2 : ZMod 2) = 0 := rfl
  have h4 : (4 : ZMod 2) = 0 := rfl
  have h8 : (8 : ZMod 2) = 0 := rfl
  ring_nf
  simp [h2, h4, h8]

theorem card_det3_alt3_ge_two (C : Fin 3 → Fin 3 → ZMod 2)
    (hex : ∃ z : Fin 3 → ZMod 2, det3 (fun i j => C i j + alt3 z i j) ≠ 0) :
    2 ≤ (Finset.univ.filter fun z : Fin 3 → ZMod 2 =>
      det3 (fun i j => C i j + alt3 z i j) ≠ 0).card := by
  classical
  let f : (Fin 3 → ZMod 2) → ZMod 2 := fun z => det3 (fun i j => C i j + alt3 z i j)
  let S := Finset.univ.filter fun z : Fin 3 → ZMod 2 => f z ≠ 0
  obtain ⟨z₀, hz₀⟩ := hex
  have hpos : 1 ≤ S.card :=
    Finset.one_le_card.mpr ⟨z₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz₀⟩⟩
  by_contra hlt
  have hcard1 : S.card = 1 := by dsimp only [S, f] at hpos ⊢; omega
  obtain ⟨z₁, hz₁⟩ := Finset.card_eq_one.mp hcard1
  have hsum : ∑ z : Fin 3 → ZMod 2, f z = f z₁ := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z => f z ≠ 0)]
    have hzero : ∑ z ∈ Finset.univ.filter (fun z => ¬ f z ≠ 0), f z = 0 :=
      Finset.sum_eq_zero fun z hz => not_not.mp (Finset.mem_filter.mp hz).2
    rw [hzero, add_zero]
    change ∑ z ∈ S, f z = f z₁
    rw [hz₁, Finset.sum_singleton]
  have hz1_mem : z₁ ∈ S := by rw [hz₁]; exact Finset.mem_singleton_self z₁
  exact (Finset.mem_filter.mp hz1_mem).2 (hsum.symm.trans (sum_det3_alt3_eq_zero C))

theorem alt3_det_zero_all_eq_alt (C : Fin 3 → Fin 3 → ZMod 2)
    (h0 : ∀ z : Fin 3 → ZMod 2, det3 (fun i j => C i j + alt3 z i j) = 0) :
    ∃ z₀ : Fin 3 → ZMod 2, ∀ i j, C i j = alt3 z₀ i j := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  have h4 : (4 : ZMod 2) = 0 := rfl
  have h000 := h0 ![0, 0, 0]; have h100 := h0 ![1, 0, 0]
  have h010 := h0 ![0, 1, 0]; have h001 := h0 ![0, 0, 1]
  have h110 := h0 ![1, 1, 0]; have h101 := h0 ![1, 0, 1]
  have h011 := h0 ![0, 1, 1]
  simp only [det3, alt3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_zero]
    at h000 h100 h010 h001 h110 h101 h011
  have hsym01 : C 0 1 + C 1 0 = 0 := by
    calc C 0 1 + C 1 0
        = (C 0 0 * (C 1 1 * C 2 2 + C 1 2 * C 2 1) +
            C 0 1 * (C 1 0 * C 2 2 + C 1 2 * C 2 0) + C 0 2 * (C 1 0 * C 2 1 + C 1 1 * C 2 0)) +
          (C 0 0 * (C 1 1 * C 2 2 + (C 1 2 + 1) * (C 2 1 + 1)) +
            C 0 1 * (C 1 0 * C 2 2 + (C 1 2 + 1) * C 2 0) +
            C 0 2 * (C 1 0 * (C 2 1 + 1) + C 1 1 * C 2 0)) +
          (C 0 0 * (C 1 1 * C 2 2 + C 1 2 * C 2 1) +
            C 0 1 * (C 1 0 * C 2 2 + C 1 2 * (C 2 0 + 1)) +
            (C 0 2 + 1) * (C 1 0 * C 2 1 + C 1 1 * (C 2 0 + 1))) +
          (C 0 0 * (C 1 1 * C 2 2 + (C 1 2 + 1) * (C 2 1 + 1)) +
            C 0 1 * (C 1 0 * C 2 2 + (C 1 2 + 1) * (C 2 0 + 1)) +
            (C 0 2 + 1) * (C 1 0 * (C 2 1 + 1) + C 1 1 * (C 2 0 + 1))) := by
          ring_nf; simp [h2, h4]
      _ = 0 + 0 + 0 + 0 := by rw [h000, h100, h010, h110]
      _ = 0 := by simp
  have hsym02 : C 0 2 + C 2 0 = 0 := by
    calc C 0 2 + C 2 0
        = (C 0 0 * (C 1 1 * C 2 2 + C 1 2 * C 2 1) +
            C 0 1 * (C 1 0 * C 2 2 + C 1 2 * C 2 0) + C 0 2 * (C 1 0 * C 2 1 + C 1 1 * C 2 0)) +
          (C 0 0 * (C 1 1 * C 2 2 + (C 1 2 + 1) * (C 2 1 + 1)) +
            C 0 1 * (C 1 0 * C 2 2 + (C 1 2 + 1) * C 2 0) +
            C 0 2 * (C 1 0 * (C 2 1 + 1) + C 1 1 * C 2 0)) +
          (C 0 0 * (C 1 1 * C 2 2 + C 1 2 * C 2 1) +
            (C 0 1 + 1) * ((C 1 0 + 1) * C 2 2 + C 1 2 * C 2 0) +
            C 0 2 * ((C 1 0 + 1) * C 2 1 + C 1 1 * C 2 0)) +
          (C 0 0 * (C 1 1 * C 2 2 + (C 1 2 + 1) * (C 2 1 + 1)) +
            (C 0 1 + 1) * ((C 1 0 + 1) * C 2 2 + (C 1 2 + 1) * C 2 0) +
            C 0 2 * ((C 1 0 + 1) * (C 2 1 + 1) + C 1 1 * C 2 0)) := by
          ring_nf; simp [h2, h4]
      _ = 0 + 0 + 0 + 0 := by rw [h000, h100, h001, h101]
      _ = 0 := by simp
  have hsym12 : C 1 2 + C 2 1 = 0 := by
    calc C 1 2 + C 2 1
        = (C 0 0 * (C 1 1 * C 2 2 + C 1 2 * C 2 1) +
            C 0 1 * (C 1 0 * C 2 2 + C 1 2 * C 2 0) + C 0 2 * (C 1 0 * C 2 1 + C 1 1 * C 2 0)) +
          (C 0 0 * (C 1 1 * C 2 2 + C 1 2 * C 2 1) +
            C 0 1 * (C 1 0 * C 2 2 + C 1 2 * (C 2 0 + 1)) +
            (C 0 2 + 1) * (C 1 0 * C 2 1 + C 1 1 * (C 2 0 + 1))) +
          (C 0 0 * (C 1 1 * C 2 2 + C 1 2 * C 2 1) +
            (C 0 1 + 1) * ((C 1 0 + 1) * C 2 2 + C 1 2 * C 2 0) +
            C 0 2 * ((C 1 0 + 1) * C 2 1 + C 1 1 * C 2 0)) +
          (C 0 0 * (C 1 1 * C 2 2 + C 1 2 * C 2 1) +
            (C 0 1 + 1) * ((C 1 0 + 1) * C 2 2 + C 1 2 * (C 2 0 + 1)) +
            (C 0 2 + 1) * ((C 1 0 + 1) * C 2 1 + C 1 1 * (C 2 0 + 1))) := by
          ring_nf; simp [h2, h4]
      _ = 0 + 0 + 0 + 0 := by rw [h000, h010, h001, h011]
      _ = 0 := by simp
  have heq01 : C 1 0 = C 0 1 := (zmod2_eq_of_add_eq_zero hsym01).symm
  have heq02 : C 2 0 = C 0 2 := (zmod2_eq_of_add_eq_zero hsym02).symm
  have heq12 : C 2 1 = C 1 2 := (zmod2_eq_of_add_eq_zero hsym12).symm
  rw [heq01, heq02, heq12] at h000 h100 h010 h001
  have h00 : C 0 0 = 0 := by
    calc C 0 0
        = (C 0 0 * (C 1 1 * C 2 2 + C 1 2 * C 1 2) +
            C 0 1 * (C 0 1 * C 2 2 + C 1 2 * C 0 2) + C 0 2 * (C 0 1 * C 1 2 + C 1 1 * C 0 2)) +
          (C 0 0 * (C 1 1 * C 2 2 + (C 1 2 + 1) * (C 1 2 + 1)) +
            C 0 1 * (C 0 1 * C 2 2 + (C 1 2 + 1) * C 0 2) +
            C 0 2 * (C 0 1 * (C 1 2 + 1) + C 1 1 * C 0 2)) := by
          ring_nf; simp [h2, h4]
      _ = 0 + 0 := by rw [h000, h100]
      _ = 0 := by simp
  have h11 : C 1 1 = 0 := by
    calc C 1 1
        = (C 0 0 * (C 1 1 * C 2 2 + C 1 2 * C 1 2) +
            C 0 1 * (C 0 1 * C 2 2 + C 1 2 * C 0 2) + C 0 2 * (C 0 1 * C 1 2 + C 1 1 * C 0 2)) +
          (C 0 0 * (C 1 1 * C 2 2 + C 1 2 * C 1 2) +
            C 0 1 * (C 0 1 * C 2 2 + C 1 2 * (C 0 2 + 1)) +
            (C 0 2 + 1) * (C 0 1 * C 1 2 + C 1 1 * (C 0 2 + 1))) := by
          ring_nf; simp [h2, h4]
      _ = 0 + 0 := by rw [h000, h010]
      _ = 0 := by simp
  have h22 : C 2 2 = 0 := by
    calc C 2 2
        = (C 0 0 * (C 1 1 * C 2 2 + C 1 2 * C 1 2) +
            C 0 1 * (C 0 1 * C 2 2 + C 1 2 * C 0 2) + C 0 2 * (C 0 1 * C 1 2 + C 1 1 * C 0 2)) +
          (C 0 0 * (C 1 1 * C 2 2 + C 1 2 * C 1 2) +
            (C 0 1 + 1) * ((C 0 1 + 1) * C 2 2 + C 1 2 * C 0 2) +
            C 0 2 * ((C 0 1 + 1) * C 1 2 + C 1 1 * C 0 2)) := by
          ring_nf; simp [h2, h4]
      _ = 0 + 0 := by rw [h000, h001]
      _ = 0 := by simp
  refine ⟨![C 1 2, C 0 2, C 0 1], fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [alt3, h00, h11, h22, heq01, heq02, heq12]

theorem two_var_row_counts_zmod2 (a b f : Fin 3 → ZMod 2)
    (hf : f 1 ≠ 0 ∨ f 2 ≠ 0) :
    let M : (Fin 3 → ZMod 2) → Fin 3 → Fin 3 → ZMod 2 := fun z =>
      ![![a 0 + z 1, a 1 + z 0, a 2], ![b 0 + z 2, b 1, b 2 + z 0], f]
    (Finset.univ.filter fun z : Fin 3 → ZMod 2 =>
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (M z))) ≤ 1).card ≤ 1 ∧
    2 ≤ (Finset.univ.filter fun z : Fin 3 → ZMod 2 => det3 (M z) ≠ 0).card := by
  classical
  intro M
  constructor
  · let S := Finset.univ.filter fun z : Fin 3 → ZMod 2 =>
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (M z))) ≤ 1
    refine Finset.card_le_one.mpr fun z₁ hz₁ z₂ hz₂ => ?_
    have hf_ne : f ≠ 0 := by
      intro h0; rcases hf with h | h <;> exact h (congrFun h0 _)
    have hin_span : ∀ z ∈ S, M z 0 ∈ (ZMod 2 ∙ f) ∧ M z 1 ∈ (ZMod 2 ∙ f) := fun z hz => by
      have hrk : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (M z))) ≤ 1 :=
        (Finset.mem_filter.mp hz).2
      have hf_mem : f ∈ Submodule.span (ZMod 2) (Set.range (M z)) :=
        Submodule.subset_span ⟨2, rfl⟩
      have heq : (ZMod 2 ∙ f) = Submodule.span (ZMod 2) (Set.range (M z)) :=
        Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hf_mem)
          (by
            have h1 := finrank_span_singleton (K := ZMod 2) hf_ne
            have hle := Submodule.finrank_mono
              ((Submodule.span_singleton_le_iff_mem _ _).mpr hf_mem)
            omega)
      exact ⟨heq.symm ▸ Submodule.subset_span ⟨0, rfl⟩, heq.symm ▸ Submodule.subset_span ⟨1, rfl⟩⟩
    have h0 : M z₁ 0 + M z₂ 0 ∈ (ZMod 2 ∙ f) :=
      Submodule.add_mem _ (hin_span z₁ hz₁).1 (hin_span z₂ hz₂).1
    have h1 : M z₁ 1 + M z₂ 1 ∈ (ZMod 2 ∙ f) :=
      Submodule.add_mem _ (hin_span z₁ hz₁).2 (hin_span z₂ hz₂).2
    obtain ⟨t₀, ht₀⟩ := Submodule.mem_span_singleton.mp h0
    obtain ⟨t₁, ht₁⟩ := Submodule.mem_span_singleton.mp h1
    have h0_0 : t₀ * f 0 = z₁ 1 + z₂ 1 := by
      have := congrFun ht₀ 0
      simp only [M, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at this
      rw [this]; linear_combination zmod2_add_self (a 0)
    have h0_1 : t₀ * f 1 = z₁ 0 + z₂ 0 := by
      have := congrFun ht₀ 1
      simp only [M, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one] at this
      rw [this]; linear_combination zmod2_add_self (a 1)
    have h0_2 : t₀ * f 2 = 0 := by
      have := congrFun ht₀ 2
      simp only [M, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val] at this
      rw [this, zmod2_add_self]
    have h1_0 : t₁ * f 0 = z₁ 2 + z₂ 2 := by
      have := congrFun ht₁ 0
      simp only [M, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero] at this
      rw [this]; linear_combination zmod2_add_self (b 0)
    have h1_1 : t₁ * f 1 = 0 := by
      have := congrFun ht₁ 1
      simp only [M, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero] at this
      rw [this, zmod2_add_self]
    have h1_2 : t₁ * f 2 = z₁ 0 + z₂ 0 := by
      have := congrFun ht₁ 2
      simp only [M, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero, Matrix.cons_val] at this
      rw [this]; linear_combination zmod2_add_self (b 2)
    rcases hf with hf1 | hf2
    · have ht10 : t₁ = 0 := (mul_eq_zero.mp h1_1).resolve_right hf1
      have dz0 : z₁ 0 + z₂ 0 = 0 := by rw [← h1_2, ht10, zero_mul]
      have dz2 : z₁ 2 + z₂ 2 = 0 := by rw [← h1_0, ht10, zero_mul]
      have ht00 : t₀ = 0 := (mul_eq_zero.mp (h0_1.trans dz0)).resolve_right hf1
      have dz1 : z₁ 1 + z₂ 1 = 0 := by rw [← h0_0, ht00, zero_mul]
      funext k; fin_cases k
      · exact zmod2_eq_of_add_eq_zero dz0
      · exact zmod2_eq_of_add_eq_zero dz1
      · exact zmod2_eq_of_add_eq_zero dz2
    · have ht00 : t₀ = 0 := (mul_eq_zero.mp h0_2).resolve_right hf2
      have dz0 : z₁ 0 + z₂ 0 = 0 := by rw [← h0_1, ht00, zero_mul]
      have dz1 : z₁ 1 + z₂ 1 = 0 := by rw [← h0_0, ht00, zero_mul]
      have ht10 : t₁ = 0 := (mul_eq_zero.mp (h1_2.trans dz0)).resolve_right hf2
      have dz2 : z₁ 2 + z₂ 2 = 0 := by rw [← h1_0, ht10, zero_mul]
      funext k; fin_cases k
      · exact zmod2_eq_of_add_eq_zero dz0
      · exact zmod2_eq_of_add_eq_zero dz1
      · exact zmod2_eq_of_add_eq_zero dz2
  · have h2 : (2 : ZMod 2) = 0 := rfl
    have h4 : (4 : ZMod 2) = 0 := rfl
    have h8 : (8 : ZMod 2) = 0 := rfl
    have hsum0 : ∑ z : Fin 3 → ZMod 2, det3 (M z) = 0 := by
      rw [sum_fin3_zmod2]
      simp only [det3, M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring_nf; simp [h2, h4, h8]
    have hex : ∃ z : Fin 3 → ZMod 2, det3 (M z) ≠ 0 := by
      by_contra hall; push Not at hall
      rcases hf with hf1 | hf2
      · have h0 := hall ![0, 0, 0]; have h1 := hall ![1, 0, 0]
        have h2' := hall ![0, 1, 0]; have h3 := hall ![1, 1, 0]
        simp only [det3, M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          add_zero] at h0 h1 h2' h3
        apply hf1
        calc f 1
            = (a 0 * (b 1 * f 2 + b 2 * f 1) + a 1 * (b 0 * f 2 + b 2 * f 0) +
                a 2 * (b 0 * f 1 + b 1 * f 0)) +
              (a 0 * (b 1 * f 2 + (b 2 + 1) * f 1) + (a 1 + 1) * (b 0 * f 2 + (b 2 + 1) * f 0) +
                a 2 * (b 0 * f 1 + b 1 * f 0)) +
              ((a 0 + 1) * (b 1 * f 2 + b 2 * f 1) + a 1 * (b 0 * f 2 + b 2 * f 0) +
                a 2 * (b 0 * f 1 + b 1 * f 0)) +
              ((a 0 + 1) * (b 1 * f 2 + (b 2 + 1) * f 1) +
                (a 1 + 1) * (b 0 * f 2 + (b 2 + 1) * f 0) +
                a 2 * (b 0 * f 1 + b 1 * f 0)) := by
              ring_nf; simp [h2, h4]
          _ = 0 + 0 + 0 + 0 := by rw [h0, h1, h2', h3]
          _ = 0 := by simp
      · have h0 := hall ![0, 0, 0]; have h1 := hall ![1, 0, 0]
        have h2' := hall ![0, 0, 1]; have h3 := hall ![1, 0, 1]
        simp only [det3, M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          add_zero] at h0 h1 h2' h3
        apply hf2
        calc f 2
            = (a 0 * (b 1 * f 2 + b 2 * f 1) + a 1 * (b 0 * f 2 + b 2 * f 0) +
                a 2 * (b 0 * f 1 + b 1 * f 0)) +
              (a 0 * (b 1 * f 2 + (b 2 + 1) * f 1) + (a 1 + 1) * (b 0 * f 2 + (b 2 + 1) * f 0) +
                a 2 * (b 0 * f 1 + b 1 * f 0)) +
              (a 0 * (b 1 * f 2 + b 2 * f 1) + a 1 * ((b 0 + 1) * f 2 + b 2 * f 0) +
                a 2 * ((b 0 + 1) * f 1 + b 1 * f 0)) +
              (a 0 * (b 1 * f 2 + (b 2 + 1) * f 1) +
                (a 1 + 1) * ((b 0 + 1) * f 2 + (b 2 + 1) * f 0) +
                a 2 * ((b 0 + 1) * f 1 + b 1 * f 0)) := by
              ring_nf; simp [h2, h4]
          _ = 0 + 0 + 0 + 0 := by rw [h0, h1, h2', h3]
          _ = 0 := by simp
    let T := Finset.univ.filter fun z : Fin 3 → ZMod 2 => det3 (M z) ≠ 0
    obtain ⟨z₀, hz₀⟩ := hex
    have hpos : 1 ≤ T.card :=
      Finset.one_le_card.mpr ⟨z₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz₀⟩⟩
    by_contra hlt
    have hcard1 : T.card = 1 := by dsimp only [T] at hpos ⊢; omega
    obtain ⟨z₁, hz₁⟩ := Finset.card_eq_one.mp hcard1
    have hsum : ∑ z : Fin 3 → ZMod 2, det3 (M z) = det3 (M z₁) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z => det3 (M z) ≠ 0)]
      have hzero : ∑ z ∈ Finset.univ.filter (fun z => ¬ det3 (M z) ≠ 0), det3 (M z) = 0 :=
        Finset.sum_eq_zero fun z hz => not_not.mp (Finset.mem_filter.mp hz).2
      rw [hzero, add_zero]
      change ∑ z ∈ T, det3 (M z) = det3 (M z₁)
      rw [hz₁, Finset.sum_singleton]
    have hz1_mem : z₁ ∈ T := by rw [hz₁]; exact Finset.mem_singleton_self z₁
    exact (Finset.mem_filter.mp hz1_mem).2 (hsum.symm.trans hsum0)

theorem two_var_row_u_score_zmod2 (a b : Fin 3 → ZMod 2) :
    let M : (Fin 3 → ZMod 2) → Fin 3 → Fin 3 → ZMod 2 := fun z =>
      ![![a 0 + z 1, a 1 + z 0, a 2], ![b 0 + z 2, b 1, b 2 + z 0], ![1, 0, 0]]
    1536 ≤ ∑ z : Fin 3 → ZMod 2,
      if det3 (M z) ≠ 0 then (512 : ℕ)
      else if 2 ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (M z))) then 192
      else 0 := by
  classical
  intro M
  let score : (Fin 3 → ZMod 2) → ℕ := fun z =>
    if det3 (M z) ≠ 0 then 512
    else if 2 ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (M z))) then 192
    else 0
  have hge2_of_nz : ∀ z : Fin 3 → ZMod 2,
      (a 1 + z 0 ≠ 0 ∨ a 2 ≠ 0 ∨ b 1 ≠ 0 ∨ b 2 + z 0 ≠ 0) →
      2 ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (M z))) := by
    intro z hnz
    have hli : ∀ r : Fin 3 → ZMod 2, r ∈ Set.range (M z) → (r 1 ≠ 0 ∨ r 2 ≠ 0) →
        2 ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (M z))) := by
      intro r hr hrnz
      have hsub : Submodule.span (ZMod 2) (Set.range ![M z 2, r]) ≤
          Submodule.span (ZMod 2) (Set.range (M z)) := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact Submodule.subset_span ⟨2, rfl⟩
        · exact Submodule.subset_span hr
      have hind : LinearIndependent (ZMod 2) ![M z 2, r] := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        rw [Fin.sum_univ_two] at hg
        have hg1 : g 1 = 0 := by
          rcases hrnz with h1 | h2
          · have := congrFun hg 1; simp [M] at this; exact this.resolve_right h1
          · have := congrFun hg 2; simp [M] at this; exact this.resolve_right h2
        have hg0 : g 0 = 0 := by
          have := congrFun hg 0; simp [M, hg1] at this; exact this
        intro i; fin_cases i; exact hg0; exact hg1
      have h2 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range ![M z 2, r])) = 2 := by
        rw [finrank_span_eq_card hind, Fintype.card_fin]
      exact h2.symm.trans_le (Submodule.finrank_mono hsub)
    rcases hnz with h | h | h | h
    · exact hli (M z 0) ⟨0, rfl⟩ (Or.inl h)
    · exact hli (M z 0) ⟨0, rfl⟩ (Or.inr h)
    · exact hli (M z 1) ⟨1, rfl⟩ (Or.inl h)
    · exact hli (M z 1) ⟨1, rfl⟩ (Or.inr h)
  by_cases h0 : a 1 = 0 ∧ a 2 = 0 ∧ b 1 = 0 ∧ b 2 = 0
  · obtain ⟨ha1, ha2, hb1, hb2⟩ := h0
    have hdet1 : ∀ z : Fin 3 → ZMod 2, z 0 = 1 → det3 (M z) ≠ 0 := fun z hz0 => by
      simp [det3, M, ha1, ha2, hb1, hb2, hz0]
    have hfilt : (Finset.univ.filter fun z : Fin 3 → ZMod 2 => z 0 = 1).card = 4 := by
      let e : (ZMod 2 × ZMod 2) ≃ {z : Fin 3 → ZMod 2 // z 0 = 1} :=
        { toFun := fun p => ⟨![1, p.1, p.2], rfl⟩
          invFun := fun z => (z.1 1, z.1 2)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨z, hz⟩ => Subtype.ext (funext fun i => by
            fin_cases i
            · exact hz.symm
            · rfl
            · rfl) }
      rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_prod, ZMod.card]
    calc 1536 ≤ 4 * 512 := by norm_num
      _ = ∑ _z ∈ Finset.univ.filter (fun z : Fin 3 → ZMod 2 => z 0 = 1), 512 := by
          rw [Finset.sum_const, smul_eq_mul, hfilt]
      _ ≤ ∑ z ∈ Finset.univ.filter (fun z : Fin 3 → ZMod 2 => z 0 = 1), score z :=
          Finset.sum_le_sum fun z hz => by
            dsimp only [score]
            split_ifs with h <;> first | exact le_rfl |
              exact absurd (hdet1 z (Finset.mem_filter.mp hz).2) h
      _ ≤ ∑ z : Fin 3 → ZMod 2, score z := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  · by_cases h1 : a 1 = 1 ∧ a 2 = 0 ∧ b 1 = 0 ∧ b 2 = 1
    · obtain ⟨ha1, ha2, hb1, hb2⟩ := h1
      have hdet0 : ∀ z : Fin 3 → ZMod 2, z 0 = 0 → det3 (M z) ≠ 0 := fun z hz0 => by
        simp [det3, M, ha1, ha2, hb1, hb2, hz0]
      have hfilt : (Finset.univ.filter fun z : Fin 3 → ZMod 2 => z 0 = 0).card = 4 := by
        let e : (ZMod 2 × ZMod 2) ≃ {z : Fin 3 → ZMod 2 // z 0 = 0} :=
          { toFun := fun p => ⟨![0, p.1, p.2], rfl⟩
            invFun := fun z => (z.1 1, z.1 2)
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨z, hz⟩ => Subtype.ext (funext fun i => by
              fin_cases i
              · exact hz.symm
              · rfl
              · rfl) }
        rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_prod, ZMod.card]
      calc 1536 ≤ 4 * 512 := by norm_num
        _ = ∑ _z ∈ Finset.univ.filter (fun z : Fin 3 → ZMod 2 => z 0 = 0), 512 := by
            rw [Finset.sum_const, smul_eq_mul, hfilt]
        _ ≤ ∑ z ∈ Finset.univ.filter (fun z : Fin 3 → ZMod 2 => z 0 = 0), score z :=
            Finset.sum_le_sum fun z hz => by
              dsimp only [score]
              split_ifs with h <;> first | exact le_rfl |
                exact absurd (hdet0 z (Finset.mem_filter.mp hz).2) h
        _ ≤ ∑ z : Fin 3 → ZMod 2, score z := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    · have hall : ∀ z : Fin 3 → ZMod 2, 192 ≤ score z := fun z => by
        have hnz : a 1 + z 0 ≠ 0 ∨ a 2 ≠ 0 ∨ b 1 ≠ 0 ∨ b 2 + z 0 ≠ 0 := by
          rcases zmod2_cases (z 0) with hz0 | hz0
          · by_contra hall'; push Not at hall'
            apply h0; simp_all
          · by_contra hall'; push Not at hall'
            apply h1
            refine ⟨?_, hall'.2.1, hall'.2.2.1, ?_⟩
            · exact zmod2_eq_of_add_eq_zero (hz0 ▸ hall'.1)
            · exact zmod2_eq_of_add_eq_zero (hz0 ▸ hall'.2.2.2)
        have hge2 := hge2_of_nz z hnz
        dsimp only [score]
        by_cases hd : det3 (M z) ≠ 0
        · simp [hd]
        · simp [hd, hge2]
      have hcard8 : (Finset.univ : Finset (Fin 3 → ZMod 2)).card = 8 := by
        rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num
      calc 1536 = 8 * 192 := by norm_num
        _ = ∑ _z : Fin 3 → ZMod 2, 192 := by rw [Finset.sum_const, smul_eq_mul, hcard8]
        _ ≤ ∑ z : Fin 3 → ZMod 2, score z := Finset.sum_le_sum fun z _ => hall z

/-! ### Canonical bases on 3-dim `H₀` over `ZMod 2` -/

theorem exists_basis_two_alt_dim3_zmod2 {H₀ : Type*}
    [AddCommGroup H₀] [Module (ZMod 2) H₀] [Module.Finite (ZMod 2) H₀]
    (hdim : Module.finrank (ZMod 2) H₀ = 3)
    (ω₁ ω₂ : H₀ →ₗ[ZMod 2] H₀ →ₗ[ZMod 2] ZMod 2)
    (hω₁ : ∀ z, ω₁ z z = 0) (hω₂ : ∀ z, ω₂ z z = 0)
    (hind : ∀ c₁ c₂ : ZMod 2, c₁ • ω₁ + c₂ • ω₂ = 0 → c₁ = 0 ∧ c₂ = 0) :
    ∃ eH : Module.Basis (Fin 3) (ZMod 2) H₀,
      (∀ x y : Fin 3 → ZMod 2,
        ω₂ (eH.equivFun.symm x) (eH.equivFun.symm y) = x 0 * y 1 + x 1 * y 0) ∧
      (∀ x y : Fin 3 → ZMod 2,
        ω₁ (eH.equivFun.symm x) (eH.equivFun.symm y) = x 0 * y 2 + x 2 * y 0) := by
  have hker_dim1 : ∀ ω : H₀ →ₗ[ZMod 2] H₀ →ₗ[ZMod 2] ZMod 2, (∀ z, ω z z = 0) → ω ≠ 0 →
      Module.finrank (ZMod 2) (LinearMap.ker ω) = 1 := fun ω hω hne => by
    have hpos : 0 < Module.finrank (ZMod 2) (LinearMap.range ω) := by
      by_contra h0; push Not at h0
      have hbot : LinearMap.range ω = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      apply hne; refine LinearMap.ext fun z =>
        (Submodule.mem_bot _).mp (hbot ▸ LinearMap.mem_range_self ω z)
    obtain ⟨k, hk⟩ := alt_even_rank 3 hdim ω hω
    have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker ω)
    rw [LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange ω), hdim] at h1
    omega
  have hne1 : ω₁ ≠ 0 := fun h => one_ne_zero (hind 1 0 (by simp [h])).1
  have hne2 : ω₂ ≠ 0 := fun h => one_ne_zero (hind 0 1 (by simp [h])).2
  have hk1 : LinearMap.ker ω₁ ≠ ⊥ := fun h => by
    have := hker_dim1 ω₁ hω₁ hne1; rw [h, finrank_bot] at this; omega
  have hk2 : LinearMap.ker ω₂ ≠ ⊥ := fun h => by
    have := hker_dim1 ω₂ hω₂ hne2; rw [h, finrank_bot] at this; omega
  obtain ⟨h₂, hh2_ker, hh2_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk1
  obtain ⟨h₃, hh3_ker, hh3_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk2
  have hh23_ne : h₂ ≠ h₃ := by
    intro heq
    subst heq
    obtain ⟨U, hU⟩ := Submodule.exists_isCompl (ZMod 2 ∙ h₂)
    have hU2 : Module.finrank (ZMod 2) U = 2 := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (ZMod 2 ∙ h₂) U
      rw [hU.codisjoint.eq_top, hU.disjoint.eq_bot, finrank_top, finrank_bot, add_zero, hdim,
        finrank_span_singleton hh2_ne] at h1
      omega
    let bU := (Module.finBasis (ZMod 2) U).reindex (finCongr hU2)
    have hkill : ∀ ω : H₀ →ₗ[ZMod 2] H₀ →ₗ[ZMod 2] ZMod 2, (∀ z, ω z z = 0) →
        h₂ ∈ LinearMap.ker ω → ω (bU 0).1 (bU 1).1 = 0 → ω = 0 := by
      intro ω hω hker h01
      have hdecomp : ∀ x : H₀, ∃ c : ZMod 2, ∃ u : U, x = c • h₂ + u.1 := fun x => by
        have hx : x ∈ (ZMod 2 ∙ h₂) ⊔ U := hU.codisjoint.eq_top.symm ▸ trivial
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
        exact ⟨c, ⟨b, hb⟩, rfl⟩
      have hU0 : ∀ u v : U, ω u.1 v.1 = 0 := fun u v => by
        have hu : u = bU.repr u 0 • bU 0 + bU.repr u 1 • bU 1 := by
          have := (bU.sum_repr u).symm; rwa [Fin.sum_univ_two] at this
        have hv : v = bU.repr v 0 • bU 0 + bU.repr v 1 • bU 1 := by
          have := (bU.sum_repr v).symm; rwa [Fin.sum_univ_two] at this
        have h10 : ω (bU 1).1 (bU 0).1 = 0 := by rw [alt_skew ω hω, h01, neg_zero]
        conv_lhs => rw [hu, hv]
        simp [map_add, map_smul, hω, h01, h10]
      refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
      obtain ⟨cx, ux, rfl⟩ := hdecomp x
      obtain ⟨cy, uy, rfl⟩ := hdecomp y
      have h1 : ∀ z, ω h₂ z = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hker)
      have h2 : ∀ z, ω z h₂ = 0 := fun z => by rw [alt_skew ω hω, h1 z, neg_zero]
      simp [map_add, map_smul, h1, h2, hU0]
    have hv1 : ω₁ (bU 0).1 (bU 1).1 = 1 :=
      zmod2_eq_one_of_ne_zero fun h => hne1 (hkill ω₁ hω₁ hh2_ker h)
    have hv2 : ω₂ (bU 0).1 (bU 1).1 = 1 :=
      zmod2_eq_one_of_ne_zero fun h => hne2 (hkill ω₂ hω₂ hh3_ker h)
    have hsum0 : (1 : ZMod 2) • ω₁ + (1 : ZMod 2) • ω₂ = 0 := by
      rw [one_smul, one_smul]
      refine hkill (ω₁ + ω₂) (fun z => by simp [hω₁, hω₂]) ?_ ?_
      · refine LinearMap.mem_ker.mpr (LinearMap.ext fun z => ?_)
        change ω₁ h₂ z + ω₂ h₂ z = 0
        simp [LinearMap.congr_fun (LinearMap.mem_ker.mp hh2_ker) z,
          LinearMap.congr_fun (LinearMap.mem_ker.mp hh3_ker) z]
      · change ω₁ (bU 0).1 (bU 1).1 + ω₂ (bU 0).1 (bU 1).1 = 0
        rw [hv1, hv2]; rfl
    exact one_ne_zero (hind 1 1 hsum0).1
  have h23_ind : LinearIndependent (ZMod 2) ![h₂, h₃] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    rw [Fin.sum_univ_two] at hg
    rcases zmod2_cases (g 0) with g0 | g0 <;> rcases zmod2_cases (g 1) with g1 | g1
    · intro i; fin_cases i <;> assumption
    · simp [g0, g1] at hg; exact absurd hg hh3_ne
    · simp [g0, g1] at hg; exact absurd hg hh2_ne
    · simp [g0, g1] at hg
      have heq : h₂ = h₃ := by
        have h' : h₂ + h₃ = 0 := hg
        have h'' : h₂ = -h₃ := eq_neg_of_add_eq_zero_left h'
        have hneg : -h₃ = h₃ := by
          have := add_smul (1 : ZMod 2) 1 h₃
          rw [show (1 : ZMod 2) + 1 = 0 from rfl, zero_smul, one_smul] at this
          exact (eq_neg_of_add_eq_zero_left this.symm).symm
        exact h''.trans hneg
      exact absurd heq hh23_ne
  let S23 := Submodule.span (ZMod 2) (Set.range ![h₂, h₃])
  have hS23_lt : S23 < ⊤ := by
    refine lt_of_le_of_ne le_top fun heq => ?_
    have h1 : Module.finrank (ZMod 2) S23 = 2 := by
      rw [finrank_span_eq_card h23_ind, Fintype.card_fin]
    rw [heq, finrank_top, hdim] at h1; omega
  obtain ⟨h₁, _, hh1_not⟩ := IsConcreteLE.exists_of_lt hS23_lt
  have h123_ind : LinearIndependent (ZMod 2) ![h₁, h₂, h₃] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    rw [Fin.sum_univ_three] at hg
    have hg0 : g 0 = 0 := by
      by_contra h0
      have h1' := zmod2_eq_one_of_ne_zero h0
      apply hh1_not
      have heq : h₁ = -(g 1 • h₂ + g 2 • h₃) := by
        rw [h1', one_smul, add_assoc] at hg
        exact eq_neg_of_add_eq_zero_left hg
      rw [heq]
      exact S23.neg_mem (S23.add_mem
        (S23.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
        (S23.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩)))
    rw [hg0, zero_smul, zero_add] at hg
    rw [Fintype.linearIndependent_iff] at h23_ind
    have h23 := h23_ind ![g 1, g 2] (by rw [Fin.sum_univ_two]; exact hg)
    intro i; fin_cases i
    · exact hg0
    · exact h23 0
    · exact h23 1
  have hspan_top : Submodule.span (ZMod 2) (Set.range ![h₁, h₂, h₃]) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card h123_ind, Fintype.card_fin, hdim])
  let eH : Module.Basis (Fin 3) (ZMod 2) H₀ := Module.Basis.mk h123_ind (le_of_eq hspan_top.symm)
  have heH0 : eH 0 = h₁ := by simp [eH]
  have heH1 : eH 1 = h₂ := by simp [eH]
  have heH2 : eH 2 = h₃ := by simp [eH]
  have h1_h2 : ∀ z, ω₁ h₂ z = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hh2_ker)
  have h1_h2' : ∀ z, ω₁ z h₂ = 0 := fun z => by rw [alt_skew ω₁ hω₁, h1_h2 z, neg_zero]
  have h2_h3 : ∀ z, ω₂ h₃ z = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hh3_ker)
  have h2_h3' : ∀ z, ω₂ z h₃ = 0 := fun z => by rw [alt_skew ω₂ hω₂, h2_h3 z, neg_zero]
  have hω1_13 : ω₁ h₁ h₃ = 1 := zmod2_eq_one_of_ne_zero fun h0 => by
    apply hne1; refine eH.ext fun i => eH.ext fun j => ?_
    change ω₁ (eH i) (eH j) = 0
    fin_cases i <;> fin_cases j <;>
      simp [heH0, heH1, heH2, hω₁, h1_h2, h1_h2', h0, alt_skew ω₁ hω₁ h₁ h₃]
  have hω2_12 : ω₂ h₁ h₂ = 1 := zmod2_eq_one_of_ne_zero fun h0 => by
    apply hne2; refine eH.ext fun i => eH.ext fun j => ?_
    change ω₂ (eH i) (eH j) = 0
    fin_cases i <;> fin_cases j <;>
      simp [heH0, heH1, heH2, hω₂, h2_h3, h2_h3', h0, alt_skew ω₂ hω₂ h₁ h₂]
  have hω1_31 : ω₁ h₃ h₁ = 1 := by rw [alt_skew ω₁ hω₁, hω1_13]; rfl
  have hω2_21 : ω₂ h₂ h₁ = 1 := by rw [alt_skew ω₂ hω₂, hω2_12]; rfl
  refine ⟨eH, fun x y => ?_, fun x y => ?_⟩
  · have hx : eH.equivFun.symm x = x 0 • h₁ + x 1 • h₂ + x 2 • h₃ := by
      rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_three, heH0, heH1, heH2]
    have hy : eH.equivFun.symm y = y 0 • h₁ + y 1 • h₂ + y 2 • h₃ := by
      rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_three, heH0, heH1, heH2]
    rw [hx, hy]
    simp [map_add, map_smul, hω₂, h2_h3, h2_h3', hω2_12, hω2_21]; ring
  · have hx : eH.equivFun.symm x = x 0 • h₁ + x 1 • h₂ + x 2 • h₃ := by
      rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_three, heH0, heH1, heH2]
    have hy : eH.equivFun.symm y = y 0 • h₁ + y 1 • h₂ + y 2 • h₃ := by
      rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_three, heH0, heH1, heH2]
    rw [hx, hy]
    simp [map_add, map_smul, hω₁, h1_h2, h1_h2', hω1_13, hω1_31]; ring

/-- Coordinate transfer: for a basis `eH : Basis (Fin 3) (ZMod 2) H₀`, the span dimension of
`k` covectors `f : Fin k → (H₀ →ₗ ZMod 2)` equals the span dimension of their coordinate rows. -/
theorem finrank_span_covec_eq_coords {H₀ : Type*}
    [AddCommGroup H₀] [Module (ZMod 2) H₀]
    (eH : Module.Basis (Fin 3) (ZMod 2) H₀)
    {k : ℕ} (f : Fin k → (H₀ →ₗ[ZMod 2] ZMod 2)) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range f)) =
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun i j => f i (eH j))) := by
  let eD : (H₀ →ₗ[ZMod 2] ZMod 2) ≃ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
    { toFun := fun g j => g (eH j)
      invFun := fun v => eH.constr (ZMod 2) v
      left_inv := fun g => eH.ext fun j => by simp
      right_inv := fun v => funext fun j => by simp
      map_add' := fun _ _ => funext fun _ => rfl
      map_smul' := fun _ _ => funext fun _ => rfl }
  have hmap : (Submodule.span (ZMod 2) (Set.range f)).map eD.toLinearMap =
      Submodule.span (ZMod 2) (Set.range fun i j => f i (eH j)) := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  rw [← hmap, LinearEquiv.finrank_map_eq]

/-- Complete a nonzero `χ₀ ∈ K ≤ P*` (`dim K = k + 1`) to a basis `Fin.cons χ₀ χs` of `K`,
avoiding `LinearMap.addCommMonoid` subtype diamonds by transporting through `Fin n → ZMod p`. -/
theorem exists_dual_subspace_compl_basis {p : ℕ} [Fact p.Prime] {P : Type*}
    [AddCommGroup P] [Module (ZMod p) P] [Module.Finite (ZMod p) P]
    (K : Submodule (ZMod p) (P →ₗ[ZMod p] ZMod p))
    {k : ℕ} (hK : Module.finrank (ZMod p) K = k + 1)
    (χ₀ : P →ₗ[ZMod p] ZMod p) (hχ₀_mem : χ₀ ∈ K) (hχ₀_ne : χ₀ ≠ 0) :
    ∃ χs : Fin k → P →ₗ[ZMod p] ZMod p,
      (∀ i, χs i ∈ K) ∧ LinearIndependent (ZMod p) (Fin.cons χ₀ χs) := by
  let bP := Module.finBasis (ZMod p) P
  let eD : (P →ₗ[ZMod p] ZMod p) ≃ₗ[ZMod p] (Fin (Module.finrank (ZMod p) P) → ZMod p) :=
    { toFun := fun f i => f (bP i)
      invFun := fun g => bP.constr (ZMod p) g
      left_inv := fun f => bP.ext fun i => by simp
      right_inv := fun g => funext fun i => by simp
      map_add' := fun _ _ => funext fun _ => rfl
      map_smul' := fun _ _ => funext fun _ => rfl }
  let K' : Submodule (ZMod p) (Fin (Module.finrank (ZMod p) P) → ZMod p) := K.map eD.toLinearMap
  have hK'_dim : Module.finrank (ZMod p) K' = k + 1 := by
    dsimp only [K']; rw [LinearEquiv.finrank_map_eq, hK]
  let bK' := (Module.finBasis (ZMod p) K').reindex (finCongr hK'_dim)
  let eK' : K' ≃ₗ[ZMod p] (Fin (k + 1) → ZMod p) := bK'.equivFun
  let v₀ : K' := ⟨eD χ₀, Submodule.mem_map_of_mem hχ₀_mem⟩
  let w₀ : Fin (k + 1) → ZMod p := eK' v₀
  have hw₀_ne : w₀ ≠ 0 := fun h => hχ₀_ne (eD.injective (by
    have hv : v₀ = 0 := eK'.injective (by simpa [w₀] using h)
    simpa [v₀] using congrArg Subtype.val hv))
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl (ZMod p ∙ w₀)
  have hU_dim : Module.finrank (ZMod p) U = k := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (ZMod p ∙ w₀) U
    rw [hU.codisjoint.eq_top, hU.disjoint.eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Module.finrank_self, smul_eq_mul, mul_one, finrank_span_singleton hw₀_ne] at h1
    omega
  let bU := (Module.finBasis (ZMod p) U).reindex (finCongr hU_dim)
  refine ⟨fun i => eD.symm (eK'.symm (bU i).1).1, fun i => ?_, ?_⟩
  · obtain ⟨χ, hχK, hχeq⟩ := (eK'.symm (bU i).1).2
    have : eD.symm (eK'.symm (bU i).1).1 = χ :=
      eD.injective (by rw [eD.apply_symm_apply]; exact hχeq.symm)
    dsimp only; rwa [this]
  · rw [Fintype.linearIndependent_iff]; intro g hg
    have hgK : g 0 • v₀ + ∑ i : Fin k, g i.succ • eK'.symm (bU i).1 = 0 := by
      apply Subtype.ext
      have hmap := congrArg eD hg
      rw [Fin.sum_univ_succ, map_add, map_smul, map_sum, map_zero] at hmap
      simpa [v₀, Fin.cons_zero, Fin.cons_succ] using hmap
    have hg' : g 0 • w₀ + ∑ i : Fin k, g i.succ • (bU i).1 = 0 := by
      have hmap := congrArg eK' hgK
      simp only [map_add, map_smul, map_sum, map_zero, LinearEquiv.apply_symm_apply] at hmap
      exact hmap
    have hmem : g 0 • w₀ ∈ (ZMod p ∙ w₀) ⊓ U :=
      ⟨Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), by
        rw [eq_neg_of_add_eq_zero_left hg']
        exact U.neg_mem (U.sum_mem fun i _ => U.smul_mem _ (bU i).2)⟩
    rw [hU.disjoint.eq_bot] at hmem
    have hg0 : g 0 = 0 := (smul_eq_zero.mp ((Submodule.mem_bot _).mp hmem)).resolve_right hw₀_ne
    rw [hg0, zero_smul, zero_add] at hg'
    have hU0 : ∑ i : Fin k, g i.succ • bU i = 0 := Subtype.ext (by simpa using hg')
    have hli := bU.linearIndependent
    rw [Fintype.linearIndependent_iff] at hli
    have htail := hli (fun i => g i.succ) hU0
    intro i; refine Fin.cases hg0 htail i

end AmitClass3Rank2
