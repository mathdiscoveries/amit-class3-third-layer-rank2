/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.IntermAveragingCore

import AmitClass3Rank2.IntermAveragingHelpers
import AmitClass3Rank2.IntermAveragingT3
import AmitClass3Rank2.IntermAveragingT4BinA
import AmitClass3Rank2.IntermAveragingT4Odd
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
# Branch 3, §27.5: Four-forms averaging theorem (`s = 5`, `t = 4`, `4 ≤ m`, all `p ≥ 2`)

Completes the binary `r₀ ∈ {0, 1}` branches and assembles `avg_four_forms_five` across all primes
`p ≥ 2`: for any spanning alternating `β : L →ₗ L →ₗ P` with `dim L = 5`, `dim P = 4`, and
`4 ≤ m`, there exists a valid contraction weight function `wt : L → ℕ` with
`p ^ (5 + 7) ≤ ∑ y, wt y`.
-/

public section

namespace AmitClass3Rank2

open scoped BigOperators

private theorem zmod2_det_ne_zero' {u₀ v₀ u v : ZMod 2}
    (h1 : (u₀, v₀) ≠ (0, 0)) (h2 : (u, v) ≠ (0, 0)) (h3 : (u, v) ≠ (u₀, v₀)) :
    -v₀ * u + u₀ * v ≠ 0 ∧ u₀ * v - v₀ * u ≠ 0 := by
  revert u₀ v₀ u v; decide

private theorem zmod2_sum_pair_facts {u₀ v₀ u₁ v₁ : ZMod 2}
    (h0 : (u₀, v₀) ≠ (0, 0)) (h1 : (u₁, v₁) ≠ (0, 0)) (h01 : (u₁, v₁) ≠ (u₀, v₀)) :
    (u₀ + u₁, v₀ + v₁) ≠ (0, 0) ∧ (u₀ + u₁, v₀ + v₁) ≠ (u₀, v₀) ∧
      (u₀ + u₁, v₀ + v₁) ≠ (u₁, v₁) ∧ u₀ * (v₀ + v₁) - v₀ * (u₀ + u₁) ≠ 0 := by
  revert u₀ v₀ u₁ v₁; decide

private theorem validWeight_d3_ge3_bin {L P : Type*}
    [AddCommGroup L] [Module (ZMod 2) L] [Finite L]
    [AddCommGroup P] [Module (ZMod 2) P] [Finite P]
    (β : L →ₗ[ZMod 2] L →ₗ[ZMod 2] P)
    (hL : Module.finrank (ZMod 2) L = 5)
    (hP : Module.finrank (ZMod 2) P = 4)
    {m : ℕ} (hm : 4 ≤ m)
    (χ₀ : P →ₗ[ZMod 2] ZMod 2) (hχ₀_ne : χ₀ ≠ 0)
    (a b : L →ₗ[ZMod 2] ZMod 2)
    (hη : ∀ x y : L, χ₀ (β x y) = a x * b y - a y * b x)
    (e₁ e₂ : L) (ha1 : a e₁ = 1) (hb1 : b e₁ = 0) (ha2 : a e₂ = 0) (hb2 : b e₂ = 1)
    (y : L) (huv0 : ((slopeEquiv a b ha1 hb1 ha2 hb2).symm y).1 ≠ (0, 0))
    (hge3 : 3 ≤ Module.finrank (ZMod 2) (LinearMap.range (β y))) :
    validWeight β m 192 y := by
  let eS := slopeEquiv a b ha1 hb1 ha2 hb2
  have huv : (eS.symm y).1.1 ≠ 0 ∨ (eS.symm y).1.2 ≠ 0 := by
    by_contra hall; push Not at hall; exact huv0 (Prod.ext hall.1 hall.2)
  have hay : a y = (eS.symm y).1.1 := by
    have h := congrArg (fun q => q.1.1) (eS.symm_apply_apply (eS.symm y))
    rw [eS.apply_symm_apply] at h; exact h
  have hby : b y = (eS.symm y).1.2 := by
    have h := congrArg (fun q => q.1.2) (eS.symm_apply_apply (eS.symm y))
    rw [eS.apply_symm_apply] at h; exact h
  have hy0 : y ≠ 0 := fun h0 => by
    rcases huv with hu | hv
    · exact hu (by rw [← hay, h0, map_zero])
    · exact hv (by rw [← hby, h0, map_zero])
  have hS3 : ∃ S : Submodule (ZMod 2) L, IsCompl (ZMod 2 ∙ y) S ∧
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
        {w : P | ∃ x ∈ S, ∃ x' ∈ S, β x x' = w}) ≤ 3 := by
    by_cases hu : (eS.symm y).1.1 ≠ 0
    · refine ⟨LinearMap.ker a, isCompl_ker_of_ne_zero a (hay.symm ▸ hu), ?_⟩
      have hd := d_add_le_of_indep_ann β (LinearMap.ker a) (fun _ : Fin 1 => χ₀)
        (linearIndependent_unique_iff.mpr hχ₀_ne) (fun _ x hx x' hx' => by
          simp [hη, LinearMap.mem_ker.mp hx, LinearMap.mem_ker.mp hx'])
      rw [hP] at hd; omega
    · push Not at hu
      have hv : (eS.symm y).1.2 ≠ 0 := huv.resolve_left (not_not.mpr hu)
      refine ⟨LinearMap.ker b, isCompl_ker_of_ne_zero b (hby.symm ▸ hv), ?_⟩
      have hd := d_add_le_of_indep_ann β (LinearMap.ker b) (fun _ : Fin 1 => χ₀)
        (linearIndependent_unique_iff.mpr hχ₀_ne) (fun _ x hx x' hx' => by
          simp [hη, LinearMap.mem_ker.mp hx, LinearMap.mem_ker.mp hx'])
      rw [hP] at hd; omega
  obtain ⟨S, hS, hd3⟩ := hS3
  have hle4 : Module.finrank (ZMod 2) (LinearMap.range (β y)) ≤ 4 :=
    (Submodule.finrank_le _).trans (le_of_eq hP)
  right
  by_cases h4 : Module.finrank (ZMod 2) (LinearMap.range (β y)) = 4
  · refine ⟨hy0, S, hS, Or.inl ⟨by rw [h4, hP], ?_⟩⟩
    exact (show 192 ≤ 2 ^ 9 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  · refine ⟨hy0, S, hS, Or.inr ⟨by omega, ?_⟩⟩
    exact (show 192 = (2 ^ 2 - 1) * 2 ^ 6 by norm_num).le.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega)))

private theorem validWeight_d2_ge3_bin {L P : Type*}
    [AddCommGroup L] [Module (ZMod 2) L] [Finite L]
    [AddCommGroup P] [Module (ZMod 2) P] [Finite P]
    (β : L →ₗ[ZMod 2] L →ₗ[ZMod 2] P)
    (hL : Module.finrank (ZMod 2) L = 5)
    (hP : Module.finrank (ZMod 2) P = 4)
    {m : ℕ} (hm : 4 ≤ m)
    (y : L) (S : Submodule (ZMod 2) L) (hy0 : y ≠ 0) (hS : IsCompl (ZMod 2 ∙ y) S)
    (hd2 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      {w : P | ∃ x ∈ S, ∃ x' ∈ S, β x x' = w}) ≤ 2)
    (hge3 : 3 ≤ Module.finrank (ZMod 2) (LinearMap.range (β y))) :
    validWeight β m 384 y := by
  have hle4 : Module.finrank (ZMod 2) (LinearMap.range (β y)) ≤ 4 :=
    (Submodule.finrank_le _).trans (le_of_eq hP)
  right
  by_cases h4 : Module.finrank (ZMod 2) (LinearMap.range (β y)) = 4
  · refine ⟨hy0, S, hS, Or.inl ⟨by rw [h4, hP], ?_⟩⟩
    exact (show 384 ≤ 2 ^ 10 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  · refine ⟨hy0, S, hS, Or.inr ⟨by omega, ?_⟩⟩
    exact (show 384 = (2 ^ 2 - 1) * 2 ^ 7 by norm_num).le.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega)))

private theorem avg_four_forms_five_bin_r1_sub1b {L P : Type*}
    [AddCommGroup L] [Module (ZMod 2) L] [Finite L]
    [AddCommGroup P] [Module (ZMod 2) P] [Finite P]
    (β : L →ₗ[ZMod 2] L →ₗ[ZMod 2] P)
    (hβ : ∀ x, β x x = 0)
    (hL : Module.finrank (ZMod 2) L = 5)
    (hP : Module.finrank (ZMod 2) P = 4)
    {m : ℕ} (hm : 4 ≤ m)
    (χ₀ χ₁ χ₂ χ₃ : P →ₗ[ZMod 2] ZMod 2)
    (hχ_ind : LinearIndependent (ZMod 2) ![χ₀, χ₂, χ₃])
    (a b : L →ₗ[ZMod 2] ZMod 2)
    (hab_ind : ∀ c₁ c₂ : ZMod 2, c₁ • a + c₂ • b = 0 → c₁ = 0 ∧ c₂ = 0)
    (hη : ∀ x y : L, χ₀ (β x y) = a x * b y - a y * b x)
    (e₁ e₂ : L) (ha1 : a e₁ = 1) (hb1 : b e₁ = 0) (ha2 : a e₂ = 0) (hb2 : b e₂ = 1)
    (hχ2_H0 : ∀ u ∈ a.ker ⊓ b.ker, ∀ v ∈ a.ker ⊓ b.ker, pullForm β χ₂ u v = 0)
    (hχ3_H0 : ∀ u ∈ a.ker ⊓ b.ker, ∀ v ∈ a.ker ⊓ b.ker, pullForm β χ₃ u v = 0)
    (hres1_rk2 : 2 ≤ Module.finrank (ZMod 2) (LinearMap.range
      ({ toFun := fun (u : ↥(a.ker ⊓ b.ker)) => (pullForm β χ₁ u.1).comp (a.ker ⊓ b.ker).subtype
         map_add' := fun _ _ => LinearMap.ext fun _ => by simp [pullForm]
         map_smul' := fun _ _ => LinearMap.ext fun _ => by simp [pullForm] } :
        ↥(a.ker ⊓ b.ker) →ₗ[ZMod 2] ↥(a.ker ⊓ b.ker) →ₗ[ZMod 2] ZMod 2)))
    (hcomb_inj : ∀ c₁ c₂ : ZMod 2, (c₁ ≠ 0 ∨ c₂ ≠ 0) →
      ¬ (c₁ • (pullForm β χ₂ e₁).comp (a.ker ⊓ b.ker).subtype +
          c₂ • (pullForm β χ₃ e₁).comp (a.ker ⊓ b.ker).subtype = 0 ∧
         c₁ • (pullForm β χ₂ e₂).comp (a.ker ⊓ b.ker).subtype +
          c₂ • (pullForm β χ₃ e₂).comp (a.ker ⊓ b.ker).subtype = 0))
    (u₀ v₀ : ZMod 2) (huv0_ne : (u₀, v₀) ≠ (0, 0))
    (hnot_li0 : ¬ LinearIndependent (ZMod 2) (fun i : Fin 2 =>
      (pullForm β (![χ₂, χ₃] i) (u₀ • e₁ + v₀ • e₂)).comp (a.ker ⊓ b.ker).subtype))
    (u₁ v₁ : ZMod 2) (huv1_ne : (u₁, v₁) ≠ (0, 0))
    (hli1 : LinearIndependent (ZMod 2) (fun i : Fin 2 =>
      (pullForm β (![χ₂, χ₃] i) (u₁ • e₁ + v₁ • e₂)).comp (a.ker ⊓ b.ker).subtype)) :
    letI : Fintype L := Fintype.ofFinite L
    ∃ wt : L → ℕ, (∀ y, validWeight β m (wt y) y) ∧
      2 ^ (5 + 7) ≤ ∑ y : L, wt y := by
  classical
  let : Fintype L := Fintype.ofFinite L
  let H₀ : Submodule (ZMod 2) L := a.ker ⊓ b.ker
  let : Fintype H₀ := Fintype.ofFinite H₀
  have : Finite (H₀ →ₗ[ZMod 2] ZMod 2) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let eS := slopeEquiv a b ha1 hb1 ha2 hb2
  have hdimH0 : Module.finrank (ZMod 2) H₀ = 3 := by
    have h1 : Module.finrank (ZMod 2) ((ZMod 2 × ZMod 2) × H₀) = 5 := by
      rw [LinearEquiv.finrank_eq eS, hL]
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at h1; omega
  have hcardH0 : (Finset.univ : Finset H₀).card = 8 := by
    rw [card_univ_eq_pow_finrank (p := 2), hdimH0]; norm_num
  let res1 : H₀ →ₗ[ZMod 2] (H₀ →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun u => (pullForm β χ₁ u.1).comp H₀.subtype
      map_add' := fun _ _ => LinearMap.ext fun _ => by simp [pullForm]
      map_smul' := fun _ _ => LinearMap.ext fun _ => by simp [pullForm] }
  let M : ZMod 2 × ZMod 2 → Fin 2 → (H₀ →ₗ[ZMod 2] ZMod 2) := fun uv i =>
    (pullForm β (![χ₂, χ₃] i) (uv.1 • e₁ + uv.2 • e₂)).comp H₀.subtype
  have hrho_M : ∀ uv : ZMod 2 × ZMod 2, uv ≠ (0, 0) → ∀ z : H₀,
      1 + Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (M uv))) ≤
        Module.finrank (ZMod 2) (LinearMap.range (β (eS (uv, z)))) := by
    intro ⟨u, v⟩ huv0 z
    have huv : u ≠ 0 ∨ v ≠ 0 := by
      by_contra hall; push Not at hall; exact huv0 (Prod.ext hall.1 hall.2)
    have hy : a (eS ((u, v), z)) ≠ 0 ∨ b (eS ((u, v), z)) ≠ 0 := by
      have h1 : a (eS ((u, v), z)) = u := congrArg (fun q => q.1.1) (eS.symm_apply_apply _)
      have h2 : b (eS ((u, v), z)) = v := congrArg (fun q => q.1.2) (eS.symm_apply_apply _)
      rw [h1, h2]; exact huv
    have hge := rho_ge_one_add_finrank_H0 β χ₀ a b hab_ind hη hy ![χ₂, χ₃]
    have hreq : (Set.range fun i : Fin 2 =>
        (pullForm β (![χ₂, χ₃] i) (eS ((u, v), z))).comp H₀.subtype) = Set.range (M (u, v)) := by
      congr 1; funext i; ext w; fin_cases i
      · change pullForm β χ₂ (u • e₁ + v • e₂ + z.1) w.1 = pullForm β χ₂ (u • e₁ + v • e₂) w.1
        rw [map_add, LinearMap.add_apply, hχ2_H0 z.1 z.2 w.1 w.2, add_zero]
      · change pullForm β χ₃ (u • e₁ + v • e₂ + z.1) w.1 = pullForm β χ₃ (u • e₁ + v • e₂) w.1
        rw [map_add, LinearMap.add_apply, hχ3_H0 z.1 z.2 w.1 w.2, add_zero]
    dsimp only at hge; dsimp only [H₀] at hreq; rwa [hreq] at hge
  have huv0 : u₀ ≠ 0 ∨ v₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact huv0_ne (Prod.ext hall.1 hall.2)
  rw [Fintype.linearIndependent_iff] at hnot_li0
  push Not at hnot_li0
  obtain ⟨g, hg, idx, hidx⟩ := hnot_li0
  rw [Fin.sum_univ_two] at hg
  let χ_bad : P →ₗ[ZMod 2] ZMod 2 := g 0 • χ₂ + g 1 • χ₃
  have hχ_bad_ind : LinearIndependent (ZMod 2) ![χ₀, χ_bad] := by
    rw [Fintype.linearIndependent_iff]; intro h hh
    rw [Fin.sum_univ_two] at hh
    rw [Fintype.linearIndependent_iff] at hχ_ind
    have h0 := hχ_ind ![h 0, h 1 * g 0, h 1 * g 1] (by
      rw [Fin.sum_univ_three]
      ext x
      have hx := LinearMap.congr_fun hh x
      change h 0 * χ₀ x + (h 1 * g 0) * χ₂ x + (h 1 * g 1) * χ₃ x = 0
      change h 0 * χ₀ x + h 1 * (g 0 * χ₂ x + g 1 * χ₃ x) = 0 at hx
      linear_combination hx)
    have hh0 : h 0 = 0 := h0 0
    have hh1 : h 1 = 0 := by
      fin_cases idx
      · exact (mul_eq_zero.mp (h0 1)).resolve_right hidx
      · exact (mul_eq_zero.mp (h0 2)).resolve_right hidx
    intro i; fin_cases i; exact hh0; exact hh1
  let α₀ : L →ₗ[ZMod 2] ZMod 2 := (-v₀) • a + u₀ • b
  have hd2 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      {w : P | ∃ x ∈ LinearMap.ker α₀, ∃ x' ∈ LinearMap.ker α₀, β x x' = w}) ≤ 2 := by
    have hd := d_add_le_of_indep_ann β (LinearMap.ker α₀) ![χ₀, χ_bad] hχ_bad_ind
      fun i x hx x' hx' => by
        fin_cases i
        · change χ₀ (β x x') = 0; rw [hη]
          exact wedge_eq_zero_on_ker_comb a b
            (huv0.elim Or.inr (Or.inl ∘ neg_ne_zero.mpr))
            (LinearMap.mem_ker.mp hx) (LinearMap.mem_ker.mp hx')
        · exact vanish_on_ker_slope a b ha1 hb1 ha2 hb2 huv0 (pullForm β χ_bad)
            (fun w => by simp [pullForm, hβ])
            (fun u hu v hv => by
              change g 0 * pullForm β χ₂ u v + g 1 * pullForm β χ₃ u v = 0
              rw [hχ2_H0 u hu v hv, hχ3_H0 u hu v hv]; ring)
            (fun z hz => by
              have hgz := LinearMap.congr_fun hg ⟨z, hz⟩
              change g 0 * pullForm β χ₂ (u₀ • e₁ + v₀ • e₂) z +
                g 1 * pullForm β χ₃ (u₀ • e₁ + v₀ • e₂) z = 0 at hgz
              change g 0 * pullForm β χ₂ (u₀ • e₁ + v₀ • e₂) z +
                g 1 * pullForm β χ₃ (u₀ • e₁ + v₀ • e₂) z = 0
              exact hgz)
            x hx x' hx'
    rw [hP] at hd; omega
  let wt : L → ℕ := fun y =>
    if α₀ y = 0 then 0
    else if 3 ≤ Module.finrank (ZMod 2) (LinearMap.range (β y)) then 384
    else 0
  refine ⟨wt, fun y => ?_, ?_⟩
  · by_cases hα : α₀ y = 0
    · left; simp [wt, hα]
    · by_cases hge3 : 3 ≤ Module.finrank (ZMod 2) (LinearMap.range (β y))
      · have hy0 : y ≠ 0 := fun h0 => hα (by rw [h0, map_zero])
        simpa only [wt, hα, hge3, ite_false, ite_true] using
          validWeight_d2_ge3_bin β hL hP hm y (LinearMap.ker α₀) hy0
            (isCompl_ker_of_ne_zero α₀ hα) hd2 hge3
      · left; simp [wt, hα, hge3]
  · have sum_via_eS : ∑ y : L, wt y =
        ∑ uv : ZMod 2 × ZMod 2, ∑ z : H₀, wt (eS (uv, z)) := by
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv eS (fun q => wt (eS q)) wt fun _ => rfl).symm
    rw [sum_via_eS]
    have huv01_ne : (u₁, v₁) ≠ (u₀, v₀) := by
      rintro heq
      have h1 : u₁ = u₀ := congrArg Prod.fst heq
      have h2 : v₁ = v₀ := congrArg Prod.snd heq
      rw [h1, h2] at hli1
      rw [Fintype.linearIndependent_iff] at hli1
      exact hidx (hli1 g (by rw [Fin.sum_univ_two]; exact hg) idx)
    let uv₂ : ZMod 2 × ZMod 2 := (u₀ + u₁, v₀ + v₁)
    obtain ⟨huv2_ne0, huv2_ne0', huv2_ne1, hdet2⟩ :=
      zmod2_sum_pair_facts huv0_ne huv1_ne huv01_ne
    have hα_ne : ∀ uv : ZMod 2 × ZMod 2, uv ≠ (0, 0) → uv ≠ (u₀, v₀) →
        ∀ z : H₀, α₀ (eS (uv, z)) ≠ 0 := by
      intro ⟨u, v⟩ h1 h2 z
      have ha' : a (eS ((u, v), z)) = u := congrArg (fun q => q.1.1) (eS.symm_apply_apply _)
      have hb' : b (eS ((u, v), z)) = v := congrArg (fun q => q.1.2) (eS.symm_apply_apply _)
      have hdet := (zmod2_det_ne_zero' huv0_ne h1 h2).1
      simpa [α₀, ha', hb'] using hdet
    have hs1 : 3072 ≤ ∑ z : H₀, wt (eS ((u₁, v₁), z)) := by
      calc 3072 = 8 * 384 := by norm_num
        _ = ∑ _z : H₀, 384 := by rw [Finset.sum_const, smul_eq_mul, hcardH0]
        _ ≤ ∑ z : H₀, wt (eS ((u₁, v₁), z)) := Finset.sum_le_sum fun z _ => by
            have hge := hrho_M (u₁, v₁) huv1_ne z
            rw [finrank_span_eq_card hli1, Fintype.card_fin] at hge
            have hge3 : 3 ≤ Module.finrank (ZMod 2)
                (LinearMap.range (β (eS ((u₁, v₁), z)))) := by omega
            simp only [wt, hα_ne (u₁, v₁) huv1_ne huv01_ne z, hge3, ite_false, ite_true]
            exact le_rfl
    have hM2_ne : M uv₂ 0 ≠ 0 ∨ M uv₂ 1 ≠ 0 := by
      by_contra hall; push Not at hall
      have hg_ne : g 0 ≠ 0 ∨ g 1 ≠ 0 := by
        fin_cases idx; exact Or.inl hidx; exact Or.inr hidx
      have hkill_uv2 : g 0 • M uv₂ 0 + g 1 • M uv₂ 1 = 0 := by
        rw [hall.1, hall.2, smul_zero, smul_zero, add_zero]
      have hlin : ∀ r₁ r₂ : ZMod 2,
          g 0 • M (r₁ * u₀ + r₂ * uv₂.1, r₁ * v₀ + r₂ * uv₂.2) 0 +
          g 1 • M (r₁ * u₀ + r₂ * uv₂.1, r₁ * v₀ + r₂ * uv₂.2) 1 = 0 := by
        intro r₁ r₂; ext z
        have h' : (r₁ * u₀ + r₂ * uv₂.1) • e₁ + (r₁ * v₀ + r₂ * uv₂.2) • e₂ =
            r₁ • (u₀ • e₁ + v₀ • e₂) + r₂ • (uv₂.1 • e₁ + uv₂.2 • e₂) := by
          simp only [add_smul, smul_add, smul_smul]; abel
        have h1 := LinearMap.congr_fun hg z
        have h2 := LinearMap.congr_fun hkill_uv2 z
        change g 0 * pullForm β χ₂ ((r₁ * u₀ + r₂ * uv₂.1) • e₁ +
            (r₁ * v₀ + r₂ * uv₂.2) • e₂) z.1 +
          g 1 * pullForm β χ₃ ((r₁ * u₀ + r₂ * uv₂.1) • e₁ +
            (r₁ * v₀ + r₂ * uv₂.2) • e₂) z.1 = 0
        rw [h', map_add, map_add, map_smul, map_smul, map_smul, map_smul]
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        change g 0 * pullForm β χ₂ (u₀ • e₁ + v₀ • e₂) z.1 +
          g 1 * pullForm β χ₃ (u₀ • e₁ + v₀ • e₂) z.1 = 0 at h1
        change g 0 * pullForm β χ₂ (uv₂.1 • e₁ + uv₂.2 • e₂) z.1 +
          g 1 * pullForm β χ₃ (uv₂.1 • e₁ + uv₂.2 • e₂) z.1 = 0 at h2
        linear_combination r₁ * h1 + r₂ * h2
      have hdet : u₀ * uv₂.2 - v₀ * uv₂.1 ≠ 0 := hdet2
      apply hcomb_inj (g 0) (g 1) hg_ne
      constructor
      · have h := hlin (uv₂.2 * (u₀ * uv₂.2 - v₀ * uv₂.1)⁻¹)
          (-v₀ * (u₀ * uv₂.2 - v₀ * uv₂.1)⁻¹)
        have hx1 : uv₂.2 * (u₀ * uv₂.2 - v₀ * uv₂.1)⁻¹ * u₀ +
            -v₀ * (u₀ * uv₂.2 - v₀ * uv₂.1)⁻¹ * uv₂.1 = 1 := by
          have h1 : uv₂.2 * (u₀ * uv₂.2 - v₀ * uv₂.1)⁻¹ * u₀ +
              -v₀ * (u₀ * uv₂.2 - v₀ * uv₂.1)⁻¹ * uv₂.1 =
              (u₀ * uv₂.2 - v₀ * uv₂.1) * (u₀ * uv₂.2 - v₀ * uv₂.1)⁻¹ := by ring
          rw [h1, mul_inv_cancel₀ hdet]
        have hx2 : uv₂.2 * (u₀ * uv₂.2 - v₀ * uv₂.1)⁻¹ * v₀ +
            -v₀ * (u₀ * uv₂.2 - v₀ * uv₂.1)⁻¹ * uv₂.2 = 0 := by ring
        rw [hx1, hx2] at h; simpa [M] using h
      · have h := hlin (-uv₂.1 * (u₀ * uv₂.2 - v₀ * uv₂.1)⁻¹)
          (u₀ * (u₀ * uv₂.2 - v₀ * uv₂.1)⁻¹)
        have hx1 : -uv₂.1 * (u₀ * uv₂.2 - v₀ * uv₂.1)⁻¹ * u₀ +
            u₀ * (u₀ * uv₂.2 - v₀ * uv₂.1)⁻¹ * uv₂.1 = 0 := by ring
        have hx2 : -uv₂.1 * (u₀ * uv₂.2 - v₀ * uv₂.1)⁻¹ * v₀ +
            u₀ * (u₀ * uv₂.2 - v₀ * uv₂.1)⁻¹ * uv₂.2 = 1 := by
          have h1 : -uv₂.1 * (u₀ * uv₂.2 - v₀ * uv₂.1)⁻¹ * v₀ +
              u₀ * (u₀ * uv₂.2 - v₀ * uv₂.1)⁻¹ * uv₂.2 =
              (u₀ * uv₂.2 - v₀ * uv₂.1) * (u₀ * uv₂.2 - v₀ * uv₂.1)⁻¹ := by ring
          rw [h1, mul_inv_cancel₀ hdet]
        rw [hx1, hx2] at h; simpa [M] using h
    obtain ⟨k₂, hk2_ne⟩ : ∃ k₂ : Fin 2, M uv₂ k₂ ≠ 0 := by
      rcases hM2_ne with h | h; exact ⟨0, h⟩; exact ⟨1, h⟩
    let χ_c := ![χ₂, χ₃] k₂
    let e2 := uv₂.1 • e₁ + uv₂.2 • e₂
    let bad := Finset.univ.filter fun z : H₀ =>
      (pullForm β χ₁ e2).comp H₀.subtype + res1 z ∈ (ZMod 2 ∙ M uv₂ k₂)
    have hbad_le : bad.card ≤ 4 := by
      have hle := card_affine_preimage_le res1 (ZMod 2 ∙ M uv₂ k₂)
        ((pullForm β χ₁ e2).comp H₀.subtype) hres1_rk2
        (by rw [finrank_span_singleton hk2_ne])
      refine hle.trans (by rw [hdimH0]; norm_num)
    have hgood_card : 4 ≤ (Finset.univ \ bad).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, hcardH0]; omega
    have hs2 : 1536 ≤ ∑ z : H₀, wt (eS (uv₂, z)) := by
      calc 1536 = 4 * 384 := by norm_num
        _ ≤ (Finset.univ \ bad).card * 384 := Nat.mul_le_mul_right _ hgood_card
        _ = ∑ _z ∈ Finset.univ \ bad, 384 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ z ∈ Finset.univ \ bad, wt (eS (uv₂, z)) := Finset.sum_le_sum fun z hz => by
            have hz' : (pullForm β χ₁ e2).comp H₀.subtype + res1 z ∉
                (ZMod 2 ∙ M uv₂ k₂) := by simpa [bad] using (Finset.mem_sdiff.mp hz).2
            have huv2_or : uv₂.1 ≠ 0 ∨ uv₂.2 ≠ 0 := by
              by_contra h; push Not at h; exact huv2_ne0 (Prod.ext h.1 h.2)
            have hy : a (eS (uv₂, z)) ≠ 0 ∨ b (eS (uv₂, z)) ≠ 0 := by
              have h1 : a (eS (uv₂, z)) = uv₂.1 :=
                congrArg (fun q => q.1.1) (eS.symm_apply_apply _)
              have h2 : b (eS (uv₂, z)) = uv₂.2 :=
                congrArg (fun q => q.1.2) (eS.symm_apply_apply _)
              rw [h1, h2]; exact huv2_or
            have hge := rho_ge_one_add_finrank_H0 β χ₀ a b hab_ind hη hy ![χ₁, χ_c]
            have h1_eq : (pullForm β χ₁ (eS (uv₂, z))).comp H₀.subtype =
                (pullForm β χ₁ e2).comp H₀.subtype + res1 z := by
              ext w; simp [eS, slopeEquiv, e2, pullForm, res1, map_add]
            have hc_eq : (pullForm β χ_c (eS (uv₂, z))).comp H₀.subtype = M uv₂ k₂ := by
              ext w; fin_cases k₂
              · change pullForm β χ₂ (e2 + z.1) w.1 = pullForm β χ₂ e2 w.1
                rw [map_add, LinearMap.add_apply, hχ2_H0 z.1 z.2 w.1 w.2, add_zero]
              · change pullForm β χ₃ (e2 + z.1) w.1 = pullForm β χ₃ e2 w.1
                rw [map_add, LinearMap.add_apply, hχ3_H0 z.1 z.2 w.1 w.2, add_zero]
            have hli : LinearIndependent (ZMod 2) (fun i : Fin 2 =>
                (pullForm β (![χ₁, χ_c] i) (eS (uv₂, z))).comp H₀.subtype) := by
              rw [Fintype.linearIndependent_iff]; intro h hh
              rw [Fin.sum_univ_two] at hh
              change h 0 • (pullForm β χ₁ (eS (uv₂, z))).comp H₀.subtype +
                h 1 • (pullForm β χ_c (eS (uv₂, z))).comp H₀.subtype = 0 at hh
              rw [h1_eq, hc_eq] at hh
              by_cases hh0 : h 0 = 0
              · rw [hh0, zero_smul, zero_add] at hh
                have hh1 : h 1 = 0 := (smul_eq_zero.mp hh).resolve_right hk2_ne
                intro i; fin_cases i; exact hh0; exact hh1
              · exfalso; apply hz'
                have h1' := zmod2_eq_one_of_ne_zero hh0
                rw [h1', one_smul] at hh
                have heq : (pullForm β χ₁ e2).comp H₀.subtype + res1 z = h 1 • M uv₂ k₂ := by
                  have h' := eq_neg_of_add_eq_zero_left hh
                  have hneg : -(h 1 • M uv₂ k₂) = h 1 • M uv₂ k₂ := by
                    ext w; change -(h 1 * M uv₂ k₂ w) = h 1 * M uv₂ k₂ w
                    exact zmod2_neg_eq _
                  exact h'.trans hneg
                rw [heq]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
            have h2 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
                (Set.range fun i : Fin 2 =>
                  (pullForm β (![χ₁, χ_c] i) (eS (uv₂, z))).comp H₀.subtype)) = 2 := by
              rw [finrank_span_eq_card hli, Fintype.card_fin]
            have hge3 : 3 ≤ Module.finrank (ZMod 2) (LinearMap.range (β (eS (uv₂, z)))) := by
              dsimp only at hge; dsimp only [H₀] at h2; rw [h2] at hge; omega
            simp only [wt, hα_ne uv₂ huv2_ne0 huv2_ne0' z, hge3, ite_false, ite_true]
            exact le_rfl
        _ ≤ ∑ z : H₀, wt (eS (uv₂, z)) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    calc 2 ^ (5 + 7) ≤ 3072 + 1536 := by norm_num
      _ ≤ (∑ z : H₀, wt (eS ((u₁, v₁), z))) + (∑ z : H₀, wt (eS (uv₂, z))) :=
          Nat.add_le_add hs1 hs2
      _ = ∑ uv ∈ ({(u₁, v₁), uv₂} : Finset (ZMod 2 × ZMod 2)),
            ∑ z : H₀, wt (eS (uv, z)) := by
          rw [Finset.sum_pair huv2_ne1.symm]
      _ ≤ ∑ uv : ZMod 2 × ZMod 2, ∑ z : H₀, wt (eS (uv, z)) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

private theorem avg_four_forms_five_bin_r1_sub1c {L P : Type*}
    [AddCommGroup L] [Module (ZMod 2) L] [Finite L]
    [AddCommGroup P] [Module (ZMod 2) P] [Finite P]
    (β : L →ₗ[ZMod 2] L →ₗ[ZMod 2] P)
    (hβ : ∀ x, β x x = 0)
    (hL : Module.finrank (ZMod 2) L = 5)
    (hP : Module.finrank (ZMod 2) P = 4)
    {m : ℕ} (hm : 4 ≤ m)
    (χ₀ χ₁ χ₂ χ₃ : P →ₗ[ZMod 2] ZMod 2)
    (a b : L →ₗ[ZMod 2] ZMod 2)
    (hη : ∀ x y : L, χ₀ (β x y) = a x * b y - a y * b x)
    (e₁ e₂ : L) (ha1 : a e₁ = 1) (hb1 : b e₁ = 0) (ha2 : a e₂ = 0) (hb2 : b e₂ = 1)
    (hχ2_H0 : ∀ u ∈ a.ker ⊓ b.ker, ∀ v ∈ a.ker ⊓ b.ker, pullForm β χ₂ u v = 0)
    (hχ3_H0 : ∀ u ∈ a.ker ⊓ b.ker, ∀ v ∈ a.ker ⊓ b.ker, pullForm β χ₃ u v = 0)
    (hres1_ne : ¬ ∀ u ∈ a.ker ⊓ b.ker, ∀ v ∈ a.ker ⊓ b.ker, pullForm β χ₁ u v = 0)
    (hcomb_inj : ∀ c₁ c₂ : ZMod 2, (c₁ ≠ 0 ∨ c₂ ≠ 0) →
      ¬ (c₁ • (pullForm β χ₂ e₁).comp (a.ker ⊓ b.ker).subtype +
          c₂ • (pullForm β χ₃ e₁).comp (a.ker ⊓ b.ker).subtype = 0 ∧
         c₁ • (pullForm β χ₂ e₂).comp (a.ker ⊓ b.ker).subtype +
          c₂ • (pullForm β χ₃ e₂).comp (a.ker ⊓ b.ker).subtype = 0))
    (hex_rk2 : ∀ uv : ZMod 2 × ZMod 2, uv ≠ (0, 0) →
      ¬ LinearIndependent (ZMod 2) (fun i : Fin 2 =>
        (pullForm β (![χ₂, χ₃] i) (uv.1 • e₁ + uv.2 • e₂)).comp (a.ker ⊓ b.ker).subtype)) :
    letI : Fintype L := Fintype.ofFinite L
    ∃ wt : L → ℕ, (∀ y, validWeight β m (wt y) y) ∧
      2 ^ (5 + 7) ≤ ∑ y : L, wt y := by
  classical
  let : Fintype L := Fintype.ofFinite L
  let H₀ : Submodule (ZMod 2) L := a.ker ⊓ b.ker
  let eS := slopeEquiv a b ha1 hb1 ha2 hb2
  let M : ZMod 2 × ZMod 2 → Fin 2 → (H₀ →ₗ[ZMod 2] ZMod 2) := fun uv i =>
    (pullForm β (![χ₂, χ₃] i) (uv.1 • e₁ + uv.2 • e₂)).comp H₀.subtype
  have hrk_all : ∀ u v : ZMod 2,
      ¬ LinearIndependent (ZMod 2) (fun i : Fin 2 => u • M (1, 0) i + v • M (0, 1) i) := by
    intro u v
    have heq : (fun i : Fin 2 => u • M (1, 0) i + v • M (0, 1) i) = M (u, v) := by
      funext i; ext z; simp [M, pullForm, map_add, map_smul]
    rw [heq]
    by_cases huv : (u, v) = (0, 0)
    · rw [huv]; intro hli; exact hli.ne_zero 0 (by ext z; simp [M])
    · exact hex_rk2 (u, v) huv
  rcases two_rank1_pencils_common_ker_or_line (M (1, 0)) (M (0, 1)) hrk_all with
    ⟨c₀, c₁, hne, h1, h2⟩ | ⟨f₀, hf₀⟩
  · exfalso; apply hcomb_inj c₀ c₁ hne
    exact ⟨by simpa [M] using h1, by simpa [M] using h2⟩
  · have hf0_ne : f₀ ≠ 0 := by
      intro h0; apply hcomb_inj 1 0 (Or.inl one_ne_zero)
      obtain ⟨⟨a0, ha0⟩, ⟨b0, hb0⟩⟩ := hf₀ 0
      exact ⟨by simpa [M, h0] using ha0, by simpa [M, h0] using hb0⟩
    let c : L →ₗ[ZMod 2] ZMod 2 :=
      f₀.comp ((LinearMap.snd (ZMod 2) (ZMod 2 × ZMod 2) H₀).comp eS.symm.toLinearMap)
    have hc_e1 : c e₁ = 0 := by
      change f₀ (eS.symm e₁).2 = 0
      have he1 : eS.symm e₁ = ((1, 0), 0) :=
        eS.injective (by rw [eS.apply_symm_apply]; simp [eS, slopeEquiv])
      rw [he1]; exact map_zero f₀
    have hc_e2 : c e₂ = 0 := by
      change f₀ (eS.symm e₂).2 = 0
      have he2 : eS.symm e₂ = ((0, 1), 0) :=
        eS.injective (by rw [eS.apply_symm_apply]; simp [eS, slopeEquiv])
      rw [he2]; exact map_zero f₀
    have hc_H0 : ∀ z : H₀, c z.1 = f₀ z := fun z => by
      change f₀ (eS.symm z.1).2 = f₀ z
      have hz : eS.symm z.1 = ((0, 0), z) :=
        eS.injective (by rw [eS.apply_symm_apply]; simp [eS, slopeEquiv])
      rw [hz]
    obtain ⟨⟨k10, hk10⟩, ⟨k20, hk20⟩⟩ := hf₀ 0
    obtain ⟨⟨k11, hk11⟩, ⟨k21, hk21⟩⟩ := hf₀ 1
    let d₁ := pullForm β χ₂ e₁ e₂; let d₂ := pullForm β χ₃ e₁ e₂
    have hχ2_form : ∀ x y : L, pullForm β χ₂ x y =
        d₁ * (a x * b y - a y * b x) +
        k10 * (a x * c y - a y * c x) + k20 * (b x * c y - b y * c x) := by
      intro x y
      have hx : x = a x • e₁ + b x • e₂ + (eS.symm x).2.1 := (eS.apply_symm_apply x).symm
      have hy : y = a y • e₁ + b y • e₂ + (eS.symm y).2.1 := (eS.apply_symm_apply y).symm
      have he1z : ∀ z : H₀, pullForm β χ₂ e₁ z.1 = k10 * c z.1 := fun z => by
        rw [hc_H0 z]; simpa [M, pullForm] using LinearMap.congr_fun hk10 z
      have he2z : ∀ z : H₀, pullForm β χ₂ e₂ z.1 = k20 * c z.1 := fun z => by
        rw [hc_H0 z]; simpa [M, pullForm] using LinearMap.congr_fun hk20 z
      have hze1 : ∀ z : H₀, pullForm β χ₂ z.1 e₁ = -(k10 * c z.1) := fun z => by
        rw [alt_skew (pullForm β χ₂) (fun w => by simp [pullForm, hβ]), he1z z]
      have hze2 : ∀ z : H₀, pullForm β χ₂ z.1 e₂ = -(k20 * c z.1) := fun z => by
        rw [alt_skew (pullForm β χ₂) (fun w => by simp [pullForm, hβ]), he2z z]
      have h21 : pullForm β χ₂ e₂ e₁ = -d₁ :=
        alt_skew (pullForm β χ₂) (fun w => by simp [pullForm, hβ]) e₁ e₂
      have hcx : c x = c (eS.symm x).2.1 := by
        conv_lhs => rw [hx]; simp [map_add, map_smul, hc_e1, hc_e2]
      have hcy : c y = c (eS.symm y).2.1 := by
        conv_lhs => rw [hy]; simp [map_add, map_smul, hc_e1, hc_e2]
      conv_lhs => rw [hx, hy]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        show pullForm β χ₂ e₁ e₁ = 0 from by simp [pullForm, hβ],
        show pullForm β χ₂ e₂ e₂ = 0 from by simp [pullForm, hβ],
        h21, he1z, he2z, hze1, hze2, hχ2_H0 _ (eS.symm x).2.2 _ (eS.symm y).2.2,
        smul_eq_mul, mul_zero, add_zero, zero_add]
      rw [hcx, hcy]
      dsimp only [d₁]; ring
    have hχ3_form : ∀ x y : L, pullForm β χ₃ x y =
        d₂ * (a x * b y - a y * b x) +
        k11 * (a x * c y - a y * c x) + k21 * (b x * c y - b y * c x) := by
      intro x y
      have hx : x = a x • e₁ + b x • e₂ + (eS.symm x).2.1 := (eS.apply_symm_apply x).symm
      have hy : y = a y • e₁ + b y • e₂ + (eS.symm y).2.1 := (eS.apply_symm_apply y).symm
      have he1z : ∀ z : H₀, pullForm β χ₃ e₁ z.1 = k11 * c z.1 := fun z => by
        rw [hc_H0 z]; simpa [M, pullForm] using LinearMap.congr_fun hk11 z
      have he2z : ∀ z : H₀, pullForm β χ₃ e₂ z.1 = k21 * c z.1 := fun z => by
        rw [hc_H0 z]; simpa [M, pullForm] using LinearMap.congr_fun hk21 z
      have hze1 : ∀ z : H₀, pullForm β χ₃ z.1 e₁ = -(k11 * c z.1) := fun z => by
        rw [alt_skew (pullForm β χ₃) (fun w => by simp [pullForm, hβ]), he1z z]
      have hze2 : ∀ z : H₀, pullForm β χ₃ z.1 e₂ = -(k21 * c z.1) := fun z => by
        rw [alt_skew (pullForm β χ₃) (fun w => by simp [pullForm, hβ]), he2z z]
      have h21 : pullForm β χ₃ e₂ e₁ = -d₂ :=
        alt_skew (pullForm β χ₃) (fun w => by simp [pullForm, hβ]) e₁ e₂
      have hcx : c x = c (eS.symm x).2.1 := by
        conv_lhs => rw [hx]; simp [map_add, map_smul, hc_e1, hc_e2]
      have hcy : c y = c (eS.symm y).2.1 := by
        conv_lhs => rw [hy]; simp [map_add, map_smul, hc_e1, hc_e2]
      conv_lhs => rw [hx, hy]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        show pullForm β χ₃ e₁ e₁ = 0 from by simp [pullForm, hβ],
        show pullForm β χ₃ e₂ e₂ = 0 from by simp [pullForm, hβ],
        h21, he1z, he2z, hze1, hze2, hχ3_H0 _ (eS.symm x).2.2 _ (eS.symm y).2.2,
        smul_eq_mul, mul_zero, add_zero, zero_add]
      rw [hcx, hcy]
      dsimp only [d₂]; ring
    have hdetK : k10 * k21 - k20 * k11 ≠ 0 := by
      intro hdet
      by_cases h1 : k10 ≠ 0 ∨ k20 ≠ 0
      · rcases h1 with hk10_ne | hk20_ne
        · apply hcomb_inj (-k11) k10 (Or.inr hk10_ne)
          constructor
          · ext z
            have h0 := LinearMap.congr_fun hk10 z
            have h1' := LinearMap.congr_fun hk11 z
            simp only [M, one_smul, zero_smul, add_zero, Matrix.cons_val_zero,
              Matrix.cons_val_one, LinearMap.comp_apply, Submodule.coe_subtype,
              LinearMap.smul_apply, smul_eq_mul] at h0 h1'
            change (-k11) * (pullForm β χ₂ e₁ z.1) + k10 * (pullForm β χ₃ e₁ z.1) = 0
            rw [h0, h1']; ring
          · ext z
            have h0 := LinearMap.congr_fun hk20 z
            have h1' := LinearMap.congr_fun hk21 z
            simp only [M, one_smul, zero_smul, zero_add, Matrix.cons_val_zero,
              Matrix.cons_val_one, LinearMap.comp_apply, Submodule.coe_subtype,
              LinearMap.smul_apply, smul_eq_mul] at h0 h1'
            change (-k11) * (pullForm β χ₂ e₂ z.1) + k10 * (pullForm β χ₃ e₂ z.1) = 0
            rw [h0, h1']; linear_combination hdet * f₀ z
        · apply hcomb_inj (-k21) k20 (Or.inr hk20_ne)
          constructor
          · ext z
            have h0 := LinearMap.congr_fun hk10 z
            have h1' := LinearMap.congr_fun hk11 z
            simp only [M, one_smul, zero_smul, add_zero, Matrix.cons_val_zero,
              Matrix.cons_val_one, LinearMap.comp_apply, Submodule.coe_subtype,
              LinearMap.smul_apply, smul_eq_mul] at h0 h1'
            change (-k21) * (pullForm β χ₂ e₁ z.1) + k20 * (pullForm β χ₃ e₁ z.1) = 0
            rw [h0, h1']; linear_combination -hdet * f₀ z
          · ext z
            have h0 := LinearMap.congr_fun hk20 z
            have h1' := LinearMap.congr_fun hk21 z
            simp only [M, one_smul, zero_smul, zero_add, Matrix.cons_val_zero,
              Matrix.cons_val_one, LinearMap.comp_apply, Submodule.coe_subtype,
              LinearMap.smul_apply, smul_eq_mul] at h0 h1'
            change (-k21) * (pullForm β χ₂ e₂ z.1) + k20 * (pullForm β χ₃ e₂ z.1) = 0
            rw [h0, h1']; ring
      · push Not at h1
        apply hcomb_inj 1 0 (Or.inl one_ne_zero)
        exact ⟨by simpa [M, h1.1] using hk10, by simpa [M, h1.2] using hk20⟩
    let ξ_ac : P →ₗ[ZMod 2] ZMod 2 :=
      (k21 * (k10 * k21 - k20 * k11)⁻¹) • (χ₂ - d₁ • χ₀) -
      (k20 * (k10 * k21 - k20 * k11)⁻¹) • (χ₃ - d₂ • χ₀)
    let ξ_bc : P →ₗ[ZMod 2] ZMod 2 :=
      (-k11 * (k10 * k21 - k20 * k11)⁻¹) • (χ₂ - d₁ • χ₀) +
      (k10 * (k10 * k21 - k20 * k11)⁻¹) • (χ₃ - d₂ • χ₀)
    have hξ_ac : ∀ x y : L, pullForm β ξ_ac x y = a x * c y - a y * c x := fun x y => by
      change (k21 * (k10 * k21 - k20 * k11)⁻¹) *
          (pullForm β χ₂ x y - d₁ * pullForm β χ₀ x y) -
        (k20 * (k10 * k21 - k20 * k11)⁻¹) *
          (pullForm β χ₃ x y - d₂ * pullForm β χ₀ x y) = _
      have h1 : (k21 * (k10 * k21 - k20 * k11)⁻¹) *
          (pullForm β χ₂ x y - d₁ * pullForm β χ₀ x y) -
        (k20 * (k10 * k21 - k20 * k11)⁻¹) *
          (pullForm β χ₃ x y - d₂ * pullForm β χ₀ x y) =
          ((k10 * k21 - k20 * k11) * (k10 * k21 - k20 * k11)⁻¹) *
          (a x * c y - a y * c x) := by
        rw [hχ2_form, hχ3_form, show pullForm β χ₀ x y = a x * b y - a y * b x from hη x y]
        ring
      rw [h1, mul_inv_cancel₀ hdetK, one_mul]
    have hξ_bc : ∀ x y : L, pullForm β ξ_bc x y = b x * c y - b y * c x := fun x y => by
      change (-k11 * (k10 * k21 - k20 * k11)⁻¹) *
          (pullForm β χ₂ x y - d₁ * pullForm β χ₀ x y) +
        (k10 * (k10 * k21 - k20 * k11)⁻¹) *
          (pullForm β χ₃ x y - d₂ * pullForm β χ₀ x y) = _
      have h1 : (-k11 * (k10 * k21 - k20 * k11)⁻¹) *
          (pullForm β χ₂ x y - d₁ * pullForm β χ₀ x y) +
        (k10 * (k10 * k21 - k20 * k11)⁻¹) *
          (pullForm β χ₃ x y - d₂ * pullForm β χ₀ x y) =
          ((k10 * k21 - k20 * k11) * (k10 * k21 - k20 * k11)⁻¹) *
          (b x * c y - b y * c x) := by
        rw [hχ2_form, hχ3_form, show pullForm β χ₀ x y = a x * b y - a y * b x from hη x y]
        ring
      rw [h1, mul_inv_cancel₀ hdetK, one_mul]
    obtain ⟨z₀, hz₀⟩ : ∃ z₀ : H₀, f₀ z₀ ≠ 0 := by
      by_contra h; push Not at h; exact hf0_ne (LinearMap.ext h)
    let e₃ : L := (f₀ z₀)⁻¹ • z₀.1
    have ha3 : a e₃ = 0 := by simp [e₃, LinearMap.mem_ker.mp z₀.2.1]
    have hb3 : b e₃ = 0 := by simp [e₃, LinearMap.mem_ker.mp z₀.2.2]
    have hc3 : c e₃ = 1 := by simp [e₃, hc_H0, inv_mul_cancel₀ hz₀]
    have hξ_ind : LinearIndependent (ZMod 2) ![χ₀, ξ_ac, ξ_bc] := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      rw [Fin.sum_univ_three] at hg
      have h0 : ∀ x y : L, g 0 * (a x * b y - a y * b x) +
          g 1 * (a x * c y - a y * c x) + g 2 * (b x * c y - b y * c x) = 0 := by
        intro x y
        have hxy := congrArg (fun f => pullForm β f x y) hg
        change g 0 * pullForm β χ₀ x y + g 1 * pullForm β ξ_ac x y +
          g 2 * pullForm β ξ_bc x y = 0 at hxy
        rwa [show pullForm β χ₀ x y = a x * b y - a y * b x from hη x y,
          hξ_ac, hξ_bc] at hxy
      have hg0 : g 0 = 0 := by simpa [ha1, hb1, hc_e1, ha2, hb2, hc_e2] using h0 e₁ e₂
      have hg1 : g 1 = 0 := by simpa [ha1, hb1, hc_e1, ha3, hb3, hc3] using h0 e₁ e₃
      have hg2 : g 2 = 0 := by simpa [ha2, hb2, hc_e2, ha3, hb3, hc3] using h0 e₂ e₃
      intro i; fin_cases i; exact hg0; exact hg1; exact hg2
    let proj3 : L →ₗ[ZMod 2] (ZMod 2 × ZMod 2 × ZMod 2) := a.prod (b.prod c)
    have hproj3_surj : Function.Surjective proj3 := fun ⟨u, v, w⟩ =>
      ⟨u • e₁ + v • e₂ + w • e₃, by
        ext <;> simp [proj3, ha1, hb1, hc_e1, ha2, hb2, hc_e2, ha3, hb3, hc3]⟩
    let Tperp : Submodule (ZMod 2) L := LinearMap.ker proj3
    have hTperp_card : (Finset.univ.filter fun y : L => proj3 y = 0).card = 4 := by
      have hEq : (Finset.univ.filter fun y : L => proj3 y = 0).card = Nat.card Tperp := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        congr 1; ext y; simp [Tperp, LinearMap.mem_ker]
      have h1 := LinearMap.finrank_range_add_finrank_ker proj3
      rw [LinearMap.range_eq_top.mpr hproj3_surj, finrank_top, Module.finrank_prod,
        Module.finrank_prod, Module.finrank_self, hL] at h1
      have hdimT : Module.finrank (ZMod 2) Tperp = 2 := by
        change Module.finrank (ZMod 2) (LinearMap.ker proj3) = 2; omega
      rw [hEq, natCard_eq_pow_finrank (p := 2), hdimT]; norm_num
    let φ1 : L →ₗ[ZMod 2] (Tperp →ₗ[ZMod 2] ZMod 2) :=
      { toFun := fun y => (pullForm β χ₁ y).comp Tperp.subtype
        map_add' := fun _ _ => LinearMap.ext fun _ => by simp
        map_smul' := fun _ _ => LinearMap.ext fun _ => by simp }
    have hφ1_ne : φ1 ≠ 0 := by
      intro h0
      apply hres1_ne; intro u hu v hv
      have hdecompH : ∀ z : H₀, z.1 - f₀ z • e₃ ∈ Tperp := fun z => by
        refine LinearMap.mem_ker.mpr (Prod.ext ?_ (Prod.ext ?_ ?_))
        · simp [proj3, LinearMap.mem_ker.mp z.2.1, ha3]
        · simp [proj3, LinearMap.mem_ker.mp z.2.2, hb3]
        · simp [proj3, hc_H0, hc3]
      let ku : Tperp := ⟨u - f₀ ⟨u, hu⟩ • e₃, hdecompH ⟨u, hu⟩⟩
      let kv : Tperp := ⟨v - f₀ ⟨v, hv⟩ • e₃, hdecompH ⟨v, hv⟩⟩
      have hu' : u = f₀ ⟨u, hu⟩ • e₃ + ku.1 := by dsimp only [ku]; abel
      have hv' : v = f₀ ⟨v, hv⟩ • e₃ + kv.1 := by dsimp only [kv]; abel
      have hkill : ∀ (x : L) (k : Tperp), pullForm β χ₁ x k.1 = 0 := fun x k =>
        LinearMap.congr_fun (LinearMap.congr_fun h0 x) k
      have hkill' : ∀ (k : Tperp) (x : L), pullForm β χ₁ k.1 x = 0 := fun k x => by
        rw [alt_skew (pullForm β χ₁) (fun w => by simp [pullForm, hβ]), hkill x k, neg_zero]
      conv_lhs => rw [hu', hv']
      simp [map_add, map_smul, show pullForm β χ₁ e₃ e₃ = 0 from by simp [pullForm, hβ],
        hkill, hkill']
    let eT := Module.finBasis (ZMod 2) Tperp
    let φ1Mat : L →ₗ[ZMod 2] (Fin (Module.finrank (ZMod 2) Tperp) → ZMod 2) :=
      { toFun := fun y i => pullForm β χ₁ y (eT i).1
        map_add' := fun _ _ => funext fun _ => by simp [pullForm]
        map_smul' := fun _ _ => funext fun _ => by simp [pullForm] }
    have hφ1_zero : ∀ y : L, φ1 y = 0 ↔ φ1Mat y = 0 := fun y =>
      ⟨fun h => funext fun i => LinearMap.congr_fun h (eT i),
       fun h => eT.ext fun i => congrFun h i⟩
    have hkerφ1_card : (Finset.univ.filter fun y : L => φ1 y = 0).card ≤ 16 := by
      have hEq : (Finset.univ.filter fun y : L => φ1 y = 0).card =
          Nat.card (LinearMap.ker φ1Mat) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        congr 1; ext y; simp [LinearMap.mem_ker, hφ1_zero]
      have h1 := LinearMap.finrank_range_add_finrank_ker φ1Mat
      rw [hL] at h1
      have hpos : 0 < Module.finrank (ZMod 2) (LinearMap.range φ1Mat) := by
        by_contra h0; push Not at h0
        have hbot : LinearMap.range φ1Mat = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
        apply hφ1_ne; refine LinearMap.ext fun y => (hφ1_zero y).mpr ?_
        exact (Submodule.mem_bot _).mp (hbot ▸ LinearMap.mem_range_self φ1Mat y)
      rw [hEq, natCard_eq_pow_finrank (p := 2)]
      exact (Nat.pow_le_pow_right (by norm_num) (by omega :
        Module.finrank (ZMod 2) (LinearMap.ker φ1Mat) ≤ 4)).trans (by norm_num)
    let good := Finset.univ.filter fun y : L => φ1 y ≠ 0 ∧ proj3 y ≠ 0
    have hgood_card : 12 ≤ good.card := by
      have hcardL : (Finset.univ : Finset L).card = 32 := by
        rw [card_univ_eq_pow_finrank (p := 2), hL]; norm_num
      let bad := (Finset.univ.filter fun y : L => φ1 y = 0) ∪
        (Finset.univ.filter fun y : L => proj3 y = 0)
      have hbad_le : bad.card ≤ 20 := (Finset.card_union_le _ _).trans (by omega)
      have hcomp : good = Finset.univ \ bad := by ext y; simp [good, bad, not_or]
      rw [hcomp, Finset.card_sdiff, Finset.inter_univ, hcardL]; omega
    let wt : L → ℕ := fun y => if φ1 y ≠ 0 ∧ proj3 y ≠ 0 then 384 else 0
    refine ⟨wt, fun y => ?_, ?_⟩
    · by_cases hg : φ1 y ≠ 0 ∧ proj3 y ≠ 0
      · obtain ⟨hφy, hp0⟩ := hg
        have hy0 : y ≠ 0 := fun h0 => hp0 (by rw [h0, map_zero])
        have h3or : a y ≠ 0 ∨ b y ≠ 0 ∨ c y ≠ 0 := by
          by_contra hall; push Not at hall
          exact hp0 (Prod.ext hall.1 (Prod.ext hall.2.1 hall.2.2))
        have hS2 : ∃ S : Submodule (ZMod 2) L, IsCompl (ZMod 2 ∙ y) S ∧
            Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
              {w : P | ∃ u ∈ S, ∃ v ∈ S, β u v = w}) ≤ 2 := by
          rcases h3or with ha' | hb' | hc'
          · refine ⟨LinearMap.ker a, isCompl_ker_of_ne_zero a ha', ?_⟩
            have hli2 : LinearIndependent (ZMod 2) ![χ₀, ξ_ac] := by
              rw [Fintype.linearIndependent_iff]; intro g hg
              rw [Fin.sum_univ_two] at hg
              rw [Fintype.linearIndependent_iff] at hξ_ind
              have h0 := hξ_ind ![g 0, g 1, 0] (by
                rw [Fin.sum_univ_three]
                change g 0 • χ₀ + g 1 • ξ_ac + (0 : ZMod 2) • ξ_bc = 0
                rw [zero_smul, add_zero]; exact hg)
              intro i; fin_cases i; exact h0 0; exact h0 1
            have hd := d_add_le_of_indep_ann β (LinearMap.ker a) ![χ₀, ξ_ac] hli2
              fun i u hu v hv => by
                fin_cases i
                · change χ₀ (β u v) = 0
                  rw [hη, LinearMap.mem_ker.mp hu, LinearMap.mem_ker.mp hv]; ring
                · change pullForm β ξ_ac u v = 0
                  rw [hξ_ac, LinearMap.mem_ker.mp hu, LinearMap.mem_ker.mp hv]; ring
            rw [hP] at hd; omega
          · refine ⟨LinearMap.ker b, isCompl_ker_of_ne_zero b hb', ?_⟩
            have hli2 : LinearIndependent (ZMod 2) ![χ₀, ξ_bc] := by
              rw [Fintype.linearIndependent_iff]; intro g hg
              rw [Fin.sum_univ_two] at hg
              rw [Fintype.linearIndependent_iff] at hξ_ind
              have h0 := hξ_ind ![g 0, 0, g 1] (by
                rw [Fin.sum_univ_three]
                change g 0 • χ₀ + (0 : ZMod 2) • ξ_ac + g 1 • ξ_bc = 0
                rw [zero_smul, add_zero]; exact hg)
              intro i; fin_cases i; exact h0 0; exact h0 2
            have hd := d_add_le_of_indep_ann β (LinearMap.ker b) ![χ₀, ξ_bc] hli2
              fun i u hu v hv => by
                fin_cases i
                · change χ₀ (β u v) = 0
                  rw [hη, LinearMap.mem_ker.mp hu, LinearMap.mem_ker.mp hv]; ring
                · change pullForm β ξ_bc u v = 0
                  rw [hξ_bc, LinearMap.mem_ker.mp hu, LinearMap.mem_ker.mp hv]; ring
            rw [hP] at hd; omega
          · refine ⟨LinearMap.ker c, isCompl_ker_of_ne_zero c hc', ?_⟩
            have hli2 : LinearIndependent (ZMod 2) ![ξ_ac, ξ_bc] := by
              rw [Fintype.linearIndependent_iff]; intro g hg
              rw [Fin.sum_univ_two] at hg
              rw [Fintype.linearIndependent_iff] at hξ_ind
              have h0 := hξ_ind ![0, g 0, g 1] (by
                rw [Fin.sum_univ_three]
                change (0 : ZMod 2) • χ₀ + g 0 • ξ_ac + g 1 • ξ_bc = 0
                rw [zero_smul, zero_add]; exact hg)
              intro i; fin_cases i; exact h0 1; exact h0 2
            have hd := d_add_le_of_indep_ann β (LinearMap.ker c) ![ξ_ac, ξ_bc] hli2
              fun i u hu v hv => by
                fin_cases i
                · change pullForm β ξ_ac u v = 0
                  rw [hξ_ac, LinearMap.mem_ker.mp hu, LinearMap.mem_ker.mp hv]; ring
                · change pullForm β ξ_bc u v = 0
                  rw [hξ_bc, LinearMap.mem_ker.mp hu, LinearMap.mem_ker.mp hv]; ring
            rw [hP] at hd; omega
        have hge3 : 3 ≤ Module.finrank (ZMod 2) (LinearMap.range (β y)) := by
          rw [rho_eq_finrank_eval_pull]
          let ev : (P →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (L →ₗ[ZMod 2] ZMod 2) :=
            LinearMap.flip (pullForm β) y
          have hli3 : ∀ (ψ₁ ψ₂ : P →ₗ[ZMod 2] ZMod 2),
              LinearIndependent (ZMod 2) ![ev ψ₁, ev ψ₂] →
              (∀ k : Tperp, pullForm β ψ₁ y k.1 = 0 ∧ pullForm β ψ₂ y k.1 = 0) →
              3 ≤ Module.finrank (ZMod 2) (LinearMap.range ev) := by
            intro ψ₁ ψ₂ hli12 hvanK
            have hli' : LinearIndependent (ZMod 2) ![ev ψ₁, ev ψ₂, ev χ₁] := by
              rw [Fintype.linearIndependent_iff]; intro g hg
              rw [Fin.sum_univ_three] at hg
              have hg2 : g 2 = 0 := by
                by_contra h2
                have h2' := zmod2_eq_one_of_ne_zero h2
                apply hφy; refine LinearMap.ext fun k => ?_
                have hk := LinearMap.congr_fun hg k.1
                change g 0 * pullForm β ψ₁ y k.1 + g 1 * pullForm β ψ₂ y k.1 +
                  g 2 * pullForm β χ₁ y k.1 = 0 at hk
                rw [(hvanK k).1, (hvanK k).2, h2', mul_zero, mul_zero, zero_add, zero_add,
                  one_mul] at hk
                exact hk
              rw [hg2, zero_smul, add_zero] at hg
              rw [Fintype.linearIndependent_iff] at hli12
              have h12 := hli12 ![g 0, g 1] (by rw [Fin.sum_univ_two]; exact hg)
              intro i; fin_cases i; exact h12 0; exact h12 1; exact hg2
            have hsub : Submodule.span (ZMod 2) (Set.range ![ev ψ₁, ev ψ₂, ev χ₁]) ≤
                LinearMap.range ev := by
              rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
              fin_cases i
              · exact LinearMap.mem_range_self ev ψ₁
              · exact LinearMap.mem_range_self ev ψ₂
              · exact LinearMap.mem_range_self ev χ₁
            have h3 : Module.finrank (ZMod 2)
                (Submodule.span (ZMod 2) (Set.range ![ev ψ₁, ev ψ₂, ev χ₁])) = 3 := by
              rw [finrank_span_eq_card hli', Fintype.card_fin]
            exact h3.symm.trans_le (Submodule.finrank_mono hsub)
          have hk_abc : ∀ k : Tperp, a k.1 = 0 ∧ b k.1 = 0 ∧ c k.1 = 0 := fun k => by
            have h := LinearMap.mem_ker.mp k.2
            exact ⟨congrArg Prod.fst h, congrArg (fun q => q.2.1) h,
              congrArg (fun q => q.2.2) h⟩
          rcases h3or with ha' | hb' | hc'
          · refine hli3 χ₀ ξ_ac ?_ fun k => by
              obtain ⟨ha0, hb0, hc0⟩ := hk_abc k
              exact ⟨by change χ₀ (β y k.1) = 0; rw [hη, ha0, hb0]; ring,
                by rw [hξ_ac, ha0, hc0]; ring⟩
            rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
            have hg0 : g 0 = 0 := by
              have h := LinearMap.congr_fun hg e₂
              change g 0 * pullForm β χ₀ y e₂ + g 1 * pullForm β ξ_ac y e₂ = 0 at h
              rw [show pullForm β χ₀ y e₂ = a y * b e₂ - a e₂ * b y from hη y e₂,
                hξ_ac, ha2, hb2, hc_e2] at h
              have h' : g 0 * a y = 0 := by linear_combination h
              exact (mul_eq_zero.mp h').resolve_right ha'
            have hg1 : g 1 = 0 := by
              have h := LinearMap.congr_fun hg e₃
              change g 0 * pullForm β χ₀ y e₃ + g 1 * pullForm β ξ_ac y e₃ = 0 at h
              rw [show pullForm β χ₀ y e₃ = a y * b e₃ - a e₃ * b y from hη y e₃,
                hξ_ac, ha3, hb3, hc3] at h
              have h' : g 1 * a y = 0 := by linear_combination h
              exact (mul_eq_zero.mp h').resolve_right ha'
            intro i; fin_cases i; exact hg0; exact hg1
          · refine hli3 χ₀ ξ_bc ?_ fun k => by
              obtain ⟨ha0, hb0, hc0⟩ := hk_abc k
              exact ⟨by change χ₀ (β y k.1) = 0; rw [hη, ha0, hb0]; ring,
                by rw [hξ_bc, hb0, hc0]; ring⟩
            rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
            have hg0 : g 0 = 0 := by
              have h := LinearMap.congr_fun hg e₁
              change g 0 * pullForm β χ₀ y e₁ + g 1 * pullForm β ξ_bc y e₁ = 0 at h
              rw [show pullForm β χ₀ y e₁ = a y * b e₁ - a e₁ * b y from hη y e₁,
                hξ_bc, ha1, hb1, hc_e1] at h
              have h' : g 0 * b y = 0 := by linear_combination -h
              exact (mul_eq_zero.mp h').resolve_right hb'
            have hg1 : g 1 = 0 := by
              have h := LinearMap.congr_fun hg e₃
              change g 0 * pullForm β χ₀ y e₃ + g 1 * pullForm β ξ_bc y e₃ = 0 at h
              rw [show pullForm β χ₀ y e₃ = a y * b e₃ - a e₃ * b y from hη y e₃,
                hξ_bc, ha3, hb3, hc3] at h
              have h' : g 1 * b y = 0 := by linear_combination h
              exact (mul_eq_zero.mp h').resolve_right hb'
            intro i; fin_cases i; exact hg0; exact hg1
          · refine hli3 ξ_ac ξ_bc ?_ fun k => by
              obtain ⟨ha0, hb0, hc0⟩ := hk_abc k
              exact ⟨by rw [hξ_ac, ha0, hc0]; ring, by rw [hξ_bc, hb0, hc0]; ring⟩
            rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
            have hg0 : g 0 = 0 := by
              have h := LinearMap.congr_fun hg e₁
              change g 0 * pullForm β ξ_ac y e₁ + g 1 * pullForm β ξ_bc y e₁ = 0 at h
              rw [hξ_ac, hξ_bc, ha1, hb1, hc_e1] at h
              have h' : g 0 * c y = 0 := by linear_combination -h
              exact (mul_eq_zero.mp h').resolve_right hc'
            have hg1 : g 1 = 0 := by
              have h := LinearMap.congr_fun hg e₂
              change g 0 * pullForm β ξ_ac y e₂ + g 1 * pullForm β ξ_bc y e₂ = 0 at h
              rw [hξ_ac, hξ_bc, ha2, hb2, hc_e2] at h
              have h' : g 1 * c y = 0 := by linear_combination -h
              exact (mul_eq_zero.mp h').resolve_right hc'
            intro i; fin_cases i; exact hg0; exact hg1
        obtain ⟨S, hS, hd2⟩ := hS2
        have hwt_y : wt y = 384 := by simp [wt, hφy, hp0]
        rw [hwt_y]
        exact validWeight_d2_ge3_bin β hL hP hm y S hy0 hS hd2 hge3
      · left; simp [wt, hg]
    · calc 2 ^ (5 + 7) ≤ 12 * 384 := by norm_num
        _ ≤ good.card * 384 := Nat.mul_le_mul_right _ hgood_card
        _ = ∑ _y ∈ good, 384 := by rw [Finset.sum_const, smul_eq_mul]
        _ = ∑ y ∈ good, wt y := Finset.sum_congr rfl fun y hy => by
            have h := (Finset.mem_filter.mp hy).2; simp [wt, h.1, h.2]
        _ ≤ ∑ y : L, wt y := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

private theorem avg_four_forms_five_bin_r1 {L P : Type*}
    [AddCommGroup L] [Module (ZMod 2) L] [Finite L]
    [AddCommGroup P] [Module (ZMod 2) P] [Finite P]
    (β : L →ₗ[ZMod 2] L →ₗ[ZMod 2] P)
    (hβ : ∀ x, β x x = 0)
    (hsurj : Submodule.span (ZMod 2) {w : P | ∃ u v : L, β u v = w} = ⊤)
    (hL : Module.finrank (ZMod 2) L = 5)
    (hP : Module.finrank (ZMod 2) P = 4)
    {m : ℕ} (hm : 4 ≤ m)
    (χ₀ : P →ₗ[ZMod 2] ZMod 2) (hχ₀_ne : χ₀ ≠ 0)
    (a b : L →ₗ[ZMod 2] ZMod 2)
    (hab_ind : ∀ c₁ c₂ : ZMod 2, c₁ • a + c₂ • b = 0 → c₁ = 0 ∧ c₂ = 0)
    (hη : ∀ x y : L, χ₀ (β x y) = a x * b y - a y * b x)
    (e₁ e₂ : L) (ha1 : a e₁ = 1) (hb1 : b e₁ = 0) (ha2 : a e₂ = 0) (hb2 : b e₂ = 1)
    (eH0 : Module.Basis (Fin 3) (ZMod 2) ↥(a.ker ⊓ b.ker))
    (hr1 : Module.finrank (ZMod 2) (LinearMap.range
      ({ toFun := fun (χ : P →ₗ[ZMod 2] ZMod 2) (i j : Fin 3) =>
            pullForm β χ (eH0 i).1 (eH0 j).1
         map_add' := fun _ _ => funext fun _ => funext fun _ => by simp [pullForm]
         map_smul' := fun _ _ => funext fun _ => funext fun _ => by simp [pullForm] } :
        (P →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] Fin 3 → Fin 3 → ZMod 2)) = 1) :
    letI : Fintype L := Fintype.ofFinite L
    ∃ wt : L → ℕ, (∀ y, validWeight β m (wt y) y) ∧
      2 ^ (5 + 7) ≤ ∑ y : L, wt y := by
  classical
  let : Fintype L := Fintype.ofFinite L
  have hpull_inj : Function.Injective (pullForm β) := pullForm_injective β hsurj
  let H₀ : Submodule (ZMod 2) L := a.ker ⊓ b.ker
  let : Fintype H₀ := Fintype.ofFinite H₀
  let eS := slopeEquiv a b ha1 hb1 ha2 hb2
  have hdimH0 : Module.finrank (ZMod 2) H₀ = 3 := by
    rw [Module.finrank_eq_card_basis eH0, Fintype.card_fin]
  have hcardH0 : (Finset.univ : Finset H₀).card = 8 := by
    rw [card_univ_eq_pow_finrank (p := 2), hdimH0]; norm_num
  have hdualP : Module.finrank (ZMod 2) (P →ₗ[ZMod 2] ZMod 2) = 4 := by
    rw [finrank_dual_eq, hP]
  let resH : (P →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (H₀ →ₗ[ZMod 2] H₀ →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun χ =>
        { toFun := fun u => (pullForm β χ u.1).comp H₀.subtype
          map_add' := fun _ _ => LinearMap.ext fun _ => by simp [pullForm]
          map_smul' := fun _ _ => LinearMap.ext fun _ => by simp [pullForm] }
      map_add' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => by simp [pullForm]
      map_smul' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => by simp [pullForm] }
  let resMat : (P →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (Fin 3 → Fin 3 → ZMod 2) :=
    { toFun := fun χ i j => pullForm β χ (eH0 i).1 (eH0 j).1
      map_add' := fun _ _ => funext fun _ => funext fun _ => by simp [pullForm]
      map_smul' := fun _ _ => funext fun _ => funext fun _ => by simp [pullForm] }
  have hresMat_zero : ∀ χ, resMat χ = 0 ↔ resH χ = 0 := fun χ =>
    ⟨fun h => eH0.ext fun i => eH0.ext fun j => congrFun (congrFun h i) j,
     fun h => funext fun i => funext fun j => congrArg (fun f => f (eH0 i) (eH0 j)) h⟩
  have hχ₀_ker : χ₀ ∈ LinearMap.ker resMat :=
    LinearMap.mem_ker.mpr ((hresMat_zero χ₀).mpr (LinearMap.ext fun u => LinearMap.ext fun v => by
      change χ₀ (β u.1 v.1) = 0
      rw [hη, LinearMap.mem_ker.mp u.2.1, LinearMap.mem_ker.mp u.2.2]; ring))
  have hker_dim3 : Module.finrank (ZMod 2) (LinearMap.ker resMat) = 3 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker resMat
    rw [hdualP, hr1] at h1; omega
  let bR := (Module.finBasis (ZMod 2) (LinearMap.range resMat)).reindex (finCongr hr1)
  obtain ⟨χ₁, hχ1⟩ := (bR 0).2
  have hres1_ne : resH χ₁ ≠ 0 := fun h0 =>
    bR.ne_zero 0 (Subtype.ext (hχ1.symm.trans ((hresMat_zero χ₁).mpr h0)))
  have hres1_ne' : ¬ ∀ u ∈ a.ker ⊓ b.ker, ∀ v ∈ a.ker ⊓ b.ker, pullForm β χ₁ u v = 0 := by
    intro hall; apply hres1_ne
    exact LinearMap.ext fun u => LinearMap.ext fun v => hall u.1 u.2 v.1 v.2
  have hres1_rk2 : 2 ≤ Module.finrank (ZMod 2) (LinearMap.range (resH χ₁)) := by
    have hpos : 0 < Module.finrank (ZMod 2) (LinearMap.range (resH χ₁)) := by
      by_contra h0; push Not at h0
      have hbot : LinearMap.range (resH χ₁) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      apply hres1_ne; refine LinearMap.ext fun z =>
        (Submodule.mem_bot _).mp (hbot ▸ LinearMap.mem_range_self _ z)
    obtain ⟨k, hk⟩ := alt_even_rank 3 hdimH0 (resH χ₁) (fun z => by simp [resH, pullForm, hβ])
    omega
  obtain ⟨χs, hχs_ker, hχs_ind⟩ := exists_dual_subspace_compl_basis
    (K := LinearMap.ker resMat) (k := 2) hker_dim3 χ₀ hχ₀_ker hχ₀_ne
  let χ₂ := χs 0; let χ₃ := χs 1
  have hχ2_H0 : ∀ u ∈ H₀, ∀ v ∈ H₀, pullForm β χ₂ u v = 0 := fun u hu v hv =>
    congrArg (fun f => f ⟨u, hu⟩ ⟨v, hv⟩) ((hresMat_zero χ₂).mp (LinearMap.mem_ker.mp (hχs_ker 0)))
  have hχ3_H0 : ∀ u ∈ H₀, ∀ v ∈ H₀, pullForm β χ₃ u v = 0 := fun u hu v hv =>
    congrArg (fun f => f ⟨u, hu⟩ ⟨v, hv⟩) ((hresMat_zero χ₃).mp (LinearMap.mem_ker.mp (hχs_ker 1)))
  have hχ_ind : LinearIndependent (ZMod 2) ![χ₀, χ₂, χ₃] := by
    have heq : (![χ₀, χ₂, χ₃] : Fin 3 → P →ₗ[ZMod 2] ZMod 2) = Fin.cons χ₀ χs := by
      funext i; fin_cases i <;> rfl
    rwa [heq]
  let M : ZMod 2 × ZMod 2 → Fin 2 → (H₀ →ₗ[ZMod 2] ZMod 2) := fun uv i =>
    (pullForm β (![χ₂, χ₃] i) (uv.1 • e₁ + uv.2 • e₂)).comp H₀.subtype
  have hcomb_inj : ∀ c₁ c₂ : ZMod 2, (c₁ ≠ 0 ∨ c₂ ≠ 0) →
      ¬ (c₁ • (pullForm β χ₂ e₁).comp H₀.subtype +
          c₂ • (pullForm β χ₃ e₁).comp H₀.subtype = 0 ∧
         c₁ • (pullForm β χ₂ e₂).comp H₀.subtype +
          c₂ • (pullForm β χ₃ e₂).comp H₀.subtype = 0) := by
    rintro c₁ c₂ hne ⟨h1, h2⟩
    let χ := c₁ • χ₂ + c₂ • χ₃
    have hχ_H0 : ∀ u ∈ H₀, ∀ v ∈ H₀, pullForm β χ u v = 0 := fun u hu v hv => by
      change c₁ * pullForm β χ₂ u v + c₂ * pullForm β χ₃ u v = 0
      rw [hχ2_H0 u hu v hv, hχ3_H0 u hu v hv]; ring
    have hEq := eq_smul_wedge_of_vanish_H0 a b ha1 hb1 ha2 hb2 (pullForm β χ)
      (fun x => by simp [pullForm, hβ]) hχ_H0
      (fun z hz => by
        have := LinearMap.congr_fun h1 ⟨z, hz⟩
        simpa [χ, pullForm, map_add, map_smul] using this)
      (fun z hz => by
        have := LinearMap.congr_fun h2 ⟨z, hz⟩
        simpa [χ, pullForm, map_add, map_smul] using this)
    have hpull_eq : pullForm β χ = (pullForm β χ e₁ e₂) • pullForm β χ₀ :=
      LinearMap.ext fun x => LinearMap.ext fun y => by
        change pullForm β χ x y = pullForm β χ e₁ e₂ * χ₀ (β x y)
        rw [hη]; exact hEq x y
    have hχ_eq : χ = (pullForm β χ e₁ e₂) • χ₀ :=
      hpull_inj (by rw [map_smul]; exact hpull_eq)
    rw [Fintype.linearIndependent_iff] at hχ_ind
    have h0 := hχ_ind ![-(pullForm β χ e₁ e₂), c₁, c₂] (by
      rw [Fin.sum_univ_three]
      ext x
      have hx := LinearMap.congr_fun hχ_eq x
      change (-(pullForm β χ e₁ e₂)) * χ₀ x + c₁ * χ₂ x + c₂ * χ₃ x = 0
      change c₁ * χ₂ x + c₂ * χ₃ x = pullForm β χ e₁ e₂ * χ₀ x at hx
      linear_combination hx)
    rcases hne with h | h
    · exact h (h0 1)
    · exact h (h0 2)
  have hrho_M : ∀ uv : ZMod 2 × ZMod 2, uv ≠ (0, 0) → ∀ z : H₀,
      1 + Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (M uv))) ≤
        Module.finrank (ZMod 2) (LinearMap.range (β (eS (uv, z)))) := by
    intro ⟨u, v⟩ huv0 z
    have huv : u ≠ 0 ∨ v ≠ 0 := by
      by_contra hall; push Not at hall; exact huv0 (Prod.ext hall.1 hall.2)
    have hy : a (eS ((u, v), z)) ≠ 0 ∨ b (eS ((u, v), z)) ≠ 0 := by
      have h1 : a (eS ((u, v), z)) = u := congrArg (fun q => q.1.1) (eS.symm_apply_apply _)
      have h2 : b (eS ((u, v), z)) = v := congrArg (fun q => q.1.2) (eS.symm_apply_apply _)
      rw [h1, h2]; exact huv
    have hge := rho_ge_one_add_finrank_H0 β χ₀ a b hab_ind hη hy ![χ₂, χ₃]
    have hreq : (Set.range fun i : Fin 2 =>
        (pullForm β (![χ₂, χ₃] i) (eS ((u, v), z))).comp H₀.subtype) = Set.range (M (u, v)) := by
      congr 1; funext i; ext w; fin_cases i
      · change pullForm β χ₂ (u • e₁ + v • e₂ + z.1) w.1 = pullForm β χ₂ (u • e₁ + v • e₂) w.1
        rw [map_add, LinearMap.add_apply, hχ2_H0 z.1 z.2 w.1 w.2, add_zero]
      · change pullForm β χ₃ (u • e₁ + v • e₂ + z.1) w.1 = pullForm β χ₃ (u • e₁ + v • e₂) w.1
        rw [map_add, LinearMap.add_apply, hχ3_H0 z.1 z.2 w.1 w.2, add_zero]
    dsimp only at hge; dsimp only [H₀] at hreq; rwa [hreq] at hge
  by_cases hall_rk2 : ∀ uv : ZMod 2 × ZMod 2, uv ≠ (0, 0) → LinearIndependent (ZMod 2) (M uv)
  · let wt : L → ℕ := fun y => if (eS.symm y).1 = (0, 0) then 0 else 192
    refine ⟨wt, fun y => ?_, ?_⟩
    · by_cases huv0 : (eS.symm y).1 = (0, 0)
      · left; simp [wt, huv0]
      · have hge := hrho_M (eS.symm y).1 huv0 (eS.symm y).2
        rw [eS.apply_symm_apply, finrank_span_eq_card (hall_rk2 _ huv0),
          Fintype.card_fin] at hge
        simpa only [wt, huv0, ite_false] using
          validWeight_d3_ge3_bin β hL hP hm χ₀ hχ₀_ne a b hη e₁ e₂ ha1 hb1 ha2 hb2 y huv0
            (by omega)
    · have sum_via_eS : ∑ y : L, wt y =
          ∑ uv : ZMod 2 × ZMod 2, ∑ z : H₀, wt (eS (uv, z)) := by
        rw [← Fintype.sum_prod_type']
        exact (Fintype.sum_equiv eS (fun q => wt (eS q)) wt fun _ => rfl).symm
      rw [sum_via_eS]
      let U_nz := (Finset.univ : Finset (ZMod 2 × ZMod 2)).erase (0, 0)
      have hU : U_nz.card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
          ZMod.card]
      calc 2 ^ (5 + 7) ≤ 3 * (8 * 192) := by norm_num
        _ = ∑ _uv ∈ U_nz, ∑ _z : H₀, 192 := by
            simp [Finset.sum_const, smul_eq_mul, hU, hcardH0]
        _ = ∑ uv ∈ U_nz, ∑ z : H₀, wt (eS (uv, z)) :=
            Finset.sum_congr rfl fun uv huv => Finset.sum_congr rfl fun z _ => by
              simp [wt, (Finset.mem_erase.mp huv).1]
        _ ≤ ∑ uv : ZMod 2 × ZMod 2, ∑ z : H₀, wt (eS (uv, z)) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  · push Not at hall_rk2
    obtain ⟨⟨u₀, v₀⟩, huv0_ne, hnot_li0⟩ := hall_rk2
    by_cases hex_rk2 : ∃ uv₁ : ZMod 2 × ZMod 2, uv₁ ≠ (0, 0) ∧
        LinearIndependent (ZMod 2) (M uv₁)
    · obtain ⟨⟨u₁, v₁⟩, huv1_ne, hli1⟩ := hex_rk2
      exact avg_four_forms_five_bin_r1_sub1b β hβ hL hP hm χ₀ χ₁ χ₂ χ₃ hχ_ind a b hab_ind
        hη e₁ e₂ ha1 hb1 ha2 hb2 hχ2_H0 hχ3_H0 hres1_rk2 hcomb_inj
        u₀ v₀ huv0_ne hnot_li0 u₁ v₁ huv1_ne hli1
    · push Not at hex_rk2
      exact avg_four_forms_five_bin_r1_sub1c β hβ hL hP hm χ₀ χ₁ χ₂ χ₃ a b hη
        e₁ e₂ ha1 hb1 ha2 hb2 hχ2_H0 hχ3_H0 hres1_ne' hcomb_inj hex_rk2

private theorem avg_four_forms_five_bin_r0 {L P : Type*}
    [AddCommGroup L] [Module (ZMod 2) L] [Finite L]
    [AddCommGroup P] [Module (ZMod 2) P] [Finite P]
    (β : L →ₗ[ZMod 2] L →ₗ[ZMod 2] P)
    (hβ : ∀ x, β x x = 0)
    (hsurj : Submodule.span (ZMod 2) {w : P | ∃ u v : L, β u v = w} = ⊤)
    (hL : Module.finrank (ZMod 2) L = 5)
    (hP : Module.finrank (ZMod 2) P = 4)
    {m : ℕ} (hm : 4 ≤ m)
    (χ₀ : P →ₗ[ZMod 2] ZMod 2) (hχ₀_ne : χ₀ ≠ 0)
    (a b : L →ₗ[ZMod 2] ZMod 2)
    (hab_ind : ∀ c₁ c₂ : ZMod 2, c₁ • a + c₂ • b = 0 → c₁ = 0 ∧ c₂ = 0)
    (hη : ∀ x y : L, χ₀ (β x y) = a x * b y - a y * b x)
    (e₁ e₂ : L) (ha1 : a e₁ = 1) (hb1 : b e₁ = 0) (ha2 : a e₂ = 0) (hb2 : b e₂ = 1)
    (eH0 : Module.Basis (Fin 3) (ZMod 2) ↥(a.ker ⊓ b.ker))
    (hr0 : Module.finrank (ZMod 2) (LinearMap.range
      ({ toFun := fun (χ : P →ₗ[ZMod 2] ZMod 2) (i j : Fin 3) =>
            pullForm β χ (eH0 i).1 (eH0 j).1
         map_add' := fun _ _ => funext fun _ => funext fun _ => by simp [pullForm]
         map_smul' := fun _ _ => funext fun _ => funext fun _ => by simp [pullForm] } :
        (P →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] Fin 3 → Fin 3 → ZMod 2)) = 0) :
    letI : Fintype L := Fintype.ofFinite L
    ∃ wt : L → ℕ, (∀ y, validWeight β m (wt y) y) ∧
      2 ^ (5 + 7) ≤ ∑ y : L, wt y := by
  classical
  let : Fintype L := Fintype.ofFinite L
  have hpull_inj : Function.Injective (pullForm β) := pullForm_injective β hsurj
  let H₀ : Submodule (ZMod 2) L := a.ker ⊓ b.ker
  let : Fintype H₀ := Fintype.ofFinite H₀
  let eS := slopeEquiv a b ha1 hb1 ha2 hb2
  have hdimH0 : Module.finrank (ZMod 2) H₀ = 3 := by
    rw [Module.finrank_eq_card_basis eH0, Fintype.card_fin]
  have hcardH0 : (Finset.univ : Finset H₀).card = 8 := by
    rw [card_univ_eq_pow_finrank (p := 2), hdimH0]; norm_num
  have hdualP : Module.finrank (ZMod 2) (P →ₗ[ZMod 2] ZMod 2) = 4 := by
    rw [finrank_dual_eq, hP]
  let resH : (P →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (H₀ →ₗ[ZMod 2] H₀ →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun χ =>
        { toFun := fun u => (pullForm β χ u.1).comp H₀.subtype
          map_add' := fun _ _ => LinearMap.ext fun _ => by simp [pullForm]
          map_smul' := fun _ _ => LinearMap.ext fun _ => by simp [pullForm] }
      map_add' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => by simp [pullForm]
      map_smul' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => by simp [pullForm] }
  let resMat : (P →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (Fin 3 → Fin 3 → ZMod 2) :=
    { toFun := fun χ i j => pullForm β χ (eH0 i).1 (eH0 j).1
      map_add' := fun _ _ => funext fun _ => funext fun _ => by simp [pullForm]
      map_smul' := fun _ _ => funext fun _ => funext fun _ => by simp [pullForm] }
  have hres0 : ∀ χ : P →ₗ[ZMod 2] ZMod 2, ∀ u ∈ H₀, ∀ v ∈ H₀, pullForm β χ u v = 0 := by
    intro χ u hu v hv
    have hbot : LinearMap.range resMat = ⊥ := Submodule.finrank_eq_zero.mp hr0
    have h0 : resMat χ = 0 := (Submodule.mem_bot _).mp (hbot ▸ LinearMap.mem_range_self resMat χ)
    have hlin : resH χ = 0 := eH0.ext fun i => eH0.ext fun j => congrFun (congrFun h0 i) j
    exact congrArg (fun f => f ⟨u, hu⟩ ⟨v, hv⟩) hlin
  obtain ⟨χs, _, hχs_ind⟩ := exists_dual_subspace_compl_basis
    (K := (⊤ : Submodule (ZMod 2) (P →ₗ[ZMod 2] ZMod 2))) (k := 3)
    (by rw [finrank_top, hdualP]) χ₀ trivial hχ₀_ne
  let M : ZMod 2 × ZMod 2 → Fin 3 → (H₀ →ₗ[ZMod 2] ZMod 2) := fun uv i =>
    (pullForm β (χs i) (uv.1 • e₁ + uv.2 • e₂)).comp H₀.subtype
  let φ : ZMod 2 × ZMod 2 → (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
    fun uv =>
      { toFun := fun g j => ∑ i : Fin 3, g i * M uv i (eH0 j)
        map_add' := fun g h => funext fun j => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r g => funext fun j => by
          simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] }
  have hker_eq : ∀ uv (g : Fin 3 → ZMod 2),
      g ∈ LinearMap.ker (φ uv) ↔ ∀ z ∈ H₀,
        pullForm β (∑ i : Fin 3, g i • χs i) (uv.1 • e₁ + uv.2 • e₂) z = 0 := by
    intro uv g
    constructor
    · intro hg z hz
      have h0 : (pullForm β (∑ i : Fin 3, g i • χs i) (uv.1 • e₁ + uv.2 • e₂)).comp H₀.subtype =
          0 := eH0.ext fun j => by
        have hj := congrFun (LinearMap.mem_ker.mp hg) j
        simpa [φ, M, pullForm, map_sum, map_smul, smul_eq_mul, mul_add] using hj
      exact LinearMap.congr_fun h0 ⟨z, hz⟩
    · intro hz
      refine LinearMap.mem_ker.mpr (funext fun j => ?_)
      have hj := hz (eH0 j).1 (eH0 j).2
      simpa [φ, M, pullForm, map_sum, map_smul, smul_eq_mul, mul_add] using hj
  have hker_ge2 : ∀ uv : ZMod 2 × ZMod 2,
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (M uv))) ≤ 1 →
      2 ≤ Module.finrank (ZMod 2) (LinearMap.ker (φ uv)) := fun uv hrk => by
    have hrg_le : LinearMap.range (φ uv) ≤
        Submodule.span (ZMod 2) (Set.range fun i : Fin 3 => fun j => M uv i (eH0 j)) := by
      rintro _ ⟨g, rfl⟩
      have hvec : φ uv g = ∑ i : Fin 3, g i • (fun j => M uv i (eH0 j)) :=
        funext fun j => by simp [φ]
      rw [hvec]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hspan_eq : Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (Set.range fun i : Fin 3 => fun j => M uv i (eH0 j))) =
        Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (M uv))) :=
      (finrank_span_covec_eq_coords eH0 (M uv)).symm
    have h1 := LinearMap.finrank_range_add_finrank_ker (φ uv)
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Module.finrank_self, smul_eq_mul, mul_one] at h1
    have hle := (Submodule.finrank_mono hrg_le).trans_eq hspan_eq
    omega
  have hnot_two_low : ∀ uv₁ uv₂ : ZMod 2 × ZMod 2, uv₁ ≠ (0, 0) → uv₂ ≠ (0, 0) → uv₁ ≠ uv₂ →
      ¬ (Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (M uv₁))) ≤ 1 ∧
         Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (M uv₂))) ≤ 1) := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ hu1 hu2 h12 ⟨hrk1, hrk2⟩
    have hdet : u₁ * v₂ - v₁ * u₂ ≠ 0 := (zmod2_det_ne_zero' hu1 hu2 h12.symm).2
    have hdim_inf : 1 ≤ Module.finrank (ZMod 2)
        ↥(LinearMap.ker (φ (u₁, v₁)) ⊓ LinearMap.ker (φ (u₂, v₂))) := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq
        (LinearMap.ker (φ (u₁, v₁))) (LinearMap.ker (φ (u₂, v₂)))
      have hsup_le : Module.finrank (ZMod 2)
          ↥(LinearMap.ker (φ (u₁, v₁)) ⊔ LinearMap.ker (φ (u₂, v₂))) ≤ 3 :=
        (Submodule.finrank_le _).trans (by
          rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, Module.finrank_self, smul_eq_mul, mul_one])
      have hk1 := hker_ge2 (u₁, v₁) hrk1; have hk2 := hker_ge2 (u₂, v₂) hrk2; omega
    have hne_bot : LinearMap.ker (φ (u₁, v₁)) ⊓ LinearMap.ker (φ (u₂, v₂)) ≠ ⊥ := fun h => by
      rw [h, finrank_bot] at hdim_inf; omega
    obtain ⟨g, hg_mem, hg_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    let χ : P →ₗ[ZMod 2] ZMod 2 := ∑ i : Fin 3, g i • χs i
    have hvan : ∀ r₁ r₂ : ZMod 2, ∀ z ∈ H₀,
        pullForm β χ ((r₁ * u₁ + r₂ * u₂) • e₁ + (r₁ * v₁ + r₂ * v₂) • e₂) z = 0 := by
      intro r₁ r₂ z hz
      have h1' := (hker_eq (u₁, v₁) g).mp hg_mem.1 z hz
      have h2' := (hker_eq (u₂, v₂) g).mp hg_mem.2 z hz
      have hlin : (r₁ * u₁ + r₂ * u₂) • e₁ + (r₁ * v₁ + r₂ * v₂) • e₂ =
          r₁ • (u₁ • e₁ + v₁ • e₂) + r₂ • (u₂ • e₁ + v₂ • e₂) := by
        simp only [add_smul, smul_add, smul_smul]; abel
      rw [hlin, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, h1', h2', smul_zero, smul_zero, add_zero]
    have he1 : ∀ z ∈ H₀, pullForm β χ e₁ z = 0 := fun z hz => by
      have h := hvan (v₂ * (u₁ * v₂ - v₁ * u₂)⁻¹) (-v₁ * (u₁ * v₂ - v₁ * u₂)⁻¹) z hz
      have hx1 : v₂ * (u₁ * v₂ - v₁ * u₂)⁻¹ * u₁ + -v₁ * (u₁ * v₂ - v₁ * u₂)⁻¹ * u₂ = 1 := by
        have h1 : v₂ * (u₁ * v₂ - v₁ * u₂)⁻¹ * u₁ + -v₁ * (u₁ * v₂ - v₁ * u₂)⁻¹ * u₂ =
            (u₁ * v₂ - v₁ * u₂) * (u₁ * v₂ - v₁ * u₂)⁻¹ := by ring
        rw [h1, mul_inv_cancel₀ hdet]
      have hx2 : v₂ * (u₁ * v₂ - v₁ * u₂)⁻¹ * v₁ + -v₁ * (u₁ * v₂ - v₁ * u₂)⁻¹ * v₂ = 0 := by
        ring
      rw [hx1, hx2, one_smul, zero_smul, add_zero] at h; exact h
    have he2 : ∀ z ∈ H₀, pullForm β χ e₂ z = 0 := fun z hz => by
      have h := hvan (-u₂ * (u₁ * v₂ - v₁ * u₂)⁻¹) (u₁ * (u₁ * v₂ - v₁ * u₂)⁻¹) z hz
      have hx1 : -u₂ * (u₁ * v₂ - v₁ * u₂)⁻¹ * u₁ + u₁ * (u₁ * v₂ - v₁ * u₂)⁻¹ * u₂ = 0 := by
        ring
      have hx2 : -u₂ * (u₁ * v₂ - v₁ * u₂)⁻¹ * v₁ + u₁ * (u₁ * v₂ - v₁ * u₂)⁻¹ * v₂ = 1 := by
        have h1 : -u₂ * (u₁ * v₂ - v₁ * u₂)⁻¹ * v₁ + u₁ * (u₁ * v₂ - v₁ * u₂)⁻¹ * v₂ =
            (u₁ * v₂ - v₁ * u₂) * (u₁ * v₂ - v₁ * u₂)⁻¹ := by ring
        rw [h1, mul_inv_cancel₀ hdet]
      rw [hx1, hx2, zero_smul, one_smul, zero_add] at h; exact h
    have hEq := eq_smul_wedge_of_vanish_H0 a b ha1 hb1 ha2 hb2 (pullForm β χ)
      (fun x => by simp [pullForm, hβ]) (hres0 χ) he1 he2
    have hpull_eq : pullForm β χ = (pullForm β χ e₁ e₂) • pullForm β χ₀ :=
      LinearMap.ext fun x => LinearMap.ext fun y => by
        change pullForm β χ x y = pullForm β χ e₁ e₂ * χ₀ (β x y)
        rw [hη]; exact hEq x y
    have hχ_eq : χ = (pullForm β χ e₁ e₂) • χ₀ :=
      hpull_inj (by rw [map_smul]; exact hpull_eq)
    rw [Fintype.linearIndependent_iff] at hχs_ind
    have h0 := hχs_ind (Fin.cons (-(pullForm β χ e₁ e₂)) g) (by
      ext x
      have hx := LinearMap.congr_fun hχ_eq x
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.sum_apply, smul_eq_mul, LinearMap.zero_apply]
      change ∑ i : Fin 3, g i * χs i x = pullForm β χ e₁ e₂ * χ₀ x at hx
      linear_combination hx)
    exact hg_ne (funext fun i => h0 i.succ)
  have hrho_M0 : ∀ uv : ZMod 2 × ZMod 2, uv ≠ (0, 0) → ∀ z : H₀,
      1 + Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (M uv))) ≤
        Module.finrank (ZMod 2) (LinearMap.range (β (eS (uv, z)))) := by
    intro ⟨u, v⟩ huv0 z
    have huv_or : u ≠ 0 ∨ v ≠ 0 := by
      by_contra h; push Not at h; exact huv0 (Prod.ext h.1 h.2)
    have hy : a (eS ((u, v), z)) ≠ 0 ∨ b (eS ((u, v), z)) ≠ 0 := by
      have h1 : a (eS ((u, v), z)) = u := congrArg (fun q => q.1.1) (eS.symm_apply_apply _)
      have h2 : b (eS ((u, v), z)) = v := congrArg (fun q => q.1.2) (eS.symm_apply_apply _)
      rw [h1, h2]; exact huv_or
    have hge := rho_ge_one_add_finrank_H0 β χ₀ a b hab_ind hη hy χs
    have hreq : (Set.range fun i : Fin 3 =>
        (pullForm β (χs i) (eS ((u, v), z))).comp H₀.subtype) = Set.range (M (u, v)) := by
      congr 1; funext i; ext w
      change pullForm β (χs i) (u • e₁ + v • e₂ + z.1) w.1 =
        pullForm β (χs i) (u • e₁ + v • e₂) w.1
      rw [map_add, LinearMap.add_apply, hres0 _ z.1 z.2 w.1 w.2, add_zero]
    dsimp only at hge; dsimp only [H₀] at hreq; rwa [hreq] at hge
  have sum_via_eS : ∀ wt : L → ℕ,
      ∑ y : L, wt y = ∑ uv : ZMod 2 × ZMod 2, ∑ z : H₀, wt (eS (uv, z)) := fun wt => by
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv eS (fun q => wt (eS q)) wt fun _ => rfl).symm
  by_cases hall_ge2 : ∀ uv : ZMod 2 × ZMod 2, uv ≠ (0, 0) →
      2 ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (M uv)))
  · let wt : L → ℕ := fun y => if (eS.symm y).1 = (0, 0) then 0 else 192
    refine ⟨wt, fun y => ?_, ?_⟩
    · by_cases huv0 : (eS.symm y).1 = (0, 0)
      · left; simp [wt, huv0]
      · have hge := hrho_M0 (eS.symm y).1 huv0 (eS.symm y).2
        rw [eS.apply_symm_apply] at hge
        have h2 := hall_ge2 (eS.symm y).1 huv0
        simpa only [wt, huv0, ite_false] using
          validWeight_d3_ge3_bin β hL hP hm χ₀ hχ₀_ne a b hη e₁ e₂ ha1 hb1 ha2 hb2 y huv0
            (by omega)
    · rw [sum_via_eS]
      let U_nz := (Finset.univ : Finset (ZMod 2 × ZMod 2)).erase (0, 0)
      have hU : U_nz.card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
          ZMod.card]
      calc 2 ^ (5 + 7) ≤ 3 * (8 * 192) := by norm_num
        _ = ∑ _uv ∈ U_nz, ∑ _z : H₀, 192 := by
            simp [Finset.sum_const, smul_eq_mul, hU, hcardH0]
        _ = ∑ uv ∈ U_nz, ∑ z : H₀, wt (eS (uv, z)) :=
            Finset.sum_congr rfl fun uv huv => Finset.sum_congr rfl fun z _ => by
              simp [wt, (Finset.mem_erase.mp huv).1]
        _ ≤ ∑ uv : ZMod 2 × ZMod 2, ∑ z : H₀, wt (eS (uv, z)) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  · push Not at hall_ge2
    obtain ⟨⟨u₀, v₀⟩, huv0_ne, hlow0⟩ := hall_ge2
    have huv0 : u₀ ≠ 0 ∨ v₀ ≠ 0 := by
      by_contra h; push Not at h; exact huv0_ne (Prod.ext h.1 h.2)
    have hdim_k := hker_ge2 (u₀, v₀) (by omega)
    have hne_bot : LinearMap.ker (φ (u₀, v₀)) ≠ ⊥ := fun h => by
      rw [h, finrank_bot] at hdim_k; omega
    obtain ⟨g, hg_mem, hg_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    let χ_bad : P →ₗ[ZMod 2] ZMod 2 := ∑ i : Fin 3, g i • χs i
    have hχ_bad_ind : LinearIndependent (ZMod 2) ![χ₀, χ_bad] := by
      rw [Fintype.linearIndependent_iff]; intro h hh
      rw [Fin.sum_univ_two] at hh
      rw [Fintype.linearIndependent_iff] at hχs_ind
      have h0 := hχs_ind (Fin.cons (h 0) (fun i => h 1 * g i)) (by
        ext x
        have hx := LinearMap.congr_fun hh x
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, LinearMap.add_apply, LinearMap.smul_apply,
          LinearMap.sum_apply, smul_eq_mul, LinearMap.zero_apply]
        change h 0 * χ₀ x + h 1 * ∑ i : Fin 3, g i * χs i x = 0 at hx
        rw [Finset.mul_sum] at hx
        have hmul : ∑ i : Fin 3, h 1 * g i * χs i x = ∑ i : Fin 3, h 1 * (g i * χs i x) :=
          Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
        rw [hmul]; exact hx)
      have hh0 : h 0 = 0 := h0 0
      have hh1 : h 1 = 0 := by
        obtain ⟨j, hj⟩ : ∃ j : Fin 3, g j ≠ 0 := by
          by_contra hall; push Not at hall; exact hg_ne (funext hall)
        exact (mul_eq_zero.mp (h0 j.succ)).resolve_right hj
      intro i; fin_cases i; exact hh0; exact hh1
    let α₀ : L →ₗ[ZMod 2] ZMod 2 := (-v₀) • a + u₀ • b
    have hd2 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
        {w : P | ∃ x ∈ LinearMap.ker α₀, ∃ x' ∈ LinearMap.ker α₀, β x x' = w}) ≤ 2 := by
      have hd := d_add_le_of_indep_ann β (LinearMap.ker α₀) ![χ₀, χ_bad] hχ_bad_ind
        fun i x hx x' hx' => by
          fin_cases i
          · change χ₀ (β x x') = 0; rw [hη]
            exact wedge_eq_zero_on_ker_comb a b
              (huv0.elim Or.inr (Or.inl ∘ neg_ne_zero.mpr))
              (LinearMap.mem_ker.mp hx) (LinearMap.mem_ker.mp hx')
          · exact vanish_on_ker_slope a b ha1 hb1 ha2 hb2 huv0 (pullForm β χ_bad)
              (fun w => by simp [pullForm, hβ]) (hres0 χ_bad)
              ((hker_eq (u₀, v₀) g).mp hg_mem) x hx x' hx'
      rw [hP] at hd; omega
    let wt : L → ℕ := fun y =>
      if α₀ y = 0 then 0
      else if 3 ≤ Module.finrank (ZMod 2) (LinearMap.range (β y)) then 384
      else 0
    refine ⟨wt, fun y => ?_, ?_⟩
    · by_cases hα : α₀ y = 0
      · left; simp [wt, hα]
      · by_cases hge3 : 3 ≤ Module.finrank (ZMod 2) (LinearMap.range (β y))
        · have hy0 : y ≠ 0 := fun h0 => hα (by rw [h0, map_zero])
          simpa only [wt, hα, hge3, ite_false, ite_true] using
            validWeight_d2_ge3_bin β hL hP hm y (LinearMap.ker α₀) hy0
              (isCompl_ker_of_ne_zero α₀ hα) hd2 hge3
        · left; simp [wt, hα, hge3]
    · rw [sum_via_eS]
      let Sother := ((Finset.univ : Finset (ZMod 2 × ZMod 2)).erase (0, 0)).erase (u₀, v₀)
      have hSother_card : Sother.card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv0_ne, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
          ZMod.card]
      calc 2 ^ (5 + 7) ≤ 2 * (8 * 384) := by norm_num
        _ = ∑ _uv ∈ Sother, ∑ _z : H₀, 384 := by
            simp [Finset.sum_const, smul_eq_mul, hSother_card, hcardH0]
        _ ≤ ∑ uv ∈ Sother, ∑ z : H₀, wt (eS (uv, z)) := Finset.sum_le_sum fun ⟨u, v⟩ huv =>
            Finset.sum_le_sum fun z _ => by
              have huv_ne0 : (u, v) ≠ (0, 0) :=
                (Finset.mem_erase.mp (Finset.mem_erase.mp huv).2).1
              have huv_ne_u0 : (u, v) ≠ (u₀, v₀) := (Finset.mem_erase.mp huv).1
              have hdet := (zmod2_det_ne_zero' huv0_ne huv_ne0 huv_ne_u0).1
              have hα_ne : α₀ (eS ((u, v), z)) ≠ 0 := by
                have h1 : a (eS ((u, v), z)) = u :=
                  congrArg (fun q => q.1.1) (eS.symm_apply_apply _)
                have h2 : b (eS ((u, v), z)) = v :=
                  congrArg (fun q => q.1.2) (eS.symm_apply_apply _)
                simpa [α₀, h1, h2] using hdet
              have hrk2 : 2 ≤ Module.finrank (ZMod 2)
                  (Submodule.span (ZMod 2) (Set.range (M (u, v)))) := by
                by_contra hlt; push Not at hlt
                exact hnot_two_low (u₀, v₀) (u, v) huv0_ne huv_ne0 huv_ne_u0.symm
                  ⟨by omega, by omega⟩
              have hge := hrho_M0 (u, v) huv_ne0 z
              have hge3 : 3 ≤ Module.finrank (ZMod 2)
                  (LinearMap.range (β (eS ((u, v), z)))) := by omega
              simp only [wt, hα_ne, hge3, ite_false, ite_true]; exact le_rfl
        _ ≤ ∑ uv : ZMod 2 × ZMod 2, ∑ z : H₀, wt (eS (uv, z)) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- Four-forms averaging lemma for `s = 5, t = 4, m ≥ 4`, all primes `p ≥ 2` (`Intermediate.md`
§27.5). -/
theorem avg_four_forms_five {p : ℕ} [Fact p.Prime] {L P : Type*}
    [AddCommGroup L] [Module (ZMod p) L] [Finite L]
    [AddCommGroup P] [Module (ZMod p) P] [Finite P]
    (β : L →ₗ[ZMod p] L →ₗ[ZMod p] P)
    (hβ : ∀ x, β x x = 0)
    (hsurj : Submodule.span (ZMod p) {w : P | ∃ u v : L, β u v = w} = ⊤)
    (hL : Module.finrank (ZMod p) L = 5)
    (hP : Module.finrank (ZMod p) P = 4)
    {m : ℕ} (hm : 4 ≤ m) :
    letI : Fintype L := Fintype.ofFinite L
    ∃ wt : L → ℕ, (∀ y, validWeight β m (wt y) y) ∧
      p ^ (5 + 7) ≤ ∑ y : L, wt y := by
  classical
  have hp : p.Prime := Fact.out
  have hpull_inj : Function.Injective (pullForm β) := pullForm_injective β hsurj
  by_cases hrank2 : ∃ χ : P →ₗ[ZMod p] ZMod p, χ ≠ 0 ∧
      Module.finrank (ZMod p) (LinearMap.range (pullForm β χ)) = 2
  · obtain ⟨χ₀, hχ₀_ne, hχ₀_rk⟩ := hrank2
    by_cases hp3 : 3 ≤ p
    · exact avg_four_forms_five_odd β hβ hsurj hL hP hm hp3 χ₀ hχ₀_ne hχ₀_rk
    · have hp2 : p = 2 := by have := hp.two_le; omega
      subst hp2
      obtain ⟨a, b, hab_ind, hηp⟩ :=
        alt_rank_two_of_eq_two (pullForm β χ₀) (fun x => by simp [pullForm, hβ]) hχ₀_rk
      have hη : ∀ x y : L, χ₀ (β x y) = a x * b y - a y * b x := hηp
      obtain ⟨e₁, e₂, ha1, hb1, ha2, hb2⟩ := exists_dual_pair_of_indep a b hab_ind
      let H₀ : Submodule (ZMod 2) L := a.ker ⊓ b.ker
      let eS := slopeEquiv a b ha1 hb1 ha2 hb2
      have hdimH0 : Module.finrank (ZMod 2) H₀ = 3 := by
        have h1 : Module.finrank (ZMod 2) ((ZMod 2 × ZMod 2) × H₀) = 5 := by
          rw [LinearEquiv.finrank_eq eS, hL]
        rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at h1; omega
      let eH0 : Module.Basis (Fin 3) (ZMod 2) ↥(a.ker ⊓ b.ker) :=
        (Module.finBasis (ZMod 2) H₀).reindex (finCongr hdimH0)
      let resMat : (P →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (Fin 3 → Fin 3 → ZMod 2) :=
        { toFun := fun χ i j => pullForm β χ (eH0 i).1 (eH0 j).1
          map_add' := fun _ _ => funext fun _ => funext fun _ => by simp [pullForm]
          map_smul' := fun _ _ => funext fun _ => funext fun _ => by simp [pullForm] }
      have hχ₀_ker : χ₀ ∈ LinearMap.ker resMat :=
        LinearMap.mem_ker.mpr (funext fun i => funext fun j => by
          change χ₀ (β (eH0 i).1 (eH0 j).1) = 0
          rw [hη, LinearMap.mem_ker.mp (eH0 i).2.1, LinearMap.mem_ker.mp (eH0 i).2.2]; ring)
      have hker_ge1 : 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker resMat) := by
        have hsub : (ZMod 2 ∙ χ₀) ≤ LinearMap.ker resMat :=
          (Submodule.span_singleton_le_iff_mem _ _).mpr hχ₀_ker
        have h1 : Module.finrank (ZMod 2) (ZMod 2 ∙ χ₀) = 1 := finrank_span_singleton hχ₀_ne
        exact h1.symm.trans_le (Submodule.finrank_mono hsub)
      have hrg_le3 : Module.finrank (ZMod 2) (LinearMap.range resMat) ≤ 3 := by
        have h1 := LinearMap.finrank_range_add_finrank_ker resMat
        have hdualP : Module.finrank (ZMod 2) (P →ₗ[ZMod 2] ZMod 2) = 4 := by
          rw [finrank_dual_eq, hP]
        rw [hdualP] at h1; omega
      set r₀ := Module.finrank (ZMod 2) (LinearMap.range resMat)
      have hr0_cases : r₀ = 3 ∨ r₀ = 2 ∨ r₀ = 1 ∨ r₀ = 0 := by omega
      rcases hr0_cases with hr3 | hr2 | hr1 | hr0
      · exact avg_four_forms_five_bin_r3 β hβ hL hP hm χ₀ hχ₀_ne a b hab_ind hη
          e₁ e₂ ha1 hb1 ha2 hb2 eH0 hr3
      · exact avg_four_forms_five_bin_r2 β hβ hsurj hL hP hm χ₀ hχ₀_ne a b hab_ind hη
          e₁ e₂ ha1 hb1 ha2 hb2 eH0 hr2
      · exact avg_four_forms_five_bin_r1 β hβ hsurj hL hP hm χ₀ hχ₀_ne a b hab_ind hη
          e₁ e₂ ha1 hb1 ha2 hb2 eH0 hr1
      · exact avg_four_forms_five_bin_r0 β hβ hsurj hL hP hm χ₀ hχ₀_ne a b hab_ind hη
          e₁ e₂ ha1 hb1 ha2 hb2 eH0 hr0
  · push Not at hrank2
    refine avg_four_forms_no_rank2 β hL hP hm fun χ hχ_ne => ?_
    have hne0 : pullForm β χ ≠ 0 := fun h0 => hχ_ne (hpull_inj (by rw [h0, map_zero]))
    have hpos : 0 < Module.finrank (ZMod p) (LinearMap.range (pullForm β χ)) := by
      by_contra h0; push Not at h0
      have hbot : LinearMap.range (pullForm β χ) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      apply hne0; refine LinearMap.ext fun u =>
        (Submodule.mem_bot _).mp (hbot ▸ LinearMap.mem_range_self _ u)
    obtain ⟨k, hk⟩ := alt_even_rank 5 hL (pullForm β χ) (fun x => by simp [pullForm, hβ])
    have hne2 := hrank2 χ hχ_ne
    omega

end AmitClass3Rank2
