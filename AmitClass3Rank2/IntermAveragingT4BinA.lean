/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.IntermAveragingCore

import AmitClass3Rank2.IntermAveragingHelpers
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
# Branch 3, appendix §27.4 (`p = 2`, `r₀ ∈ {2, 3}`): Binary four-forms averaging

Proves `avg_four_forms_five_bin_r3` and `avg_four_forms_five_bin_r2`, covering the `r₀ = 3` and
`r₀ = 2` restriction-rank branches of the four-forms averaging lemma at `p = 2, s = 5, t = 4`.
-/

public section

namespace AmitClass3Rank2

open scoped BigOperators

private theorem zmod2_det_ne_zero {u₀ v₀ u v : ZMod 2}
    (h1 : (u₀, v₀) ≠ (0, 0)) (h2 : (u, v) ≠ (0, 0)) (h3 : (u, v) ≠ (u₀, v₀)) :
    -v₀ * u + u₀ * v ≠ 0 := by
  revert u₀ v₀ u v; decide

private theorem zmod2_add_pair_ne_zero {a1 b1 a2 b2 : ZMod 2}
    (h1 : (a1, b1) ≠ (0, 0)) (h2 : (a2, b2) ≠ (0, 0)) (h3 : (a1, b1) ≠ (a2, b2)) :
    (a1 + a2, b1 + b2) ≠ (0, 0) := by
  revert a1 b1 a2 b2; decide

private def stdAlt3 {L : Type*} [AddCommGroup L] [Module (ZMod 2) L]
    {H₀ : Submodule (ZMod 2) L} (eH : Module.Basis (Fin 3) (ZMod 2) H₀) :
    Fin 3 → (H₀ →ₗ[ZMod 2] H₀ →ₗ[ZMod 2] ZMod 2) := fun k =>
  { toFun := fun u =>
      { toFun := fun v =>
          match k with
          | 0 => eH.repr u 1 * eH.repr v 2 + eH.repr u 2 * eH.repr v 1
          | 1 => eH.repr u 0 * eH.repr v 2 + eH.repr u 2 * eH.repr v 0
          | 2 => eH.repr u 0 * eH.repr v 1 + eH.repr u 1 * eH.repr v 0
        map_add' := fun x y => by fin_cases k <;> simp [map_add] <;> ring
        map_smul' := fun r x => by fin_cases k <;> simp [map_smul] <;> ring }
    map_add' := fun x y => LinearMap.ext fun v => by
      fin_cases k <;> simp [map_add] <;> ring
    map_smul' := fun r x => LinearMap.ext fun v => by
      fin_cases k <;> simp [map_smul] <;> ring }

private theorem stdAlt3_symm_basis {L : Type*} [AddCommGroup L] [Module (ZMod 2) L]
    {H₀ : Submodule (ZMod 2) L} (eH : Module.Basis (Fin 3) (ZMod 2) H₀)
    (x : Fin 3 → ZMod 2) (i j : Fin 3) :
    stdAlt3 eH i (eH.equivFun.symm x) (eH j) = alt3 x i j := by
  have hx : ∀ k : Fin 3, eH.repr (eH.equivFun.symm x) k = x k := fun k =>
    congrFun (eH.equivFun.apply_symm_apply x) k
  have hj : ∀ k : Fin 3, eH.repr (eH j) k = if j = k then 1 else 0 := fun k => by
    rw [eH.repr_self, Finsupp.single_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [stdAlt3, alt3, LinearMap.coe_mk, AddHom.coe_mk, hx, hj, Fin.isValue] <;>
    simp

private theorem avg_four_forms_five_bin_r3_det0 {L P : Type*}
    [AddCommGroup L] [Module (ZMod 2) L] [Finite L]
    [AddCommGroup P] [Module (ZMod 2) P] [Finite P]
    (β : L →ₗ[ZMod 2] L →ₗ[ZMod 2] P)
    (hβ : ∀ x, β x x = 0)
    (hL : Module.finrank (ZMod 2) L = 5)
    (hP : Module.finrank (ZMod 2) P = 4)
    {m : ℕ} (hm : 4 ≤ m)
    (χ₀ : P →ₗ[ZMod 2] ZMod 2)
    (a b : L →ₗ[ZMod 2] ZMod 2)
    (hab_ind : ∀ c₁ c₂ : ZMod 2, c₁ • a + c₂ • b = 0 → c₁ = 0 ∧ c₂ = 0)
    (hη : ∀ x y : L, χ₀ (β x y) = a x * b y - a y * b x)
    (e₁ e₂ : L) (ha1 : a e₁ = 1) (hb1 : b e₁ = 0) (ha2 : a e₂ = 0) (hb2 : b e₂ = 1)
    (eH : Module.Basis (Fin 3) (ZMod 2) ↥(a.ker ⊓ b.ker))
    (χ : Fin 3 → P →ₗ[ZMod 2] ZMod 2)
    (hχ_mat : ∀ k i j, pullForm β (χ k) (eH i).1 (eH j).1 = stdAlt3 eH k (eH i) (eH j))
    (hdet0 : ∀ uv : ZMod 2 × ZMod 2, uv ≠ (0, 0) →
      ∀ x : Fin 3 → ZMod 2, det3 (fun i j =>
        pullForm β (χ i) (uv.1 • e₁ + uv.2 • e₂) (eH j).1 + alt3 x i j) = 0) :
    letI : Fintype L := Fintype.ofFinite L
    ∃ wt : L → ℕ, (∀ y, validWeight β m (wt y) y) ∧
      2 ^ (5 + 7) ≤ ∑ y : L, wt y := by
  classical
  let : Fintype L := Fintype.ofFinite L
  let : Fintype P := Fintype.ofFinite P
  let H₀ : Submodule (ZMod 2) L := a.ker ⊓ b.ker
  let : Fintype H₀ := Fintype.ofFinite H₀
  let eS := slopeEquiv a b ha1 hb1 ha2 hb2
  have hdimH0 : Module.finrank (ZMod 2) H₀ = 3 := by
    rw [Module.finrank_eq_card_basis eH, Fintype.card_fin]
  have hcardH0 : (Finset.univ : Finset H₀).card = 2 ^ 3 := by
    rw [card_univ_eq_pow_finrank (p := 2), hdimH0]
  let resH : (P →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (H₀ →ₗ[ZMod 2] H₀ →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun f =>
        { toFun := fun u => (pullForm β f u.1).comp H₀.subtype
          map_add' := fun _ _ => LinearMap.ext fun _ => by simp [pullForm]
          map_smul' := fun _ _ => LinearMap.ext fun _ => by simp [pullForm] }
      map_add' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => by simp [pullForm]
      map_smul' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => by simp [pullForm] }
  let resMat : (P →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (Fin 3 → Fin 3 → ZMod 2) :=
    { toFun := fun f i j => pullForm β f (eH i).1 (eH j).1
      map_add' := fun _ _ => funext fun _ => funext fun _ => by simp [pullForm]
      map_smul' := fun _ _ => funext fun _ => funext fun _ => by simp [pullForm] }
  have hχ : ∀ k : Fin 3, resH (χ k) = stdAlt3 eH k := fun k =>
    eH.ext fun i => eH.ext fun j => hχ_mat k i j
  let stdMat : Fin 3 → (Fin 3 → Fin 3 → ZMod 2) := fun k i j => stdAlt3 eH k (eH i) (eH j)
  have hstdMat_ind : LinearIndependent (ZMod 2) stdMat := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have h0 : g 0 = 0 := by
      have := congrFun (congrFun hg 1) 2
      simpa [Fin.sum_univ_three, stdMat, stdAlt3] using this
    have h1 : g 1 = 0 := by
      have := congrFun (congrFun hg 0) 2
      simpa [Fin.sum_univ_three, stdMat, stdAlt3] using this
    have h2 : g 2 = 0 := by
      have := congrFun (congrFun hg 0) 1
      simpa [Fin.sum_univ_three, stdMat, stdAlt3] using this
    intro i; fin_cases i; exact h0; exact h1; exact h2
  let C_of : ZMod 2 × ZMod 2 → Fin 3 → Fin 3 → ZMod 2 := fun uv i j =>
    pullForm β (χ i) (uv.1 • e₁ + uv.2 • e₂) (eH j).1
  have hM_eq : ∀ (uv : ZMod 2 × ZMod 2) (x : Fin 3 → ZMod 2) (i j : Fin 3),
      pullForm β (χ i) (eS (uv, eH.equivFun.symm x)) (eH j).1 =
        C_of uv i j + alt3 x i j := by
    intro uv x i j
    have h1 : pullForm β (χ i) (eS (uv, eH.equivFun.symm x)) (eH j).1 =
        C_of uv i j + resH (χ i) (eH.equivFun.symm x) (eH j) := by
      simp [eS, slopeEquiv, C_of, resH, pullForm, map_add]
    rw [h1, hχ i, stdAlt3_symm_basis]
  obtain ⟨z₁, hz₁⟩ := alt3_det_zero_all_eq_alt (C_of (1, 0)) (hdet0 (1, 0) (by decide))
  obtain ⟨z₂, hz₂⟩ := alt3_det_zero_all_eq_alt (C_of (0, 1)) (hdet0 (0, 1) (by decide))
  let e₁' : L := e₁ + (eH.equivFun.symm z₁).1
  let e₂' : L := e₂ + (eH.equivFun.symm z₂).1
  have ha1' : a e₁' = 1 := by
    have hz : a (eH.equivFun.symm z₁).1 = 0 := LinearMap.mem_ker.mp (eH.equivFun.symm z₁).2.1
    change a (e₁ + (eH.equivFun.symm z₁).1) = 1; rw [map_add, ha1, hz, add_zero]
  have hb1' : b e₁' = 0 := by
    have hz : b (eH.equivFun.symm z₁).1 = 0 := LinearMap.mem_ker.mp (eH.equivFun.symm z₁).2.2
    change b (e₁ + (eH.equivFun.symm z₁).1) = 0; rw [map_add, hb1, hz, add_zero]
  have ha2' : a e₂' = 0 := by
    have hz : a (eH.equivFun.symm z₂).1 = 0 := LinearMap.mem_ker.mp (eH.equivFun.symm z₂).2.1
    change a (e₂ + (eH.equivFun.symm z₂).1) = 0; rw [map_add, ha2, hz, add_zero]
  have hb2' : b e₂' = 1 := by
    have hz : b (eH.equivFun.symm z₂).1 = 0 := LinearMap.mem_ker.mp (eH.equivFun.symm z₂).2.2
    change b (e₂ + (eH.equivFun.symm z₂).1) = 1; rw [map_add, hb2, hz, add_zero]
  let eS' := slopeEquiv a b ha1' hb1' ha2' hb2'
  have hkill1 : ∀ k : Fin 3, ∀ z : H₀, pullForm β (χ k) e₁' z.1 = 0 := by
    intro k z
    suffices h : (pullForm β (χ k) e₁').comp H₀.subtype = 0 from LinearMap.congr_fun h z
    refine eH.ext fun j => ?_
    change pullForm β (χ k) (e₁ + (eH.equivFun.symm z₁).1) (eH j).1 = 0
    have h1 : pullForm β (χ k) (e₁ + (eH.equivFun.symm z₁).1) (eH j).1 =
        C_of (1, 0) k j + alt3 z₁ k j := by
      have := hM_eq (1, 0) z₁ k j
      change pullForm β (χ k) ((1 : ZMod 2) • e₁ + (0 : ZMod 2) • e₂ +
        (eH.equivFun.symm z₁).1) (eH j).1 = _ at this
      rwa [one_smul, zero_smul, add_zero] at this
    rw [h1, hz₁ k j, zmod2_add_self]
  have hkill2 : ∀ k : Fin 3, ∀ z : H₀, pullForm β (χ k) e₂' z.1 = 0 := by
    intro k z
    suffices h : (pullForm β (χ k) e₂').comp H₀.subtype = 0 from LinearMap.congr_fun h z
    refine eH.ext fun j => ?_
    change pullForm β (χ k) (e₂ + (eH.equivFun.symm z₂).1) (eH j).1 = 0
    have h1 : pullForm β (χ k) (e₂ + (eH.equivFun.symm z₂).1) (eH j).1 =
        C_of (0, 1) k j + alt3 z₂ k j := by
      have := hM_eq (0, 1) z₂ k j
      change pullForm β (χ k) ((0 : ZMod 2) • e₁ + (1 : ZMod 2) • e₂ +
        (eH.equivFun.symm z₂).1) (eH j).1 = _ at this
      rwa [zero_smul, one_smul, zero_add] at this
    rw [h1, hz₂ k j, zmod2_add_self]
  let ξ : Fin 3 → P →ₗ[ZMod 2] ZMod 2 := fun k =>
    χ k + (pullForm β (χ k) e₁' e₂') • χ₀
  have hξ_res : ∀ k : Fin 3, resH (ξ k) = stdAlt3 eH k := fun k => by
    ext u v
    change pullForm β (χ k) u.1 v.1 + pullForm β (χ k) e₁' e₂' * χ₀ (β u.1 v.1) = _
    rw [hη, LinearMap.mem_ker.mp u.2.1, LinearMap.mem_ker.mp u.2.2]
    simpa [resH, pullForm] using congrArg (fun f => f u v) (hχ k)
  have hξ_mat : ∀ k : Fin 3, resMat (ξ k) = stdMat k := fun k =>
    funext fun i => funext fun j => congrArg (fun f => f (eH i) (eH j)) (hξ_res k)
  have hξ_ind : LinearIndependent (ZMod 2) ξ := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have h0 : ∑ k : Fin 3, g k • stdMat k = 0 := by
      have := congrArg resMat hg
      simp only [map_sum, map_smul, map_zero, hξ_mat] at this
      exact this
    rw [Fintype.linearIndependent_iff] at hstdMat_ind
    exact hstdMat_ind g h0
  have hξ_pure : ∀ (k : Fin 3) (x y : L),
      pullForm β (ξ k) x y = stdAlt3 eH k (eS'.symm x).2 (eS'.symm y).2 := by
    intro k x y
    have hx : x = a x • e₁' + b x • e₂' + (eS'.symm x).2.1 := (eS'.apply_symm_apply x).symm
    have hy : y = a y • e₁' + b y • e₂' + (eS'.symm y).2.1 := (eS'.apply_symm_apply y).symm
    have hk1' : ∀ z : H₀, pullForm β (ξ k) e₁' z.1 = 0 := fun z => by
      change pullForm β (χ k) e₁' z.1 + pullForm β (χ k) e₁' e₂' * χ₀ (β e₁' z.1) = 0
      rw [hkill1 k z, hη, LinearMap.mem_ker.mp z.2.1, LinearMap.mem_ker.mp z.2.2]; ring
    have hk2' : ∀ z : H₀, pullForm β (ξ k) e₂' z.1 = 0 := fun z => by
      change pullForm β (χ k) e₂' z.1 + pullForm β (χ k) e₁' e₂' * χ₀ (β e₂' z.1) = 0
      rw [hkill2 k z, hη, LinearMap.mem_ker.mp z.2.1, LinearMap.mem_ker.mp z.2.2]; ring
    have hkz1 : ∀ z : H₀, pullForm β (ξ k) z.1 e₁' = 0 := fun z => by
      rw [alt_skew (pullForm β (ξ k)) (fun w => by simp [pullForm, hβ]), hk1' z, neg_zero]
    have hkz2 : ∀ z : H₀, pullForm β (ξ k) z.1 e₂' = 0 := fun z => by
      rw [alt_skew (pullForm β (ξ k)) (fun w => by simp [pullForm, hβ]), hk2' z, neg_zero]
    have h12' : pullForm β (ξ k) e₁' e₂' = 0 := by
      change pullForm β (χ k) e₁' e₂' + pullForm β (χ k) e₁' e₂' * χ₀ (β e₁' e₂') = 0
      rw [hη, ha1', hb2', ha2', hb1', mul_one, mul_zero, sub_zero, mul_one, zmod2_add_self]
    have h21' : pullForm β (ξ k) e₂' e₁' = 0 := by
      rw [alt_skew (pullForm β (ξ k)) (fun w => by simp [pullForm, hβ]), h12', neg_zero]
    have hzz : pullForm β (ξ k) (eS'.symm x).2.1 (eS'.symm y).2.1 =
        stdAlt3 eH k (eS'.symm x).2 (eS'.symm y).2 :=
      congrArg (fun f => f (eS'.symm x).2 (eS'.symm y).2) (hξ_res k)
    conv_lhs => rw [hx, hy]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      show pullForm β (ξ k) e₁' e₁' = 0 from by simp [pullForm, hβ],
      show pullForm β (ξ k) e₂' e₂' = 0 from by simp [pullForm, hβ],
      h12', h21', hk1', hk2', hkz1, hkz2, hzz, smul_eq_mul, mul_zero, add_zero, zero_add]
  let uL : Fin 3 → L →ₗ[ZMod 2] ZMod 2 := fun j =>
    (eH.coord j).comp ((LinearMap.snd (ZMod 2) (ZMod 2 × ZMod 2) H₀).comp eS'.symm.toLinearMap)
  have hpair_d2 : ∀ (j₀ k₁ k₂ : Fin 3), k₁ ≠ k₂ →
      (∀ u ∈ LinearMap.ker (uL j₀), ∀ v ∈ LinearMap.ker (uL j₀),
        pullForm β (ξ k₁) u v = 0 ∧ pullForm β (ξ k₂) u v = 0) →
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
        {w : P | ∃ u ∈ LinearMap.ker (uL j₀), ∃ v ∈ LinearMap.ker (uL j₀), β u v = w}) ≤ 2 := by
    intro j₀ k₁ k₂ hk12 hv
    have hli2 : LinearIndependent (ZMod 2) ![ξ k₁, ξ k₂] := by
      rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
      rw [Fintype.linearIndependent_iff] at hξ_ind
      let g3 : Fin 3 → ZMod 2 := fun k => if k = k₁ then g 0 else if k = k₂ then g 1 else 0
      have hsum : ∑ k : Fin 3, g3 k • ξ k = g 0 • ξ k₁ + g 1 • ξ k₂ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₁)]
        have hk2m : k₂ ∈ (Finset.univ : Finset (Fin 3)).erase k₁ :=
          Finset.mem_erase.mpr ⟨hk12.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hk2m]
        have hrest : ∑ k ∈ ((Finset.univ : Finset (Fin 3)).erase k₁).erase k₂,
            g3 k • ξ k = 0 := Finset.sum_eq_zero fun k hk => by
          have h1 := (Finset.mem_erase.mp hk).1
          have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [g3, h1, h2]
        rw [hrest, add_zero]; simp [g3, hk12.symm]
      have h0 := hξ_ind g3 (hsum.trans hg)
      intro i; fin_cases i
      · simpa [g3] using h0 k₁
      · simpa [g3, hk12.symm] using h0 k₂
    have hd := d_add_le_of_indep_ann β (LinearMap.ker (uL j₀)) ![ξ k₁, ξ k₂] hli2
      fun i u hu v hv' => by
        fin_cases i; exact (hv u hu v hv').1; exact (hv u hu v hv').2
    rw [hP] at hd; omega
  have hS_d2_all : ∀ j₀ : Fin 3, Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      {w : P | ∃ u ∈ LinearMap.ker (uL j₀), ∃ v ∈ LinearMap.ker (uL j₀), β u v = w}) ≤ 2 := by
    intro j₀
    fin_cases j₀
    · exact hpair_d2 0 1 2 (by decide) fun u hu v hv => by
        have hu0 : eH.repr (eS'.symm u).2 0 = 0 := LinearMap.mem_ker.mp hu
        have hv0 : eH.repr (eS'.symm v).2 0 = 0 := LinearMap.mem_ker.mp hv
        simp [hξ_pure, stdAlt3, hu0, hv0]
    · exact hpair_d2 1 0 2 (by decide) fun u hu v hv => by
        have hu1 : eH.repr (eS'.symm u).2 1 = 0 := LinearMap.mem_ker.mp hu
        have hv1 : eH.repr (eS'.symm v).2 1 = 0 := LinearMap.mem_ker.mp hv
        simp [hξ_pure, stdAlt3, hu1, hv1]
    · exact hpair_d2 2 0 1 (by decide) fun u hu v hv => by
        have hu2 : eH.repr (eS'.symm u).2 2 = 0 := LinearMap.mem_ker.mp hu
        have hv2 : eH.repr (eS'.symm v).2 2 = 0 := LinearMap.mem_ker.mp hv
        simp [hξ_pure, stdAlt3, hu2, hv2]
  have halt3_rk2 : ∀ (zc : Fin 3 → ZMod 2) (j₀ : Fin 3), zc j₀ ≠ 0 →
      2 ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (alt3 zc))) := by
    intro zc j₀ hj₀
    have hli2 : ∀ i₁ i₂ : Fin 3, LinearIndependent (ZMod 2) ![alt3 zc i₁, alt3 zc i₂] →
        2 ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (alt3 zc))) := by
      intro i₁ i₂ hli
      have hsub : Submodule.span (ZMod 2) (Set.range ![alt3 zc i₁, alt3 zc i₂]) ≤
          Submodule.span (ZMod 2) (Set.range (alt3 zc)) := by
        rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
        fin_cases k
        · exact Submodule.subset_span ⟨i₁, rfl⟩
        · exact Submodule.subset_span ⟨i₂, rfl⟩
      have h2' : Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) (Set.range ![alt3 zc i₁, alt3 zc i₂])) = 2 := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      exact h2'.symm.trans_le (Submodule.finrank_mono hsub)
    fin_cases j₀
    · refine hli2 1 2 ?_
      rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
      have hg0 : g 0 = 0 := by
        have := congrFun hg 2; simp [alt3] at this; exact this.resolve_right hj₀
      have hg1 : g 1 = 0 := by
        have := congrFun hg 1; simp [alt3] at this; exact this.resolve_right hj₀
      intro i; fin_cases i; exact hg0; exact hg1
    · refine hli2 0 2 ?_
      rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
      have hg0 : g 0 = 0 := by
        have := congrFun hg 2; simp [alt3] at this; exact this.resolve_right hj₀
      have hg1 : g 1 = 0 := by
        have := congrFun hg 0; simp [alt3] at this; exact this.resolve_right hj₀
      intro i; fin_cases i; exact hg0; exact hg1
    · refine hli2 0 1 ?_
      rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
      have hg0 : g 0 = 0 := by
        have := congrFun hg 1; simp [alt3] at this; exact this.resolve_right hj₀
      have hg1 : g 1 = 0 := by
        have := congrFun hg 0; simp [alt3] at this; exact this.resolve_right hj₀
      intro i; fin_cases i; exact hg0; exact hg1
  let wt : L → ℕ := fun y =>
    if (eS'.symm y).1 ≠ (0, 0) ∧ (eS'.symm y).2 ≠ 0 then 384 else 0
  refine ⟨wt, fun y => ?_, ?_⟩
  · by_cases hgood : (eS'.symm y).1 ≠ (0, 0) ∧ (eS'.symm y).2 ≠ 0
    · have huv0 := hgood.1
      have hz0 := hgood.2
      have hy0 : y ≠ 0 := fun h0 => huv0 (by rw [h0, map_zero]; rfl)
      have huv_or : a y ≠ 0 ∨ b y ≠ 0 := by
        have h1 : a y = (eS'.symm y).1.1 := rfl
        have h2 : b y = (eS'.symm y).1.2 := rfl
        by_contra hall; push Not at hall
        exact huv0 (Prod.ext (h1.symm.trans hall.1) (h2.symm.trans hall.2))
      have hge := rho_ge_one_add_finrank_H0 β χ₀ a b hab_ind hη huv_or ξ
      have hc_ne : ∃ j : Fin 3, eH.repr (eS'.symm y).2 j ≠ 0 := by
        by_contra hall; push Not at hall
        exact hz0 (eH.repr.injective (Finsupp.ext fun j => by simpa using hall j))
      obtain ⟨j₀, hj₀⟩ := hc_ne
      have h2_le : 2 ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
          (Set.range fun i : Fin 3 => (pullForm β (ξ i) y).comp H₀.subtype)) := by
        rw [finrank_span_covec_eq_coords eH]
        let zc := fun j => eH.repr (eS'.symm y).2 j
        have hrow : (fun i j => ((pullForm β (ξ i) y).comp H₀.subtype) (eH j)) =
            alt3 zc := funext fun i => funext fun j => by
          change pullForm β (ξ i) y (eH j).1 = alt3 zc i j
          rw [hξ_pure i y (eH j).1]
          have heH_symm : (eS'.symm (eH j).1).2 = eH j := by
            have : eS'.symm (eH j).1 = ((0, 0), eH j) :=
              eS'.injective (by rw [eS'.apply_symm_apply]; simp [eS', slopeEquiv])
            rw [this]
          rw [heH_symm, ← eH.equivFun.symm_apply_apply (eS'.symm y).2, stdAlt3_symm_basis]
          rfl
        rw [hrow]
        exact halt3_rk2 zc j₀ hj₀
      have hge3 : 3 ≤ Module.finrank (ZMod 2) (LinearMap.range (β y)) := by
        change 1 + Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
          (Set.range fun i : Fin 3 => (pullForm β (ξ i) y).comp H₀.subtype)) ≤ _ at hge
        omega
      have hu_ne : uL j₀ y ≠ 0 := hj₀
      have hle4 : Module.finrank (ZMod 2) (LinearMap.range (β y)) ≤ 4 :=
        (Submodule.finrank_le _).trans (le_of_eq hP)
      have hd2 := hS_d2_all j₀
      have hwt_y : wt y = 384 := by simp [wt, hgood]
      rw [hwt_y]
      right
      by_cases h4 : Module.finrank (ZMod 2) (LinearMap.range (β y)) = 4
      · refine ⟨hy0, LinearMap.ker (uL j₀), isCompl_ker_of_ne_zero (uL j₀) hu_ne,
          Or.inl ⟨by rw [h4, hP], ?_⟩⟩
        exact (show 384 ≤ 2 ^ 10 by norm_num).trans
          (Nat.pow_le_pow_right (by norm_num) (by omega))
      · refine ⟨hy0, LinearMap.ker (uL j₀), isCompl_ker_of_ne_zero (uL j₀) hu_ne,
          Or.inr ⟨by omega, ?_⟩⟩
        exact (show 384 = (2 ^ 2 - 1) * 2 ^ 7 by norm_num).le.trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega)))
    · left; simp [wt, hgood]
  · have hsum_eS' : ∑ y : L, wt y =
        ∑ uv : ZMod 2 × ZMod 2, ∑ z : H₀, wt (eS' (uv, z)) := by
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv eS' (fun q => wt (eS' q)) wt fun _ => rfl).symm
    rw [hsum_eS']
    let U_nz := (Finset.univ : Finset (ZMod 2 × ZMod 2)).erase (0, 0)
    let H_nz := (Finset.univ : Finset H₀).erase 0
    have hU : U_nz.card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
        ZMod.card]
    have hH : H_nz.card = 7 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), hcardH0]; norm_num
    calc 2 ^ (5 + 7) ≤ 3 * (7 * 384) := by norm_num
      _ = ∑ _uv ∈ U_nz, ∑ _z ∈ H_nz, 384 := by simp [Finset.sum_const, smul_eq_mul, hU, hH]
      _ = ∑ uv ∈ U_nz, ∑ z ∈ H_nz, wt (eS' (uv, z)) :=
          Finset.sum_congr rfl fun uv huv => Finset.sum_congr rfl fun z hz => by
            simp [wt, (Finset.mem_erase.mp huv).1, (Finset.mem_erase.mp hz).1]
      _ ≤ ∑ uv : ZMod 2 × ZMod 2, ∑ z : H₀, wt (eS' (uv, z)) := by
          refine (Finset.sum_le_sum fun uv _ =>
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans
            (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)

private theorem avg_four_forms_five_bin_r3_detne {L P : Type*}
    [AddCommGroup L] [Module (ZMod 2) L] [Finite L]
    [AddCommGroup P] [Module (ZMod 2) P] [Finite P]
    (β : L →ₗ[ZMod 2] L →ₗ[ZMod 2] P)
    (hL : Module.finrank (ZMod 2) L = 5)
    (hP : Module.finrank (ZMod 2) P = 4)
    {m : ℕ} (hm : 4 ≤ m)
    (χ₀ : P →ₗ[ZMod 2] ZMod 2) (hχ₀_ne : χ₀ ≠ 0)
    (a b : L →ₗ[ZMod 2] ZMod 2)
    (hab_ind : ∀ c₁ c₂ : ZMod 2, c₁ • a + c₂ • b = 0 → c₁ = 0 ∧ c₂ = 0)
    (hη : ∀ x y : L, χ₀ (β x y) = a x * b y - a y * b x)
    (e₁ e₂ : L) (ha1 : a e₁ = 1) (hb1 : b e₁ = 0) (ha2 : a e₂ = 0) (hb2 : b e₂ = 1)
    (eH : Module.Basis (Fin 3) (ZMod 2) ↥(a.ker ⊓ b.ker))
    (χ : Fin 3 → P →ₗ[ZMod 2] ZMod 2)
    (hχ_mat : ∀ k i j, pullForm β (χ k) (eH i).1 (eH j).1 = stdAlt3 eH k (eH i) (eH j))
    (uv₀ : ZMod 2 × ZMod 2) (huv₀_ne : uv₀ ≠ (0, 0))
    (hex₀ : ∃ x : Fin 3 → ZMod 2, det3 (fun i j =>
      pullForm β (χ i) (uv₀.1 • e₁ + uv₀.2 • e₂) (eH j).1 + alt3 x i j) ≠ 0) :
    letI : Fintype L := Fintype.ofFinite L
    ∃ wt : L → ℕ, (∀ y, validWeight β m (wt y) y) ∧
      2 ^ (5 + 7) ≤ ∑ y : L, wt y := by
  classical
  let : Fintype L := Fintype.ofFinite L
  let : Fintype P := Fintype.ofFinite P
  let H₀ : Submodule (ZMod 2) L := a.ker ⊓ b.ker
  let : Fintype H₀ := Fintype.ofFinite H₀
  let eS := slopeEquiv a b ha1 hb1 ha2 hb2
  let resH : (P →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (H₀ →ₗ[ZMod 2] H₀ →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun f =>
        { toFun := fun u => (pullForm β f u.1).comp H₀.subtype
          map_add' := fun _ _ => LinearMap.ext fun _ => by simp [pullForm]
          map_smul' := fun _ _ => LinearMap.ext fun _ => by simp [pullForm] }
      map_add' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => by simp [pullForm]
      map_smul' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => by simp [pullForm] }
  have hχ : ∀ k : Fin 3, resH (χ k) = stdAlt3 eH k := fun k =>
    eH.ext fun i => eH.ext fun j => hχ_mat k i j
  let C_of : ZMod 2 × ZMod 2 → Fin 3 → Fin 3 → ZMod 2 := fun uv i j =>
    pullForm β (χ i) (uv.1 • e₁ + uv.2 • e₂) (eH j).1
  have hM_eq : ∀ (uv : ZMod 2 × ZMod 2) (x : Fin 3 → ZMod 2) (i j : Fin 3),
      pullForm β (χ i) (eS (uv, eH.equivFun.symm x)) (eH j).1 =
        C_of uv i j + alt3 x i j := by
    intro uv x i j
    have h1 : pullForm β (χ i) (eS (uv, eH.equivFun.symm x)) (eH j).1 =
        C_of uv i j + resH (χ i) (eH.equivFun.symm x) (eH j) := by
      simp [eS, slopeEquiv, C_of, resH, pullForm, map_add]
    rw [h1, hχ i, stdAlt3_symm_basis]
  have hvalid_d3 : ∀ (u v : ZMod 2) (z : H₀), (u ≠ 0 ∨ v ≠ 0) →
      let y := eS ((u, v), z)
      y ≠ 0 ∧ ∃ S : Submodule (ZMod 2) L, IsCompl (ZMod 2 ∙ y) S ∧
        Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
          {w : P | ∃ x ∈ S, ∃ x' ∈ S, β x x' = w}) ≤ 3 := by
    intro u v z huv; dsimp only
    have hay : a (eS ((u, v), z)) = u :=
      congrArg (fun q => q.1.1) (eS.symm_apply_apply ((u, v), z))
    have hby : b (eS ((u, v), z)) = v :=
      congrArg (fun q => q.1.2) (eS.symm_apply_apply ((u, v), z))
    have hy0 : eS ((u, v), z) ≠ 0 := fun h0 => by
      rcases huv with hu | hv
      · exact hu (by rw [← hay, h0, map_zero])
      · exact hv (by rw [← hby, h0, map_zero])
    refine ⟨hy0, ?_⟩
    by_cases hu : u ≠ 0
    · refine ⟨LinearMap.ker a, isCompl_ker_of_ne_zero a (hay.symm ▸ hu), ?_⟩
      have hd := d_add_le_of_indep_ann β (LinearMap.ker a) (fun _ : Fin 1 => χ₀)
        (linearIndependent_unique_iff.mpr hχ₀_ne) (fun _ x hx x' hx' => by
          simp [hη, LinearMap.mem_ker.mp hx, LinearMap.mem_ker.mp hx'])
      rw [hP] at hd; omega
    · push Not at hu
      have hv : v ≠ 0 := huv.resolve_left (not_not.mpr hu)
      refine ⟨LinearMap.ker b, isCompl_ker_of_ne_zero b (hby.symm ▸ hv), ?_⟩
      have hd := d_add_le_of_indep_ann β (LinearMap.ker b) (fun _ : Fin 1 => χ₀)
        (linearIndependent_unique_iff.mpr hχ₀_ne) (fun _ x hx x' hx' => by
          simp [hη, LinearMap.mem_ker.mp hx, LinearMap.mem_ker.mp hx'])
      rw [hP] at hd; omega
  have sum_via_eS : ∀ wt : L → ℕ,
      ∑ y : L, wt y = ∑ uv : ZMod 2 × ZMod 2, ∑ z : H₀, wt (eS (uv, z)) := fun wt => by
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv eS (fun q => wt (eS q)) wt fun _ => rfl).symm
  let wt : L → ℕ := fun y =>
    if (eS.symm y).1 = (0, 0) then 0
    else if Module.finrank (ZMod 2) (LinearMap.range (β y)) = 4 then 512
    else if Module.finrank (ZMod 2) (LinearMap.range (β y)) = 3 then 192
    else 0
  refine ⟨wt, fun y => ?_, ?_⟩
  · by_cases huv0 : (eS.symm y).1 = (0, 0)
    · left; simp [wt, huv0]
    · have huv : (eS.symm y).1.1 ≠ 0 ∨ (eS.symm y).1.2 ≠ 0 := by
        by_contra hall; push Not at hall; exact huv0 (Prod.ext hall.1 hall.2)
      obtain ⟨hy0, S, hS, hd3⟩ := hvalid_d3 (eS.symm y).1.1 (eS.symm y).1.2 (eS.symm y).2 huv
      rw [eS.apply_symm_apply] at hy0 hS
      by_cases h4 : Module.finrank (ZMod 2) (LinearMap.range (β y)) = 4
      · right; refine ⟨hy0, S, hS, Or.inl ⟨by rw [h4, hP], ?_⟩⟩
        simp only [wt, huv0, h4, ite_false, ite_true]
        calc 512 = 2 ^ 9 := by norm_num
          _ ≤ 2 ^ (m + Module.finrank (ZMod 2) L + 3 - _) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
      · by_cases h3 : Module.finrank (ZMod 2) (LinearMap.range (β y)) = 3
        · right; refine ⟨hy0, S, hS, Or.inr ⟨by omega, ?_⟩⟩
          simp only [wt, huv0, h4, ite_false]; simp only [h3, ite_true]
          calc 192 = (2 ^ 2 - 1) * 2 ^ 6 := by norm_num
            _ ≤ (2 ^ 2 - 1) * 2 ^ (m + Module.finrank (ZMod 2) L - _) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
        · left; simp [wt, huv0, h4, h3]
  · rw [sum_via_eS]
    have hslice_base : ∀ uv : ZMod 2 × ZMod 2, uv ≠ (0, 0) →
        1152 ≤ ∑ z : H₀, wt (eS (uv, z)) ∧
        ((∃ x : Fin 3 → ZMod 2, det3 (fun i j => C_of uv i j + alt3 x i j) ≠ 0) →
          1792 ≤ ∑ z : H₀, wt (eS (uv, z))) := by
      intro ⟨u, v⟩ huv0
      have huv_or : u ≠ 0 ∨ v ≠ 0 := by
        by_contra h; push Not at h; exact huv0 (Prod.ext h.1 h.2)
      let M : (Fin 3 → ZMod 2) → Fin 3 → Fin 3 → ZMod 2 :=
        fun x i j => C_of (u, v) i j + alt3 x i j
      have hsum_x : ∑ z : H₀, wt (eS ((u, v), z)) =
          ∑ x : Fin 3 → ZMod 2, wt (eS ((u, v), eH.equivFun.symm x)) :=
        (Fintype.sum_equiv eH.equivFun.symm.toEquiv _ _ fun _ => rfl).symm
      rw [hsum_x]
      have hrho_x : ∀ x : Fin 3 → ZMod 2,
          1 + Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (M x))) ≤
            Module.finrank (ZMod 2)
              (LinearMap.range (β (eS ((u, v), eH.equivFun.symm x)))) := fun x => by
        have hy : a (eS ((u, v), eH.equivFun.symm x)) ≠ 0 ∨
            b (eS ((u, v), eH.equivFun.symm x)) ≠ 0 := by
          have h1 : a (eS ((u, v), eH.equivFun.symm x)) = u :=
            congrArg (fun q => q.1.1) (eS.symm_apply_apply _)
          have h2 : b (eS ((u, v), eH.equivFun.symm x)) = v :=
            congrArg (fun q => q.1.2) (eS.symm_apply_apply _)
          rw [h1, h2]; exact huv_or
        have hge := rho_ge_one_add_finrank_H0 β χ₀ a b hab_ind hη hy χ
        dsimp only at hge
        rw [finrank_span_covec_eq_coords eH] at hge
        have heq : (fun i j => ((pullForm β (χ i) (eS ((u, v), eH.equivFun.symm x))).comp
            H₀.subtype) (eH j)) = M x := funext fun i => funext fun j => hM_eq (u, v) x i j
        rwa [heq] at hge
      let low := Finset.univ.filter fun x : Fin 3 → ZMod 2 =>
        Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (M x))) ≤ 1
      have hlow_le : low.card ≤ 2 := alt3_low_rank_card_le_two (C_of (u, v))
      have hcard8 : (Finset.univ : Finset (Fin 3 → ZMod 2)).card = 8 := by
        rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num
      have hgood_card : 6 ≤ (Finset.univ \ low).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, hcard8]; omega
      have hwt_good : ∀ x ∈ Finset.univ \ low,
          192 ≤ wt (eS ((u, v), eH.equivFun.symm x)) := fun x hx => by
        have hge2 : 2 ≤ Module.finrank (ZMod 2)
            (Submodule.span (ZMod 2) (Set.range (M x))) := by
          have := (Finset.mem_sdiff.mp hx).2; simp only [low, Finset.mem_filter,
            Finset.mem_univ, true_and, not_le] at this; omega
        have hge3 := hrho_x x
        have hle4 : Module.finrank (ZMod 2)
            (LinearMap.range (β (eS ((u, v), eH.equivFun.symm x)))) ≤ 4 :=
          (Submodule.finrank_le _).trans (le_of_eq hP)
        by_cases h4 : Module.finrank (ZMod 2)
            (LinearMap.range (β (eS ((u, v), eH.equivFun.symm x)))) = 4
        · simp only [wt, eS.symm_apply_apply, huv0, h4, ite_false, ite_true]; norm_num
        · have h3 : Module.finrank (ZMod 2)
              (LinearMap.range (β (eS ((u, v), eH.equivFun.symm x)))) = 3 := by omega
          simp only [wt, eS.symm_apply_apply, huv0, h4, ite_false]; simp only [h3, ite_true]
          exact le_rfl
      constructor
      · calc 1152 = 6 * 192 := by norm_num
          _ ≤ (Finset.univ \ low).card * 192 := Nat.mul_le_mul_right _ hgood_card
          _ = ∑ _x ∈ Finset.univ \ low, 192 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ x ∈ Finset.univ \ low, wt (eS ((u, v), eH.equivFun.symm x)) :=
              Finset.sum_le_sum hwt_good
          _ ≤ ∑ x : Fin 3 → ZMod 2, wt (eS ((u, v), eH.equivFun.symm x)) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      · intro hex
        let hi := Finset.univ.filter fun x : Fin 3 → ZMod 2 => det3 (M x) ≠ 0
        have hhi_card : 2 ≤ hi.card := card_det3_alt3_ge_two (C_of (u, v)) hex
        have hhi_sub : hi ⊆ Finset.univ \ low := by
          intro x hx
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [low, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
          have hli := det3_ne_zero_linearIndependent (M x) (Finset.mem_filter.mp hx).2
          rw [finrank_span_eq_card hli, Fintype.card_fin]; omega
        have hwt_hi : ∀ x ∈ hi, 512 ≤ wt (eS ((u, v), eH.equivFun.symm x)) := fun x hx => by
          have hli := det3_ne_zero_linearIndependent (M x) (Finset.mem_filter.mp hx).2
          have hge := hrho_x x
          rw [finrank_span_eq_card hli, Fintype.card_fin] at hge
          have hle4 : Module.finrank (ZMod 2)
              (LinearMap.range (β (eS ((u, v), eH.equivFun.symm x)))) ≤ 4 :=
            (Submodule.finrank_le _).trans (le_of_eq hP)
          have h4 : Module.finrank (ZMod 2)
              (LinearMap.range (β (eS ((u, v), eH.equivFun.symm x)))) = 4 := by omega
          simp only [wt, eS.symm_apply_apply, huv0, h4, ite_false, ite_true]; exact le_rfl
        let mid := (Finset.univ \ low) \ hi
        have hdisj : Disjoint hi mid := disjoint_sdiff_self_right
        have hunion : hi ∪ mid = Finset.univ \ low := Finset.union_sdiff_of_subset hhi_sub
        have hcard_sum : 6 ≤ hi.card + mid.card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]; exact hgood_card
        calc 1792 = 2 * 512 + 4 * 192 := by norm_num
          _ ≤ hi.card * 512 + mid.card * 192 := by omega
          _ = ∑ _x ∈ hi, 512 + ∑ _x ∈ mid, 192 := by simp [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ x ∈ hi, wt (eS ((u, v), eH.equivFun.symm x)) +
                ∑ x ∈ mid, wt (eS ((u, v), eH.equivFun.symm x)) :=
              Nat.add_le_add (Finset.sum_le_sum hwt_hi)
                (Finset.sum_le_sum fun x hx => hwt_good x (Finset.mem_sdiff.mp hx).1)
          _ = ∑ x ∈ hi ∪ mid, wt (eS ((u, v), eH.equivFun.symm x)) :=
              (Finset.sum_union hdisj).symm
          _ ≤ ∑ x : Fin 3 → ZMod 2, wt (eS ((u, v), eH.equivFun.symm x)) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    let S3 := (Finset.univ : Finset (ZMod 2 × ZMod 2)).erase (0, 0)
    have huv₀_mem : uv₀ ∈ S3 := Finset.mem_erase.mpr ⟨huv₀_ne, Finset.mem_univ _⟩
    have hS3_erase : (S3.erase uv₀).card = 2 := by
      rw [Finset.card_erase_of_mem huv₀_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_prod, ZMod.card]
    calc 2 ^ (5 + 7) = 1792 + 2 * 1152 := by norm_num
      _ ≤ ∑ z : H₀, wt (eS (uv₀, z)) +
            ∑ uv ∈ S3.erase uv₀, ∑ z : H₀, wt (eS (uv, z)) :=
          Nat.add_le_add ((hslice_base uv₀ huv₀_ne).2 hex₀) (by
            calc 2 * 1152 = ∑ _uv ∈ S3.erase uv₀, 1152 := by
                  rw [Finset.sum_const, smul_eq_mul, hS3_erase]
              _ ≤ ∑ uv ∈ S3.erase uv₀, ∑ z : H₀, wt (eS (uv, z)) :=
                  Finset.sum_le_sum fun uv huv =>
                    (hslice_base uv (Finset.mem_erase.mp (Finset.mem_erase.mp huv).2).1).1)
      _ = ∑ uv ∈ S3, ∑ z : H₀, wt (eS (uv, z)) :=
          Finset.add_sum_erase S3 (fun uv => ∑ z : H₀, wt (eS (uv, z))) huv₀_mem
      _ ≤ ∑ uv : ZMod 2 × ZMod 2, ∑ z : H₀, wt (eS (uv, z)) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- Binary (`p = 2`), `r₀ = 3` branch of `avg_four_forms_five`. -/
theorem avg_four_forms_five_bin_r3 {L P : Type*}
    [AddCommGroup L] [Module (ZMod 2) L] [Finite L]
    [AddCommGroup P] [Module (ZMod 2) P] [Finite P]
    (β : L →ₗ[ZMod 2] L →ₗ[ZMod 2] P)
    (hβ : ∀ x, β x x = 0)
    (hL : Module.finrank (ZMod 2) L = 5)
    (hP : Module.finrank (ZMod 2) P = 4)
    {m : ℕ} (hm : 4 ≤ m)
    (χ₀ : P →ₗ[ZMod 2] ZMod 2) (hχ₀_ne : χ₀ ≠ 0)
    (a b : L →ₗ[ZMod 2] ZMod 2)
    (hab_ind : ∀ c₁ c₂ : ZMod 2, c₁ • a + c₂ • b = 0 → c₁ = 0 ∧ c₂ = 0)
    (hη : ∀ x y : L, χ₀ (β x y) = a x * b y - a y * b x)
    (e₁ e₂ : L) (ha1 : a e₁ = 1) (hb1 : b e₁ = 0) (ha2 : a e₂ = 0) (hb2 : b e₂ = 1)
    (eH : Module.Basis (Fin 3) (ZMod 2) ↥(a.ker ⊓ b.ker))
    (hr3 : Module.finrank (ZMod 2) (LinearMap.range
      ({ toFun := fun (χ : P →ₗ[ZMod 2] ZMod 2) (i j : Fin 3) =>
            pullForm β χ (eH i).1 (eH j).1
         map_add' := fun _ _ => funext fun _ => funext fun _ => by simp [pullForm]
         map_smul' := fun _ _ => funext fun _ => funext fun _ => by simp [pullForm] } :
        (P →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] Fin 3 → Fin 3 → ZMod 2)) = 3) :
    letI : Fintype L := Fintype.ofFinite L
    ∃ wt : L → ℕ, (∀ y, validWeight β m (wt y) y) ∧
      2 ^ (5 + 7) ≤ ∑ y : L, wt y := by
  classical
  let H₀ : Submodule (ZMod 2) L := a.ker ⊓ b.ker
  let resH : (P →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (H₀ →ₗ[ZMod 2] H₀ →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun χ =>
        { toFun := fun u => (pullForm β χ u.1).comp H₀.subtype
          map_add' := fun _ _ => LinearMap.ext fun _ => by simp [pullForm]
          map_smul' := fun _ _ => LinearMap.ext fun _ => by simp [pullForm] }
      map_add' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => by simp [pullForm]
      map_smul' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => by simp [pullForm] }
  let resMat : (P →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (Fin 3 → Fin 3 → ZMod 2) :=
    { toFun := fun χ i j => pullForm β χ (eH i).1 (eH j).1
      map_add' := fun _ _ => funext fun _ => funext fun _ => by simp [pullForm]
      map_smul' := fun _ _ => funext fun _ => funext fun _ => by simp [pullForm] }
  let stdMat : Fin 3 → (Fin 3 → Fin 3 → ZMod 2) := fun k i j => stdAlt3 eH k (eH i) (eH j)
  have hstdMat_ind : LinearIndependent (ZMod 2) stdMat := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have h0 : g 0 = 0 := by
      have := congrFun (congrFun hg 1) 2
      simpa [Fin.sum_univ_three, stdMat, stdAlt3] using this
    have h1 : g 1 = 0 := by
      have := congrFun (congrFun hg 0) 2
      simpa [Fin.sum_univ_three, stdMat, stdAlt3] using this
    have h2 : g 2 = 0 := by
      have := congrFun (congrFun hg 0) 1
      simpa [Fin.sum_univ_three, stdMat, stdAlt3] using this
    intro i; fin_cases i; exact h0; exact h1; exact h2
  have hrg_le_std : LinearMap.range resMat ≤ Submodule.span (ZMod 2) (Set.range stdMat) := by
    rintro _ ⟨χ, rfl⟩
    have hω : ∀ z : H₀, resH χ z z = 0 := fun z => by simp [resH, pullForm, hβ]
    have hsk : ∀ u v : H₀, resH χ v u = resH χ u v := fun u v => by
      rw [alt_skew (resH χ) hω, zmod2_neg_eq]
    have hsm : ∀ k i j, stdMat k i j =
        match k with
        | 0 => (if i = 1 ∧ j = 2 then 1 else 0) + (if i = 2 ∧ j = 1 then 1 else 0)
        | 1 => (if i = 0 ∧ j = 2 then 1 else 0) + (if i = 2 ∧ j = 0 then 1 else 0)
        | 2 => (if i = 0 ∧ j = 1 then 1 else 0) + (if i = 1 ∧ j = 0 then 1 else 0) :=
      fun k i j => by
        fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [stdMat, stdAlt3]
    have heq : resMat χ = resH χ (eH 1) (eH 2) • stdMat 0 +
        resH χ (eH 0) (eH 2) • stdMat 1 + resH χ (eH 0) (eH 1) • stdMat 2 := by
      funext i j
      change resH χ (eH i) (eH j) =
        resH χ (eH 1) (eH 2) * stdMat 0 i j +
        resH χ (eH 0) (eH 2) * stdMat 1 i j +
        resH χ (eH 0) (eH 1) * stdMat 2 i j
      rw [hsm 0, hsm 1, hsm 2]
      fin_cases i <;> fin_cases j <;>
        simp [hω, hsk (eH 0) (eH 1), hsk (eH 0) (eH 2), hsk (eH 1) (eH 2)]
    rw [heq]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  have hrg_eq_std : LinearMap.range resMat = Submodule.span (ZMod 2) (Set.range stdMat) :=
    Submodule.eq_of_le_of_finrank_eq hrg_le_std
      (by rw [finrank_span_eq_card hstdMat_ind, Fintype.card_fin]; exact hr3)
  have hex_χ : ∀ k : Fin 3, ∃ χ : P →ₗ[ZMod 2] ZMod 2, resMat χ = stdMat k := fun k => by
    have hmem : stdMat k ∈ LinearMap.range resMat :=
      hrg_eq_std.symm ▸ Submodule.subset_span ⟨k, rfl⟩
    exact hmem
  choose χ hχm using hex_χ
  by_cases hdet_ex : ∃ uv : ZMod 2 × ZMod 2, uv ≠ (0, 0) ∧
      ∃ x : Fin 3 → ZMod 2, det3 (fun i j =>
        pullForm β (χ i) (uv.1 • e₁ + uv.2 • e₂) (eH j).1 + alt3 x i j) ≠ 0
  · obtain ⟨uv₀, huv₀_ne, hex₀⟩ := hdet_ex
    exact avg_four_forms_five_bin_r3_detne β hL hP hm χ₀ hχ₀_ne a b hab_ind hη e₁ e₂
      ha1 hb1 ha2 hb2 eH χ (fun k i j => congrFun (congrFun (hχm k) i) j) uv₀ huv₀_ne hex₀
  · push Not at hdet_ex
    exact avg_four_forms_five_bin_r3_det0 β hβ hL hP hm χ₀ a b hab_ind hη e₁ e₂
      ha1 hb1 ha2 hb2 eH χ (fun k i j => congrFun (congrFun (hχm k) i) j) hdet_ex

private theorem bin_r2_slope_score {L P : Type*}
    [AddCommGroup L] [Module (ZMod 2) L] [Finite L]
    [AddCommGroup P] [Module (ZMod 2) P] [Finite P]
    (β : L →ₗ[ZMod 2] L →ₗ[ZMod 2] P)
    (hP : Module.finrank (ZMod 2) P = 4)
    (χ₀ χ₁ χ₂ χ₃ : P →ₗ[ZMod 2] ZMod 2)
    (a b : L →ₗ[ZMod 2] ZMod 2)
    (hab_ind : ∀ c₁ c₂ : ZMod 2, c₁ • a + c₂ • b = 0 → c₁ = 0 ∧ c₂ = 0)
    (hη : ∀ x y : L, χ₀ (β x y) = a x * b y - a y * b x)
    (e₁ e₂ : L) (ha1 : a e₁ = 1) (hb1 : b e₁ = 0) (ha2 : a e₂ = 0) (hb2 : b e₂ = 1)
    (eH : Module.Basis (Fin 3) (ZMod 2) ↥(a.ker ⊓ b.ker))
    (hω₂ : ∀ x y : Fin 3 → ZMod 2,
      pullForm β χ₂ (eH.equivFun.symm x).1 (eH.equivFun.symm y).1 = x 0 * y 1 + x 1 * y 0)
    (hω₁ : ∀ x y : Fin 3 → ZMod 2,
      pullForm β χ₁ (eH.equivFun.symm x).1 (eH.equivFun.symm y).1 = x 0 * y 2 + x 2 * y 0)
    (hχ3_H0 : ∀ u ∈ a.ker ⊓ b.ker, ∀ v ∈ a.ker ⊓ b.ker, pullForm β χ₃ u v = 0)
    (uv : ZMod 2 × ZMod 2) (huv0 : uv ≠ (0, 0))
    (hFne : (fun j : Fin 3 => pullForm β χ₃ (uv.1 • e₁ + uv.2 • e₂) (eH j).1) ≠ 0)
    [Fintype ↥(a.ker ⊓ b.ker)]
    (fwt : ↥(a.ker ⊓ b.ker) → ℕ)
    (h4w : ∀ z : ↥(a.ker ⊓ b.ker),
      Module.finrank (ZMod 2) (LinearMap.range (β (slopeEquiv a b ha1 hb1 ha2 hb2 (uv, z)))) = 4 →
      512 ≤ fwt z)
    (h3w : ∀ z : ↥(a.ker ⊓ b.ker),
      3 ≤ Module.finrank (ZMod 2) (LinearMap.range (β (slopeEquiv a b ha1 hb1 ha2 hb2 (uv, z)))) →
      192 ≤ fwt z) :
    1536 ≤ ∑ z : ↥(a.ker ⊓ b.ker), fwt z ∧
    ((pullForm β χ₃ (uv.1 • e₁ + uv.2 • e₂) (eH 1).1 ≠ 0 ∨
      pullForm β χ₃ (uv.1 • e₁ + uv.2 • e₂) (eH 2).1 ≠ 0) →
      1984 ≤ ∑ z : ↥(a.ker ⊓ b.ker), fwt z) := by
  classical
  let H₀ : Submodule (ZMod 2) L := a.ker ⊓ b.ker
  let eS := slopeEquiv a b ha1 hb1 ha2 hb2
  let a_v : Fin 3 → ZMod 2 := fun j => pullForm β χ₂ (uv.1 • e₁ + uv.2 • e₂) (eH j).1
  let b_v : Fin 3 → ZMod 2 := fun j => pullForm β χ₁ (uv.1 • e₁ + uv.2 • e₂) (eH j).1
  let F_v : Fin 3 → ZMod 2 := fun j => pullForm β χ₃ (uv.1 • e₁ + uv.2 • e₂) (eH j).1
  let M2 : (Fin 3 → ZMod 2) → Fin 3 → Fin 3 → ZMod 2 := fun x =>
    ![![a_v 0 + x 1, a_v 1 + x 0, a_v 2],
      ![b_v 0 + x 2, b_v 1, b_v 2 + x 0], F_v]
  have hM2_eq : ∀ (x : Fin 3 → ZMod 2) (i j : Fin 3),
      pullForm β (![χ₂, χ₁, χ₃] i) (eS (uv, eH.equivFun.symm x)) (eH j).1 = M2 x i j := by
    intro x i j
    have heHj : eH j = eH.equivFun.symm (Pi.single j 1) := by
      apply eH.equivFun.injective; ext k; simp [Pi.single_apply, eq_comm]
    fin_cases i
    · change pullForm β χ₂ (eS (uv, eH.equivFun.symm x)) (eH j).1 = M2 x 0 j
      have h1 : pullForm β χ₂ (eS (uv, eH.equivFun.symm x)) (eH j).1 =
          a_v j + pullForm β χ₂ (eH.equivFun.symm x).1 (eH j).1 := by
        simp [eS, slopeEquiv, a_v, pullForm, map_add]
      rw [h1, heHj, hω₂]; fin_cases j <;> simp [M2]
    · change pullForm β χ₁ (eS (uv, eH.equivFun.symm x)) (eH j).1 = M2 x 1 j
      have h1 : pullForm β χ₁ (eS (uv, eH.equivFun.symm x)) (eH j).1 =
          b_v j + pullForm β χ₁ (eH.equivFun.symm x).1 (eH j).1 := by
        simp [eS, slopeEquiv, b_v, pullForm, map_add]
      rw [h1, heHj, hω₁]; fin_cases j <;> simp [M2]
    · change pullForm β χ₃ (uv.1 • e₁ + uv.2 • e₂ + (eH.equivFun.symm x).1) (eH j).1 = F_v j
      rw [map_add, LinearMap.add_apply, hχ3_H0 _ (eH.equivFun.symm x).2 _ (eH j).2, add_zero]
  have hrho_M2 : ∀ x : Fin 3 → ZMod 2,
      1 + Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (M2 x))) ≤
        Module.finrank (ZMod 2)
          (LinearMap.range (β (slopeEquiv a b ha1 hb1 ha2 hb2 (uv, eH.equivFun.symm x)))) := by
    intro x
    have huv_or : uv.1 ≠ 0 ∨ uv.2 ≠ 0 := by
      by_contra h; push Not at h; exact huv0 (Prod.ext h.1 h.2)
    have hy : a (eS (uv, eH.equivFun.symm x)) ≠ 0 ∨ b (eS (uv, eH.equivFun.symm x)) ≠ 0 := by
      have h1 : a (eS (uv, eH.equivFun.symm x)) = uv.1 :=
        congrArg (fun q => q.1.1) (eS.symm_apply_apply _)
      have h2 : b (eS (uv, eH.equivFun.symm x)) = uv.2 :=
        congrArg (fun q => q.1.2) (eS.symm_apply_apply _)
      rw [h1, h2]; exact huv_or
    have hge := rho_ge_one_add_finrank_H0 β χ₀ a b hab_ind hη hy ![χ₂, χ₁, χ₃]
    dsimp only at hge
    rw [finrank_span_covec_eq_coords eH] at hge
    have heq : (fun i j => ((pullForm β (![χ₂, χ₁, χ₃] i)
        (eS (uv, eH.equivFun.symm x))).comp H₀.subtype) (eH j)) = M2 x :=
      funext fun i => funext fun j => hM2_eq x i j
    rwa [heq] at hge
  have hsum_x : ∑ z : H₀, fwt z = ∑ x : Fin 3 → ZMod 2, fwt (eH.equivFun.symm x) :=
    (Fintype.sum_equiv eH.equivFun.symm.toEquiv _ _ fun _ => rfl).symm
  rw [hsum_x]
  have hcase_ne : (F_v 1 ≠ 0 ∨ F_v 2 ≠ 0) →
      1984 ≤ ∑ x : Fin 3 → ZMod 2, fwt (eH.equivFun.symm x) := by
    intro hF12
    obtain ⟨hlow0, hhi0⟩ := two_var_row_counts_zmod2 a_v b_v F_v hF12
    let low := Finset.univ.filter fun x : Fin 3 → ZMod 2 =>
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (M2 x))) ≤ 1
    let hi := Finset.univ.filter fun x : Fin 3 → ZMod 2 => det3 (M2 x) ≠ 0
    have hlow : low.card ≤ 1 := hlow0
    have hhi : 2 ≤ hi.card := hhi0
    have hcard8 : (Finset.univ : Finset (Fin 3 → ZMod 2)).card = 8 := by
      rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num
    have hgood_card : 7 ≤ (Finset.univ \ low).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, hcard8]; omega
    have hhi_sub : hi ⊆ Finset.univ \ low := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [low, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      have hli := det3_ne_zero_linearIndependent (M2 x) (Finset.mem_filter.mp hx).2
      rw [finrank_span_eq_card hli, Fintype.card_fin]; omega
    let mid := (Finset.univ \ low) \ hi
    have hdisj : Disjoint hi mid := disjoint_sdiff_self_right
    have hunion : hi ∪ mid = Finset.univ \ low := Finset.union_sdiff_of_subset hhi_sub
    have hcard_sum : 7 ≤ hi.card + mid.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]; exact hgood_card
    have hhi_w : ∀ x ∈ hi, 512 ≤ fwt (eH.equivFun.symm x) := fun x hx => by
      have hli := det3_ne_zero_linearIndependent (M2 x) (Finset.mem_filter.mp hx).2
      have hge := hrho_M2 x
      rw [finrank_span_eq_card hli, Fintype.card_fin] at hge
      have hle4 : Module.finrank (ZMod 2)
          (LinearMap.range (β (slopeEquiv a b ha1 hb1 ha2 hb2 (uv, eH.equivFun.symm x)))) ≤ 4 :=
        (Submodule.finrank_le _).trans (le_of_eq hP)
      exact h4w _ (by omega)
    have hmid_w : ∀ x ∈ mid, 192 ≤ fwt (eH.equivFun.symm x) := fun x hx => by
      have hx_not : x ∉ low := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2
      simp only [low, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx_not
      have hge := hrho_M2 x
      exact h3w _ (by omega)
    calc 1984 = 2 * 512 + 5 * 192 := by norm_num
      _ ≤ hi.card * 512 + mid.card * 192 := by omega
      _ = ∑ _x ∈ hi, 512 + ∑ _x ∈ mid, 192 := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ hi, fwt (eH.equivFun.symm x) + ∑ x ∈ mid, fwt (eH.equivFun.symm x) :=
          Nat.add_le_add (Finset.sum_le_sum hhi_w) (Finset.sum_le_sum hmid_w)
      _ = ∑ x ∈ hi ∪ mid, fwt (eH.equivFun.symm x) := (Finset.sum_union hdisj).symm
      _ ≤ ∑ x : Fin 3 → ZMod 2, fwt (eH.equivFun.symm x) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  refine ⟨?_, hcase_ne⟩
  by_cases hF12 : F_v 1 ≠ 0 ∨ F_v 2 ≠ 0
  · exact (by norm_num : 1536 ≤ 1984).trans (hcase_ne hF12)
  · push Not at hF12
    have hFu : F_v = ![1, 0, 0] := by
      have hf0 : F_v 0 = 1 := zmod2_eq_one_of_ne_zero fun h0 => hFne (funext fun j => by
        fin_cases j; exact h0; exact hF12.1; exact hF12.2)
      funext j; fin_cases j; exact hf0; exact hF12.1; exact hF12.2
    have hsc := two_var_row_u_score_zmod2 a_v b_v
    refine hsc.trans (Finset.sum_le_sum fun x _ => ?_)
    have hMeq : (![![a_v 0 + x 1, a_v 1 + x 0, a_v 2],
        ![b_v 0 + x 2, b_v 1, b_v 2 + x 0], ![1, 0, 0]] :
        Fin 3 → Fin 3 → ZMod 2) = M2 x := by
      simp [M2, hFu]
    dsimp only
    split_ifs with hd hr2x
    · rw [hMeq] at hd
      have hli := det3_ne_zero_linearIndependent (M2 x) hd
      have hge := hrho_M2 x
      rw [finrank_span_eq_card hli, Fintype.card_fin] at hge
      have hle4 : Module.finrank (ZMod 2)
          (LinearMap.range (β (slopeEquiv a b ha1 hb1 ha2 hb2 (uv, eH.equivFun.symm x)))) ≤ 4 :=
        (Submodule.finrank_le _).trans (le_of_eq hP)
      exact h4w _ (by omega)
    · have hr2x' : 2 ≤ Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) (Set.range (M2 x))) := by
        have hfeq : Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
            (Set.range ![![a_v 0 + x 1, a_v 1 + x 0, a_v 2],
              ![b_v 0 + x 2, b_v 1, b_v 2 + x 0], ![1, 0, 0]])) =
            Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (M2 x))) :=
          congrArg (fun f : Fin 3 → Fin 3 → ZMod 2 =>
            Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range f))) hMeq
        exact hfeq ▸ hr2x
      have hge := hrho_M2 x
      exact h3w _ (by omega)
    · exact Nat.zero_le _

private theorem avg_four_forms_five_bin_r2_allne {L P : Type*}
    [AddCommGroup L] [Module (ZMod 2) L] [Finite L]
    [AddCommGroup P] [Module (ZMod 2) P] [Finite P]
    (β : L →ₗ[ZMod 2] L →ₗ[ZMod 2] P)
    (hL : Module.finrank (ZMod 2) L = 5)
    (hP : Module.finrank (ZMod 2) P = 4)
    {m : ℕ} (hm : 4 ≤ m)
    (χ₀ χ₁ χ₂ χ₃ : P →ₗ[ZMod 2] ZMod 2) (hχ₀_ne : χ₀ ≠ 0)
    (a b : L →ₗ[ZMod 2] ZMod 2)
    (hab_ind : ∀ c₁ c₂ : ZMod 2, c₁ • a + c₂ • b = 0 → c₁ = 0 ∧ c₂ = 0)
    (hη : ∀ x y : L, χ₀ (β x y) = a x * b y - a y * b x)
    (e₁ e₂ : L) (ha1 : a e₁ = 1) (hb1 : b e₁ = 0) (ha2 : a e₂ = 0) (hb2 : b e₂ = 1)
    (eH : Module.Basis (Fin 3) (ZMod 2) ↥(a.ker ⊓ b.ker))
    (hω₂ : ∀ x y : Fin 3 → ZMod 2,
      pullForm β χ₂ (eH.equivFun.symm x).1 (eH.equivFun.symm y).1 = x 0 * y 1 + x 1 * y 0)
    (hω₁ : ∀ x y : Fin 3 → ZMod 2,
      pullForm β χ₁ (eH.equivFun.symm x).1 (eH.equivFun.symm y).1 = x 0 * y 2 + x 2 * y 0)
    (hχ3_H0 : ∀ u ∈ a.ker ⊓ b.ker, ∀ v ∈ a.ker ⊓ b.ker, pullForm β χ₃ u v = 0)
    (hall_F : ∀ uv : ZMod 2 × ZMod 2, uv ≠ (0, 0) →
      (fun j : Fin 3 => pullForm β χ₃ (uv.1 • e₁ + uv.2 • e₂) (eH j).1) ≠ 0) :
    letI : Fintype L := Fintype.ofFinite L
    ∃ wt : L → ℕ, (∀ y, validWeight β m (wt y) y) ∧
      2 ^ (5 + 7) ≤ ∑ y : L, wt y := by
  classical
  let : Fintype L := Fintype.ofFinite L
  let H₀ : Submodule (ZMod 2) L := a.ker ⊓ b.ker
  let : Fintype H₀ := Fintype.ofFinite H₀
  let eS := slopeEquiv a b ha1 hb1 ha2 hb2
  let F_of : ZMod 2 × ZMod 2 → Fin 3 → ZMod 2 := fun uv j =>
    pullForm β χ₃ (uv.1 • e₁ + uv.2 • e₂) (eH j).1
  have sum_via_eS : ∀ wt : L → ℕ,
      ∑ y : L, wt y = ∑ uv : ZMod 2 × ZMod 2, ∑ z : H₀, wt (eS (uv, z)) := fun wt => by
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv eS (fun q => wt (eS q)) wt fun _ => rfl).symm
  have hvalid_d3 : ∀ (u v : ZMod 2) (z : H₀), (u ≠ 0 ∨ v ≠ 0) →
      let y := eS ((u, v), z)
      y ≠ 0 ∧ ∃ S : Submodule (ZMod 2) L, IsCompl (ZMod 2 ∙ y) S ∧
        Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
          {w : P | ∃ x ∈ S, ∃ x' ∈ S, β x x' = w}) ≤ 3 := by
    intro u v z huv; dsimp only
    have hay : a (eS ((u, v), z)) = u :=
      congrArg (fun q => q.1.1) (eS.symm_apply_apply ((u, v), z))
    have hby : b (eS ((u, v), z)) = v :=
      congrArg (fun q => q.1.2) (eS.symm_apply_apply ((u, v), z))
    have hy0 : eS ((u, v), z) ≠ 0 := fun h0 => by
      rcases huv with hu | hv
      · exact hu (by rw [← hay, h0, map_zero])
      · exact hv (by rw [← hby, h0, map_zero])
    refine ⟨hy0, ?_⟩
    by_cases hu : u ≠ 0
    · refine ⟨LinearMap.ker a, isCompl_ker_of_ne_zero a (hay.symm ▸ hu), ?_⟩
      have hd := d_add_le_of_indep_ann β (LinearMap.ker a) (fun _ : Fin 1 => χ₀)
        (linearIndependent_unique_iff.mpr hχ₀_ne) (fun _ x hx x' hx' => by
          simp [hη, LinearMap.mem_ker.mp hx, LinearMap.mem_ker.mp hx'])
      rw [hP] at hd; omega
    · push Not at hu
      have hv : v ≠ 0 := huv.resolve_left (not_not.mpr hu)
      refine ⟨LinearMap.ker b, isCompl_ker_of_ne_zero b (hby.symm ▸ hv), ?_⟩
      have hd := d_add_le_of_indep_ann β (LinearMap.ker b) (fun _ : Fin 1 => χ₀)
        (linearIndependent_unique_iff.mpr hχ₀_ne) (fun _ x hx x' hx' => by
          simp [hη, LinearMap.mem_ker.mp hx, LinearMap.mem_ker.mp hx'])
      rw [hP] at hd; omega
  let wt : L → ℕ := fun y =>
    if (eS.symm y).1 = (0, 0) then 0
    else if Module.finrank (ZMod 2) (LinearMap.range (β y)) = 4 then 512
    else if Module.finrank (ZMod 2) (LinearMap.range (β y)) = 3 then 192
    else 0
  refine ⟨wt, fun y => ?_, ?_⟩
  · by_cases huv0 : (eS.symm y).1 = (0, 0)
    · left; simp [wt, huv0]
    · have huv : (eS.symm y).1.1 ≠ 0 ∨ (eS.symm y).1.2 ≠ 0 := by
        by_contra hall; push Not at hall; exact huv0 (Prod.ext hall.1 hall.2)
      obtain ⟨hy0, S, hS, hd3⟩ := hvalid_d3 (eS.symm y).1.1 (eS.symm y).1.2 (eS.symm y).2 huv
      rw [eS.apply_symm_apply] at hy0 hS
      by_cases h4 : Module.finrank (ZMod 2) (LinearMap.range (β y)) = 4
      · right; refine ⟨hy0, S, hS, Or.inl ⟨by rw [h4, hP], ?_⟩⟩
        simp only [wt, huv0, h4, ite_false, ite_true]
        calc 512 = 2 ^ 9 := by norm_num
          _ ≤ 2 ^ (m + Module.finrank (ZMod 2) L + 3 - _) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
      · by_cases h3 : Module.finrank (ZMod 2) (LinearMap.range (β y)) = 3
        · right; refine ⟨hy0, S, hS, Or.inr ⟨by omega, ?_⟩⟩
          simp only [wt, huv0, h4, ite_false]; simp only [h3, ite_true]
          calc 192 = (2 ^ 2 - 1) * 2 ^ 6 := by norm_num
            _ ≤ (2 ^ 2 - 1) * 2 ^ (m + Module.finrank (ZMod 2) L - _) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
        · left; simp [wt, huv0, h4, h3]
  · rw [sum_via_eS]
    have hwt_bound : ∀ uv : ZMod 2 × ZMod 2, uv ≠ (0, 0) →
        (∀ z : H₀, Module.finrank (ZMod 2) (LinearMap.range (β (eS (uv, z)))) = 4 →
          512 ≤ wt (eS (uv, z))) ∧
        (∀ z : H₀, 3 ≤ Module.finrank (ZMod 2) (LinearMap.range (β (eS (uv, z)))) →
          192 ≤ wt (eS (uv, z))) := fun uv huv0 =>
      ⟨fun z h4 => by simp [wt, huv0, h4],
       fun z h3 => by
        have hle4 : Module.finrank (ZMod 2) (LinearMap.range (β (eS (uv, z)))) ≤ 4 :=
          (Submodule.finrank_le _).trans (le_of_eq hP)
        by_cases h4 : Module.finrank (ZMod 2) (LinearMap.range (β (eS (uv, z)))) = 4
        · simp [wt, huv0, h4]
        · have h3' : Module.finrank (ZMod 2) (LinearMap.range (β (eS (uv, z)))) = 3 := by omega
          simp [wt, huv0, h3']⟩
    have h10 := bin_r2_slope_score β hP χ₀ χ₁ χ₂ χ₃ a b hab_ind hη e₁ e₂ ha1 hb1 ha2 hb2 eH
      hω₂ hω₁ hχ3_H0 (1, 0) (by decide) (hall_F (1, 0) (by decide))
      (fun z => wt (eS ((1, 0), z))) (hwt_bound _ (by decide)).1 (hwt_bound _ (by decide)).2
    have h01 := bin_r2_slope_score β hP χ₀ χ₁ χ₂ χ₃ a b hab_ind hη e₁ e₂ ha1 hb1 ha2 hb2 eH
      hω₂ hω₁ hχ3_H0 (0, 1) (by decide) (hall_F (0, 1) (by decide))
      (fun z => wt (eS ((0, 1), z))) (hwt_bound _ (by decide)).1 (hwt_bound _ (by decide)).2
    have h11 := bin_r2_slope_score β hP χ₀ χ₁ χ₂ χ₃ a b hab_ind hη e₁ e₂ ha1 hb1 ha2 hb2 eH
      hω₂ hω₁ hχ3_H0 (1, 1) (by decide) (hall_F (1, 1) (by decide))
      (fun z => wt (eS ((1, 1), z))) (hwt_bound _ (by decide)).1 (hwt_bound _ (by decide)).2
    have hsum_z2 : ∀ f : ZMod 2 → ℕ, ∑ x : ZMod 2, f x = f 0 + f 1 := fun f =>
      Fin.sum_univ_two f
    have hsum3 : ∑ uv : ZMod 2 × ZMod 2, ∑ z : H₀, wt (eS (uv, z)) =
        (∑ z : H₀, wt (eS ((0, 0), z))) + (∑ z : H₀, wt (eS ((0, 1), z))) +
        (∑ z : H₀, wt (eS ((1, 0), z))) + (∑ z : H₀, wt (eS ((1, 1), z))) := by
      rw [Fintype.sum_prod_type]
      simp only [hsum_z2]; ring
    rw [hsum3]
    have h2of3 : ((F_of (1, 0) 1 ≠ 0 ∨ F_of (1, 0) 2 ≠ 0) ∧
                  (F_of (0, 1) 1 ≠ 0 ∨ F_of (0, 1) 2 ≠ 0)) ∨
                 ((F_of (1, 0) 1 ≠ 0 ∨ F_of (1, 0) 2 ≠ 0) ∧
                  (F_of (1, 1) 1 ≠ 0 ∨ F_of (1, 1) 2 ≠ 0)) ∨
                 ((F_of (0, 1) 1 ≠ 0 ∨ F_of (0, 1) 2 ≠ 0) ∧
                  (F_of (1, 1) 1 ≠ 0 ∨ F_of (1, 1) 2 ≠ 0)) := by
      by_contra hnot
      have hneq_u : ∀ u1 u2 : ZMod 2 × ZMod 2, u1 ≠ (0, 0) → u2 ≠ (0, 0) →
          u1 ≠ u2 → ¬ ((F_of u1 1 = 0 ∧ F_of u1 2 = 0) ∧
            (F_of u2 1 = 0 ∧ F_of u2 2 = 0)) := by
        intro ⟨a1, b1⟩ ⟨a2, b2⟩ hu1 hu2 h12 ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
        have hf1 : F_of (a1, b1) = ![1, 0, 0] := funext fun j => by
          fin_cases j
          · exact zmod2_eq_one_of_ne_zero fun h0 => hall_F (a1, b1) hu1 (funext fun k => by
              fin_cases k; exact h0; exact h1a; exact h1b)
          · exact h1a
          · exact h1b
        have hf2 : F_of (a2, b2) = ![1, 0, 0] := funext fun j => by
          fin_cases j
          · exact zmod2_eq_one_of_ne_zero fun h0 => hall_F (a2, b2) hu2 (funext fun k => by
              fin_cases k; exact h0; exact h2a; exact h2b)
          · exact h2a
          · exact h2b
        have hsum_ne := zmod2_add_pair_ne_zero hu1 hu2 h12
        apply hall_F (a1 + a2, b1 + b2) hsum_ne
        funext j
        have hlin : F_of (a1 + a2, b1 + b2) j = F_of (a1, b1) j + F_of (a2, b2) j := by
          change pullForm β χ₃ ((a1 + a2) • e₁ + (b1 + b2) • e₂) (eH j).1 =
            pullForm β χ₃ (a1 • e₁ + b1 • e₂) (eH j).1 +
            pullForm β χ₃ (a2 • e₁ + b2 • e₂) (eH j).1
          simp only [add_smul, map_add, LinearMap.add_apply]; ring
        change F_of (a1 + a2, b1 + b2) j = 0
        rw [hlin, hf1, hf2, zmod2_add_self]
      have h10_01 := hneq_u (1, 0) (0, 1) (by decide) (by decide) (by decide)
      have h10_11 := hneq_u (1, 0) (1, 1) (by decide) (by decide) (by decide)
      have h01_11 := hneq_u (0, 1) (1, 1) (by decide) (by decide) (by decide)
      by_cases h1 : F_of (1, 0) 1 ≠ 0 ∨ F_of (1, 0) 2 ≠ 0
      · by_cases h2 : F_of (0, 1) 1 ≠ 0 ∨ F_of (0, 1) 2 ≠ 0
        · exact hnot (Or.inl ⟨h1, h2⟩)
        · by_cases h3 : F_of (1, 1) 1 ≠ 0 ∨ F_of (1, 1) 2 ≠ 0
          · exact hnot (Or.inr (Or.inl ⟨h1, h3⟩))
          · push Not at h2 h3; exact h01_11 ⟨h2, h3⟩
      · by_cases h2 : F_of (0, 1) 1 ≠ 0 ∨ F_of (0, 1) 2 ≠ 0
        · by_cases h3 : F_of (1, 1) 1 ≠ 0 ∨ F_of (1, 1) 2 ≠ 0
          · exact hnot (Or.inr (Or.inr ⟨h2, h3⟩))
          · push Not at h1 h3; exact h10_11 ⟨h1, h3⟩
        · push Not at h1 h2; exact h10_01 ⟨h1, h2⟩
    rcases h2of3 with ⟨ha', hb'⟩ | ⟨ha', hc'⟩ | ⟨hb', hc'⟩
    · have s1 : 1984 ≤ ∑ z : H₀, wt (eS ((1, 0), z)) := h10.2 ha'
      have s2 : 1984 ≤ ∑ z : H₀, wt (eS ((0, 1), z)) := h01.2 hb'
      have s3 : 1536 ≤ ∑ z : H₀, wt (eS ((1, 1), z)) := h11.1
      omega
    · have s1 : 1984 ≤ ∑ z : H₀, wt (eS ((1, 0), z)) := h10.2 ha'
      have s2 : 1536 ≤ ∑ z : H₀, wt (eS ((0, 1), z)) := h01.1
      have s3 : 1984 ≤ ∑ z : H₀, wt (eS ((1, 1), z)) := h11.2 hc'
      omega
    · have s1 : 1536 ≤ ∑ z : H₀, wt (eS ((1, 0), z)) := h10.1
      have s2 : 1984 ≤ ∑ z : H₀, wt (eS ((0, 1), z)) := h01.2 hb'
      have s3 : 1984 ≤ ∑ z : H₀, wt (eS ((1, 1), z)) := h11.2 hc'
      omega

private theorem avg_four_forms_five_bin_r2_has0 {L P : Type*}
    [AddCommGroup L] [Module (ZMod 2) L] [Finite L]
    [AddCommGroup P] [Module (ZMod 2) P] [Finite P]
    (β : L →ₗ[ZMod 2] L →ₗ[ZMod 2] P)
    (hβ : ∀ x, β x x = 0)
    (hL : Module.finrank (ZMod 2) L = 5)
    (hP : Module.finrank (ZMod 2) P = 4)
    {m : ℕ} (hm : 4 ≤ m)
    (χ₀ χ₁ χ₂ χ₃ : P →ₗ[ZMod 2] ZMod 2)
    (hχ03_ind : LinearIndependent (ZMod 2) ![χ₀, χ₃])
    (a b : L →ₗ[ZMod 2] ZMod 2)
    (hab_ind : ∀ c₁ c₂ : ZMod 2, c₁ • a + c₂ • b = 0 → c₁ = 0 ∧ c₂ = 0)
    (hη : ∀ x y : L, χ₀ (β x y) = a x * b y - a y * b x)
    (e₁ e₂ : L) (ha1 : a e₁ = 1) (hb1 : b e₁ = 0) (ha2 : a e₂ = 0) (hb2 : b e₂ = 1)
    (eH : Module.Basis (Fin 3) (ZMod 2) ↥(a.ker ⊓ b.ker))
    (hω₂ : ∀ x y : Fin 3 → ZMod 2,
      pullForm β χ₂ (eH.equivFun.symm x).1 (eH.equivFun.symm y).1 = x 0 * y 1 + x 1 * y 0)
    (hω₁ : ∀ x y : Fin 3 → ZMod 2,
      pullForm β χ₁ (eH.equivFun.symm x).1 (eH.equivFun.symm y).1 = x 0 * y 2 + x 2 * y 0)
    (hχ3_H0 : ∀ u ∈ a.ker ⊓ b.ker, ∀ v ∈ a.ker ⊓ b.ker, pullForm β χ₃ u v = 0)
    (hF_not_both :
      ¬ ((fun j : Fin 3 => pullForm β χ₃ ((1 : ZMod 2) • e₁ + (0 : ZMod 2) • e₂) (eH j).1) = 0 ∧
      (fun j : Fin 3 => pullForm β χ₃ ((0 : ZMod 2) • e₁ + (1 : ZMod 2) • e₂) (eH j).1) = 0))
    (u₀ v₀ : ZMod 2) (huv0_ne : (u₀, v₀) ≠ (0, 0))
    (hF0 : (fun j : Fin 3 => pullForm β χ₃ (u₀ • e₁ + v₀ • e₂) (eH j).1) = 0) :
    letI : Fintype L := Fintype.ofFinite L
    ∃ wt : L → ℕ, (∀ y, validWeight β m (wt y) y) ∧
      2 ^ (5 + 7) ≤ ∑ y : L, wt y := by
  classical
  let : Fintype L := Fintype.ofFinite L
  let H₀ : Submodule (ZMod 2) L := a.ker ⊓ b.ker
  let : Fintype H₀ := Fintype.ofFinite H₀
  let eS := slopeEquiv a b ha1 hb1 ha2 hb2
  let F_of : ZMod 2 × ZMod 2 → Fin 3 → ZMod 2 := fun uv j =>
    pullForm β χ₃ (uv.1 • e₁ + uv.2 • e₂) (eH j).1
  have sum_via_eS : ∀ wt : L → ℕ,
      ∑ y : L, wt y = ∑ uv : ZMod 2 × ZMod 2, ∑ z : H₀, wt (eS (uv, z)) := fun wt => by
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv eS (fun q => wt (eS q)) wt fun _ => rfl).symm
  have huv0_or : u₀ ≠ 0 ∨ v₀ ≠ 0 := by
    by_contra h; push Not at h; exact huv0_ne (Prod.ext h.1 h.2)
  let α₀ : L →ₗ[ZMod 2] ZMod 2 := (-v₀) • a + u₀ • b
  have hd2 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      {w : P | ∃ x ∈ LinearMap.ker α₀, ∃ x' ∈ LinearMap.ker α₀, β x x' = w}) ≤ 2 := by
    have hd := d_add_le_of_indep_ann β (LinearMap.ker α₀) ![χ₀, χ₃] hχ03_ind
      fun i x hx x' hx' => by
        fin_cases i
        · change χ₀ (β x x') = 0; rw [hη]
          exact wedge_eq_zero_on_ker_comb a b
            (huv0_or.elim Or.inr (Or.inl ∘ neg_ne_zero.mpr))
            (LinearMap.mem_ker.mp hx) (LinearMap.mem_ker.mp hx')
        · exact vanish_on_ker_slope a b ha1 hb1 ha2 hb2 huv0_or (pullForm β χ₃)
            (fun w => by simp [pullForm, hβ]) hχ3_H0
            (fun z hz => by
              have h0 : (pullForm β χ₃ (u₀ • e₁ + v₀ • e₂)).comp H₀.subtype = 0 :=
                eH.ext fun j => by simpa [F_of] using congrFun hF0 j
              exact LinearMap.congr_fun h0 ⟨z, hz⟩)
            x hx x' hx'
    rw [hP] at hd; omega
  let wt : L → ℕ := fun y =>
    if α₀ y = 0 then 0
    else if Module.finrank (ZMod 2) (LinearMap.range (β y)) = 4 then 1024
    else if Module.finrank (ZMod 2) (LinearMap.range (β y)) = 3 then 384
    else 0
  refine ⟨wt, fun y => ?_, ?_⟩
  · by_cases hα : α₀ y = 0
    · left; simp [wt, hα]
    · have hy0 : y ≠ 0 := fun h0 => hα (by rw [h0, map_zero])
      by_cases h4 : Module.finrank (ZMod 2) (LinearMap.range (β y)) = 4
      · right; refine ⟨hy0, LinearMap.ker α₀, isCompl_ker_of_ne_zero α₀ hα,
          Or.inl ⟨by rw [h4, hP], ?_⟩⟩
        simp only [wt, hα, h4, ite_false, ite_true]
        calc 1024 = 2 ^ 10 := by norm_num
          _ ≤ 2 ^ (m + Module.finrank (ZMod 2) L + 3 - _) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
      · by_cases h3 : Module.finrank (ZMod 2) (LinearMap.range (β y)) = 3
        · right; refine ⟨hy0, LinearMap.ker α₀, isCompl_ker_of_ne_zero α₀ hα,
            Or.inr ⟨by omega, ?_⟩⟩
          simp only [wt, hα, h4, ite_false]; simp only [h3, ite_true]
          calc 384 = (2 ^ 2 - 1) * 2 ^ 7 := by norm_num
            _ ≤ (2 ^ 2 - 1) * 2 ^ (m + Module.finrank (ZMod 2) L - _) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
        · left; simp [wt, hα, h4, h3]
  · rw [sum_via_eS]
    let Sother := ((Finset.univ : Finset (ZMod 2 × ZMod 2)).erase (0, 0)).erase (u₀, v₀)
    have hSother_card : Sother.card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv0_ne, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
        ZMod.card]
    have hslice2 : ∀ uv ∈ Sother, 3072 ≤ ∑ z : H₀, wt (eS (uv, z)) := by
      intro ⟨u, v⟩ huv
      have huv_ne0 : (u, v) ≠ (0, 0) := (Finset.mem_erase.mp (Finset.mem_erase.mp huv).2).1
      have huv_ne_u0 : (u, v) ≠ (u₀, v₀) := (Finset.mem_erase.mp huv).1
      have hdet := zmod2_det_ne_zero huv0_ne huv_ne0 huv_ne_u0
      have hF_ne : F_of (u, v) ≠ 0 := by
        intro hFuv
        apply hF_not_both
        have hlin : ∀ r₁ r₂ : ZMod 2, F_of (r₁ * u₀ + r₂ * u, r₁ * v₀ + r₂ * v) = 0 := by
          intro r₁ r₂; funext j
          have h' : (r₁ * u₀ + r₂ * u) • e₁ + (r₁ * v₀ + r₂ * v) • e₂ =
              r₁ • (u₀ • e₁ + v₀ • e₂) + r₂ • (u • e₁ + v • e₂) := by
            simp only [add_smul, smul_add, smul_smul]; abel
          change pullForm β χ₃ ((r₁ * u₀ + r₂ * u) • e₁ + (r₁ * v₀ + r₂ * v) • e₂)
            (eH j).1 = 0
          rw [h', map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            LinearMap.smul_apply]
          have h1 := congrFun hF0 j; have h2 := congrFun hFuv j
          change pullForm β χ₃ (u₀ • e₁ + v₀ • e₂) (eH j).1 = 0 at h1
          change pullForm β χ₃ (u • e₁ + v • e₂) (eH j).1 = 0 at h2
          rw [h1, h2, smul_zero, smul_zero, add_zero]
        constructor
        · have h := hlin (v * (-v₀ * u + u₀ * v)⁻¹) (-v₀ * (-v₀ * u + u₀ * v)⁻¹)
          have hx1 : v * (-v₀ * u + u₀ * v)⁻¹ * u₀ + -v₀ * (-v₀ * u + u₀ * v)⁻¹ * u = 1 := by
            have h1 : v * (-v₀ * u + u₀ * v)⁻¹ * u₀ + -v₀ * (-v₀ * u + u₀ * v)⁻¹ * u =
                (-v₀ * u + u₀ * v) * (-v₀ * u + u₀ * v)⁻¹ := by ring
            rw [h1, mul_inv_cancel₀ hdet]
          have hx2 : v * (-v₀ * u + u₀ * v)⁻¹ * v₀ + -v₀ * (-v₀ * u + u₀ * v)⁻¹ * v = 0 := by
            ring
          rwa [hx1, hx2] at h
        · have h := hlin (-u * (-v₀ * u + u₀ * v)⁻¹) (u₀ * (-v₀ * u + u₀ * v)⁻¹)
          have hx1 : -u * (-v₀ * u + u₀ * v)⁻¹ * u₀ + u₀ * (-v₀ * u + u₀ * v)⁻¹ * u = 0 := by
            ring
          have hx2 : -u * (-v₀ * u + u₀ * v)⁻¹ * v₀ + u₀ * (-v₀ * u + u₀ * v)⁻¹ * v = 1 := by
            have h1 : -u * (-v₀ * u + u₀ * v)⁻¹ * v₀ + u₀ * (-v₀ * u + u₀ * v)⁻¹ * v =
                (-v₀ * u + u₀ * v) * (-v₀ * u + u₀ * v)⁻¹ := by ring
            rw [h1, mul_inv_cancel₀ hdet]
          rwa [hx1, hx2] at h
      have hα_ne : ∀ z : H₀, α₀ (eS ((u, v), z)) ≠ 0 := fun z => by
        have h1 : a (eS ((u, v), z)) = u :=
          congrArg (fun q => q.1.1) (eS.symm_apply_apply _)
        have h2 : b (eS ((u, v), z)) = v :=
          congrArg (fun q => q.1.2) (eS.symm_apply_apply _)
        simpa [α₀, h1, h2] using hdet
      have hhalf := (bin_r2_slope_score β hP χ₀ χ₁ χ₂ χ₃ a b hab_ind hη e₁ e₂ ha1 hb1 ha2 hb2
        eH hω₂ hω₁ hχ3_H0 (u, v) huv_ne0 hF_ne (fun z => wt (eS ((u, v), z)) / 2)
        (fun z h4 => by
          change Module.finrank (ZMod 2) (LinearMap.range (β (eS ((u, v), z)))) = 4 at h4
          simp [wt, hα_ne z, h4])
        (fun z h3 => by
          change 3 ≤ Module.finrank (ZMod 2) (LinearMap.range (β (eS ((u, v), z)))) at h3
          have hle4 : Module.finrank (ZMod 2)
              (LinearMap.range (β (eS ((u, v), z)))) ≤ 4 :=
            (Submodule.finrank_le _).trans (le_of_eq hP)
          by_cases h4 : Module.finrank (ZMod 2) (LinearMap.range (β (eS ((u, v), z)))) = 4
          · simp [wt, hα_ne z, h4]
          · have h3' : Module.finrank (ZMod 2)
                (LinearMap.range (β (eS ((u, v), z)))) = 3 := by omega
            simp [wt, hα_ne z, h3'])).1
      have hdbl : ∑ z : H₀, wt (eS ((u, v), z)) ≥ 2 * ∑ z : H₀, wt (eS ((u, v), z)) / 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun z _ => Nat.mul_div_le _ 2
      change 1536 ≤ ∑ z : H₀, wt (eS ((u, v), z)) / 2 at hhalf
      omega
    calc 2 ^ (5 + 7) ≤ 2 * 3072 := by norm_num
      _ = ∑ _uv ∈ Sother, 3072 := by rw [Finset.sum_const, smul_eq_mul, hSother_card]
      _ ≤ ∑ uv ∈ Sother, ∑ z : H₀, wt (eS (uv, z)) := Finset.sum_le_sum hslice2
      _ ≤ ∑ uv : ZMod 2 × ZMod 2, ∑ z : H₀, wt (eS (uv, z)) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- Binary (`p = 2`), `r₀ = 2` branch of `avg_four_forms_five`. -/
theorem avg_four_forms_five_bin_r2 {L P : Type*}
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
    (hr2 : Module.finrank (ZMod 2) (LinearMap.range
      ({ toFun := fun (χ : P →ₗ[ZMod 2] ZMod 2) (i j : Fin 3) =>
            pullForm β χ (eH0 i).1 (eH0 j).1
         map_add' := fun _ _ => funext fun _ => funext fun _ => by simp [pullForm]
         map_smul' := fun _ _ => funext fun _ => funext fun _ => by simp [pullForm] } :
        (P →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] Fin 3 → Fin 3 → ZMod 2)) = 2) :
    letI : Fintype L := Fintype.ofFinite L
    ∃ wt : L → ℕ, (∀ y, validWeight β m (wt y) y) ∧
      2 ^ (5 + 7) ≤ ∑ y : L, wt y := by
  classical
  let : Fintype L := Fintype.ofFinite L
  let : Fintype P := Fintype.ofFinite P
  have hpull_inj : Function.Injective (pullForm β) := pullForm_injective β hsurj
  let H₀ : Submodule (ZMod 2) L := a.ker ⊓ b.ker
  let : Fintype H₀ := Fintype.ofFinite H₀
  let eS := slopeEquiv a b ha1 hb1 ha2 hb2
  have hdimH0 : Module.finrank (ZMod 2) H₀ = 3 := by
    rw [Module.finrank_eq_card_basis eH0, Fintype.card_fin]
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
  have sum_via_eS : ∀ wt : L → ℕ,
      ∑ y : L, wt y = ∑ uv : ZMod 2 × ZMod 2, ∑ z : H₀, wt (eS (uv, z)) := fun wt => by
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv eS (fun q => wt (eS q)) wt fun _ => rfl).symm
  have hker_dim2 : Module.finrank (ZMod 2) (LinearMap.ker resMat) = 2 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker resMat
    rw [hdualP, hr2] at h1; omega
  let bR := (Module.finBasis (ZMod 2) (LinearMap.range resMat)).reindex (finCongr hr2)
  obtain ⟨χ₁, hχ1⟩ := (bR 0).2
  obtain ⟨χ₂, hχ2⟩ := (bR 1).2
  have hres_ind : ∀ c₁ c₂ : ZMod 2, c₁ • resH χ₁ + c₂ • resH χ₂ = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ hc
    have h0 : c₁ • bR 0 + c₂ • bR 1 = 0 := Subtype.ext (by
      change c₁ • (bR 0).1 + c₂ • (bR 1).1 = 0
      rw [← hχ1, ← hχ2, ← map_smul, ← map_smul, ← map_add]
      exact (hresMat_zero _).mpr (by rw [map_add, map_smul, map_smul]; exact hc))
    have hli := bR.linearIndependent
    rw [Fintype.linearIndependent_iff] at hli
    have h' := hli ![c₁, c₂] (by rw [Fin.sum_univ_two]; exact h0)
    exact ⟨h' 0, h' 1⟩
  obtain ⟨eH, hω₂, hω₁⟩ := exists_basis_two_alt_dim3_zmod2 hdimH0 (resH χ₁) (resH χ₂)
    (fun z => by simp [resH, pullForm, hβ]) (fun z => by simp [resH, pullForm, hβ]) hres_ind
  have hspan_lt : (ZMod 2 ∙ χ₀) < LinearMap.ker resMat := by
    refine lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem _ _).mpr hχ₀_ker) fun heq => ?_
    have h1 : Module.finrank (ZMod 2) (ZMod 2 ∙ χ₀) = 1 := finrank_span_singleton hχ₀_ne
    rw [heq, hker_dim2] at h1; omega
  obtain ⟨χ₃, hχ3_ker, hχ3_not⟩ := IsConcreteLE.exists_of_lt hspan_lt
  have hχ3_H0 : ∀ u ∈ H₀, ∀ v ∈ H₀, pullForm β χ₃ u v = 0 := fun u hu v hv =>
    congrArg (fun f => f ⟨u, hu⟩ ⟨v, hv⟩) ((hresMat_zero χ₃).mp (LinearMap.mem_ker.mp hχ3_ker))
  have hχ03_ind : LinearIndependent (ZMod 2) ![χ₀, χ₃] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    rw [Fin.sum_univ_two] at hg
    by_cases hg1 : g 1 = 0
    · rw [hg1, zero_smul, add_zero] at hg
      have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right hχ₀_ne
      intro i; fin_cases i; exact hg0; exact hg1
    · exfalso; apply hχ3_not
      have hg1' := zmod2_eq_one_of_ne_zero hg1
      rw [hg1', one_smul] at hg
      have hχ3_eq : χ₃ = g 0 • χ₀ := by
        have h1 := eq_neg_of_add_eq_zero_right hg
        have hneg : -(g 0 • χ₀) = g 0 • χ₀ := by
          ext w; change -(g 0 * χ₀ w) = g 0 * χ₀ w; exact zmod2_neg_eq _
        exact h1.trans hneg
      rw [hχ3_eq]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  let F_of : ZMod 2 × ZMod 2 → Fin 3 → ZMod 2 := fun uv j =>
    pullForm β χ₃ (uv.1 • e₁ + uv.2 • e₂) (eH j).1
  have hF_not_both : ¬ (F_of (1, 0) = 0 ∧ F_of (0, 1) = 0) := by
    rintro ⟨h1, h2⟩
    have he1 : ∀ z ∈ H₀, pullForm β χ₃ e₁ z = 0 := fun z hz => by
      have h0 : (pullForm β χ₃ e₁).comp H₀.subtype = 0 :=
        eH.ext fun j => by simpa [F_of] using congrFun h1 j
      exact LinearMap.congr_fun h0 ⟨z, hz⟩
    have he2 : ∀ z ∈ H₀, pullForm β χ₃ e₂ z = 0 := fun z hz => by
      have h0 : (pullForm β χ₃ e₂).comp H₀.subtype = 0 :=
        eH.ext fun j => by simpa [F_of] using congrFun h2 j
      exact LinearMap.congr_fun h0 ⟨z, hz⟩
    have hEq := eq_smul_wedge_of_vanish_H0 a b ha1 hb1 ha2 hb2 (pullForm β χ₃)
      (fun x => by simp [pullForm, hβ]) hχ3_H0 he1 he2
    have hpull_eq : pullForm β χ₃ = (pullForm β χ₃ e₁ e₂) • pullForm β χ₀ :=
      LinearMap.ext fun x => LinearMap.ext fun y => by
        change pullForm β χ₃ x y = pullForm β χ₃ e₁ e₂ * χ₀ (β x y)
        rw [hη]; exact hEq x y
    have hχ3_eq : χ₃ = (pullForm β χ₃ e₁ e₂) • χ₀ :=
      hpull_inj (by rw [map_smul]; exact hpull_eq)
    exact hχ3_not (hχ3_eq ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  by_cases hall_F : ∀ uv : ZMod 2 × ZMod 2, uv ≠ (0, 0) → F_of uv ≠ 0
  · exact avg_four_forms_five_bin_r2_allne β hL hP hm χ₀ χ₁ χ₂ χ₃ hχ₀_ne a b hab_ind hη e₁ e₂
      ha1 hb1 ha2 hb2 eH hω₂ hω₁ hχ3_H0 hall_F
  · push Not at hall_F
    obtain ⟨⟨u₀, v₀⟩, huv0_ne, hF0⟩ := hall_F
    exact avg_four_forms_five_bin_r2_has0 β hβ hL hP hm χ₀ χ₁ χ₂ χ₃ hχ03_ind a b hab_ind hη
      e₁ e₂ ha1 hb1 ha2 hb2 eH hω₂ hω₁ hχ3_H0 hF_not_both u₀ v₀ huv0_ne hF0

end AmitClass3Rank2
