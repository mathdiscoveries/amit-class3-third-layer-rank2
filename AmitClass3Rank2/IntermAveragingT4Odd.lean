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
# Branch 3, appendix §27.4 (odd primes): Four-forms averaging (`s = 5`, `t = 4`, `4 ≤ m`, `p ≥ 3`)

Proves `avg_four_forms_five_odd`, covering the rank-2 form branch of the four-forms averaging lemma
for every odd prime `p ≥ 3`, split by the restriction rank `r₀ ∈ {0, 1, ≥ 2}` on
`H₀ = ker a ⊓ ker b`.
-/

public section

namespace AmitClass3Rank2

open scoped BigOperators

private theorem avg_four_forms_five_odd_r2 {p : ℕ} [Fact p.Prime] {L P : Type*}
    [AddCommGroup L] [Module (ZMod p) L] [Finite L]
    [AddCommGroup P] [Module (ZMod p) P] [Finite P]
    (β : L →ₗ[ZMod p] L →ₗ[ZMod p] P)
    (hβ : ∀ x, β x x = 0)
    (hL : Module.finrank (ZMod p) L = 5)
    (hp3 : 3 ≤ p)
    (χ₀ : P →ₗ[ZMod p] ZMod p)
    (a b : L →ₗ[ZMod p] ZMod p)
    (hab_ind : ∀ c₁ c₂ : ZMod p, c₁ • a + c₂ • b = 0 → c₁ = 0 ∧ c₂ = 0)
    (hη : ∀ x y : L, χ₀ (β x y) = a x * b y - a y * b x)
    (e₁ e₂ : L) (ha1 : a e₁ = 1) (hb1 : b e₁ = 0) (ha2 : a e₂ = 0) (hb2 : b e₂ = 1)
    (χ₁ χ₂ : P →ₗ[ZMod p] ZMod p)
    (hres_ind0 : ∀ c₁ c₂ : ZMod p,
      (∀ u ∈ a.ker ⊓ b.ker, ∀ v ∈ a.ker ⊓ b.ker,
        c₁ * pullForm β χ₁ u v + c₂ * pullForm β χ₂ u v = 0) → c₁ = 0 ∧ c₂ = 0)
    [Fintype ↥(a.ker ⊓ b.ker)] :
    let eS := slopeEquiv a b ha1 hb1 ha2 hb2
    p ^ (5 + 7) ≤ ∑ uv : ZMod p × ZMod p, ∑ z : ↥(a.ker ⊓ b.ker),
      (if uv = (0, 0) then 0
       else if 3 ≤ Module.finrank (ZMod p) (LinearMap.range (β (eS (uv, z))))
       then (p ^ 2 - 1) * p ^ 6 else 0) := by
  classical
  let : Fintype L := Fintype.ofFinite L
  let H₀ : Submodule (ZMod p) L := LinearMap.ker a ⊓ LinearMap.ker b
  have : Finite (H₀ →ₗ[ZMod p] ZMod p) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let eS := slopeEquiv a b ha1 hb1 ha2 hb2
  have hdimH0 : Module.finrank (ZMod p) H₀ = 3 := by
    have h := LinearEquiv.finrank_eq eS
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, hL] at h
    dsimp only [H₀]; omega
  have hcardH0 : (Finset.univ : Finset H₀).card = p ^ 3 := by
    rw [card_univ_eq_pow_finrank (p := p), hdimH0]
  let resH : (P →ₗ[ZMod p] ZMod p) →ₗ[ZMod p] (H₀ →ₗ[ZMod p] H₀ →ₗ[ZMod p] ZMod p) :=
    { toFun := fun χ =>
        { toFun := fun u => (pullForm β χ u.1).comp H₀.subtype
          map_add' := fun _ _ => LinearMap.ext fun _ => by simp
          map_smul' := fun _ _ => LinearMap.ext fun _ => by simp }
      map_add' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => rfl }
  have hres_ind : ∀ c₁ c₂ : ZMod p, c₁ • resH χ₁ + c₂ • resH χ₂ = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ hc
    refine hres_ind0 c₁ c₂ fun u hu v hv => ?_
    have h := congrArg (fun f => f ⟨u, hu⟩ ⟨v, hv⟩) hc
    simpa [resH, pullForm, smul_eq_mul] using h
  have hres_rk2 : ∀ c₁ c₂ : ZMod p, (c₁ ≠ 0 ∨ c₂ ≠ 0) →
      2 ≤ Module.finrank (ZMod p) (LinearMap.range (resH (c₁ • χ₁ + c₂ • χ₂))) := by
    intro c₁ c₂ hne
    have hne0 : resH (c₁ • χ₁ + c₂ • χ₂) ≠ 0 := by
      intro h0; rw [map_add, map_smul, map_smul] at h0
      obtain ⟨h1, h2⟩ := hres_ind c₁ c₂ h0; rcases hne with h | h <;> contradiction
    have hpos : 0 < Module.finrank (ZMod p) (LinearMap.range (resH (c₁ • χ₁ + c₂ • χ₂))) := by
      by_contra h0; push Not at h0
      have hbot : LinearMap.range (resH (c₁ • χ₁ + c₂ • χ₂)) = ⊥ :=
        Submodule.finrank_eq_zero.mp (by omega)
      apply hne0; refine LinearMap.ext fun z =>
        (Submodule.mem_bot _).mp (hbot ▸ LinearMap.mem_range_self _ z)
    obtain ⟨k, hk⟩ := alt_even_rank 3 hdimH0 (resH (c₁ • χ₁ + c₂ • χ₂))
      (fun z => by simp [resH, pullForm, hβ])
    omega
  let w : (ZMod p × ZMod p) → H₀ → ℕ := fun uv z =>
    if uv = (0, 0) then 0
    else if 3 ≤ Module.finrank (ZMod p) (LinearMap.range (β (eS (uv, z))))
    then (p ^ 2 - 1) * p ^ 6 else 0
  have hslice : ∀ uv : ZMod p × ZMod p, uv ≠ (0, 0) →
      p * (p ^ 2 - p - 1) * ((p ^ 2 - 1) * p ^ 6) ≤ ∑ z : H₀, w uv z := by
    intro ⟨u, v⟩ huv0
    have huv : u ≠ 0 ∨ v ≠ 0 := by
      by_contra hall; push Not at hall; exact huv0 (Prod.ext hall.1 hall.2)
    let e0 := u • e₁ + v • e₂
    let reps : Finset (ZMod p × ZMod p) :=
      (Finset.univ.image fun c : ZMod p => ((1 : ZMod p), c)) ∪ {((0 : ZMod p), (1 : ZMod p))}
    have hreps_card : reps.card ≤ p + 1 :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add
        (Finset.card_image_le.trans (by simp)) (by simp))
    let bad : Finset H₀ := reps.biUnion fun c =>
      Finset.univ.filter fun z : H₀ =>
        (pullForm β (c.1 • χ₁ + c.2 • χ₂) e0).comp H₀.subtype +
          resH (c.1 • χ₁ + c.2 • χ₂) z = 0
    have hbad_le : bad.card ≤ (p + 1) * p := by
      calc bad.card
          ≤ ∑ c ∈ reps, (Finset.univ.filter fun z : H₀ =>
              (pullForm β (c.1 • χ₁ + c.2 • χ₂) e0).comp H₀.subtype +
                resH (c.1 • χ₁ + c.2 • χ₂) z = 0).card := Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ reps, p := Finset.sum_le_sum fun c hc => by
            have hc_ne : c.1 ≠ 0 ∨ c.2 ≠ 0 := by
              simp only [reps, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
                true_and, Finset.mem_singleton] at hc
              rcases hc with ⟨_, rfl⟩ | rfl
              · exact Or.inl one_ne_zero
              · exact Or.inr one_ne_zero
            have hle := card_affine_preimage_le (resH (c.1 • χ₁ + c.2 • χ₂)) ⊥
              ((pullForm β (c.1 • χ₁ + c.2 • χ₂) e0).comp H₀.subtype)
              (hres_rk2 c.1 c.2 hc_ne) (by rw [finrank_bot])
            have heq : (Finset.univ.filter fun z : H₀ =>
                (pullForm β (c.1 • χ₁ + c.2 • χ₂) e0).comp H₀.subtype +
                  resH (c.1 • χ₁ + c.2 • χ₂) z = 0) =
              (Finset.univ.filter fun z : H₀ =>
                (pullForm β (c.1 • χ₁ + c.2 • χ₂) e0).comp H₀.subtype +
                  resH (c.1 • χ₁ + c.2 • χ₂) z ∈ (⊥ : Submodule (ZMod p) _)) := by
              ext z; simp
            rw [heq]; refine hle.trans (by rw [hdimH0]; simp)
        _ = reps.card * p := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (p + 1) * p := Nat.mul_le_mul_right p hreps_card
    have hgood_card : p * (p ^ 2 - p - 1) ≤ (Finset.univ \ bad).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, hcardH0]
      have hle1 : p + 1 ≤ p ^ 2 := by nlinarith
      have hid : p * (p ^ 2 - p - 1) + (p + 1) * p = p ^ 3 := by
        zify [show p ≤ p ^ 2 by omega, show 1 ≤ p ^ 2 - p by omega]
        ring
      omega
    have hwt_g : ∀ z ∈ Finset.univ \ bad, (p ^ 2 - 1) * p ^ 6 ≤ w (u, v) z := fun z hz => by
      have hz_not : z ∉ bad := (Finset.mem_sdiff.mp hz).2
      have hy : a (eS ((u, v), z)) ≠ 0 ∨ b (eS ((u, v), z)) ≠ 0 := by
        have h1 : a (eS ((u, v), z)) = u :=
          congrArg (fun q => q.1.1) (eS.symm_apply_apply ((u, v), z))
        have h2 : b (eS ((u, v), z)) = v :=
          congrArg (fun q => q.1.2) (eS.symm_apply_apply ((u, v), z))
        rw [h1, h2]; exact huv
      have hge := rho_ge_one_add_finrank_H0 β χ₀ a b hab_ind hη hy ![χ₁, χ₂]
      have hli : LinearIndependent (ZMod p) (fun i : Fin 2 =>
          (pullForm β (![χ₁, χ₂] i) (eS ((u, v), z))).comp H₀.subtype) := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        rw [Fin.sum_univ_two] at hg
        have hzero : (pullForm β (g 0 • χ₁ + g 1 • χ₂) e0).comp H₀.subtype +
            resH (g 0 • χ₁ + g 1 • χ₂) z = 0 := by
          ext x; have hw := LinearMap.congr_fun hg x
          simp only [eS, slopeEquiv, e0, pullForm, resH, map_add, map_smul,
            LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
            Submodule.coe_subtype, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_mk,
            LinearMap.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            smul_eq_mul] at hw ⊢
          linear_combination hw
        by_contra hne
        push Not at hne
        have hne2 : g 0 ≠ 0 ∨ g 1 ≠ 0 := by
          obtain ⟨i, hi⟩ := hne; fin_cases i; exact Or.inl hi; exact Or.inr hi
        have hrep : ∃ c ∈ reps, ∃ s : ZMod p,
            c.1 • χ₁ + c.2 • χ₂ = s • (g 0 • χ₁ + g 1 • χ₂) := by
          by_cases hg0 : g 0 ≠ 0
          · refine ⟨(1, (g 0)⁻¹ * g 1), by simp [reps], (g 0)⁻¹, ?_⟩
            rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hg0]
          · push Not at hg0
            have hg1 : g 1 ≠ 0 := hne2.resolve_left (not_not.mpr hg0)
            refine ⟨(0, 1), by simp [reps], (g 1)⁻¹, ?_⟩
            simp [hg0, smul_smul, inv_mul_cancel₀ hg1]
        obtain ⟨c, hc, s, hceq⟩ := hrep
        apply hz_not
        refine Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have heq0 : (pullForm β (c.1 • χ₁ + c.2 • χ₂) e0).comp H₀.subtype +
            resH (c.1 • χ₁ + c.2 • χ₂) z =
            s • ((pullForm β (g 0 • χ₁ + g 1 • χ₂) e0).comp H₀.subtype +
              resH (g 0 • χ₁ + g 1 • χ₂) z) := by
          rw [hceq]; ext x; simp [pullForm, resH, map_smul, mul_add]
        rw [heq0, hzero, smul_zero]
      have h2 : Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range fun i : Fin 2 =>
          (pullForm β (![χ₁, χ₂] i) (eS ((u, v), z))).comp H₀.subtype)) = 2 := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      have hge3 : 3 ≤ Module.finrank (ZMod p) (LinearMap.range (β (eS ((u, v), z)))) := by
        dsimp only at hge; dsimp only [H₀] at h2; rw [h2] at hge; omega
      simp only [w, huv0, hge3, ite_false, ite_true]; exact le_rfl
    calc p * (p ^ 2 - p - 1) * ((p ^ 2 - 1) * p ^ 6)
        ≤ (Finset.univ \ bad).card * ((p ^ 2 - 1) * p ^ 6) := Nat.mul_le_mul_right _ hgood_card
      _ = ∑ _z ∈ Finset.univ \ bad, (p ^ 2 - 1) * p ^ 6 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ z ∈ Finset.univ \ bad, w (u, v) z := Finset.sum_le_sum hwt_g
      _ ≤ ∑ z : H₀, w (u, v) z := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hnz_uv : (Finset.univ.erase ((0 : ZMod p), (0 : ZMod p))).card = p ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
      ZMod.card, sq]
  have hcoeff : p ^ 5 ≤ (p ^ 2 - 1) ^ 2 * (p ^ 2 - p - 1) := by
    have h1 : 1 ≤ p ^ 2 := by nlinarith
    have h2 : p ≤ p ^ 2 := by nlinarith
    have h3 : 1 ≤ p ^ 2 - p := Nat.le_sub_of_add_le (by nlinarith)
    zify [h1, h2, h3]
    have hq : (0 : ℤ) ≤ (p : ℤ) - 3 := by omega
    have h4 : (0 : ℤ) ≤ (p : ℤ) ^ 4 * ((p : ℤ) - 3) * ((p : ℤ) + 1) := by positivity
    nlinarith [h4, sq_nonneg (p : ℤ)]
  calc p ^ (5 + 7) = p ^ 5 * p ^ 7 := by rw [← pow_add]
    _ ≤ (p ^ 2 - 1) ^ 2 * (p ^ 2 - p - 1) * p ^ 7 := Nat.mul_le_mul_right _ hcoeff
    _ = (p ^ 2 - 1) * (p * (p ^ 2 - p - 1) * ((p ^ 2 - 1) * p ^ 6)) := by ring
    _ = ∑ _uv ∈ Finset.univ.erase ((0 : ZMod p), (0 : ZMod p)),
          p * (p ^ 2 - p - 1) * ((p ^ 2 - 1) * p ^ 6) := by
        rw [Finset.sum_const, smul_eq_mul, hnz_uv]
    _ ≤ ∑ uv ∈ Finset.univ.erase ((0 : ZMod p), (0 : ZMod p)), ∑ z : H₀, w uv z :=
        Finset.sum_le_sum fun uv huv => hslice uv (Finset.mem_erase.mp huv).1
    _ ≤ ∑ uv : ZMod p × ZMod p, ∑ z : H₀, w uv z :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

private theorem avg_four_forms_five_odd_r1 {p : ℕ} [Fact p.Prime] {L P : Type*}
    [AddCommGroup L] [Module (ZMod p) L] [Finite L]
    [AddCommGroup P] [Module (ZMod p) P] [Finite P]
    (β : L →ₗ[ZMod p] L →ₗ[ZMod p] P)
    (hβ : ∀ x, β x x = 0)
    (hsurj : Submodule.span (ZMod p) {w : P | ∃ u v : L, β u v = w} = ⊤)
    (hL : Module.finrank (ZMod p) L = 5)
    (hp3 : 3 ≤ p)
    (χ₀ χ₁ χ₂ : P →ₗ[ZMod p] ZMod p)
    (a b : L →ₗ[ZMod p] ZMod p)
    (hab_ind : ∀ c₁ c₂ : ZMod p, c₁ • a + c₂ • b = 0 → c₁ = 0 ∧ c₂ = 0)
    (hη : ∀ x y : L, χ₀ (β x y) = a x * b y - a y * b x)
    (e₁ e₂ : L) (ha1 : a e₁ = 1) (hb1 : b e₁ = 0) (ha2 : a e₂ = 0) (hb2 : b e₂ = 1)
    (hres1_ne0 : ¬ ∀ u ∈ a.ker ⊓ b.ker, ∀ v ∈ a.ker ⊓ b.ker, pullForm β χ₁ u v = 0)
    (hχ2_H0 : ∀ u ∈ a.ker ⊓ b.ker, ∀ v ∈ a.ker ⊓ b.ker, pullForm β χ₂ u v = 0)
    (hχ2_not : χ₂ ∉ (ZMod p ∙ χ₀))
    [Fintype ↥(a.ker ⊓ b.ker)] :
    let eS := slopeEquiv a b ha1 hb1 ha2 hb2
    p ^ (5 + 7) ≤ ∑ uv : ZMod p × ZMod p, ∑ z : ↥(a.ker ⊓ b.ker),
      (if uv = (0, 0) then 0
       else if 3 ≤ Module.finrank (ZMod p) (LinearMap.range (β (eS (uv, z))))
       then (p ^ 2 - 1) * p ^ 6 else 0) := by
  classical
  let : Fintype L := Fintype.ofFinite L
  have hp : p.Prime := Fact.out
  have hpull_inj := pullForm_injective β hsurj
  let H₀ : Submodule (ZMod p) L := LinearMap.ker a ⊓ LinearMap.ker b
  have : Finite (H₀ →ₗ[ZMod p] ZMod p) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let eS := slopeEquiv a b ha1 hb1 ha2 hb2
  have hdimH0 : Module.finrank (ZMod p) H₀ = 3 := by
    have h := LinearEquiv.finrank_eq eS
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, hL] at h
    dsimp only [H₀]; omega
  have hcardH0 : (Finset.univ : Finset H₀).card = p ^ 3 := by
    rw [card_univ_eq_pow_finrank (p := p), hdimH0]
  let resH : (P →ₗ[ZMod p] ZMod p) →ₗ[ZMod p] (H₀ →ₗ[ZMod p] H₀ →ₗ[ZMod p] ZMod p) :=
    { toFun := fun χ =>
        { toFun := fun u => (pullForm β χ u.1).comp H₀.subtype
          map_add' := fun _ _ => LinearMap.ext fun _ => by simp
          map_smul' := fun _ _ => LinearMap.ext fun _ => by simp }
      map_add' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => rfl }
  have hres1_ne : resH χ₁ ≠ 0 := fun h0 =>
    hres1_ne0 fun u hu v hv => congrArg (fun f => f ⟨u, hu⟩ ⟨v, hv⟩) h0
  have hres1_rk2 : 2 ≤ Module.finrank (ZMod p) (LinearMap.range (resH χ₁)) := by
    have hpos : 0 < Module.finrank (ZMod p) (LinearMap.range (resH χ₁)) := by
      by_contra h0; push Not at h0
      have hbot : LinearMap.range (resH χ₁) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      apply hres1_ne; refine LinearMap.ext fun z =>
        (Submodule.mem_bot _).mp (hbot ▸ LinearMap.mem_range_self _ z)
    obtain ⟨k, hk⟩ := alt_even_rank 3 hdimH0 (resH χ₁)
      (fun z => by simp [resH, pullForm, hβ])
    omega
  let c₂ : ZMod p × ZMod p → (H₀ →ₗ[ZMod p] ZMod p) := fun uv =>
    (pullForm β χ₂ (uv.1 • e₁ + uv.2 • e₂)).comp H₀.subtype
  have hc2_not_both : ¬ (c₂ (1, 0) = 0 ∧ c₂ (0, 1) = 0) := by
    rintro ⟨h1, h2⟩
    have hEq := eq_smul_wedge_of_vanish_H0 a b ha1 hb1 ha2 hb2 (pullForm β χ₂)
      (fun x => by simp [pullForm, hβ]) hχ2_H0
      (fun z hz => by simpa [c₂] using LinearMap.congr_fun h1 ⟨z, hz⟩)
      (fun z hz => by simpa [c₂] using LinearMap.congr_fun h2 ⟨z, hz⟩)
    have hpull_eq : pullForm β χ₂ = (pullForm β χ₂ e₁ e₂) • pullForm β χ₀ :=
      LinearMap.ext fun x => LinearMap.ext fun y => by
        change pullForm β χ₂ x y = pullForm β χ₂ e₁ e₂ * χ₀ (β x y)
        rw [hη]; exact hEq x y
    have hχ2_eq : χ₂ = (pullForm β χ₂ e₁ e₂) • χ₀ :=
      hpull_inj (by rw [map_smul]; exact hpull_eq)
    exact hχ2_not (hχ2_eq ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self χ₀))
  let actUV := Finset.univ.filter fun uv : ZMod p × ZMod p => c₂ uv ≠ 0
  have hact_card : p * (p - 1) ≤ actUV.card := by
    let eH0 := Module.finBasis (ZMod p) H₀
    let f : (ZMod p × ZMod p) →ₗ[ZMod p] (Fin (Module.finrank (ZMod p) H₀) → ZMod p) :=
      { toFun := fun uv i => c₂ uv (eH0 i)
        map_add' := fun u v => funext fun i => by
          change pullForm β χ₂ ((u.1 + v.1) • e₁ + (u.2 + v.2) • e₂) (eH0 i).1 =
            pullForm β χ₂ (u.1 • e₁ + u.2 • e₂) (eH0 i).1 +
            pullForm β χ₂ (v.1 • e₁ + v.2 • e₂) (eH0 i).1
          simp only [add_smul, map_add, LinearMap.add_apply]; ring
        map_smul' := fun r u => funext fun i => by
          change pullForm β χ₂ ((r * u.1) • e₁ + (r * u.2) • e₂) (eH0 i).1 =
            r * pullForm β χ₂ (u.1 • e₁ + u.2 • e₂) (eH0 i).1
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
          ring }
    have hf_zero : ∀ uv, f uv = 0 ↔ c₂ uv = 0 := fun uv =>
      ⟨fun h => eH0.ext fun i => congrFun h i, fun h => funext fun i => by simp [f, h]⟩
    have hf_ne : f ≠ 0 := fun h0 => hc2_not_both
      ⟨(hf_zero (1, 0)).mp (by simpa using LinearMap.congr_fun h0 (1, 0)),
       (hf_zero (0, 1)).mp (by simpa using LinearMap.congr_fun h0 (0, 1))⟩
    have hker_le : Module.finrank (ZMod p) (LinearMap.ker f) ≤ 1 := by
      have h1 := LinearMap.finrank_range_add_finrank_ker f
      rw [Module.finrank_prod, Module.finrank_self] at h1
      have hpos : 0 < Module.finrank (ZMod p) (LinearMap.range f) := by
        by_contra h0; push Not at h0
        have hbot : LinearMap.range f = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
        apply hf_ne; refine LinearMap.ext fun uv =>
          (Submodule.mem_bot _).mp (hbot ▸ LinearMap.mem_range_self f uv)
      omega
    have hker_card : (Finset.univ.filter fun uv : ZMod p × ZMod p => c₂ uv = 0).card ≤ p := by
      have hEq : (Finset.univ.filter fun uv : ZMod p × ZMod p => c₂ uv = 0).card =
          Nat.card (LinearMap.ker f) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        congr 1; ext uv; simp [LinearMap.mem_ker, hf_zero]
      rw [hEq, natCard_eq_pow_finrank (p := p)]
      exact (Nat.pow_le_pow_right hp.pos hker_le).trans (by simp)
    have hcomp : actUV = Finset.univ \ (Finset.univ.filter fun uv => c₂ uv = 0) := by
      ext uv; simp [actUV]
    rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_prod,
      ZMod.card]
    have hid : p * (p - 1) + p = p * p := by zify [hp.one_le]; ring
    omega
  let w : (ZMod p × ZMod p) → H₀ → ℕ := fun uv z =>
    if uv = (0, 0) then 0
    else if 3 ≤ Module.finrank (ZMod p) (LinearMap.range (β (eS (uv, z))))
    then (p ^ 2 - 1) * p ^ 6 else 0
  have hslice : ∀ uv ∈ actUV,
      p ^ 2 * (p - 1) * ((p ^ 2 - 1) * p ^ 6) ≤ ∑ z : H₀, w uv z := by
    intro ⟨u, v⟩ huv
    have hc2_ne : c₂ (u, v) ≠ 0 := (Finset.mem_filter.mp huv).2
    have huv0 : (u, v) ≠ (0, 0) := by rintro ⟨rfl, rfl⟩; exact hc2_ne (by ext z; simp [c₂])
    have huv_or : u ≠ 0 ∨ v ≠ 0 := by
      by_contra hall; push Not at hall; exact huv0 (Prod.ext hall.1 hall.2)
    let e0 := u • e₁ + v • e₂
    let bad := Finset.univ.filter fun z : H₀ =>
      (pullForm β χ₁ e0).comp H₀.subtype + resH χ₁ z ∈ (ZMod p ∙ c₂ (u, v))
    have hbad_le : bad.card ≤ p ^ 2 := by
      have hle := card_affine_preimage_le (resH χ₁) (ZMod p ∙ c₂ (u, v))
        ((pullForm β χ₁ e0).comp H₀.subtype) hres1_rk2
        (by rw [finrank_span_singleton hc2_ne])
      refine hle.trans (by rw [hdimH0])
    have hgood_card : p ^ 2 * (p - 1) ≤ (Finset.univ \ bad).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, hcardH0]
      have hid : p ^ 2 * (p - 1) + p ^ 2 = p ^ 3 := by zify [hp.one_le]; ring
      omega
    have hwt_g : ∀ z ∈ Finset.univ \ bad, (p ^ 2 - 1) * p ^ 6 ≤ w (u, v) z := fun z hz => by
      have hz' : (pullForm β χ₁ e0).comp H₀.subtype + resH χ₁ z ∉ (ZMod p ∙ c₂ (u, v)) := by
        simpa [bad] using (Finset.mem_sdiff.mp hz).2
      have h2_eq : (pullForm β χ₂ (eS ((u, v), z))).comp H₀.subtype = c₂ (u, v) := by
        ext x; change pullForm β χ₂ (e0 + z.1) x.1 = pullForm β χ₂ e0 x.1
        rw [map_add, LinearMap.add_apply, hχ2_H0 z.1 z.2 x.1 x.2, add_zero]
      have h1_eq : (pullForm β χ₁ (eS ((u, v), z))).comp H₀.subtype =
          (pullForm β χ₁ e0).comp H₀.subtype + resH χ₁ z := by
        ext x; simp [eS, slopeEquiv, e0, pullForm, resH, map_add]
      have hy : a (eS ((u, v), z)) ≠ 0 ∨ b (eS ((u, v), z)) ≠ 0 := by
        have h1 : a (eS ((u, v), z)) = u :=
          congrArg (fun q => q.1.1) (eS.symm_apply_apply ((u, v), z))
        have h2 : b (eS ((u, v), z)) = v :=
          congrArg (fun q => q.1.2) (eS.symm_apply_apply ((u, v), z))
        rw [h1, h2]; exact huv_or
      have hge := rho_ge_one_add_finrank_H0 β χ₀ a b hab_ind hη hy ![χ₁, χ₂]
      have hli : LinearIndependent (ZMod p) (fun i : Fin 2 =>
          (pullForm β (![χ₁, χ₂] i) (eS ((u, v), z))).comp H₀.subtype) := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        rw [Fin.sum_univ_two] at hg
        change g 0 • (pullForm β χ₁ (eS ((u, v), z))).comp H₀.subtype +
          g 1 • (pullForm β χ₂ (eS ((u, v), z))).comp H₀.subtype = 0 at hg
        rw [h1_eq, h2_eq] at hg
        by_cases hg0 : g 0 = 0
        · rw [hg0, zero_smul, zero_add] at hg
          have hg1 : g 1 = 0 := (smul_eq_zero.mp hg).resolve_right hc2_ne
          intro i; fin_cases i; exact hg0; exact hg1
        · exfalso; apply hz'
          have heq : (pullForm β χ₁ e0).comp H₀.subtype + resH χ₁ z =
              (-((g 0)⁻¹ * g 1)) • c₂ (u, v) := by
            ext x; have hx := LinearMap.congr_fun hg x
            simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
              smul_eq_mul] at hx ⊢
            have hinv : (g 0)⁻¹ * g 0 = 1 := inv_mul_cancel₀ hg0
            linear_combination (g 0)⁻¹ * hx -
              (((pullForm β χ₁ e0).comp H₀.subtype) x + (resH χ₁ z) x) * hinv
          rw [heq]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      have h2 : Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range fun i : Fin 2 =>
          (pullForm β (![χ₁, χ₂] i) (eS ((u, v), z))).comp H₀.subtype)) = 2 := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      have hge3 : 3 ≤ Module.finrank (ZMod p) (LinearMap.range (β (eS ((u, v), z)))) := by
        dsimp only at hge; dsimp only [H₀] at h2; rw [h2] at hge; omega
      simp only [w, huv0, hge3, ite_false, ite_true]; exact le_rfl
    calc p ^ 2 * (p - 1) * ((p ^ 2 - 1) * p ^ 6)
        ≤ (Finset.univ \ bad).card * ((p ^ 2 - 1) * p ^ 6) := Nat.mul_le_mul_right _ hgood_card
      _ = ∑ _z ∈ Finset.univ \ bad, (p ^ 2 - 1) * p ^ 6 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ z ∈ Finset.univ \ bad, w (u, v) z := Finset.sum_le_sum hwt_g
      _ ≤ ∑ z : H₀, w (u, v) z := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hcoeff : p ^ 3 ≤ (p - 1) ^ 2 * (p ^ 2 - 1) := by
    have h1 : 1 ≤ p := hp.one_le
    have h2 : 1 ≤ p ^ 2 := by nlinarith
    zify [h1, h2]
    have hq : (0 : ℤ) ≤ (p : ℤ) - 3 := by omega
    have h3 : (0 : ℤ) ≤ (p : ℤ) ^ 3 * ((p : ℤ) - 3) := by positivity
    nlinarith [h3]
  calc p ^ (5 + 7) = p ^ 3 * p ^ 9 := by rw [← pow_add]
    _ ≤ (p - 1) ^ 2 * (p ^ 2 - 1) * p ^ 9 := Nat.mul_le_mul_right _ hcoeff
    _ = (p * (p - 1)) * (p ^ 2 * (p - 1) * ((p ^ 2 - 1) * p ^ 6)) := by ring
    _ ≤ actUV.card * (p ^ 2 * (p - 1) * ((p ^ 2 - 1) * p ^ 6)) :=
        Nat.mul_le_mul_right _ hact_card
    _ = ∑ _uv ∈ actUV, p ^ 2 * (p - 1) * ((p ^ 2 - 1) * p ^ 6) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ uv ∈ actUV, ∑ z : H₀, w uv z := Finset.sum_le_sum hslice
    _ ≤ ∑ uv : ZMod p × ZMod p, ∑ z : H₀, w uv z :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

private theorem avg_four_forms_five_odd_r0 {p : ℕ} [Fact p.Prime] {L P : Type*}
    [AddCommGroup L] [Module (ZMod p) L] [Finite L]
    [AddCommGroup P] [Module (ZMod p) P] [Finite P]
    (β : L →ₗ[ZMod p] L →ₗ[ZMod p] P)
    (hβ : ∀ x, β x x = 0)
    (hsurj : Submodule.span (ZMod p) {w : P | ∃ u v : L, β u v = w} = ⊤)
    (hL : Module.finrank (ZMod p) L = 5)
    (hP : Module.finrank (ZMod p) P = 4)
    (hp3 : 3 ≤ p)
    (χ₀ : P →ₗ[ZMod p] ZMod p) (hχ₀_ne : χ₀ ≠ 0)
    (a b : L →ₗ[ZMod p] ZMod p)
    (hab_ind : ∀ c₁ c₂ : ZMod p, c₁ • a + c₂ • b = 0 → c₁ = 0 ∧ c₂ = 0)
    (hη : ∀ x y : L, χ₀ (β x y) = a x * b y - a y * b x)
    (e₁ e₂ : L) (ha1 : a e₁ = 1) (hb1 : b e₁ = 0) (ha2 : a e₂ = 0) (hb2 : b e₂ = 1)
    (hres0 : ∀ χ : P →ₗ[ZMod p] ZMod p, ∀ u ∈ a.ker ⊓ b.ker, ∀ v ∈ a.ker ⊓ b.ker,
      pullForm β χ u v = 0)
    [Fintype ↥(a.ker ⊓ b.ker)] :
    let eS := slopeEquiv a b ha1 hb1 ha2 hb2
    p ^ (5 + 7) ≤ ∑ uv : ZMod p × ZMod p, ∑ z : ↥(a.ker ⊓ b.ker),
      (if uv = (0, 0) then 0
       else if 3 ≤ Module.finrank (ZMod p) (LinearMap.range (β (eS (uv, z))))
       then (p ^ 2 - 1) * p ^ 6 else 0) := by
  classical
  let : Fintype L := Fintype.ofFinite L
  have hp : p.Prime := Fact.out
  have hpull_inj := pullForm_injective β hsurj
  let H₀ : Submodule (ZMod p) L := LinearMap.ker a ⊓ LinearMap.ker b
  let eS := slopeEquiv a b ha1 hb1 ha2 hb2
  have hdimH0 : Module.finrank (ZMod p) H₀ = 3 := by
    have h := LinearEquiv.finrank_eq eS
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, hL] at h
    dsimp only [H₀]; omega
  have hcardH0 : (Finset.univ : Finset H₀).card = p ^ 3 := by
    rw [card_univ_eq_pow_finrank (p := p), hdimH0]
  have hdualP : Module.finrank (ZMod p) (P →ₗ[ZMod p] ZMod p) = 4 := by
    rw [finrank_dual_eq, hP]
  obtain ⟨χs, _, hχs_li⟩ := exists_dual_subspace_compl_basis (K := ⊤)
    (by rw [finrank_top, hdualP]) χ₀ trivial hχ₀_ne
  let eH0 := Module.finBasis (ZMod p) H₀
  let M : ZMod p × ZMod p → Fin 3 → (H₀ →ₗ[ZMod p] ZMod p) := fun uv i =>
    (pullForm β (χs i) (uv.1 • e₁ + uv.2 • e₂)).comp H₀.subtype
  have hnot_two_low : ∀ uv₁ uv₂ : ZMod p × ZMod p, uv₁.1 * uv₂.2 - uv₁.2 * uv₂.1 ≠ 0 →
      ¬ (Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range (M uv₁))) ≤ 1 ∧
         Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range (M uv₂))) ≤ 1) := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ hdet ⟨hrk1, hrk2⟩
    let φ : ZMod p × ZMod p → (Fin 3 → ZMod p) →ₗ[ZMod p]
        (Fin (Module.finrank (ZMod p) H₀) → ZMod p) := fun uv =>
      { toFun := fun g j => ∑ i : Fin 3, g i * M uv i (eH0 j)
        map_add' := fun g h => funext fun j => by
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun r g => funext fun j => by
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
            RingHom.id_apply] }
    have hker_ge2 : ∀ uv : ZMod p × ZMod p,
        Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range (M uv))) ≤ 1 →
        2 ≤ Module.finrank (ZMod p) (LinearMap.ker (φ uv)) := fun uv hrk => by
      let evH : (H₀ →ₗ[ZMod p] ZMod p) →ₗ[ZMod p]
          (Fin (Module.finrank (ZMod p) H₀) → ZMod p) :=
        { toFun := fun f j => f (eH0 j)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hrg_le : LinearMap.range (φ uv) ≤
          (Submodule.span (ZMod p) (Set.range (M uv))).map evH := by
        rintro _ ⟨g, rfl⟩
        refine ⟨∑ i : Fin 3, g i • M uv i,
          Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩),
          funext fun j => by simp [evH, φ]⟩
      have h1 := LinearMap.finrank_range_add_finrank_ker (φ uv)
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Module.finrank_self, smul_eq_mul, mul_one] at h1
      have hle := (Submodule.finrank_mono hrg_le).trans (Submodule.finrank_map_le evH _)
      omega
    have hdim_inf : 1 ≤ Module.finrank (ZMod p)
        ↥(LinearMap.ker (φ (u₁, v₁)) ⊓ LinearMap.ker (φ (u₂, v₂))) := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq
        (LinearMap.ker (φ (u₁, v₁))) (LinearMap.ker (φ (u₂, v₂)))
      have hsup_le : Module.finrank (ZMod p)
          ↥(LinearMap.ker (φ (u₁, v₁)) ⊔ LinearMap.ker (φ (u₂, v₂))) ≤ 3 :=
        (Submodule.finrank_le _).trans (by
          rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, Module.finrank_self, smul_eq_mul, mul_one])
      have hk1 := hker_ge2 (u₁, v₁) hrk1
      have hk2 := hker_ge2 (u₂, v₂) hrk2
      omega
    have hne_bot : LinearMap.ker (φ (u₁, v₁)) ⊓ LinearMap.ker (φ (u₂, v₂)) ≠ ⊥ := fun h => by
      rw [h, finrank_bot] at hdim_inf; omega
    obtain ⟨g, hg_mem, hg_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    let χ : P →ₗ[ZMod p] ZMod p := ∑ i : Fin 3, g i • χs i
    have hvan : ∀ r₁ r₂ : ZMod p, ∀ z ∈ H₀,
        pullForm β χ ((r₁ * u₁ + r₂ * u₂) • e₁ + (r₁ * v₁ + r₂ * v₂) • e₂) z = 0 := by
      intro r₁ r₂ z hz
      have h10 : (pullForm β χ (u₁ • e₁ + v₁ • e₂)).comp H₀.subtype = 0 := eH0.ext fun j => by
        have h1 := congrFun (LinearMap.mem_ker.mp hg_mem.1) j
        simp only [φ, χ, M, pullForm, map_sum, map_smul, map_add, LinearMap.sum_apply,
          LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
          LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, LinearMap.zero_apply, smul_eq_mul,
          mul_add] at h1 ⊢
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        convert h1 using 2 with x _; ring
      have h20 : (pullForm β χ (u₂ • e₁ + v₂ • e₂)).comp H₀.subtype = 0 := eH0.ext fun j => by
        have h2 := congrFun (LinearMap.mem_ker.mp hg_mem.2) j
        simp only [φ, χ, M, pullForm, map_sum, map_smul, map_add, LinearMap.sum_apply,
          LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
          LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, LinearMap.zero_apply, smul_eq_mul,
          mul_add] at h2 ⊢
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        convert h2 using 2 with x _; ring
      have h1' : pullForm β χ (u₁ • e₁ + v₁ • e₂) z = 0 := LinearMap.congr_fun h10 ⟨z, hz⟩
      have h2' : pullForm β χ (u₂ • e₁ + v₂ • e₂) z = 0 := LinearMap.congr_fun h20 ⟨z, hz⟩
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
      have hx2 : v₂ * (u₁ * v₂ - v₁ * u₂)⁻¹ * v₁ + -v₁ * (u₁ * v₂ - v₁ * u₂)⁻¹ * v₂ = 0 := by ring
      rw [hx1, hx2, one_smul, zero_smul, add_zero] at h; exact h
    have he2 : ∀ z ∈ H₀, pullForm β χ e₂ z = 0 := fun z hz => by
      have h := hvan (-u₂ * (u₁ * v₂ - v₁ * u₂)⁻¹) (u₁ * (u₁ * v₂ - v₁ * u₂)⁻¹) z hz
      have hx1 : -u₂ * (u₁ * v₂ - v₁ * u₂)⁻¹ * u₁ + u₁ * (u₁ * v₂ - v₁ * u₂)⁻¹ * u₂ = 0 := by ring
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
    have hzero : ∑ j : Fin 4,
        (Fin.cons (-(pullForm β χ e₁ e₂)) g : Fin 4 → ZMod p) j •
        (Fin.cons χ₀ χs : Fin 4 → P →ₗ[ZMod p] ZMod p) j = 0 := by
      rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
      change (-(pullForm β χ e₁ e₂)) • χ₀ + χ = 0
      ext x; have hx := LinearMap.congr_fun hχ_eq x
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
        smul_eq_mul] at hx ⊢
      linear_combination hx
    rw [Fintype.linearIndependent_iff] at hχs_li
    have h0 := hχs_li _ hzero
    exact hg_ne (funext fun i => by simpa [Fin.cons_succ] using h0 i.succ)
  let goodUV := Finset.univ.filter fun uv : ZMod p × ZMod p =>
    uv ≠ (0, 0) ∧ 2 ≤ Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range (M uv)))
  have hgoodUV_card : p * (p - 1) ≤ goodUV.card := by
    by_cases hall : ∀ uv : ZMod p × ZMod p, uv ≠ (0, 0) →
        2 ≤ Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range (M uv)))
    · have heq : goodUV = Finset.univ.erase ((0 : ZMod p), (0 : ZMod p)) := by
        ext uv; simp only [goodUV, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, and_true]
        exact ⟨fun h => h.1, fun h => ⟨h, hall uv h⟩⟩
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
        ZMod.card]
      have h1 : 1 ≤ p := hp.one_le
      have h2 : 1 ≤ p * p := by nlinarith
      zify [h1, h2]; nlinarith
    · push Not at hall
      obtain ⟨⟨u₀, v₀⟩, huv0_ne, hlow0⟩ := hall
      let badLine := Finset.univ.filter fun uv : ZMod p × ZMod p => u₀ * uv.2 - v₀ * uv.1 = 0
      have hsub : Finset.univ \ badLine ⊆ goodUV := by
        intro ⟨u, v⟩ hmem
        have hdet : u₀ * v - v₀ * u ≠ 0 := by simpa [badLine] using (Finset.mem_sdiff.mp hmem).2
        have huv_ne : (u, v) ≠ (0, 0) := by rintro ⟨rfl, rfl⟩; simp at hdet
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv_ne, ?_⟩
        by_contra hlt; push Not at hlt
        exact hnot_two_low (u₀, v₀) (u, v) hdet ⟨by omega, by omega⟩
      have hbad_card : badLine.card = p := by
        let f : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p :=
          (-v₀) • LinearMap.fst (ZMod p) (ZMod p) (ZMod p) +
          u₀ • LinearMap.snd (ZMod p) (ZMod p) (ZMod p)
        have hf_ne : f ≠ 0 := by
          intro h0; apply huv0_ne
          have h1 := LinearMap.congr_fun h0 (1, 0)
          have h2 := LinearMap.congr_fun h0 (0, 1)
          simp only [f, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply,
            LinearMap.snd_apply, LinearMap.zero_apply, smul_eq_mul, mul_one, mul_zero,
            add_zero, zero_add, neg_eq_zero] at h1 h2
          exact Prod.ext h2 h1
        have hEq : badLine.card = Nat.card (LinearMap.ker f) := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          congr 1; ext ⟨u, v⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, badLine, LinearMap.mem_ker, f,
            LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply, LinearMap.snd_apply,
            smul_eq_mul]
          constructor <;> intro h <;> linear_combination h
        have h1 := LinearMap.finrank_range_add_finrank_ker f
        rw [Module.finrank_prod, Module.finrank_self] at h1
        have hrg1 : Module.finrank (ZMod p) (LinearMap.range f) = 1 := by
          have hle : Module.finrank (ZMod p) (LinearMap.range f) ≤ 1 :=
            (Submodule.finrank_le _).trans (by rw [Module.finrank_self])
          have hpos : 0 < Module.finrank (ZMod p) (LinearMap.range f) := by
            by_contra h0; push Not at h0
            have hbot : LinearMap.range f = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
            apply hf_ne; refine LinearMap.ext fun uv =>
              (Submodule.mem_bot _).mp (hbot ▸ LinearMap.mem_range_self f uv)
          omega
        rw [hEq, natCard_eq_pow_finrank (p := p),
          show Module.finrank (ZMod p) (LinearMap.ker f) = 1 by omega, pow_one]
      have hcard_sdiff : (Finset.univ \ badLine).card = p * (p - 1) := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_prod,
          ZMod.card, hbad_card]
        have hid : p * (p - 1) + p = p * p := by zify [hp.one_le]; ring
        omega
      exact hcard_sdiff ▸ Finset.card_le_card hsub
  let w : (ZMod p × ZMod p) → H₀ → ℕ := fun uv z =>
    if uv = (0, 0) then 0
    else if 3 ≤ Module.finrank (ZMod p) (LinearMap.range (β (eS (uv, z))))
    then (p ^ 2 - 1) * p ^ 6 else 0
  have hslice : ∀ uv ∈ goodUV,
      p ^ 3 * ((p ^ 2 - 1) * p ^ 6) ≤ ∑ z : H₀, w uv z := by
    intro ⟨u, v⟩ huv
    obtain ⟨huv0, hrk2⟩ := (Finset.mem_filter.mp huv).2
    have huv_or : u ≠ 0 ∨ v ≠ 0 := by
      by_contra hall; push Not at hall; exact huv0 (Prod.ext hall.1 hall.2)
    have hwt_all : ∀ z : H₀, (p ^ 2 - 1) * p ^ 6 ≤ w (u, v) z := fun z => by
      have hy : a (eS ((u, v), z)) ≠ 0 ∨ b (eS ((u, v), z)) ≠ 0 := by
        have h1 : a (eS ((u, v), z)) = u :=
          congrArg (fun q => q.1.1) (eS.symm_apply_apply ((u, v), z))
        have h2 : b (eS ((u, v), z)) = v :=
          congrArg (fun q => q.1.2) (eS.symm_apply_apply ((u, v), z))
        rw [h1, h2]; exact huv_or
      have hge := rho_ge_one_add_finrank_H0 β χ₀ a b hab_ind hη hy χs
      have hreq : (Set.range fun i : Fin 3 =>
          (pullForm β (χs i) (eS ((u, v), z))).comp H₀.subtype) = Set.range (M (u, v)) := by
        congr 1; funext i; ext x
        change pullForm β (χs i) (u • e₁ + v • e₂ + z.1) x.1 =
          pullForm β (χs i) (u • e₁ + v • e₂) x.1
        rw [map_add, LinearMap.add_apply, hres0 _ z.1 z.2 x.1 x.2, add_zero]
      have hge3 : 3 ≤ Module.finrank (ZMod p) (LinearMap.range (β (eS ((u, v), z)))) := by
        dsimp only at hge; dsimp only [H₀] at hreq hrk2; rw [hreq] at hge; omega
      simp only [w, huv0, hge3, ite_false, ite_true]; exact le_rfl
    calc p ^ 3 * ((p ^ 2 - 1) * p ^ 6)
        = ∑ _z : H₀, (p ^ 2 - 1) * p ^ 6 := by rw [Finset.sum_const, smul_eq_mul, hcardH0]
      _ ≤ ∑ z : H₀, w (u, v) z := Finset.sum_le_sum fun z _ => hwt_all z
  have hcoeff : p ^ 2 ≤ (p - 1) * (p ^ 2 - 1) := by
    have h1 : 1 ≤ p := hp.one_le
    have h2 : 1 ≤ p ^ 2 := by nlinarith
    zify [h1, h2]
    have hq : (0 : ℤ) ≤ (p : ℤ) - 3 := by omega
    have h3 : (0 : ℤ) ≤ (p : ℤ) ^ 2 * ((p : ℤ) - 3) := by positivity
    nlinarith [h3]
  calc p ^ (5 + 7) = p ^ 2 * p ^ 10 := by rw [← pow_add]
    _ ≤ (p - 1) * (p ^ 2 - 1) * p ^ 10 := Nat.mul_le_mul_right _ hcoeff
    _ = (p * (p - 1)) * (p ^ 3 * ((p ^ 2 - 1) * p ^ 6)) := by ring
    _ ≤ goodUV.card * (p ^ 3 * ((p ^ 2 - 1) * p ^ 6)) := Nat.mul_le_mul_right _ hgoodUV_card
    _ = ∑ _uv ∈ goodUV, p ^ 3 * ((p ^ 2 - 1) * p ^ 6) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ uv ∈ goodUV, ∑ z : H₀, w uv z := Finset.sum_le_sum hslice
    _ ≤ ∑ uv : ZMod p × ZMod p, ∑ z : H₀, w uv z :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- Odd-prime (`p ≥ 3`) rank-2 branch of `avg_four_forms_five`. -/
theorem avg_four_forms_five_odd {p : ℕ} [Fact p.Prime] {L P : Type*}
    [AddCommGroup L] [Module (ZMod p) L] [Finite L]
    [AddCommGroup P] [Module (ZMod p) P] [Finite P]
    (β : L →ₗ[ZMod p] L →ₗ[ZMod p] P)
    (hβ : ∀ x, β x x = 0)
    (hsurj : Submodule.span (ZMod p) {w : P | ∃ u v : L, β u v = w} = ⊤)
    (hL : Module.finrank (ZMod p) L = 5)
    (hP : Module.finrank (ZMod p) P = 4)
    {m : ℕ} (hm : 4 ≤ m) (hp3 : 3 ≤ p)
    (χ₀ : P →ₗ[ZMod p] ZMod p) (hχ₀_ne : χ₀ ≠ 0)
    (hχ₀_rk : Module.finrank (ZMod p) (LinearMap.range (pullForm β χ₀)) = 2) :
    letI : Fintype L := Fintype.ofFinite L
    ∃ wt : L → ℕ, (∀ y, validWeight β m (wt y) y) ∧
      p ^ (5 + 7) ≤ ∑ y : L, wt y := by
  classical
  let : Fintype L := Fintype.ofFinite L
  let : Fintype P := Fintype.ofFinite P
  have hp : p.Prime := Fact.out
  obtain ⟨a, b, hab_ind, hηp⟩ :=
    alt_rank_two_of_eq_two (pullForm β χ₀) (fun x => by simp [pullForm, hβ]) hχ₀_rk
  have hη : ∀ x y : L, χ₀ (β x y) = a x * b y - a y * b x := hηp
  obtain ⟨e₁, e₂, ha1, hb1, ha2, hb2⟩ := exists_dual_pair_of_indep a b hab_ind
  let H₀ : Submodule (ZMod p) L := LinearMap.ker a ⊓ LinearMap.ker b
  let : Fintype ↥(a.ker ⊓ b.ker) := Fintype.ofFinite _
  let eS := slopeEquiv a b ha1 hb1 ha2 hb2
  let eH0 := Module.finBasis (ZMod p) H₀
  let resMat : (P →ₗ[ZMod p] ZMod p) →ₗ[ZMod p]
      (Fin (Module.finrank (ZMod p) H₀) → Fin (Module.finrank (ZMod p) H₀) → ZMod p) :=
    { toFun := fun χ i j => pullForm β χ (eH0 i).1 (eH0 j).1
      map_add' := fun _ _ => funext fun _ => funext fun _ => rfl
      map_smul' := fun _ _ => funext fun _ => funext fun _ => rfl }
  have hresMat_zero : ∀ χ, resMat χ = 0 ↔ ∀ u ∈ H₀, ∀ v ∈ H₀, pullForm β χ u v = 0 := fun χ => by
    constructor
    · intro h0 u hu v hv
      have hlin : (LinearMap.mk₂ (ZMod p) (fun (x y : H₀) => pullForm β χ x.1 y.1)
          (fun _ _ _ => by simp) (fun _ _ _ => by simp)
          (fun _ _ _ => by simp) (fun _ _ _ => by simp)) = 0 :=
        eH0.ext fun i => eH0.ext fun j => congrFun (congrFun h0 i) j
      exact congrArg (fun f => f ⟨u, hu⟩ ⟨v, hv⟩) hlin
    · intro h0; funext i j; exact h0 _ (eH0 i).2 _ (eH0 j).2
  have hχ₀_ker : χ₀ ∈ LinearMap.ker resMat :=
    LinearMap.mem_ker.mpr ((hresMat_zero χ₀).mpr fun u hu v _ => by
      change χ₀ (β u v) = 0; rw [hη, LinearMap.mem_ker.mp hu.1, LinearMap.mem_ker.mp hu.2]; ring)
  have hdualP : Module.finrank (ZMod p) (P →ₗ[ZMod p] ZMod p) = 4 := by
    rw [finrank_dual_eq, hP]
  set r₀ := Module.finrank (ZMod p) (LinearMap.range resMat)
  have hvalid_d3 : ∀ (u v : ZMod p) (z : H₀), (u ≠ 0 ∨ v ≠ 0) →
      let y := eS ((u, v), z)
      y ≠ 0 ∧ ∃ S : Submodule (ZMod p) L, IsCompl (ZMod p ∙ y) S ∧
        Module.finrank (ZMod p)
          (Submodule.span (ZMod p) {w : P | ∃ x ∈ S, ∃ x' ∈ S, β x x' = w}) ≤ 3 := by
    intro u v z huv
    let y := eS ((u, v), z)
    have hay : a y = u := congrArg (fun q => q.1.1) (eS.symm_apply_apply ((u, v), z))
    have hby : b y = v := congrArg (fun q => q.1.2) (eS.symm_apply_apply ((u, v), z))
    have hy0 : y ≠ 0 := by
      rintro h0; rcases huv with hu | hv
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
    else if 3 ≤ Module.finrank (ZMod p) (LinearMap.range (β y)) then (p ^ 2 - 1) * p ^ 6
    else 0
  refine ⟨wt, fun y => ?_, ?_⟩
  · by_cases huv0 : (eS.symm y).1 = (0, 0)
    · left; simp [wt, huv0]
    · by_cases hge3 : 3 ≤ Module.finrank (ZMod p) (LinearMap.range (β y))
      · have huv : (eS.symm y).1.1 ≠ 0 ∨ (eS.symm y).1.2 ≠ 0 := by
          by_contra hall; push Not at hall; exact huv0 (Prod.ext hall.1 hall.2)
        obtain ⟨hy0, S, hS, hd3⟩ := hvalid_d3 (eS.symm y).1.1 (eS.symm y).1.2 (eS.symm y).2 huv
        rw [eS.apply_symm_apply] at hy0 hS
        have hle4 : Module.finrank (ZMod p) (LinearMap.range (β y)) ≤ 4 :=
          (Submodule.finrank_le _).trans (le_of_eq hP)
        simp only [wt, huv0, hge3, ite_false, ite_true]
        right
        by_cases h4 : Module.finrank (ZMod p) (LinearMap.range (β y)) = 4
        · refine ⟨hy0, S, hS, Or.inl ⟨by rw [h4, hP], ?_⟩⟩
          calc (p ^ 2 - 1) * p ^ 6 ≤ p ^ 2 * p ^ 6 := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
            _ = p ^ 8 := by rw [← pow_add]
            _ ≤ p ^ (m + Module.finrank (ZMod p) L + 3 - _) :=
                Nat.pow_le_pow_right hp.pos (by omega)
        · refine ⟨hy0, S, hS, Or.inr ⟨by omega, ?_⟩⟩
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos (by omega))
      · left; simp [wt, huv0, hge3]
  · have hsum : ∑ y : L, wt y =
        ∑ uv : ZMod p × ZMod p, ∑ z : H₀,
          (if uv = (0, 0) then 0
           else if 3 ≤ Module.finrank (ZMod p) (LinearMap.range (β (eS (uv, z))))
           then (p ^ 2 - 1) * p ^ 6 else 0) := by
      rw [← Fintype.sum_prod_type']
      refine (Fintype.sum_equiv eS (fun q => wt (eS q)) wt fun _ => rfl).symm.trans ?_
      exact Finset.sum_congr rfl fun ⟨uv, z⟩ _ => by simp [wt]
    rw [hsum]
    have hr0_cases : 2 ≤ r₀ ∨ r₀ = 1 ∨ r₀ = 0 := by omega
    rcases hr0_cases with hr2 | hr1 | hr0
    · let bR := Module.finBasis (ZMod p) (LinearMap.range resMat)
      let i0 : Fin r₀ := ⟨0, by omega⟩
      let i1 : Fin r₀ := ⟨1, by omega⟩
      obtain ⟨χ₁, hχ1⟩ := (bR i0).2
      obtain ⟨χ₂, hχ2⟩ := (bR i1).2
      refine avg_four_forms_five_odd_r2 β hβ hL hp3 χ₀ a b hab_ind hη e₁ e₂ ha1 hb1 ha2 hb2
        χ₁ χ₂ fun c₁ c₂ hc => ?_
      have h0 : c₁ • bR i0 + c₂ • bR i1 = 0 := Subtype.ext (by
        change c₁ • (bR i0).1 + c₂ • (bR i1).1 = 0
        rw [← hχ1, ← hχ2, ← map_smul, ← map_smul, ← map_add]
        exact (hresMat_zero _).mpr fun u hu v hv => by
          simpa [pullForm, smul_eq_mul] using hc u hu v hv)
      have hli := bR.linearIndependent
      rw [Fintype.linearIndependent_iff] at hli
      have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
      let g : Fin r₀ → ZMod p := fun i => if i = i0 then c₁ else if i = i1 then c₂ else 0
      have hsumg : ∑ i : Fin r₀, g i • bR i = c₁ • bR i0 + c₂ • bR i1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        have hi1m : i1 ∈ (Finset.univ : Finset (Fin r₀)).erase i0 :=
          Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hi1m]
        have hrest : ∑ i ∈ ((Finset.univ : Finset (Fin r₀)).erase i0).erase i1,
            g i • bR i = 0 := Finset.sum_eq_zero fun i hi => by
          have h1 := (Finset.mem_erase.mp hi).1
          have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [g, h1, h2]
        rw [hrest, add_zero]; simp [g, hi01.symm]
      have hg0 := hli g (hsumg.trans h0)
      exact ⟨by simpa [g] using hg0 i0, by simpa [g, hi01.symm] using hg0 i1⟩
    · have hker_dim3 : Module.finrank (ZMod p) (LinearMap.ker resMat) = 3 := by
        have h1 := LinearMap.finrank_range_add_finrank_ker resMat
        rw [hdualP] at h1; change r₀ + _ = 4 at h1; omega
      let bR := (Module.finBasis (ZMod p) (LinearMap.range resMat)).reindex (finCongr hr1)
      obtain ⟨χ₁, hχ1⟩ := (bR 0).2
      have hres1_ne0 : ¬ ∀ u ∈ a.ker ⊓ b.ker, ∀ v ∈ a.ker ⊓ b.ker, pullForm β χ₁ u v = 0 :=
        fun h0 => bR.ne_zero 0 (Subtype.ext (hχ1.symm.trans ((hresMat_zero χ₁).mpr h0)))
      have hspan_lt : (ZMod p ∙ χ₀) < LinearMap.ker resMat := by
        refine lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem _ _).mpr hχ₀_ker) fun heq => ?_
        have h1 : Module.finrank (ZMod p) (ZMod p ∙ χ₀) = 1 := finrank_span_singleton hχ₀_ne
        rw [heq, hker_dim3] at h1; omega
      obtain ⟨χ₂, hχ2_ker, hχ2_not⟩ := IsConcreteLE.exists_of_lt hspan_lt
      exact avg_four_forms_five_odd_r1 β hβ hsurj hL hp3 χ₀ χ₁ χ₂ a b hab_ind hη e₁ e₂
        ha1 hb1 ha2 hb2 hres1_ne0 ((hresMat_zero χ₂).mp (LinearMap.mem_ker.mp hχ2_ker)) hχ2_not
    · refine avg_four_forms_five_odd_r0 β hβ hsurj hL hP hp3 χ₀ hχ₀_ne a b hab_ind hη e₁ e₂
        ha1 hb1 ha2 hb2 fun χ => (hresMat_zero χ).mp ?_
      have hbot : LinearMap.range resMat = ⊥ := Submodule.finrank_eq_zero.mp hr0
      exact (Submodule.mem_bot _).mp (hbot ▸ LinearMap.mem_range_self resMat χ)

end AmitClass3Rank2
