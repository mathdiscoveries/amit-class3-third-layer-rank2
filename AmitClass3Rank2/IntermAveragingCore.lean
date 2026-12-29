/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Span.Defs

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
# Branch 3, appendix §27.4 core: contraction weights, alternating forms, no-rank-2, and slope geometry

Pure finite-field linear algebra foundations for the three- and four-forms averaging lemmas:

1. `validWeight`: scaled (`p ^ 7`) contraction weight predicate matching estimate `(27.2)`.
2. `alt_skew`, `alt_even_rank`, `alt_rank_two_of_eq_two`, `exists_ternary_quad_zero`,
   `exists_rank_two_of_dim4_dim3`: alternating form decomposition and ternary quadratic zeros.
3. `pullForm`, `rho_eq_finrank_eval_pull`, `d_add_le_of_indep_ann`, `avg_three_forms_no_rank2`,
   `avg_four_forms_no_rank2`: dual-annihilator rank bounds and the no-rank-2 branches.
4. `exists_dual_pair_of_indep`, `slopeEquiv`, `rho_ge_one_add_finrank_H0`,
   `eq_smul_wedge_of_vanish_H0`, `vanish_on_ker_slope`, `card_affine_preimage_le`:
   slope-decomposition infrastructure on `H₀ = ker a ⊓ ker b`.
-/

public section

namespace AmitClass3Rank2

open scoped BigOperators

/-! ### 1. Contraction weights, alternating rank, and Chevalley–Warning -/

/-- Scaled (`p^7`) contraction weight predicate matching estimate `(27.2)`. -/
@[expose] def validWeight {p : ℕ} [Fact p.Prime] {L P : Type*}
    [AddCommGroup L] [Module (ZMod p) L] [AddCommGroup P] [Module (ZMod p) P]
    (β : L →ₗ[ZMod p] L →ₗ[ZMod p] P) (m y_wt : ℕ) (y : L) : Prop :=
  y_wt = 0 ∨ (y ≠ 0 ∧ ∃ S : Submodule (ZMod p) L, IsCompl (ZMod p ∙ y) S ∧
    let s := Module.finrank (ZMod p) L
    let t := Module.finrank (ZMod p) P
    let ρ := Module.finrank (ZMod p) (LinearMap.range (β y))
    let d := Module.finrank (ZMod p)
      (Submodule.span (ZMod p) {w : P | ∃ u ∈ S, ∃ v ∈ S, β u v = w})
    (ρ = t ∧ y_wt ≤ p ^ (m + s + 3 - d)) ∨
    (ρ + 1 = t ∧ y_wt ≤ (p ^ 2 - 1) * p ^ (m + s - d)))

theorem alt_skew {K L P : Type*} [Field K] [AddCommGroup L] [Module K L]
    [AddCommGroup P] [Module K P] (B : L →ₗ[K] L →ₗ[K] P) (hB : ∀ x, B x x = 0) (x y : L) :
    B y x = -B x y := by
  have h := hB (y + x)
  rw [map_add B, LinearMap.add_apply, map_add, map_add, hB, hB, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Every alternating scalar form `ω : L →ₗ L →ₗ K` has even rank (`2 ∣ finrank (range ω)`). -/
theorem alt_even_rank {K : Type*} [Field K] :
    ∀ (n : ℕ) {L : Type*} [AddCommGroup L] [Module K L] [Module.Finite K L],
      Module.finrank K L = n →
      ∀ (ω : L →ₗ[K] L →ₗ[K] K), (∀ x, ω x x = 0) →
        Even (Module.finrank K (LinearMap.range ω)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro L _ _ _ hdim ω hω
    by_cases h0 : ω = 0
    · rw [h0, LinearMap.range_zero, finrank_bot]; exact ⟨0, rfl⟩
    · obtain ⟨e₁, e₂, hne⟩ : ∃ e₁ e₂ : L, ω e₁ e₂ ≠ 0 := by
        by_contra hall; push Not at hall
        exact h0 (LinearMap.ext fun x => LinearMap.ext fun y => hall x y)
      let f₂ := (ω e₁ e₂)⁻¹ • e₂
      have h12 : ω e₁ f₂ = 1 := by simp [f₂, inv_mul_cancel₀ hne]
      have h21 : ω f₂ e₁ = -1 := by rw [alt_skew ω hω, h12]
      let U : Submodule K L := LinearMap.ker (ω e₁) ⊓ LinearMap.ker (ω f₂)
      let ωU : U →ₗ[K] U →ₗ[K] K :=
        { toFun := fun u => (ω u.1).comp U.subtype
          map_add' := fun _ _ => LinearMap.ext fun _ => by simp
          map_smul' := fun _ _ => LinearMap.ext fun _ => by simp }
      have hωU : ∀ u : U, ωU u u = 0 := fun u => hω u.1
      have hdecomp : ∀ x : L, x - ω x f₂ • e₁ + ω x e₁ • f₂ ∈ U := fun x => by
        refine ⟨LinearMap.mem_ker.mpr ?_, LinearMap.mem_ker.mpr ?_⟩
        · simp [map_add, map_sub, map_smul, hω e₁, h12, alt_skew ω hω e₁ x]
        · simp [map_add, map_smul, hω f₂, h21, alt_skew ω hω f₂ x]
      have hker_iso : LinearMap.ker ωU ≃ₗ[K] LinearMap.ker ω :=
        { toFun := fun ⟨u, hu⟩ => ⟨u.1, LinearMap.mem_ker.mpr (LinearMap.ext fun y => by
            let u' : U := ⟨y - ω y f₂ • e₁ + ω y e₁ • f₂, hdecomp y⟩
            have hy : y = u'.1 + ω y f₂ • e₁ - ω y e₁ • f₂ := by dsimp only [u']; abel
            have h1 : ω u.1 u'.1 = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hu) u'
            have h2 : ω u.1 e₁ = 0 := by
              rw [alt_skew ω hω, LinearMap.mem_ker.mp u.2.1, neg_zero]
            have h3 : ω u.1 f₂ = 0 := by
              rw [alt_skew ω hω, LinearMap.mem_ker.mp u.2.2, neg_zero]
            change ω u.1 y = 0
            rw [hy]
            simp only [map_sub, map_add, map_smul, h1, h2, h3, smul_zero, add_zero, sub_zero])⟩
          invFun := fun ⟨x, hx⟩ =>
            ⟨⟨x, ⟨LinearMap.mem_ker.mpr (by
                rw [alt_skew ω hω, LinearMap.mem_ker.mp hx, LinearMap.zero_apply, neg_zero]),
              LinearMap.mem_ker.mpr (by
                rw [alt_skew ω hω, LinearMap.mem_ker.mp hx, LinearMap.zero_apply, neg_zero])⟩⟩,
              LinearMap.mem_ker.mpr (LinearMap.ext fun y => by
                change ω x y.1 = 0; rw [LinearMap.mem_ker.mp hx]; rfl)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let proj2 : L →ₗ[K] (K × K) := (ω e₁).prod (ω f₂)
      have hproj2_ker : LinearMap.ker proj2 = U := by
        ext x; simp [proj2, U, LinearMap.mem_ker]
      have hproj2_surj : Function.Surjective proj2 := fun ⟨a, b⟩ => by
        refine ⟨(-b) • e₁ + a • f₂, Prod.ext ?_ ?_⟩
        · change ω e₁ ((-b) • e₁ + a • f₂) = a
          simp [map_add, map_smul, hω e₁, h12]
        · change ω f₂ ((-b) • e₁ + a • f₂) = b
          simp [map_add, map_smul, hω f₂, h21]
      have hdimU : Module.finrank K U + 2 = Module.finrank K L := by
        have h1 := Submodule.finrank_quotient_add_finrank U
        have h2 : Module.finrank K (L ⧸ U) = 2 := by
          rw [← hproj2_ker, LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange proj2),
            LinearMap.range_eq_top.mpr hproj2_surj, finrank_top, Module.finrank_prod,
            Module.finrank_self]
        omega
      have hevenU := ih (Module.finrank K U) (by omega) rfl ωU hωU
      have hrk : Module.finrank K (LinearMap.range ω) =
          Module.finrank K (LinearMap.range ωU) + 2 := by
        have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker ω)
        rw [LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange ω)] at h1
        have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.ker ωU)
        rw [LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange ωU)] at h2
        have h3 := LinearEquiv.finrank_eq hker_iso
        omega
      rw [hrk]
      exact hevenU.add ⟨1, rfl⟩

theorem alt_rank_two_of_eq_two {K L : Type*} [Field K]
    [AddCommGroup L] [Module K L] [Module.Finite K L]
    (ω : L →ₗ[K] L →ₗ[K] K) (hω : ∀ x, ω x x = 0)
    (hrk : Module.finrank K (LinearMap.range ω) = 2) :
    ∃ a b : L →ₗ[K] K,
      (∀ c₁ c₂ : K, c₁ • a + c₂ • b = 0 → c₁ = 0 ∧ c₂ = 0) ∧
      ∀ x y : L, ω x y = a x * b y - a y * b x := by
  have hne0 : ω ≠ 0 := fun h => by rw [h, LinearMap.range_zero, finrank_bot] at hrk; omega
  obtain ⟨e₁, e₂, hne⟩ : ∃ e₁ e₂ : L, ω e₁ e₂ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne0 (LinearMap.ext fun x => LinearMap.ext fun y => hall x y)
  let f₂ := (ω e₁ e₂)⁻¹ • e₂
  have h12 : ω e₁ f₂ = 1 := by simp [f₂, inv_mul_cancel₀ hne]
  have h21 : ω f₂ e₁ = -1 := by rw [alt_skew ω hω, h12]
  let U : Submodule K L := LinearMap.ker (ω e₁) ⊓ LinearMap.ker (ω f₂)
  have hdecomp : ∀ x : L, x - ω x f₂ • e₁ + ω x e₁ • f₂ ∈ U := fun x => by
    refine ⟨LinearMap.mem_ker.mpr ?_, LinearMap.mem_ker.mpr ?_⟩
    · simp [map_add, map_sub, map_smul, hω e₁, h12, alt_skew ω hω e₁ x]
    · simp [map_add, map_smul, hω f₂, h21, alt_skew ω hω f₂ x]
  let proj2 : L →ₗ[K] (K × K) := (ω e₁).prod (ω f₂)
  have hproj2_ker : LinearMap.ker proj2 = U := by
    ext x; simp [proj2, U, LinearMap.mem_ker]
  have hproj2_surj : Function.Surjective proj2 := fun ⟨a, b⟩ =>
    ⟨(-b) • e₁ + a • f₂, Prod.ext (by simp [proj2, hω e₁, h12]) (by simp [proj2, hω f₂, h21])⟩
  have hdimU : Module.finrank K U + 2 = Module.finrank K L := by
    have h1 := Submodule.finrank_quotient_add_finrank U
    have h2 : Module.finrank K (L ⧸ U) = 2 := by
      rw [← hproj2_ker, LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange proj2),
        LinearMap.range_eq_top.mpr hproj2_surj, finrank_top, Module.finrank_prod,
        Module.finrank_self]
    omega
  have hle : LinearMap.ker ω ≤ U := fun x hx =>
    ⟨LinearMap.mem_ker.mpr (by rw [alt_skew ω hω, LinearMap.mem_ker.mp hx, LinearMap.zero_apply,
        neg_zero]),
     LinearMap.mem_ker.mpr (by rw [alt_skew ω hω, LinearMap.mem_ker.mp hx, LinearMap.zero_apply,
        neg_zero])⟩
  have hker_dim : Module.finrank K (LinearMap.ker ω) = Module.finrank K U := by
    have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker ω)
    rw [LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange ω), hrk] at h1
    omega
  have hU_eq : LinearMap.ker ω = U := Submodule.eq_of_le_of_finrank_eq hle hker_dim
  let a : L →ₗ[K] K := -(ω f₂)
  let b : L →ₗ[K] K := ω e₁
  refine ⟨a, b, fun c₁ c₂ hc => ?_, fun x y => ?_⟩
  · have h1 := LinearMap.congr_fun hc e₁
    have h2 := LinearMap.congr_fun hc f₂
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, a, b,
      LinearMap.neg_apply, h21, neg_neg, hω e₁, h12, hω f₂, neg_zero, smul_eq_mul, mul_one,
      mul_zero, add_zero, zero_add] at h1 h2
    exact ⟨h1, h2⟩
  · let ux := x - ω x f₂ • e₁ + ω x e₁ • f₂
    have hux : ux ∈ LinearMap.ker ω := hU_eq.symm ▸ hdecomp x
    have hx : x = ux + a x • e₁ + b x • f₂ := by
      have ha_eq : a x = ω x f₂ := by simp [a, alt_skew ω hω f₂ x]
      have hb_eq : b x = -ω x e₁ := by simp [b, alt_skew ω hω e₁ x]
      rw [ha_eq, hb_eq]; dsimp only [ux]; simp only [neg_smul]; abel
    conv_lhs => rw [hx]
    rw [map_add ω, map_add ω, map_smul ω, map_smul ω, LinearMap.add_apply,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      LinearMap.mem_ker.mp hux, LinearMap.zero_apply, zero_add]
    have hby : ω e₁ y = b y := rfl
    have hay : ω f₂ y = -a y := by simp [a]
    rw [hby, hay, smul_eq_mul, smul_eq_mul]
    ring

private theorem ternary_quad_zero_zmod2 (c01 c02 c12 : ZMod 2) :
    ∃ x y z : ZMod 2, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      1 * x * x + 1 * y * y + 1 * z * z + c01 * x * y + c02 * x * z + c12 * y * z = 0 := by
  fin_cases c01 <;> fin_cases c02 <;> fin_cases c12
  · exact ⟨1, 1, 0, Or.inl one_ne_zero, by decide⟩
  · exact ⟨1, 1, 0, Or.inl one_ne_zero, by decide⟩
  · exact ⟨1, 1, 0, Or.inl one_ne_zero, by decide⟩
  · exact ⟨1, 1, 0, Or.inl one_ne_zero, by decide⟩
  · exact ⟨1, 0, 1, Or.inl one_ne_zero, by decide⟩
  · exact ⟨1, 0, 1, Or.inl one_ne_zero, by decide⟩
  · exact ⟨0, 1, 1, Or.inr (Or.inl one_ne_zero), by decide⟩
  · exact ⟨1, 1, 1, Or.inl one_ne_zero, by decide⟩

/-- Every ternary homogeneous quadratic form over `ZMod p` has a nontrivial zero. -/
theorem exists_ternary_quad_zero {p : ℕ} [Fact p.Prime] (c00 c11 c22 c01 c02 c12 : ZMod p) :
    ∃ x y z : ZMod p, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      c00 * x * x + c11 * y * y + c22 * z * z + c01 * x * y + c02 * x * z + c12 * y * z = 0 := by
  by_cases h00 : c00 = 0
  · exact ⟨1, 0, 0, Or.inl one_ne_zero, by simp [h00]⟩
  by_cases h11 : c11 = 0
  · exact ⟨0, 1, 0, Or.inr (Or.inl one_ne_zero), by simp [h11]⟩
  by_cases h22 : c22 = 0
  · exact ⟨0, 0, 1, Or.inr (Or.inr one_ne_zero), by simp [h22]⟩
  by_cases hp2 : p = 2
  · subst hp2
    have h1 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := fun a ha => by
      fin_cases a
      · exact absurd rfl ha
      · rfl
    rw [h1 c00 h00, h1 c11 h11, h1 c22 h22]
    exact ternary_quad_zero_zmod2 c01 c02 c12
  · have hp : p.Prime := Fact.out
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h2
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
      have hle := Nat.le_of_dvd (by norm_num) hdvd
      have := hp.two_le; omega
    let A := c11 - c01 * c01 * (4 * c00)⁻¹
    let B := c12 - 2 * c01 * c02 * (4 * c00)⁻¹
    let C := c22 - c02 * c02 * (4 * c00)⁻¹
    have h4ne : (4 : ZMod p) ≠ 0 := by
      have h4 : (4 : ZMod p) = 2 * 2 := by norm_num
      rw [h4]; exact mul_ne_zero h2ne h2ne
    have h4c00 : 4 * c00 ≠ 0 := mul_ne_zero h4ne h00
    have h2c00 : 2 * c00 ≠ 0 := mul_ne_zero h2ne h00
    have hsq1 : ∀ u y z : ZMod p,
        let x := u - (c01 * y + c02 * z) * (2 * c00)⁻¹
        c00 * x * x + c11 * y * y + c22 * z * z + c01 * x * y + c02 * x * z + c12 * y * z =
        c00 * u * u + A * y * y + B * y * z + C * z * z := fun u y z => by
      dsimp only [A, B, C]
      field_simp [h2c00, h4c00, h2ne, h4ne, h00]
      ring
    by_cases hA : A = 0
    · refine ⟨-(c01 * (2 * c00)⁻¹), 1, 0, Or.inr (Or.inl one_ne_zero), ?_⟩
      have h := hsq1 0 1 0
      dsimp only at h
      linear_combination h + hA
    · let D := C - B * B * (4 * A)⁻¹
      have h4A : 4 * A ≠ 0 := mul_ne_zero h4ne hA
      have h2A : 2 * A ≠ 0 := mul_ne_zero h2ne hA
      have hsq2 : ∀ u v z : ZMod p,
          let y := v - B * z * (2 * A)⁻¹
          c00 * u * u + A * y * y + B * y * z + C * z * z =
          c00 * u * u + A * v * v + D * z * z := fun u v z => by
        dsimp only [D]
        field_simp [h2A, h4A, h2ne, h4ne, hA]
        ring
      let S1 : Finset (ZMod p) := Finset.univ.image fun u : ZMod p => c00 * u * u
      let S2 : Finset (ZMod p) := Finset.univ.image fun v : ZMod p => -(D + A * v * v)
      have hcard_sq : ∀ (a b : ZMod p), a ≠ 0 →
          p < 2 * (Finset.univ.image fun u : ZMod p => a * u * u + b).card := by
        intro a b ha
        let f : ZMod p → ZMod p := fun u => a * u * u + b
        have hfib : ∀ y : ZMod p, (Finset.univ.filter fun u => f u = y).card ≤ 2 := by
          intro y
          by_cases hex : ∃ u₀ : ZMod p, f u₀ = y
          · obtain ⟨u₀, hu₀⟩ := hex
            have hsub : Finset.univ.filter (fun u => f u = y) ⊆ {u₀, -u₀} := by
              intro u hu
              have hfu : a * u * u + b = a * u₀ * u₀ + b :=
                (Finset.mem_filter.mp hu).2.trans hu₀.symm
              have hdiff : a * ((u - u₀) * (u + u₀)) = 0 := by linear_combination hfu
              have h0' := (mul_eq_zero.mp hdiff).resolve_left ha
              rcases mul_eq_zero.mp h0' with h1 | h2
              · simp [sub_eq_zero.mp h1]
              · simp [eq_neg_of_add_eq_zero_left h2]
            exact (Finset.card_le_card hsub).trans Finset.card_le_two
          · push Not at hex
            have hemp : Finset.univ.filter (fun u => f u = y) = ∅ :=
              Finset.filter_eq_empty_iff.mpr fun u _ => hex u
            rw [hemp]; simp
        have hfib0 : (Finset.univ.filter fun u => f u = b).card = 1 := by
          have heq : Finset.univ.filter (fun u => f u = b) = {0} := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, f]
            constructor
            · intro h
              have h0' : a * (u * u) = 0 := by linear_combination h
              exact mul_self_eq_zero.mp ((mul_eq_zero.mp h0').resolve_left ha)
            · rintro rfl; simp
          rw [heq]; simp
        have hsum : p = ∑ y ∈ Finset.univ.image f,
            (Finset.univ.filter fun u => f u = y).card := by
          have h1 := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
            (t := Finset.univ.image f) (fun x _ => Finset.mem_image_of_mem f (Finset.mem_univ x))
          rwa [Finset.card_univ, ZMod.card] at h1
        have hb_mem : b ∈ Finset.univ.image f :=
          Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [f]⟩
        rw [← Finset.add_sum_erase _ _ hb_mem, hfib0] at hsum
        have hle_sum : ∑ y ∈ (Finset.univ.image f).erase b,
            (Finset.univ.filter fun u => f u = y).card ≤
            2 * ((Finset.univ.image f).card - 1) := by
          calc ∑ y ∈ (Finset.univ.image f).erase b,
                (Finset.univ.filter fun u => f u = y).card
              ≤ ∑ _y ∈ (Finset.univ.image f).erase b, 2 := Finset.sum_le_sum fun y _ => hfib y
            _ = ((Finset.univ.image f).erase b).card * 2 := by rw [Finset.sum_const, smul_eq_mul]
            _ = 2 * ((Finset.univ.image f).card - 1) := by
                rw [Finset.card_erase_of_mem hb_mem, mul_comm]
        have hpos_card : 1 ≤ (Finset.univ.image f).card := Finset.one_le_card.mpr ⟨b, hb_mem⟩
        have hsum' : p ≤ 1 + 2 * ((Finset.univ.image f).card - 1) := by
          calc p = 1 + ∑ y ∈ (Finset.univ.image f).erase b,
                (Finset.univ.filter fun u => f u = y).card := hsum
            _ ≤ 1 + 2 * ((Finset.univ.image f).card - 1) := Nat.add_le_add_left hle_sum 1
        change p < 2 * (Finset.univ.image f).card
        omega
      have hS1 : p < 2 * S1.card := by simpa [S1] using hcard_sq c00 0 h00
      have hS2 : p < 2 * S2.card := by
        have hS2_eq : S2 = Finset.univ.image fun v : ZMod p => (-A) * v * v + (-D) := by
          ext w; simp only [S2, Finset.mem_image, Finset.mem_univ, true_and]
          constructor <;> rintro ⟨v, rfl⟩ <;> exact ⟨v, by ring⟩
        rw [hS2_eq]
        exact hcard_sq (-A) (-D) (neg_ne_zero.mpr hA)
      have hinter : (S1 ∩ S2).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hdisj : Disjoint S1 S2 := Finset.disjoint_iff_inter_eq_empty.mpr hemp
        have hcard_u := Finset.card_union_of_disjoint hdisj
        have hle_p : (S1 ∪ S2).card ≤ p := by
          have := Finset.card_le_univ (S1 ∪ S2); rwa [ZMod.card] at this
        omega
      obtain ⟨w, hw⟩ := hinter
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).1
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
      have huv : c00 * u * u + A * v * v + D * 1 * 1 = 0 := by
        have h1 : c00 * u * u = -(D + A * v * v) := hu.trans hv.symm
        linear_combination h1
      let y := v - B * 1 * (2 * A)⁻¹
      let x := u - (c01 * y + c02 * 1) * (2 * c00)⁻¹
      refine ⟨x, y, 1, Or.inr (Or.inr one_ne_zero), ?_⟩
      rw [hsq1 u y 1, hsq2 u v 1]
      exact huv

/-- **Pfaffian zero lemma (4-dim `L`, 3-dim `P`):** every spanning alternating `β : L × L → P`
with `dim L = 4, dim P = 3` has a nonzero `χ ∈ P*` such that `χ ∘ β` has rank `2`. -/
theorem exists_rank_two_of_dim4_dim3 {p : ℕ} [Fact p.Prime] {L P : Type*}
    [AddCommGroup L] [Module (ZMod p) L] [Finite L]
    [AddCommGroup P] [Module (ZMod p) P] [Finite P]
    (β : L →ₗ[ZMod p] L →ₗ[ZMod p] P) (hβ : ∀ x, β x x = 0)
    (hspan : Submodule.span (ZMod p) {w : P | ∃ x y, β x y = w} = ⊤)
    (hL : Module.finrank (ZMod p) L = 4) (hP : Module.finrank (ZMod p) P = 3) :
    ∃ χ : P →ₗ[ZMod p] ZMod p, χ ≠ 0 ∧
      Module.finrank (ZMod p) (LinearMap.range
        ((LinearMap.llcomp (ZMod p) L P (ZMod p) χ).comp β)) = 2 := by
  let eL := (Module.finBasis (ZMod p) L).reindex (finCongr hL)
  let eP := (Module.finBasis (ZMod p) P).reindex (finCongr hP)
  let pull : (P →ₗ[ZMod p] ZMod p) →ₗ[ZMod p] (L →ₗ[ZMod p] L →ₗ[ZMod p] ZMod p) :=
    { toFun := fun χ => (LinearMap.llcomp (ZMod p) L P (ZMod p) χ).comp β
      map_add' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => rfl }
  have hpull_inj : Function.Injective pull := by
    rw [injective_iff_map_eq_zero]
    intro χ hχ
    refine LinearMap.ext fun w => ?_
    change χ w = 0
    have hw : w ∈ Submodule.span (ZMod p) {z : P | ∃ x y, β x y = z} := by rw [hspan]; trivial
    refine Submodule.span_induction ?_ (map_zero χ)
      (fun _ _ _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun c _ _ hx => by rw [map_smul, hx, smul_zero]) hw
    rintro _ ⟨x, y, rfl⟩
    exact congrArg (fun f => f x y) hχ
  let pf : (L →ₗ[ZMod p] L →ₗ[ZMod p] ZMod p) → ZMod p := fun ω =>
    ω (eL 0) (eL 1) * ω (eL 2) (eL 3) - ω (eL 0) (eL 2) * ω (eL 1) (eL 3) +
      ω (eL 0) (eL 3) * ω (eL 1) (eL 2)
  have hker_of_pf : ∀ ω : L →ₗ[ZMod p] L →ₗ[ZMod p] ZMod p, (∀ x, ω x x = 0) →
      pf ω = 0 → LinearMap.ker ω ≠ ⊥ := by
    intro ω hω hpf
    set a := ω (eL 0) (eL 1); set b := ω (eL 0) (eL 2); set c := ω (eL 0) (eL 3)
    set d := ω (eL 1) (eL 2); set e := ω (eL 1) (eL 3); set f := ω (eL 2) (eL 3)
    have hpf' : a * f - b * e + c * d = 0 := hpf
    have h10 : ω (eL 1) (eL 0) = -a := alt_skew ω hω (eL 0) (eL 1)
    have h20 : ω (eL 2) (eL 0) = -b := alt_skew ω hω (eL 0) (eL 2)
    have h30 : ω (eL 3) (eL 0) = -c := alt_skew ω hω (eL 0) (eL 3)
    have h21 : ω (eL 2) (eL 1) = -d := alt_skew ω hω (eL 1) (eL 2)
    have h31 : ω (eL 3) (eL 1) = -e := alt_skew ω hω (eL 1) (eL 3)
    have h32 : ω (eL 3) (eL 2) = -f := alt_skew ω hω (eL 2) (eL 3)
    have hv0_ker : f • eL 1 - e • eL 2 + d • eL 3 ∈ LinearMap.ker ω := by
      refine LinearMap.mem_ker.mpr (eL.ext fun i => ?_)
      change ω (f • eL 1 - e • eL 2 + d • eL 3) (eL i) = 0
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul]
      match i with
      | 0 => rw [h10, h20, h30]; linear_combination -hpf'
      | 1 => rw [hω (eL 1), h21, h31]; ring
      | 2 => rw [hω (eL 2), h32]; change f * d - e * 0 + d * -f = 0; ring
      | 3 => rw [hω (eL 3)]; change f * e - e * f + d * 0 = 0; ring
    have hv1_ker : (-f) • eL 0 + c • eL 2 - b • eL 3 ∈ LinearMap.ker ω := by
      refine LinearMap.mem_ker.mpr (eL.ext fun i => ?_)
      change ω ((-f) • eL 0 + c • eL 2 - b • eL 3) (eL i) = 0
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul]
      match i with
      | 0 => rw [hω (eL 0), h20, h30]; ring
      | 1 => rw [h21, h31]; change -f * a + c * -d - b * -e = 0; linear_combination -hpf'
      | 2 => rw [hω (eL 2), h32]; change -f * b + c * 0 - b * -f = 0; ring
      | 3 => rw [hω (eL 3)]; change -f * c + c * f - b * 0 = 0; ring
    have hv2_ker : e • eL 0 - c • eL 1 + a • eL 3 ∈ LinearMap.ker ω := by
      refine LinearMap.mem_ker.mpr (eL.ext fun i => ?_)
      change ω (e • eL 0 - c • eL 1 + a • eL 3) (eL i) = 0
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul]
      match i with
      | 0 => rw [hω (eL 0), h10, h30]; ring
      | 1 => rw [hω (eL 1), h31]; change e * a - c * 0 + a * -e = 0; ring
      | 2 => rw [h32]; change e * b - c * d + a * -f = 0; linear_combination -hpf'
      | 3 => rw [hω (eL 3)]; change e * c - c * e + a * 0 = 0; ring
    intro hbot
    have h0 := (Submodule.mem_bot _).mp (hbot ▸ hv0_ker)
    have h1 := (Submodule.mem_bot _).mp (hbot ▸ hv1_ker)
    have h2 := (Submodule.mem_bot _).mp (hbot ▸ hv2_ker)
    have hf0 : f = 0 := by have := congrArg (eL.coord 1) h0; simp at this; exact this
    have he0 : e = 0 := by have := congrArg (eL.coord 2) h0; simp at this; exact this
    have hd0 : d = 0 := by have := congrArg (eL.coord 3) h0; simp at this; exact this
    have hc0 : c = 0 := by have := congrArg (eL.coord 2) h1; simp at this; exact this
    have hb0 : b = 0 := by have := congrArg (eL.coord 3) h1; simp at this; exact this
    have ha0 : a = 0 := by have := congrArg (eL.coord 3) h2; simp at this; exact this
    have hω0 : ω = 0 := by
      refine eL.ext fun i => eL.ext fun j => ?_
      change ω (eL i) (eL j) = 0
      match i, j with
      | 0, 0 => exact hω (eL 0)
      | 0, 1 => exact ha0
      | 0, 2 => exact hb0
      | 0, 3 => exact hc0
      | 1, 0 => rw [h10, ha0, neg_zero]
      | 1, 1 => exact hω (eL 1)
      | 1, 2 => exact hd0
      | 1, 3 => exact he0
      | 2, 0 => rw [h20, hb0, neg_zero]
      | 2, 1 => rw [h21, hd0, neg_zero]
      | 2, 2 => exact hω (eL 2)
      | 2, 3 => exact hf0
      | 3, 0 => rw [h30, hc0, neg_zero]
      | 3, 1 => rw [h31, he0, neg_zero]
      | 3, 2 => rw [h32, hf0, neg_zero]
      | 3, 3 => exact hω (eL 3)
    have htop : LinearMap.ker ω = ⊤ := by rw [hω0]; simp
    have hdim0 : Module.finrank (ZMod p) L = 0 := by
      rw [← finrank_top (R := ZMod p), ← htop, hbot, finrank_bot]
    omega
  let ω₀ := pull (eP.coord 0); let ω₁ := pull (eP.coord 1); let ω₂ := pull (eP.coord 2)
  let pairPf : (L →ₗ[ZMod p] L →ₗ[ZMod p] ZMod p) → (L →ₗ[ZMod p] L →ₗ[ZMod p] ZMod p) → ZMod p :=
    fun X Y =>
      X (eL 0) (eL 1) * Y (eL 2) (eL 3) + Y (eL 0) (eL 1) * X (eL 2) (eL 3) -
      X (eL 0) (eL 2) * Y (eL 1) (eL 3) - Y (eL 0) (eL 2) * X (eL 1) (eL 3) +
      X (eL 0) (eL 3) * Y (eL 1) (eL 2) + Y (eL 0) (eL 3) * X (eL 1) (eL 2)
  obtain ⟨x, y, z, hne, hQ0⟩ :=
    exists_ternary_quad_zero (pf ω₀) (pf ω₁) (pf ω₂)
      (pairPf ω₀ ω₁) (pairPf ω₀ ω₂) (pairPf ω₁ ω₂)
  let χ : P →ₗ[ZMod p] ZMod p := x • eP.coord 0 + y • eP.coord 1 + z • eP.coord 2
  have hχ_ne : χ ≠ 0 := by
    intro h0
    rcases hne with hx | hy | hz
    · exact hx (by have := LinearMap.congr_fun h0 (eP 0); simpa [χ] using this)
    · exact hy (by have := LinearMap.congr_fun h0 (eP 1); simpa [χ] using this)
    · exact hz (by have := LinearMap.congr_fun h0 (eP 2); simpa [χ] using this)
  have hpf_χ : pf (pull χ) = 0 := by
    have hpull_eq : pull χ = x • ω₀ + y • ω₁ + z • ω₂ := by
      simp [χ, ω₀, ω₁, ω₂, map_add, map_smul]
    rw [hpull_eq]
    dsimp only [pf, pairPf] at hQ0 ⊢
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    set a0 := ω₀ (eL 0) (eL 1); set b0 := ω₀ (eL 0) (eL 2); set c0 := ω₀ (eL 0) (eL 3)
    set d0 := ω₀ (eL 1) (eL 2); set e0 := ω₀ (eL 1) (eL 3); set f0 := ω₀ (eL 2) (eL 3)
    set a1 := ω₁ (eL 0) (eL 1); set b1 := ω₁ (eL 0) (eL 2); set c1 := ω₁ (eL 0) (eL 3)
    set d1 := ω₁ (eL 1) (eL 2); set e1 := ω₁ (eL 1) (eL 3); set f1 := ω₁ (eL 2) (eL 3)
    set a2 := ω₂ (eL 0) (eL 1); set b2 := ω₂ (eL 0) (eL 2); set c2 := ω₂ (eL 0) (eL 3)
    set d2 := ω₂ (eL 1) (eL 2); set e2 := ω₂ (eL 1) (eL 3); set f2 := ω₂ (eL 2) (eL 3)
    linear_combination hQ0
  have hω_alt : ∀ u, pull χ u u = 0 := fun u => by simp [pull, hβ]
  have hker_ne : LinearMap.ker (pull χ) ≠ ⊥ := hker_of_pf (pull χ) hω_alt hpf_χ
  have hω_ne : pull χ ≠ 0 := fun h0 => hχ_ne (hpull_inj (by rw [h0, map_zero]))
  have hrk_pos : 0 < Module.finrank (ZMod p) (LinearMap.range (pull χ)) := by
    by_contra h0; push Not at h0
    have hbot : LinearMap.range (pull χ) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    apply hω_ne; refine LinearMap.ext fun u => ?_
    have hm : pull χ u ∈ (⊥ : Submodule (ZMod p) _) := hbot ▸ LinearMap.mem_range_self _ u
    exact (Submodule.mem_bot _).mp hm
  have hrk_lt : Module.finrank (ZMod p) (LinearMap.range (pull χ)) < 4 := by
    have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker (pull χ))
    rw [LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange (pull χ)), hL] at h1
    have hkp : 0 < Module.finrank (ZMod p) (LinearMap.ker (pull χ)) := by
      by_contra h0; push Not at h0
      exact hker_ne (Submodule.finrank_eq_zero.mp (by omega))
    omega
  obtain ⟨k, hk⟩ := alt_even_rank 4 hL (pull χ) hω_alt
  refine ⟨χ, hχ_ne, ?_⟩
  change Module.finrank (ZMod p) (LinearMap.range (pull χ)) = 2
  omega

/-! ### 2. Pullback forms, annihilator bounds, and no-rank-2 averaging -/

/-! ### Shared `ρ(y)` / `d(S)` duality and no-rank-2 bounds -/

/-- Dual pullback `χ ↦ χ ∘ β` into bilinear forms on `L`, alternating if `β` is alternating. -/
@[expose] def pullForm {p : ℕ} [Fact p.Prime] {L P : Type*}
    [AddCommGroup L] [Module (ZMod p) L] [AddCommGroup P] [Module (ZMod p) P]
    (β : L →ₗ[ZMod p] L →ₗ[ZMod p] P) :
    (P →ₗ[ZMod p] ZMod p) →ₗ[ZMod p] (L →ₗ[ZMod p] L →ₗ[ZMod p] ZMod p) where
  toFun χ := (LinearMap.llcomp (ZMod p) L P (ZMod p) χ).comp β
  map_add' _ _ := LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => LinearMap.ext fun _ => rfl

theorem pullForm_injective {p : ℕ} [Fact p.Prime] {L P : Type*}
    [AddCommGroup L] [Module (ZMod p) L] [AddCommGroup P] [Module (ZMod p) P]
    (β : L →ₗ[ZMod p] L →ₗ[ZMod p] P)
    (hspan : Submodule.span (ZMod p) {w : P | ∃ x y, β x y = w} = ⊤) :
    Function.Injective (pullForm β) := by
  rw [injective_iff_map_eq_zero]
  intro χ hχ
  refine LinearMap.ext fun w => ?_
  change χ w = 0
  have hw : w ∈ Submodule.span (ZMod p) {z : P | ∃ x y, β x y = z} := by rw [hspan]; trivial
  refine Submodule.span_induction ?_ (map_zero χ)
    (fun _ _ _ _ hx hy => by rw [map_add, hx, hy, add_zero])
    (fun c _ _ hx => by rw [map_smul, hx, smul_zero]) hw
  rintro _ ⟨x, y, rfl⟩
  exact congrArg (fun f => f x y) hχ

/-- `dim (V →ₗ[K] K) = dim V` for a finite-dimensional vector space `V`. -/
theorem finrank_dual_eq {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] :
    Module.finrank K (V →ₗ[K] K) = Module.finrank K V := by
  let b := Module.finBasis K V
  let e : (V →ₗ[K] K) ≃ₗ[K] (Fin (Module.finrank K V) → K) :=
    { toFun := fun f i => f (b i)
      invFun := fun g => b.constr K g
      left_inv := fun f => b.ext fun i => by simp
      right_inv := fun g => funext fun i => by simp
      map_add' := fun _ _ => funext fun _ => rfl
      map_smul' := fun _ _ => funext fun _ => rfl }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, Module.finrank_self, smul_eq_mul, mul_one]

/-- `Nat.card V = p ^ finrank (ZMod p) V` for a finite `𝔽_p`-vector space `V`. -/
theorem natCard_eq_pow_finrank {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V] :
    Nat.card V = p ^ Module.finrank (ZMod p) V := by
  let e := (Module.finBasis (ZMod p) V).equivFun.toEquiv
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `(Finset.univ : Finset V).card = p ^ finrank (ZMod p) V`. -/
theorem card_univ_eq_pow_finrank {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Fintype V] :
    (Finset.univ : Finset V).card = p ^ Module.finrank (ZMod p) V := by
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, natCard_eq_pow_finrank (p := p)]

/-- For any subspace `R ≤ P`, `dim R + dim {χ : P* | ∀ w ∈ R, χ w = 0} = dim P`. -/
theorem finrank_add_ann_eq {K P : Type*} [Field K]
    [AddCommGroup P] [Module K P] [Module.Finite K P] (R : Submodule K P) :
    Module.finrank K R +
      Module.finrank K (LinearMap.ker (LinearMap.lcomp K K R.subtype)) =
    Module.finrank K P := by
  let res : (P →ₗ[K] K) →ₗ[K] (R →ₗ[K] K) := LinearMap.lcomp K K R.subtype
  have hsurj : Function.Surjective res := by
    obtain ⟨g, hg⟩ := R.subtype.exists_leftInverse_of_injective R.ker_subtype
    intro f
    refine ⟨f.comp g, LinearMap.ext fun r => ?_⟩
    change f ((g.comp R.subtype) r) = f r
    rw [hg]; rfl
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker res)
  rw [LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange res),
    LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_dual_eq, finrank_dual_eq] at h1
  exact h1

/-- `ρ(y) = dim (range (χ ↦ (pullForm β χ) y))`. -/
theorem rho_eq_finrank_eval_pull {p : ℕ} [Fact p.Prime] {L P : Type*}
    [AddCommGroup L] [Module (ZMod p) L] [Module.Finite (ZMod p) L]
    [AddCommGroup P] [Module (ZMod p) P] [Module.Finite (ZMod p) P]
    (β : L →ₗ[ZMod p] L →ₗ[ZMod p] P) (y : L) :
    Module.finrank (ZMod p) (LinearMap.range (β y)) =
      Module.finrank (ZMod p) (LinearMap.range
        (LinearMap.flip (pullForm β) y :
          (P →ₗ[ZMod p] ZMod p) →ₗ[ZMod p] (L →ₗ[ZMod p] ZMod p))) := by
  let ev : (P →ₗ[ZMod p] ZMod p) →ₗ[ZMod p] (L →ₗ[ZMod p] ZMod p) := LinearMap.flip (pullForm β) y
  have hker : LinearMap.ker ev =
      LinearMap.ker (LinearMap.lcomp (ZMod p) (ZMod p) (LinearMap.range (β y)).subtype) := by
    ext χ
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, ev, LinearMap.flip_apply, pullForm,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearMap.llcomp_apply,
      LinearMap.zero_apply, LinearMap.lcomp_apply, Submodule.coe_subtype]
    constructor
    · rintro h ⟨_, ⟨z, rfl⟩⟩; exact h z
    · intro h z; exact h ⟨β y z, LinearMap.mem_range_self (β y) z⟩
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker ev)
  rw [LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange ev), hker, finrank_dual_eq] at h1
  have h2 := finrank_add_ann_eq (LinearMap.range (β y))
  dsimp only [ev] at h1
  omega

/-- If `k` linearly independent `χ : Fin k → P*` vanish on `β(S, S)`, then `d(S) + k ≤ dim P`. -/
theorem d_add_le_of_indep_ann {p : ℕ} [Fact p.Prime] {L P : Type*}
    [AddCommGroup L] [Module (ZMod p) L] [AddCommGroup P] [Module (ZMod p) P]
    [Module.Finite (ZMod p) P]
    (β : L →ₗ[ZMod p] L →ₗ[ZMod p] P) (S : Submodule (ZMod p) L)
    {k : ℕ} (χ : Fin k → P →ₗ[ZMod p] ZMod p)
    (hind : LinearIndependent (ZMod p) χ)
    (hann : ∀ i, ∀ u ∈ S, ∀ v ∈ S, χ i (β u v) = 0) :
    Module.finrank (ZMod p)
      (Submodule.span (ZMod p) {w : P | ∃ u ∈ S, ∃ v ∈ S, β u v = w}) + k ≤
    Module.finrank (ZMod p) P := by
  let R := Submodule.span (ZMod p) {w : P | ∃ u ∈ S, ∃ v ∈ S, β u v = w}
  have h2 := finrank_add_ann_eq R
  let ann := LinearMap.ker (LinearMap.lcomp (ZMod p) (ZMod p) R.subtype)
  have hmem : ∀ i, χ i ∈ ann := fun i => by
    refine LinearMap.mem_ker.mpr (LinearMap.ext fun ⟨w, hw⟩ => ?_)
    change χ i w = 0
    refine Submodule.span_induction ?_ (map_zero (χ i))
      (fun _ _ _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun c _ _ hx => by rw [map_smul, hx, smul_zero]) hw
    rintro _ ⟨u, hu, v, hv, rfl⟩
    exact hann i u hu v hv
  have hle : Submodule.span (ZMod p) (Set.range χ) ≤ ann := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hmem i
  have hdim_span : Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range χ)) = k := by
    rw [finrank_span_eq_card hind, Fintype.card_fin]
  have hle_dim := Submodule.finrank_mono hle
  rw [hdim_span] at hle_dim
  dsimp only [ann, R] at hle_dim h2
  omega

/-- Every nonzero vector `y` admits a complementary hyperplane `S` (`IsCompl (span {y}) S`). -/
theorem exists_compl_hyperplane {K L : Type*} [Field K] [AddCommGroup L] [Module K L] (y : L) :
    ∃ S : Submodule K L, IsCompl (K ∙ y) S :=
  Submodule.exists_isCompl (K ∙ y)

/-- `ker α` is complementary to `span {y}` whenever `α y ≠ 0`. -/
theorem isCompl_ker_of_ne_zero {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (α : L →ₗ[K] K) {y : L} (hy : α y ≠ 0) : IsCompl (K ∙ y) (LinearMap.ker α) := by
  constructor
  · rw [Submodule.disjoint_def]
    rintro x hx1 hx2
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx1
    have h0 : c * α y = 0 := by simpa [map_smul, smul_eq_mul] using LinearMap.mem_ker.mp hx2
    rw [(mul_eq_zero.mp h0).resolve_right hy, zero_smul]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    let c := α x * (α y)⁻¹
    have hker : x - c • y ∈ LinearMap.ker α := by
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hy,
        mul_one, sub_self]
    have hx : x = c • y + (x - c • y) := by abel
    rw [hx]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self y)) hker

/-- For `t = 3`, `s ≥ 5`, `m ≥ 3`, if every nonzero `χ ∈ P*` has `rank(χ ∘ β) ≥ 4`,
then `∃ wt, (∀ y, validWeight β m (wt y) y) ∧ p ^ (s + 7) ≤ ∑ y, wt y`. -/
theorem avg_three_forms_no_rank2 {p : ℕ} [Fact p.Prime] {L P : Type*}
    [AddCommGroup L] [Module (ZMod p) L] [Finite L]
    [AddCommGroup P] [Module (ZMod p) P] [Finite P]
    (β : L →ₗ[ZMod p] L →ₗ[ZMod p] P)
    (hL : 5 ≤ Module.finrank (ZMod p) L) (hP : Module.finrank (ZMod p) P = 3)
    {m : ℕ} (hm : 3 ≤ m)
    (hno2 : ∀ χ : P →ₗ[ZMod p] ZMod p, χ ≠ 0 →
      4 ≤ Module.finrank (ZMod p) (LinearMap.range (pullForm β χ))) :
    ∃ wt : L → ℕ, (∀ y, validWeight β m (wt y) y) ∧
      letI := Fintype.ofFinite L
      p ^ (Module.finrank (ZMod p) L + 7) ≤ ∑ y : L, wt y := by
  classical
  let : Fintype L := Fintype.ofFinite L
  let : Fintype P := Fintype.ofFinite P
  have hp : p.Prime := Fact.out
  set s := Module.finrank (ZMod p) L
  let eP := (Module.finBasis (ZMod p) P).reindex (finCongr hP)
  -- Enumerate representatives of the `p² + p + 1` projective lines in `P* \ {0}`:
  -- `(1, a, b)` (`p²`), `(0, 1, c)` (`p`), `(0, 0, 1)` (`1`).
  let mkχ : ZMod p × ZMod p × ZMod p → P →ₗ[ZMod p] ZMod p := fun v =>
    v.1 • eP.coord 0 + v.2.1 • eP.coord 1 + v.2.2 • eP.coord 2
  let reps : Finset (ZMod p × ZMod p × ZMod p) :=
    (Finset.univ.image fun ab : ZMod p × ZMod p => ((1 : ZMod p), ab.1, ab.2)) ∪
    (Finset.univ.image fun c : ZMod p => ((0 : ZMod p), (1 : ZMod p), c)) ∪
    {((0 : ZMod p), (0 : ZMod p), (1 : ZMod p))}
  have hreps_card : reps.card ≤ p ^ 2 + p + 1 := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (by simp))
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact Finset.card_image_le.trans (by simp [sq])
    · exact Finset.card_image_le.trans (by simp)
  have hreps_ne : ∀ v ∈ reps, mkχ v ≠ 0 := by
    intro v hv h0
    simp only [reps, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hv
    rcases hv with (⟨⟨a, b⟩, rfl⟩ | ⟨c, rfl⟩) | rfl
    · have := LinearMap.congr_fun h0 (eP 0); simp [mkχ] at this
    · have := LinearMap.congr_fun h0 (eP 1); simp [mkχ] at this
    · have := LinearMap.congr_fun h0 (eP 2); simp [mkχ] at this
  have hker_le : ∀ v ∈ reps,
      (Finset.univ.filter fun y : L => pullForm β (mkχ v) y = 0).card ≤ p ^ (s - 4) := by
    intro v hv
    have hrk := hno2 (mkχ v) (hreps_ne v hv)
    have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker (pullForm β (mkχ v)))
    rw [LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange (pullForm β (mkχ v)))] at h1
    have hkd : Module.finrank (ZMod p) (LinearMap.ker (pullForm β (mkχ v))) ≤ s - 4 := by omega
    have hcard_ker : (Finset.univ.filter fun y : L => pullForm β (mkχ v) y = 0).card =
        Nat.card (LinearMap.ker (pullForm β (mkχ v))) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rfl
    rw [hcard_ker, natCard_eq_pow_finrank (p := p)]
    exact Nat.pow_le_pow_right hp.pos hkd
  let bad : Finset L :=
    reps.biUnion fun v => Finset.univ.filter fun y : L => pullForm β (mkχ v) y = 0
  have hbad_card : bad.card ≤ (p ^ 2 + p + 1) * p ^ (s - 4) := by
    calc bad.card
        ≤ ∑ v ∈ reps, (Finset.univ.filter fun y : L => pullForm β (mkχ v) y = 0).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ reps, p ^ (s - 4) := Finset.sum_le_sum hker_le
      _ = reps.card * p ^ (s - 4) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (p ^ 2 + p + 1) * p ^ (s - 4) := Nat.mul_le_mul_right _ hreps_card
  have hgood_rho : ∀ y : L, y ∉ bad →
      y ≠ 0 ∧ Module.finrank (ZMod p) (LinearMap.range (β y)) = 3 := by
    intro y hy
    have hy0 : y ≠ 0 := by
      rintro rfl
      apply hy
      refine Finset.mem_biUnion.mpr ⟨(0, 0, 1), ?_, ?_⟩
      · simp [reps]
      · simp
    refine ⟨hy0, ?_⟩
    rw [rho_eq_finrank_eval_pull]
    let ev : (P →ₗ[ZMod p] ZMod p) →ₗ[ZMod p] (L →ₗ[ZMod p] ZMod p) := LinearMap.flip (pullForm β) y
    have hker_bot : LinearMap.ker ev = ⊥ := by
      rw [eq_bot_iff]; intro χ hχ
      by_contra hχ_ne
      have hχ0 : pullForm β χ y = 0 := LinearMap.mem_ker.mp hχ
      -- Normalize `(χ (eP 0), χ (eP 1), χ (eP 2))` into `reps`.
      let a := χ (eP 0); let b := χ (eP 1); let c := χ (eP 2)
      have hχ_eq : χ = mkχ (a, b, c) := eP.ext fun i => by
        match i with
        | 0 => simp [mkχ, a]
        | 1 => simp [mkχ, b]
        | 2 => simp [mkχ, c]
      have hrep_hit : ∃ v ∈ reps, ∃ u : ZMod p, u ≠ 0 ∧ mkχ v = u • χ := by
        by_cases ha : a ≠ 0
        · refine ⟨(1, a⁻¹ * b, a⁻¹ * c), ?_, a⁻¹, inv_ne_zero ha, ?_⟩
          · simp [reps]
          · rw [hχ_eq]; ext w; simp [mkχ, smul_add, smul_smul, inv_mul_cancel₀ ha]
        · push Not at ha
          by_cases hb : b ≠ 0
          · refine ⟨(0, 1, b⁻¹ * c), ?_, b⁻¹, inv_ne_zero hb, ?_⟩
            · simp [reps]
            · rw [hχ_eq, ha]; ext w; simp [mkχ, smul_add, smul_smul, inv_mul_cancel₀ hb]
          · push Not at hb
            have hc : c ≠ 0 := fun hc0 => hχ_ne (by rw [hχ_eq, ha, hb, hc0]; simp [mkχ])
            refine ⟨(0, 0, 1), ?_, c⁻¹, inv_ne_zero hc, ?_⟩
            · simp [reps]
            · rw [hχ_eq, ha, hb]; ext w; simp [mkχ, smul_smul, inv_mul_cancel₀ hc]
      obtain ⟨v, hv, u, _, hv_eq⟩ := hrep_hit
      apply hy
      refine Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [hv_eq, map_smul, LinearMap.smul_apply, hχ0, smul_zero]
    have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker ev)
    rw [LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange ev), hker_bot, finrank_bot,
      add_zero] at h1
    have hdual : Module.finrank (ZMod p) (P →ₗ[ZMod p] ZMod p) = 3 := by
      let e : (P →ₗ[ZMod p] ZMod p) ≃ₗ[ZMod p] (Fin 3 → ZMod p) :=
        { toFun := fun f i => f (eP i)
          invFun := fun g => eP.constr (ZMod p) g
          left_inv := fun f => eP.ext fun i => by simp
          right_inv := fun g => funext fun i => by simp
          map_add' := fun _ _ => funext fun _ => rfl
          map_smul' := fun _ _ => funext fun _ => rfl }
      rw [LinearEquiv.finrank_eq e, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, Module.finrank_self, smul_eq_mul, mul_one]
    exact h1.trans hdual
  let wt : L → ℕ := fun y => if y ∈ bad then 0 else p ^ (s + 3)
  refine ⟨wt, fun y => ?_, ?_⟩
  · by_cases hy : y ∈ bad
    · left; simp [wt, hy]
    · right
      obtain ⟨hy0, hrho⟩ := hgood_rho y hy
      obtain ⟨S, hS⟩ := exists_compl_hyperplane (K := ZMod p) y
      refine ⟨hy0, S, hS, Or.inl ⟨by rw [hrho, hP], ?_⟩⟩
      simp only [wt, hy, ite_false]
      have hd_le : Module.finrank (ZMod p)
          (Submodule.span (ZMod p) {w : P | ∃ u ∈ S, ∃ v ∈ S, β u v = w}) ≤ 3 :=
        (Submodule.finrank_le _).trans (le_of_eq hP)
      exact Nat.pow_le_pow_right hp.pos (by omega)
  · have hgood_card : p ^ (s - 1) ≤ (Finset.univ \ bad).card := by
      have hcardL : (Finset.univ : Finset L).card = p ^ s :=
        card_univ_eq_pow_finrank (p := p)
      have hsdiff : (Finset.univ \ bad).card = p ^ s - bad.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, hcardL]
      rw [hsdiff]
      have hpow4 : p ^ 3 + (p ^ 2 + p + 1) ≤ p ^ 4 := by
        have hp2 := hp.two_le
        zify
        have h1 : (0 : ℤ) ≤ (p : ℤ) - 2 := by omega
        have h2 : (0 : ℤ) ≤ (p : ℤ) ^ 3 + (p : ℤ) ^ 2 + (p : ℤ) + 1 := by positivity
        nlinarith [mul_nonneg h1 h2]
      have hmul : p ^ (s - 1) + (p ^ 2 + p + 1) * p ^ (s - 4) ≤ p ^ s := by
        calc p ^ (s - 1) + (p ^ 2 + p + 1) * p ^ (s - 4)
            = p ^ 3 * p ^ (s - 4) + (p ^ 2 + p + 1) * p ^ (s - 4) := by
              rw [← pow_add, show 3 + (s - 4) = s - 1 by omega]
          _ = (p ^ 3 + (p ^ 2 + p + 1)) * p ^ (s - 4) := by ring
          _ ≤ p ^ 4 * p ^ (s - 4) := Nat.mul_le_mul_right _ hpow4
          _ = p ^ s := by rw [← pow_add, show 4 + (s - 4) = s by omega]
      omega
    have hsum : (Finset.univ \ bad).card * p ^ (s + 3) ≤ ∑ y : L, wt y := by
      calc (Finset.univ \ bad).card * p ^ (s + 3)
          = ∑ _y ∈ Finset.univ \ bad, p ^ (s + 3) := by rw [Finset.sum_const, smul_eq_mul]
        _ = ∑ y ∈ Finset.univ \ bad, wt y := Finset.sum_congr rfl fun y hy => by
            simp [wt, (Finset.mem_sdiff.mp hy).2]
        _ ≤ ∑ y : L, wt y := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    calc p ^ (s + 7)
        ≤ p ^ (s - 1) * p ^ (s + 3) := by
          rw [← pow_add]; exact Nat.pow_le_pow_right hp.pos (by omega)
      _ ≤ (Finset.univ \ bad).card * p ^ (s + 3) := Nat.mul_le_mul_right _ hgood_card
      _ ≤ ∑ y : L, wt y := hsum

/-- For `t = 4`, `s = 5`, `m ≥ 4`, if every nonzero `χ ∈ P*` has `rank(χ ∘ β) ≥ 4`,
then `∃ wt, (∀ y, validWeight β m (wt y) y) ∧ p ^ 12 ≤ ∑ y, wt y`. -/
theorem avg_four_forms_no_rank2 {p : ℕ} [Fact p.Prime] {L P : Type*}
    [AddCommGroup L] [Module (ZMod p) L] [Finite L]
    [AddCommGroup P] [Module (ZMod p) P] [Finite P]
    (β : L →ₗ[ZMod p] L →ₗ[ZMod p] P)
    (hL : Module.finrank (ZMod p) L = 5) (hP : Module.finrank (ZMod p) P = 4)
    {m : ℕ} (hm : 4 ≤ m)
    (hno2 : ∀ χ : P →ₗ[ZMod p] ZMod p, χ ≠ 0 →
      4 ≤ Module.finrank (ZMod p) (LinearMap.range (pullForm β χ))) :
    ∃ wt : L → ℕ, (∀ y, validWeight β m (wt y) y) ∧
      letI := Fintype.ofFinite L
      p ^ (5 + 7) ≤ ∑ y : L, wt y := by
  classical
  let : Fintype L := Fintype.ofFinite L
  let : Fintype P := Fintype.ofFinite P
  have hp : p.Prime := Fact.out
  let eP := (Module.finBasis (ZMod p) P).reindex (finCongr hP)
  let mkχ : ZMod p × ZMod p × ZMod p × ZMod p → P →ₗ[ZMod p] ZMod p := fun v =>
    v.1 • eP.coord 0 + v.2.1 • eP.coord 1 + v.2.2.1 • eP.coord 2 + v.2.2.2 • eP.coord 3
  let reps : Finset (ZMod p × ZMod p × ZMod p × ZMod p) :=
    (Finset.univ.image fun v : ZMod p × ZMod p × ZMod p => (1, v.1, v.2.1, v.2.2)) ∪
    (Finset.univ.image fun v : ZMod p × ZMod p => (0, 1, v.1, v.2)) ∪
    (Finset.univ.image fun c : ZMod p => (0, 0, 1, c)) ∪
    {(0, 0, 0, 1)}
  have hreps_card : reps.card ≤ p ^ 3 + p ^ 2 + p + 1 := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (by simp))
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
      · exact Finset.card_image_le.trans (by simp [pow_succ]; ring_nf; exact le_rfl)
      · exact Finset.card_image_le.trans (by simp [sq])
    · exact Finset.card_image_le.trans (by simp)
  have hreps_ne : ∀ v ∈ reps, mkχ v ≠ 0 := by
    intro v hv h0
    simp only [reps, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hv
    rcases hv with ((⟨⟨a, b, c⟩, rfl⟩ | ⟨⟨a, b⟩, rfl⟩) | ⟨c, rfl⟩) | rfl
    · have := LinearMap.congr_fun h0 (eP 0); simp [mkχ] at this
    · have := LinearMap.congr_fun h0 (eP 1); simp [mkχ] at this
    · have := LinearMap.congr_fun h0 (eP 2); simp [mkχ] at this
    · have := LinearMap.congr_fun h0 (eP 3); simp [mkχ] at this
  have hker_nz_le : ∀ v ∈ reps,
      (Finset.univ.filter fun y : L => y ≠ 0 ∧ pullForm β (mkχ v) y = 0).card ≤ p - 1 := by
    intro v hv
    have hrk := hno2 (mkχ v) (hreps_ne v hv)
    have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker (pullForm β (mkχ v)))
    rw [LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange (pullForm β (mkχ v))), hL] at h1
    have hkd : Module.finrank (ZMod p) (LinearMap.ker (pullForm β (mkχ v))) ≤ 1 := by omega
    have hcard_ker : (Finset.univ.filter fun y : L => pullForm β (mkχ v) y = 0).card ≤ p := by
      have hEq : (Finset.univ.filter fun y : L => pullForm β (mkχ v) y = 0).card =
          Nat.card (LinearMap.ker (pullForm β (mkχ v))) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
      rw [hEq, natCard_eq_pow_finrank (p := p)]
      exact (Nat.pow_le_pow_right hp.pos hkd).trans (by simp)
    have h0mem : (0 : L) ∈ Finset.univ.filter fun y : L => pullForm β (mkχ v) y = 0 := by simp
    have hsub : (Finset.univ.filter fun y : L => y ≠ 0 ∧ pullForm β (mkχ v) y = 0) =
        (Finset.univ.filter fun y : L => pullForm β (mkχ v) y = 0).erase 0 := by
      ext y; simp
    rw [hsub, Finset.card_erase_of_mem h0mem]
    omega
  let bad : Finset L := {0} ∪
    reps.biUnion fun v => Finset.univ.filter fun y : L => y ≠ 0 ∧ pullForm β (mkχ v) y = 0
  have hbad_card : bad.card ≤ p ^ 4 := by
    have h1 : bad.card ≤ 1 + (p ^ 3 + p ^ 2 + p + 1) * (p - 1) := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add (by simp) ?_)
      calc (reps.biUnion fun v =>
              Finset.univ.filter fun y : L => y ≠ 0 ∧ pullForm β (mkχ v) y = 0).card
          ≤ ∑ v ∈ reps, (Finset.univ.filter fun y : L =>
              y ≠ 0 ∧ pullForm β (mkχ v) y = 0).card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ reps, (p - 1) := Finset.sum_le_sum hker_nz_le
        _ = reps.card * (p - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (p ^ 3 + p ^ 2 + p + 1) * (p - 1) := Nat.mul_le_mul_right _ hreps_card
    have hid : 1 + (p ^ 3 + p ^ 2 + p + 1) * (p - 1) = p ^ 4 := by
      have hp1 := hp.one_le
      zify [hp1]; ring
    omega
  have hgood_rho : ∀ y : L, y ∉ bad →
      y ≠ 0 ∧ Module.finrank (ZMod p) (LinearMap.range (β y)) = 4 := by
    intro y hy
    have hy0 : y ≠ 0 := fun h0 => hy (by simp [bad, h0])
    refine ⟨hy0, ?_⟩
    rw [rho_eq_finrank_eval_pull]
    let ev : (P →ₗ[ZMod p] ZMod p) →ₗ[ZMod p] (L →ₗ[ZMod p] ZMod p) := LinearMap.flip (pullForm β) y
    have hker_bot : LinearMap.ker ev = ⊥ := by
      rw [eq_bot_iff]; intro χ hχ
      by_contra hχ_ne
      have hχ0 : pullForm β χ y = 0 := LinearMap.mem_ker.mp hχ
      let a := χ (eP 0); let b := χ (eP 1); let c := χ (eP 2); let d := χ (eP 3)
      have hχ_eq : χ = mkχ (a, b, c, d) := eP.ext fun i => by
        match i with
        | 0 => simp [mkχ, a]
        | 1 => simp [mkχ, b]
        | 2 => simp [mkχ, c]
        | 3 => simp [mkχ, d]
      have hrep_hit : ∃ v ∈ reps, ∃ u : ZMod p, u ≠ 0 ∧ mkχ v = u • χ := by
        by_cases ha : a ≠ 0
        · refine ⟨(1, a⁻¹ * b, a⁻¹ * c, a⁻¹ * d), ?_, a⁻¹, inv_ne_zero ha, ?_⟩
          · simp [reps]
          · rw [hχ_eq]; ext w; simp [mkχ, smul_add, smul_smul, inv_mul_cancel₀ ha]
        · push Not at ha
          by_cases hb : b ≠ 0
          · refine ⟨(0, 1, b⁻¹ * c, b⁻¹ * d), ?_, b⁻¹, inv_ne_zero hb, ?_⟩
            · simp [reps]
            · rw [hχ_eq, ha]; ext w; simp [mkχ, smul_add, smul_smul, inv_mul_cancel₀ hb]
          · push Not at hb
            by_cases hc : c ≠ 0
            · refine ⟨(0, 0, 1, c⁻¹ * d), ?_, c⁻¹, inv_ne_zero hc, ?_⟩
              · simp [reps]
              · rw [hχ_eq, ha, hb]; ext w; simp [mkχ, smul_add, smul_smul, inv_mul_cancel₀ hc]
            · push Not at hc
              have hd : d ≠ 0 := fun hd0 => hχ_ne (by rw [hχ_eq, ha, hb, hc, hd0]; simp [mkχ])
              refine ⟨(0, 0, 0, 1), ?_, d⁻¹, inv_ne_zero hd, ?_⟩
              · simp [reps]
              · rw [hχ_eq, ha, hb, hc]; ext w; simp [mkχ, smul_smul, inv_mul_cancel₀ hd]
      obtain ⟨v, hv, u, _, hv_eq⟩ := hrep_hit
      apply hy
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hv,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0, ?_⟩⟩)
      rw [hv_eq, map_smul, LinearMap.smul_apply, hχ0, smul_zero]
    have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker ev)
    rw [LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange ev), hker_bot, finrank_bot,
      add_zero] at h1
    have hdual : Module.finrank (ZMod p) (P →ₗ[ZMod p] ZMod p) = 4 := by
      let e : (P →ₗ[ZMod p] ZMod p) ≃ₗ[ZMod p] (Fin 4 → ZMod p) :=
        { toFun := fun f i => f (eP i)
          invFun := fun g => eP.constr (ZMod p) g
          left_inv := fun f => eP.ext fun i => by simp
          right_inv := fun g => funext fun i => by simp
          map_add' := fun _ _ => funext fun _ => rfl
          map_smul' := fun _ _ => funext fun _ => rfl }
      rw [LinearEquiv.finrank_eq e, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, Module.finrank_self, smul_eq_mul, mul_one]
    exact h1.trans hdual
  let wt : L → ℕ := fun y => if y ∈ bad then 0 else p ^ 8
  refine ⟨wt, fun y => ?_, ?_⟩
  · by_cases hy : y ∈ bad
    · left; simp [wt, hy]
    · right
      obtain ⟨hy0, hrho⟩ := hgood_rho y hy
      obtain ⟨S, hS⟩ := exists_compl_hyperplane (K := ZMod p) y
      refine ⟨hy0, S, hS, Or.inl ⟨by rw [hrho, hP], ?_⟩⟩
      simp only [wt, hy, ite_false]
      have hd_le : Module.finrank (ZMod p)
          (Submodule.span (ZMod p) {w : P | ∃ u ∈ S, ∃ v ∈ S, β u v = w}) ≤ 4 :=
        (Submodule.finrank_le _).trans (le_of_eq hP)
      exact Nat.pow_le_pow_right hp.pos (by omega)
  · have hgood_card : p ^ 4 ≤ (Finset.univ \ bad).card := by
      have hcardL : (Finset.univ : Finset L).card = p ^ 5 := by
        rw [card_univ_eq_pow_finrank (p := p), hL]
      rw [Finset.card_sdiff, Finset.inter_univ, hcardL]
      have h2 : 2 * p ^ 4 ≤ p ^ 5 :=
        (Nat.mul_le_mul_right (p ^ 4) hp.two_le).trans_eq (by ring)
      omega
    calc p ^ (5 + 7) = p ^ 4 * p ^ 8 := by rw [← pow_add]
      _ ≤ (Finset.univ \ bad).card * p ^ 8 := Nat.mul_le_mul_right _ hgood_card
      _ = ∑ _y ∈ Finset.univ \ bad, p ^ 8 := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ y ∈ Finset.univ \ bad, wt y := Finset.sum_congr rfl fun y hy => by
          simp [wt, (Finset.mem_sdiff.mp hy).2]
      _ ≤ ∑ y : L, wt y := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-! ### 3. Slope decomposition and affine preimage bounds -/

/-! ### Slope decomposition for a rank-2 form `η = a ∧ b ∈ U` -/

/-- Two linearly independent functionals `a, b : L →ₗ K` have a dual pair `e₁, e₂ ∈ L`
with `a e₁ = 1, b e₁ = 0, a e₂ = 0, b e₂ = 1`. -/
theorem exists_dual_pair_of_indep {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (a b : L →ₗ[K] K) (hind : ∀ c₁ c₂ : K, c₁ • a + c₂ • b = 0 → c₁ = 0 ∧ c₂ = 0) :
    ∃ e₁ e₂ : L, a e₁ = 1 ∧ b e₁ = 0 ∧ a e₂ = 0 ∧ b e₂ = 1 := by
  have ha_ne : a ≠ 0 := fun h => one_ne_zero (hind 1 0 (by simp [h])).1
  have hb_ne : b ≠ 0 := fun h => one_ne_zero (hind 0 1 (by simp [h])).2
  have h1 : ¬ (LinearMap.ker b ≤ LinearMap.ker a) := by
    intro hle
    obtain ⟨v, hv⟩ : ∃ v : L, b v ≠ 0 := by
      by_contra h; push Not at h; exact hb_ne (LinearMap.ext h)
    let c := a v * (b v)⁻¹
    have heq : a = c • b := LinearMap.ext fun x => by
      have hx : x - (b x * (b v)⁻¹) • v ∈ LinearMap.ker b := by
        rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv,
          mul_one, sub_self]
      have ha0 := LinearMap.mem_ker.mp (hle hx)
      rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at ha0
      change a x = c * b x
      rw [ha0]; dsimp only [c]; ring
    exact one_ne_zero (hind 1 (-c) (by rw [heq, one_smul, ← add_smul, add_neg_cancel,
      zero_smul])).1
  have h2 : ¬ (LinearMap.ker a ≤ LinearMap.ker b) := by
    intro hle
    obtain ⟨v, hv⟩ : ∃ v : L, a v ≠ 0 := by
      by_contra h; push Not at h; exact ha_ne (LinearMap.ext h)
    let c := b v * (a v)⁻¹
    have heq : b = c • a := LinearMap.ext fun x => by
      have hx : x - (a x * (a v)⁻¹) • v ∈ LinearMap.ker a := by
        rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv,
          mul_one, sub_self]
      have hb0 := LinearMap.mem_ker.mp (hle hx)
      rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hb0
      change b x = c * a x
      rw [hb0]; dsimp only [c]; ring
    exact one_ne_zero (hind (-c) 1 (by rw [heq, one_smul, ← add_smul, neg_add_cancel,
      zero_smul])).2
  obtain ⟨v₁, hv₁b, hv₁a⟩ := Set.not_subset.mp h1
  obtain ⟨v₂, hv₂a, hv₂b⟩ := Set.not_subset.mp h2
  have ha1 : a v₁ ≠ 0 := hv₁a
  have hb2 : b v₂ ≠ 0 := hv₂b
  refine ⟨(a v₁)⁻¹ • v₁, (b v₂)⁻¹ • v₂, ?_, ?_, ?_, ?_⟩
  · simp [inv_mul_cancel₀ ha1]
  · simp [LinearMap.mem_ker.mp hv₁b]
  · simp [LinearMap.mem_ker.mp hv₂a]
  · simp [inv_mul_cancel₀ hb2]

/-- Direct-sum equivalence `(K × K) × (ker a ⊓ ker b) ≃ₗ L` given a dual pair `(e₁, e₂)`. -/
@[expose] def slopeEquiv {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (a b : L →ₗ[K] K) {e₁ e₂ : L}
    (ha1 : a e₁ = 1) (hb1 : b e₁ = 0) (ha2 : a e₂ = 0) (hb2 : b e₂ = 1) :
    ((K × K) × (LinearMap.ker a ⊓ LinearMap.ker b : Submodule K L)) ≃ₗ[K] L where
  toFun p := p.1.1 • e₁ + p.1.2 • e₂ + p.2.1
  invFun y :=
    ((a y, b y), ⟨y - a y • e₁ - b y • e₂,
      ⟨LinearMap.mem_ker.mpr (by simp [map_sub, map_smul, ha1, ha2]),
       LinearMap.mem_ker.mpr (by simp [map_sub, map_smul, hb1, hb2])⟩⟩)
  left_inv := fun ⟨⟨u, v⟩, ⟨z, hz⟩⟩ => by
    have haz : a z = 0 := LinearMap.mem_ker.mp hz.1
    have hbz : b z = 0 := LinearMap.mem_ker.mp hz.2
    apply Prod.ext
    · apply Prod.ext <;> simp [map_add, map_smul, ha1, hb1, ha2, hb2, haz, hbz]
    · apply Subtype.ext
      simp only [map_add, map_smul, ha1, hb1, ha2, hb2, haz, hbz, smul_eq_mul, mul_one,
        mul_zero, add_zero, zero_add]
      abel
  right_inv := fun y => by simp only; abel
  map_add' := fun ⟨⟨u₁, v₁⟩, ⟨z₁, _⟩⟩ ⟨⟨u₂, v₂⟩, ⟨z₂, _⟩⟩ => by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]; abel
  map_smul' := fun c ⟨⟨u, v⟩, ⟨z, _⟩⟩ => by
    simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply, smul_add,
      smul_smul, smul_eq_mul]

/-- For any nonzero combination `α = c₁ • a + c₂ • b`, `a ∧ b` vanishes on `ker α × ker α`. -/
theorem wedge_eq_zero_on_ker_comb {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (a b : L →ₗ[K] K) {c₁ c₂ : K} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) {x y : L}
    (hx : (c₁ • a + c₂ • b) x = 0) (hy : (c₁ • a + c₂ • b) y = 0) :
    a x * b y - a y * b x = 0 := by
  have hx' : c₁ * a x + c₂ * b x = 0 := by simpa using hx
  have hy' : c₁ * a y + c₂ * b y = 0 := by simpa using hy
  rcases hc with h1 | h2
  · have hmul : c₁ * (a x * b y - a y * b x) = 0 := by
      linear_combination b y * hx' - b x * hy'
    exact (mul_eq_zero.mp hmul).resolve_left h1
  · have hmul : c₂ * (a x * b y - a y * b x) = 0 := by
      linear_combination a x * hy' - a y * hx'
    exact (mul_eq_zero.mp hmul).resolve_left h2

/-- **Key rank formula:** if `pullForm β χ₀ = a ∧ b` and `y ∉ H₀ = ker a ⊓ ker b`, then
`ρ(y) ≥ 1 + dim (span {(pullForm β χ y)|_{H₀} | χ ∈ P*})`. -/
theorem rho_ge_one_add_finrank_H0 {p : ℕ} [Fact p.Prime] {L P : Type*}
    [AddCommGroup L] [Module (ZMod p) L] [Module.Finite (ZMod p) L]
    [AddCommGroup P] [Module (ZMod p) P] [Module.Finite (ZMod p) P]
    (β : L →ₗ[ZMod p] L →ₗ[ZMod p] P)
    (χ₀ : P →ₗ[ZMod p] ZMod p) (a b : L →ₗ[ZMod p] ZMod p)
    (hind : ∀ c₁ c₂ : ZMod p, c₁ • a + c₂ • b = 0 → c₁ = 0 ∧ c₂ = 0)
    (hη : ∀ x y, χ₀ (β x y) = a x * b y - a y * b x)
    {y : L} (hy : a y ≠ 0 ∨ b y ≠ 0)
    {k : ℕ} (χ : Fin k → P →ₗ[ZMod p] ZMod p) :
    let H₀ : Submodule (ZMod p) L := LinearMap.ker a ⊓ LinearMap.ker b
    1 + Module.finrank (ZMod p) (Submodule.span (ZMod p)
        (Set.range fun i : Fin k => (pullForm β (χ i) y).comp H₀.subtype)) ≤
      Module.finrank (ZMod p) (LinearMap.range (β y)) := by
  let H₀ : Submodule (ZMod p) L := LinearMap.ker a ⊓ LinearMap.ker b
  rw [rho_eq_finrank_eval_pull]
  let ev : (P →ₗ[ZMod p] ZMod p) →ₗ[ZMod p] (L →ₗ[ZMod p] ZMod p) := LinearMap.flip (pullForm β) y
  let resP : (P →ₗ[ZMod p] ZMod p) →ₗ[ZMod p] (H₀ →ₗ[ZMod p] ZMod p) :=
    (LinearMap.lcomp (ZMod p) (ZMod p) H₀.subtype).comp ev
  have hspan_le : Submodule.span (ZMod p)
      (Set.range fun i : Fin k => (pullForm β (χ i) y).comp H₀.subtype) ≤
      LinearMap.range resP := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨χ i, rfl⟩
  have hker_le : LinearMap.ker ev ≤ LinearMap.ker resP := fun f hf => by
    rw [LinearMap.mem_ker] at hf ⊢
    change (ev f).comp H₀.subtype = 0
    rw [hf, LinearMap.zero_comp]
  have hχ0_res : χ₀ ∈ LinearMap.ker resP := by
    refine LinearMap.mem_ker.mpr (LinearMap.ext fun z => ?_)
    change χ₀ (β y z.1) = 0
    rw [hη, LinearMap.mem_ker.mp z.2.1, LinearMap.mem_ker.mp z.2.2, mul_zero, zero_mul, sub_self]
  have hχ0_ev : χ₀ ∉ LinearMap.ker ev := by
    intro hmem
    have hev0 : ev χ₀ = 0 := LinearMap.mem_ker.mp hmem
    have hcomb : (-b y) • a + (a y) • b = 0 := LinearMap.ext fun z => by
      have hz := LinearMap.congr_fun hev0 z
      change χ₀ (β y z) = 0 at hz
      rw [hη] at hz
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul]
      linear_combination hz
    have hboth := hind (-b y) (a y) hcomb
    rcases hy with ha | hb
    · exact ha hboth.2
    · exact hb (neg_eq_zero.mp hboth.1)
  have hker_lt : LinearMap.ker ev < LinearMap.ker resP :=
    lt_of_le_of_ne hker_le fun heq => hχ0_ev (heq ▸ hχ0_res)
  have hdim_lt : Module.finrank (ZMod p) (LinearMap.ker ev) <
      Module.finrank (ZMod p) (LinearMap.ker resP) :=
    Submodule.finrank_lt_finrank_of_lt hker_lt
  have h1 := LinearMap.finrank_range_add_finrank_ker ev
  have h2 := LinearMap.finrank_range_add_finrank_ker resP
  have hle_rg := Submodule.finrank_mono hspan_le
  dsimp only [ev, resP, H₀] at h1 h2 hdim_lt hle_rg ⊢
  omega

/-- Combined injectivity for forms vanishing on `H₀ × H₀`: if `ω` is alternating, vanishes on
`H₀ × H₀`, and satisfies `ω(e₁, H₀) = 0` and `ω(e₂, H₀) = 0`, then `ω` is a scalar multiple
of `a ∧ b`! -/
theorem eq_smul_wedge_of_vanish_H0 {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (a b : L →ₗ[K] K) {e₁ e₂ : L}
    (ha1 : a e₁ = 1) (hb1 : b e₁ = 0) (ha2 : a e₂ = 0) (hb2 : b e₂ = 1)
    (ω : L →ₗ[K] L →ₗ[K] K) (hω : ∀ x, ω x x = 0)
    (hH0 : ∀ u ∈ LinearMap.ker a ⊓ LinearMap.ker b, ∀ v ∈ LinearMap.ker a ⊓ LinearMap.ker b,
      ω u v = 0)
    (he1 : ∀ z ∈ LinearMap.ker a ⊓ LinearMap.ker b, ω e₁ z = 0)
    (he2 : ∀ z ∈ LinearMap.ker a ⊓ LinearMap.ker b, ω e₂ z = 0) :
    ∀ x y : L, ω x y = ω e₁ e₂ * (a x * b y - a y * b x) := by
  intro x y
  let H₀ := LinearMap.ker a ⊓ LinearMap.ker b
  let eS := slopeEquiv a b ha1 hb1 ha2 hb2
  have hx : x = a x • e₁ + b x • e₂ + (eS.symm x).2.1 := (eS.apply_symm_apply x).symm
  have hy : y = a y • e₁ + b y • e₂ + (eS.symm y).2.1 := (eS.apply_symm_apply y).symm
  have hzx : (eS.symm x).2.1 ∈ H₀ := (eS.symm x).2.2
  have hzy : (eS.symm y).2.1 ∈ H₀ := (eS.symm y).2.2
  have h21 : ω e₂ e₁ = -ω e₁ e₂ := alt_skew ω hω e₁ e₂
  have hz1 : ω (eS.symm x).2.1 e₁ = 0 := by rw [alt_skew ω hω, he1 _ hzx, neg_zero]
  have hz2 : ω (eS.symm x).2.1 e₂ = 0 := by rw [alt_skew ω hω, he2 _ hzx, neg_zero]
  conv_lhs => rw [hx, hy]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hω e₁, hω e₂,
    h21, he1 _ hzy, he2 _ hzy, hz1, hz2, hH0 _ hzx _ hzy, smul_eq_mul, mul_zero, add_zero,
    zero_add]
  ring

/-- If an alternating form `ω` vanishes on `H₀ × H₀` and vanishes on `(e₀, H₀)` for a nonzero
`e₀ = u₀ • e₁ + v₀ • e₂`, then `ω` vanishes on `ker α₀ × ker α₀` where `α₀ = (-v₀) • a + u₀ • b`! -/
theorem vanish_on_ker_slope {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (a b : L →ₗ[K] K) {e₁ e₂ : L}
    (ha1 : a e₁ = 1) (hb1 : b e₁ = 0) (ha2 : a e₂ = 0) (hb2 : b e₂ = 1)
    {u₀ v₀ : K} (huv : u₀ ≠ 0 ∨ v₀ ≠ 0)
    (ω : L →ₗ[K] L →ₗ[K] K) (hω : ∀ x, ω x x = 0)
    (hH0 : ∀ u ∈ LinearMap.ker a ⊓ LinearMap.ker b, ∀ v ∈ LinearMap.ker a ⊓ LinearMap.ker b,
      ω u v = 0)
    (he0 : ∀ z ∈ LinearMap.ker a ⊓ LinearMap.ker b, ω (u₀ • e₁ + v₀ • e₂) z = 0) :
    let α₀ : L →ₗ[K] K := (-v₀) • a + u₀ • b
    ∀ x ∈ LinearMap.ker α₀, ∀ y ∈ LinearMap.ker α₀, ω x y = 0 := by
  intro α₀ x hx y hy
  let H₀ := LinearMap.ker a ⊓ LinearMap.ker b
  let eS := slopeEquiv a b ha1 hb1 ha2 hb2
  -- Every `w ∈ ker α₀` writes as `t • (u₀ • e₁ + v₀ • e₂) + z` with `z ∈ H₀`.
  have hdecomp : ∀ w ∈ LinearMap.ker α₀,
      ∃ t : K, ∃ z ∈ H₀, w = t • (u₀ • e₁ + v₀ • e₂) + z := fun w hw => by
    have hαw : -v₀ * a w + u₀ * b w = 0 := by simpa [α₀] using LinearMap.mem_ker.mp hw
    have hw_eq : w = a w • e₁ + b w • e₂ + (eS.symm w).2.1 := (eS.apply_symm_apply w).symm
    rcases huv with hu | hv
    · refine ⟨a w * u₀⁻¹, (eS.symm w).2.1, (eS.symm w).2.2, ?_⟩
      have hbw : b w = a w * u₀⁻¹ * v₀ := mul_left_cancel₀ hu (by
        have h1 : u₀ * b w = v₀ * a w := by linear_combination hαw
        rw [h1]; field_simp [hu])
      conv_lhs => rw [hw_eq, hbw]
      rw [smul_add, smul_smul, smul_smul, inv_mul_cancel_right₀ hu]
    · refine ⟨b w * v₀⁻¹, (eS.symm w).2.1, (eS.symm w).2.2, ?_⟩
      have haw : a w = b w * v₀⁻¹ * u₀ := mul_left_cancel₀ hv (by
        have h1 : v₀ * a w = u₀ * b w := by linear_combination -hαw
        rw [h1]; field_simp [hv])
      conv_lhs => rw [hw_eq, haw]
      rw [smul_add, smul_smul, smul_smul, inv_mul_cancel_right₀ hv]
  obtain ⟨tx, zx, hzx, rfl⟩ := hdecomp x hx
  obtain ⟨ty, zy, hzy, rfl⟩ := hdecomp y hy
  set e₀ := u₀ • e₁ + v₀ • e₂
  have hz0 : ω zx e₀ = 0 := by rw [alt_skew ω hω, he0 zx hzx, neg_zero]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hω, he0 zy hzy, hz0,
    hH0 zx hzx zy hzy, smul_eq_mul, mul_zero, add_zero]

/-! ### Affine subspace size bound (for `r₀ = 1` and `r₀ = 2`) -/

/-- For a linear map `f : H →ₗ W` with `k ≤ dim (range f)`, any subspace `T ≤ W` of dim `≤ d`,
and any shift `c : W`, `{z : H | c + f z ∈ T}` has cardinality `≤ p ^ (dim H - k + d)`. -/
theorem card_affine_preimage_le {p : ℕ} [Fact p.Prime] {H W : Type*}
    [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (f : H →ₗ[ZMod p] W) (T : Submodule (ZMod p) W) (c : W)
    [DecidablePred fun z : H => c + f z ∈ T]
    {k d : ℕ} (hk : k ≤ Module.finrank (ZMod p) (LinearMap.range f))
    (hd : Module.finrank (ZMod p) T ≤ d) :
    (Finset.univ.filter fun z : H => c + f z ∈ T).card ≤
      p ^ (Module.finrank (ZMod p) H - k + d) := by
  classical
  have hp : p.Prime := Fact.out
  by_cases hex : ∃ z₀ : H, c + f z₀ ∈ T
  · obtain ⟨z₀, hz₀⟩ := hex
    let K := T.comap f
    have hcard_eq : (Finset.univ.filter fun z : H => c + f z ∈ T).card = Nat.card K := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
      refine Fintype.card_congr
        { toFun := fun ⟨z, hz⟩ => ⟨z - z₀, by
            change f (z - z₀) ∈ T
            rw [map_sub]
            have h1 : (c + f z) - (c + f z₀) ∈ T := T.sub_mem hz hz₀
            simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h1⟩
          invFun := fun ⟨w, hw⟩ => ⟨w + z₀, by
            rw [map_add]
            have h1 : f w + (c + f z₀) ∈ T := T.add_mem hw hz₀
            simpa [add_assoc, add_comm, add_left_comm] using h1⟩
          left_inv := fun ⟨z, _⟩ => Subtype.ext (sub_add_cancel z z₀)
          right_inv := fun ⟨w, _⟩ => Subtype.ext (add_sub_cancel_right w z₀) }
    rw [hcard_eq, natCard_eq_pow_finrank (p := p)]
    -- `dim K = dim (ker f) + dim (range f ⊓ T) ≤ (dim H - k) + d`.
    let fK : K →ₗ[ZMod p] T := (f.comp K.subtype).codRestrict T fun z => z.2
    have hkerK : Module.finrank (ZMod p) (LinearMap.ker fK) =
        Module.finrank (ZMod p) (LinearMap.ker f) := by
      let eK : LinearMap.ker fK ≃ₗ[ZMod p] LinearMap.ker f :=
        { toFun := fun ⟨z, hz⟩ => ⟨z.1, LinearMap.mem_ker.mpr (congrArg Subtype.val
              (LinearMap.mem_ker.mp hz))⟩
          invFun := fun ⟨z, hz⟩ =>
            ⟨⟨z, by change f z ∈ T; rw [LinearMap.mem_ker.mp hz]; exact T.zero_mem⟩,
              LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp hz))⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      exact LinearEquiv.finrank_eq eK
    have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker fK)
    rw [LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange fK), hkerK] at h1
    have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.ker f)
    rw [LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange f)] at h2
    have hrg_le : Module.finrank (ZMod p) (LinearMap.range fK) ≤ Module.finrank (ZMod p) T :=
      Submodule.finrank_le _
    exact Nat.pow_le_pow_right hp.pos (by omega)
  · push Not at hex
    have hemp : Finset.univ.filter (fun z : H => c + f z ∈ T) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun z _ => hex z
    rw [hemp]; simp

end AmitClass3Rank2
