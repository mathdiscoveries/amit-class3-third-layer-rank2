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
# Branch 3, §27.4: Three-forms averaging theorem (`t = 3`, `4 ≤ s`, `3 ≤ m`, all `p ≥ 2`)

Proves the complete three-forms averaging lemma (`avg_three_forms`) over every prime `p ≥ 2`:
for any spanning alternating bilinear map `β : L →ₗ L →ₗ P` with `4 ≤ dim L`, `dim P = 3`, and
`3 ≤ m`, there exists a valid contraction weight function `wt : L → ℕ` with
`p ^ (dim L + 7) ≤ ∑ y, wt y`.

Also exports the rank-1 pencil dichotomy `two_rank1_pencils_common_ker_or_line` reused in `IntermAveragingT4.lean` for the four-form case of appendix §27.4.
-/

public section

namespace AmitClass3Rank2

open scoped BigOperators

/-! ### Complete §27.4 Three-Forms Theorem (`t = 3`, `s ≥ 4`, `m ≥ 3`, all primes `p ≥ 2`) -/

/-- Helper: two rank-1 matrices `M₁, M₂ : Fin 2 → W` whose every nonzero linear combination
`u • M₁ + v • M₂` has rank `≤ 1` either share a common kernel
(`∃ (c₁, c₂) ≠ 0, c₁ M₁ 0 + c₂ M₁ 1 = 0 ∧ c₁ M₂ 0 + c₂ M₂ 1 = 0`)
or share a common 1-dim image line (`∃ f : W, ∀ i, M₁ i ∈ span {f} ∧ M₂ i ∈ span {f}`). -/
theorem two_rank1_pencils_common_ker_or_line {K W : Type*} [Field K]
    [AddCommGroup W] [Module K W]
    (M₁ M₂ : Fin 2 → W)
    (hrk : ∀ u v : K, ¬ LinearIndependent K (fun i : Fin 2 => u • M₁ i + v • M₂ i)) :
    (∃ c₀ c₁ : K, (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧
      c₀ • M₁ 0 + c₁ • M₁ 1 = 0 ∧ c₀ • M₂ 0 + c₁ • M₂ 1 = 0) ∨
    (∃ f : W, ∀ i : Fin 2, (∃ a : K, M₁ i = a • f) ∧ (∃ b : K, M₂ i = b • f)) := by
  -- Helper: two vectors `x, y : W` are linearly dependent iff
  -- `∃ c₀ c₁, (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧ c₀ • x + c₁ • y = 0`.
  have dep_iff : ∀ x y : W, ¬ LinearIndependent K ![x, y] ↔
      ∃ c₀ c₁ : K, (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧ c₀ • x + c₁ • y = 0 := fun x y => by
    constructor
    · intro hnot
      rw [Fintype.linearIndependent_iff] at hnot
      push Not at hnot
      obtain ⟨g, hg, i, hi⟩ := hnot
      rw [Fin.sum_univ_two] at hg
      refine ⟨g 0, g 1, ?_, hg⟩
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · rintro ⟨c₀, c₁, hne, hsum⟩ hli
      rw [Fintype.linearIndependent_iff] at hli
      have h0 := hli ![c₀, c₁] (by rw [Fin.sum_univ_two]; exact hsum)
      rcases hne with h | h
      · exact h (h0 0)
      · exact h (h0 1)
  have hdep : ∀ u v : K, ∃ c₀ c₁ : K, (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧
      c₀ • (u • M₁ 0 + v • M₂ 0) + c₁ • (u • M₁ 1 + v • M₂ 1) = 0 := fun u v => by
    have h := hrk u v
    have heq : (fun i : Fin 2 => u • M₁ i + v • M₂ i) =
        ![u • M₁ 0 + v • M₂ 0, u • M₁ 1 + v • M₂ 1] := by
      funext i; fin_cases i <;> rfl
    rw [heq] at h
    exact (dep_iff _ _).mp h
  -- If `M₁ 0 = M₁ 1 = 0` or `M₂ 0 = M₂ 1 = 0`, trivial!
  by_cases h10 : M₁ 0 = 0 ∧ M₁ 1 = 0
  · obtain ⟨c₀, c₁, hne, h2⟩ := hdep 0 1
    simp only [zero_smul, zero_add, one_smul] at h2
    exact Or.inl ⟨c₀, c₁, hne, by simp [h10.1, h10.2], h2⟩
  by_cases h20 : M₂ 0 = 0 ∧ M₂ 1 = 0
  · obtain ⟨c₀, c₁, hne, h1⟩ := hdep 1 0
    simp only [zero_smul, add_zero, one_smul] at h1
    exact Or.inl ⟨c₀, c₁, hne, h1, by simp [h20.1, h20.2]⟩
  -- Both `M₁` and `M₂` are nonzero with rank 1, so `M₁ i = a_i • f₁` and `M₂ i = b_i • f₂`.
  have extract_rank1 : ∀ M : Fin 2 → W, ¬ (M 0 = 0 ∧ M 1 = 0) →
      (∃ c₀ c₁ : K, (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧ c₀ • M 0 + c₁ • M 1 = 0) →
      ∃ f : W, f ≠ 0 ∧ ∃ a₀ a₁ : K, (a₀ ≠ 0 ∨ a₁ ≠ 0) ∧ M 0 = a₀ • f ∧ M 1 = a₁ • f := by
    intro M hnz ⟨c₀, c₁, hne, hsum⟩
    by_cases h0 : M 0 ≠ 0
    · by_cases hc1 : c₁ ≠ 0
      · refine ⟨M 0, h0, 1, -(c₁⁻¹ * c₀), Or.inl one_ne_zero, (one_smul K _).symm, ?_⟩
        have h1 : c₁ • M 1 = -(c₀ • M 0) := eq_neg_of_add_eq_zero_right hsum
        have h2 := congrArg (c₁⁻¹ • ·) h1
        simpa [smul_smul, inv_mul_cancel₀ hc1, neg_smul] using h2
      · push Not at hc1
        rw [hc1, zero_smul, add_zero] at hsum
        have hc0 : c₀ ≠ 0 := hne.resolve_right (not_not.mpr hc1)
        exact absurd ((smul_eq_zero.mp hsum).resolve_left hc0) h0
    · push Not at h0
      have h1 : M 1 ≠ 0 := fun hm1 => hnz ⟨h0, hm1⟩
      exact ⟨M 1, h1, 0, 1, Or.inr one_ne_zero, by simp [h0], (one_smul K _).symm⟩
  obtain ⟨f₁, hf1, a₀, a₁, ha, hM10, hM11⟩ :=
    extract_rank1 M₁ h10 (by simpa using hdep 1 0)
  obtain ⟨f₂, hf2, b₀, b₁, hb, hM20, hM21⟩ :=
    extract_rank1 M₂ h20 (by simpa using hdep 0 1)
  by_cases hcol : ∃ lam : K, f₂ = lam • f₁
  · obtain ⟨lam, rfl⟩ := hcol
    right
    refine ⟨f₁, fun i => ?_⟩
    fin_cases i
    · exact ⟨⟨a₀, hM10⟩, ⟨b₀ * lam, by change M₂ 0 = _; rw [hM20, smul_smul]⟩⟩
    · exact ⟨⟨a₁, hM11⟩, ⟨b₁ * lam, by change M₂ 1 = _; rw [hM21, smul_smul]⟩⟩
  · -- `f₁, f₂` are linearly independent: `(M₁ + M₂)` having rank ≤ 1 forces `a₀ b₁ - a₁ b₀ = 0`,
    -- giving a common kernel `(c₀, c₁)`!
    push Not at hcol
    have hind12 : ∀ r s : K, r • f₁ + s • f₂ = 0 → r = 0 ∧ s = 0 := by
      intro r s hrs
      by_cases hs : s = 0
      · rw [hs, zero_smul, add_zero] at hrs
        exact ⟨(smul_eq_zero.mp hrs).resolve_right hf1, hs⟩
      · exfalso
        apply hcol (-(s⁻¹ * r))
        have h1 : s • f₂ = -(r • f₁) := eq_neg_of_add_eq_zero_right hrs
        have h2 := congrArg (s⁻¹ • ·) h1
        simpa [smul_smul, inv_mul_cancel₀ hs, neg_smul] using h2
    obtain ⟨c₀, c₁, hne, hsum⟩ := hdep 1 1
    simp only [one_smul, hM10, hM11, hM20, hM21] at hsum
    have hrearr : (c₀ * a₀ + c₁ * a₁) • f₁ + (c₀ * b₀ + c₁ * b₁) • f₂ = 0 := by
      rw [← hsum]
      simp only [smul_add, add_smul, smul_smul]; abel
    obtain ⟨hA, hB⟩ := hind12 _ _ hrearr
    left
    refine ⟨c₀, c₁, hne, ?_, ?_⟩
    · rw [hM10, hM11, smul_smul, smul_smul, ← add_smul, hA, zero_smul]
    · rw [hM20, hM21, smul_smul, smul_smul, ← add_smul, hB, zero_smul]


private theorem avg_three_forms_r2 {p : ℕ} [Fact p.Prime] {L P : Type*}
    [AddCommGroup L] [Module (ZMod p) L] [Finite L]
    [AddCommGroup P] [Module (ZMod p) P] [Finite P]
    (β : L →ₗ[ZMod p] L →ₗ[ZMod p] P) (hβ : ∀ x, β x x = 0)
    (hspan : Submodule.span (ZMod p) {w : P | ∃ x y, β x y = w} = ⊤)
    (hL : 4 ≤ Module.finrank (ZMod p) L) (hP : Module.finrank (ZMod p) P = 3)
    {m : ℕ} (hm : 3 ≤ m)
    (χ₀ χ₁ χ₂ : P →ₗ[ZMod p] ZMod p) (hχ₀_ne : χ₀ ≠ 0)
    (a b : L →ₗ[ZMod p] ZMod p)
    (hab_ind : ∀ c₁ c₂ : ZMod p, c₁ • a + c₂ • b = 0 → c₁ = 0 ∧ c₂ = 0)
    (hηp : ∀ x y : L, pullForm β χ₀ x y = a x * b y - a y * b x)
    (hres_ind0 : ∀ c₁ c₂ : ZMod p,
      (∀ u ∈ LinearMap.ker a ⊓ LinearMap.ker b, ∀ v ∈ LinearMap.ker a ⊓ LinearMap.ker b,
        c₁ * pullForm β χ₁ u v + c₂ * pullForm β χ₂ u v = 0) → c₁ = 0 ∧ c₂ = 0) :
    letI : Fintype L := Fintype.ofFinite L
    ∃ wt : L → ℕ, (∀ y, validWeight β m (wt y) y) ∧
      p ^ (Module.finrank (ZMod p) L + 7) ≤ ∑ y : L, wt y := by
  classical
  let : Fintype L := Fintype.ofFinite L
  let : Fintype P := Fintype.ofFinite P
  have hp : p.Prime := Fact.out
  set s := Module.finrank (ZMod p) L
  have hpull_inj := pullForm_injective β hspan
  have hη : ∀ x y : L, χ₀ (β x y) = a x * b y - a y * b x := hηp
  obtain ⟨e₁, e₂, ha1, hb1, ha2, hb2⟩ := exists_dual_pair_of_indep a b hab_ind
  let H₀ : Submodule (ZMod p) L := LinearMap.ker a ⊓ LinearMap.ker b
  have : Finite (H₀ →ₗ[ZMod p] ZMod p) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let eS := slopeEquiv a b ha1 hb1 ha2 hb2
  have hdimH0 : Module.finrank (ZMod p) H₀ + 2 = s := by
    have h := LinearEquiv.finrank_eq eS
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at h
    dsimp only [H₀]
    omega
  have hcardH0 : (Finset.univ : Finset H₀).card = p ^ (s - 2) := by
    rw [card_univ_eq_pow_finrank (p := p), show Module.finrank (ZMod p) H₀ = s - 2 by omega]
  let resH : (P →ₗ[ZMod p] ZMod p) →ₗ[ZMod p] (H₀ →ₗ[ZMod p] H₀ →ₗ[ZMod p] ZMod p) :=
    { toFun := fun χ =>
        { toFun := fun u => (pullForm β χ u.1).comp H₀.subtype
          map_add' := fun _ _ => LinearMap.ext fun _ => by simp
          map_smul' := fun _ _ => LinearMap.ext fun _ => by simp }
      map_add' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => rfl }
  have hdualP : Module.finrank (ZMod p) (P →ₗ[ZMod p] ZMod p) = 3 := by
    rw [finrank_dual_eq, hP]
  have hvalid_d2 : ∀ (u v : ZMod p) (z : H₀), (u ≠ 0 ∨ v ≠ 0) →
      let y := eS ((u, v), z)
      y ≠ 0 ∧ ∃ S : Submodule (ZMod p) L, IsCompl (ZMod p ∙ y) S ∧
        Module.finrank (ZMod p)
          (Submodule.span (ZMod p) {w : P | ∃ x ∈ S, ∃ x' ∈ S, β x x' = w}) ≤ 2 := by
    intro u v z huv
    let y := eS ((u, v), z)
    have hay : a y = u := by
      have := congrArg (fun p => p.1.1) (eS.symm_apply_apply ((u, v), z)); exact this
    have hby : b y = v := by
      have := congrArg (fun p => p.1.2) (eS.symm_apply_apply ((u, v), z)); exact this
    have hy0 : y ≠ 0 := by
      rintro h0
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
      ∑ y : L, wt y = ∑ uv : ZMod p × ZMod p, ∑ z : H₀, wt (eS (uv, z)) := fun wt => by
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv eS (fun p => wt (eS p)) wt fun _ => rfl).symm

  have hres_ind : ∀ c₁ c₂ : ZMod p, c₁ • resH χ₁ + c₂ • resH χ₂ = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ hc
    refine hres_ind0 c₁ c₂ fun u hu v hv => ?_
    have := congrArg (fun f => f ⟨u, hu⟩ ⟨v, hv⟩) hc
    simpa [resH, pullForm] using this
  -- `resH χ₁, resH χ₂` are linearly independent alternating forms on `H₀`, so `dim H₀ ≥ 3`.
  have hs5 : 5 ≤ s := by
    by_contra hlt; push Not at hlt
    have hdim2 : Module.finrank (ZMod p) H₀ = 2 := by omega
    let eH := (Module.finBasis (ZMod p) H₀).reindex (finCongr hdim2)
    -- Every alternating form on 2-dim `H₀` is determined by its `(eH 0, eH 1)` value!
    have hval : ∀ ω : H₀ →ₗ[ZMod p] H₀ →ₗ[ZMod p] ZMod p, (∀ z, ω z z = 0) →
        ω (eH 0) (eH 1) = 0 → ω = 0 := fun ω hω h01 => by
      refine eH.ext fun i => eH.ext fun j => ?_
      change ω (eH i) (eH j) = 0
      match i, j with
      | 0, 0 => exact hω (eH 0)
      | 0, 1 => exact h01
      | 1, 0 => rw [alt_skew ω hω, h01, neg_zero]
      | 1, 1 => exact hω (eH 1)
    let c₁ := resH χ₂ (eH 0) (eH 1); let c₂ := -resH χ₁ (eH 0) (eH 1)
    have hcomb0 : c₁ • resH χ₁ + c₂ • resH χ₂ = 0 := by
      refine hval _ (fun z => by simp [resH, pullForm, hβ]) ?_
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, c₁, c₂]; ring
    obtain ⟨hc1, hc2⟩ := hres_ind c₁ c₂ hcomb0
    have h10 : resH χ₁ = 0 := hval _ (fun z => by simp [resH, pullForm, hβ]) (neg_eq_zero.mp hc2)
    exact one_ne_zero (hres_ind 1 0 (by simp [h10])).1
  -- For `(c₁, c₂) ≠ (0, 0)`, `resH (c₁ • χ₁ + c₂ • χ₂)` is nonzero alternating on `H₀` (rank ≥ 2).
  have hres_rk2 : ∀ c₁ c₂ : ZMod p, (c₁ ≠ 0 ∨ c₂ ≠ 0) →
      2 ≤ Module.finrank (ZMod p) (LinearMap.range (resH (c₁ • χ₁ + c₂ • χ₂))) := by
    intro c₁ c₂ hne
    have hne0 : resH (c₁ • χ₁ + c₂ • χ₂) ≠ 0 := by
      intro h0
      rw [map_add, map_smul, map_smul] at h0
      obtain ⟨h1, h2⟩ := hres_ind c₁ c₂ h0
      rcases hne with h | h <;> contradiction
    have hpos : 0 < Module.finrank (ZMod p) (LinearMap.range (resH (c₁ • χ₁ + c₂ • χ₂))) := by
      by_contra h0; push Not at h0
      have hbot : LinearMap.range (resH (c₁ • χ₁ + c₂ • χ₂)) = ⊥ :=
        Submodule.finrank_eq_zero.mp (by omega)
      apply hne0; refine LinearMap.ext fun z => ?_
      exact (Submodule.mem_bot _).mp (hbot ▸ LinearMap.mem_range_self _ z)
    obtain ⟨k, hk⟩ := alt_even_rank (Module.finrank (ZMod p) H₀) rfl
      (resH (c₁ • χ₁ + c₂ • χ₂)) (fun z => by simp [resH, pullForm, hβ])
    omega
  -- Split `(p = 2 ∧ s = 5)` vs `(3 ≤ p ∨ 6 ≤ s)`!
  by_cases hbin5 : p = 2 ∧ s = 5
  · obtain ⟨hp2, hs_eq5⟩ := hbin5
    subst hp2
    -- For every nonzero `(u, v)` (`3` of them), at least `6` of the `8` vectors `z ∈ H₀`
    -- have `ρ ≥ 2`, and at least `2` have `ρ = 3`!
    let wt : L → ℕ := fun y =>
      let uv := (eS.symm y).1
      if uv = (0, 0) then 0
      else if Module.finrank (ZMod 2) (LinearMap.range (β y)) = 3 then 2 ^ (s + 4)
      else if Module.finrank (ZMod 2) (LinearMap.range (β y)) = 2 then (2 ^ 2 - 1) * 2 ^ (s + 1)
      else 0
    refine ⟨wt, fun y => ?_, ?_⟩
    · by_cases huv0 : (eS.symm y).1 = (0, 0)
      · left; simp [wt, huv0]
      · have huv : (eS.symm y).1.1 ≠ 0 ∨ (eS.symm y).1.2 ≠ 0 := by
          by_contra hall; push Not at hall; exact huv0 (Prod.ext hall.1 hall.2)
        obtain ⟨hy0, S, hS, hd2⟩ := hvalid_d2 (eS.symm y).1.1 (eS.symm y).1.2 (eS.symm y).2 huv
        rw [eS.apply_symm_apply] at hy0 hS
        by_cases h3 : Module.finrank (ZMod 2) (LinearMap.range (β y)) = 3
        · right; refine ⟨hy0, S, hS, Or.inl ⟨by rw [h3, hP], ?_⟩⟩
          simp only [wt, huv0, h3, ite_false, ite_true]
          exact Nat.pow_le_pow_right hp.pos (by omega)
        · by_cases h2 : Module.finrank (ZMod 2) (LinearMap.range (β y)) = 2
          · right; refine ⟨hy0, S, hS, Or.inr ⟨by rw [h2, hP], ?_⟩⟩
            simp only [wt, huv0, h2, ite_false, ite_true]
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos (by omega))
          · left; simp [wt, huv0, h3, h2]
    · rw [sum_via_eS]
      -- On each nonzero `(u, v)`, compute the slice sum over `z : H₀`.
      have hslice : ∀ uv : ZMod 2 × ZMod 2, uv ≠ (0, 0) →
          1792 ≤ ∑ z : H₀, wt (eS (uv, z)) := by
        intro ⟨u, v⟩ huv0
        have huv : u ≠ 0 ∨ v ≠ 0 := by
          by_contra hall; push Not at hall; exact huv0 (Prod.ext hall.1 hall.2)
        let e0 := u • e₁ + v • e₂
        -- 3 bad affine subspaces in `H₀` for `(1, 0), (0, 1), (1, 1)` (each size ≤ `p^(s-4) = 2`):
        let bad1 := Finset.univ.filter fun z : H₀ =>
          (pullForm β χ₁ e0).comp H₀.subtype + resH χ₁ z = 0
        let bad2 := Finset.univ.filter fun z : H₀ =>
          (pullForm β χ₂ e0).comp H₀.subtype + resH χ₂ z = 0
        let bad3 := Finset.univ.filter fun z : H₀ =>
          (pullForm β (χ₁ + χ₂) e0).comp H₀.subtype + resH (χ₁ + χ₂) z = 0
        have hbad_le : ∀ (c₁ c₂ : ZMod 2), (c₁ ≠ 0 ∨ c₂ ≠ 0) →
            (Finset.univ.filter fun z : H₀ =>
              (pullForm β (c₁ • χ₁ + c₂ • χ₂) e0).comp H₀.subtype +
                resH (c₁ • χ₁ + c₂ • χ₂) z = 0).card ≤ 2 := by
          intro c₁ c₂ hne
          have hle := card_affine_preimage_le (resH (c₁ • χ₁ + c₂ • χ₂)) ⊥
            ((pullForm β (c₁ • χ₁ + c₂ • χ₂) e0).comp H₀.subtype)
            (hres_rk2 c₁ c₂ hne) (by rw [finrank_bot])
          have heq : (Finset.univ.filter fun z : H₀ =>
              (pullForm β (c₁ • χ₁ + c₂ • χ₂) e0).comp H₀.subtype +
                resH (c₁ • χ₁ + c₂ • χ₂) z = 0) =
            (Finset.univ.filter fun z : H₀ =>
              (pullForm β (c₁ • χ₁ + c₂ • χ₂) e0).comp H₀.subtype +
                resH (c₁ • χ₁ + c₂ • χ₂) z ∈ (⊥ : Submodule (ZMod 2) _)) := by
            ext z; simp
          rw [heq]
          refine hle.trans ?_
          have : Module.finrank (ZMod 2) H₀ - 2 + 0 = 1 := by omega
          rw [this]; norm_num
        have hb1 : bad1.card ≤ 2 := by simpa [bad1] using hbad_le 1 0 (Or.inl one_ne_zero)
        have hb2 : bad2.card ≤ 2 := by simpa [bad2] using hbad_le 0 1 (Or.inr one_ne_zero)
        have hb3 : bad3.card ≤ 2 := by simpa [bad3] using hbad_le 1 1 (Or.inl one_ne_zero)
        -- For `z ∉ bad1`: `ρ(e0 + z) ≥ 2`!
        have hrho_ge2 : ∀ z : H₀, z ∉ bad1 →
            2 ≤ Module.finrank (ZMod 2) (LinearMap.range (β (eS ((u, v), z)))) := by
          intro z hz
          have hy : a (eS ((u, v), z)) ≠ 0 ∨ b (eS ((u, v), z)) ≠ 0 := by
            have h1 : a (eS ((u, v), z)) = u :=
              congrArg (fun p => p.1.1) (eS.symm_apply_apply ((u, v), z))
            have h2 : b (eS ((u, v), z)) = v :=
              congrArg (fun p => p.1.2) (eS.symm_apply_apply ((u, v), z))
            rw [h1, h2]; exact huv
          have hge := rho_ge_one_add_finrank_H0 β χ₀ a b hab_ind hη hy (fun _ : Fin 1 => χ₁)
          have hne : (pullForm β χ₁ (eS ((u, v), z))).comp H₀.subtype ≠ 0 := by
            intro h0; apply hz; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            ext w
            have hw := LinearMap.congr_fun h0 w
            simpa [eS, slopeEquiv, e0, pullForm, resH, map_add] using hw
          have h1 : 1 ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
              (Set.range fun _ : Fin 1 => (pullForm β χ₁ (eS ((u, v), z))).comp H₀.subtype)) := by
            rw [finrank_span_eq_card (linearIndependent_unique_iff.mpr hne), Fintype.card_fin]
          dsimp only at hge; dsimp only [H₀] at h1
          omega
        -- For `z ∉ bad1 ∪ bad2 ∪ bad3`: `ρ(e0 + z) = 3`! (Only 3 nonzero combos at `p = 2`!)
        have hrho_eq3 : ∀ z : H₀, z ∉ bad1 ∪ bad2 ∪ bad3 →
            Module.finrank (ZMod 2) (LinearMap.range (β (eS ((u, v), z)))) = 3 := by
          intro z hz
          have hy : a (eS ((u, v), z)) ≠ 0 ∨ b (eS ((u, v), z)) ≠ 0 := by
            have h1 : a (eS ((u, v), z)) = u :=
              congrArg (fun p => p.1.1) (eS.symm_apply_apply ((u, v), z))
            have h2 : b (eS ((u, v), z)) = v :=
              congrArg (fun p => p.1.2) (eS.symm_apply_apply ((u, v), z))
            rw [h1, h2]; exact huv
          have hge := rho_ge_one_add_finrank_H0 β χ₀ a b hab_ind hη hy ![χ₁, χ₂]
          have hli : LinearIndependent (ZMod 2) (fun i : Fin 2 =>
              (pullForm β (![χ₁, χ₂] i) (eS ((u, v), z))).comp H₀.subtype) := by
            rw [Fintype.linearIndependent_iff]
            intro g hg
            rw [Fin.sum_univ_two] at hg
            have hzero_comb : (pullForm β (g 0 • χ₁ + g 1 • χ₂) e0).comp H₀.subtype +
                resH (g 0 • χ₁ + g 1 • χ₂) z = 0 := by
              ext w
              have hw := LinearMap.congr_fun hg w
              simp only [eS, slopeEquiv, e0, pullForm, resH, map_add, map_smul,
                LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
                LinearMap.llcomp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
                Submodule.coe_subtype, LinearEquiv.coe_mk, Matrix.cons_val_zero,
                Matrix.cons_val_one, smul_eq_mul] at hw ⊢
              linear_combination hw
            have hboth0 : g 0 = 0 ∧ g 1 = 0 := by
              rcases zmod2_cases (g 0) with g0 | g0 <;> rcases zmod2_cases (g 1) with g1 | g1
              · exact ⟨g0, g1⟩
              · exfalso; apply hz; refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                simpa [g0, g1] using hzero_comb
              · exfalso; apply hz; refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                simpa [g0, g1] using hzero_comb
              · exfalso; apply hz; refine Finset.mem_union_right _ ?_
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                simpa [g0, g1] using hzero_comb
            intro i; fin_cases i; exact hboth0.1; exact hboth0.2
          have h2 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun i : Fin 2 =>
              (pullForm β (![χ₁, χ₂] i) (eS ((u, v), z))).comp H₀.subtype)) = 2 := by
            rw [finrank_span_eq_card hli, Fintype.card_fin]
          have hle3 : Module.finrank (ZMod 2) (LinearMap.range (β (eS ((u, v), z)))) ≤ 3 :=
            (Submodule.finrank_le _).trans (le_of_eq hP)
          dsimp only at hge; dsimp only [H₀] at h2; rw [h2] at hge
          omega
        let S3 := Finset.univ \ (bad1 ∪ bad2 ∪ bad3)
        let S2 := (Finset.univ \ bad1) \ S3
        have hS3_card : 2 ≤ S3.card := by
          have hu_le : (bad1 ∪ bad2 ∪ bad3).card ≤ 6 :=
            (Finset.card_union_le _ _).trans
              (Nat.add_le_add ((Finset.card_union_le _ _).trans (by omega)) hb3)
          rw [Finset.card_sdiff, Finset.inter_univ, hcardH0, hs_eq5]; omega
        have hS2_sub : S3 ⊆ Finset.univ \ bad1 := by
          intro z hz; simp only [S3, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_union, not_or] at hz ⊢
          exact hz.1.1
        have hS1_card : 6 ≤ (Finset.univ \ bad1).card := by
          rw [Finset.card_sdiff, Finset.inter_univ, hcardH0, hs_eq5]; omega
        have hwt_S3 : ∀ z ∈ S3, 512 ≤ wt (eS ((u, v), z)) := fun z hz => by
          have h3 := hrho_eq3 z (Finset.mem_sdiff.mp hz).2
          simp only [wt, eS.symm_apply_apply, huv0, h3, ite_false, ite_true, hs_eq5]
          norm_num
        have hwt_S2 : ∀ z ∈ S2, 192 ≤ wt (eS ((u, v), z)) := fun z hz => by
          have hz1 : z ∉ bad1 := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz).1).2
          have hge2 := hrho_ge2 z hz1
          have hle3 : Module.finrank (ZMod 2) (LinearMap.range (β (eS ((u, v), z)))) ≤ 3 :=
            (Submodule.finrank_le _).trans (le_of_eq hP)
          by_cases h3 : Module.finrank (ZMod 2) (LinearMap.range (β (eS ((u, v), z)))) = 3
          · simp only [wt, eS.symm_apply_apply, huv0, h3, ite_false, ite_true, hs_eq5]
            norm_num
          · have h2 : Module.finrank (ZMod 2) (LinearMap.range (β (eS ((u, v), z)))) = 2 := by
              omega
            simp only [wt, eS.symm_apply_apply, huv0, h2, ite_false, ite_true, hs_eq5]
            norm_num
        have hdisj : Disjoint S3 S2 := disjoint_sdiff_self_right
        have hunion : S3 ∪ S2 = Finset.univ \ bad1 := Finset.union_sdiff_of_subset hS2_sub
        have hS2_card : 6 ≤ S3.card + S2.card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]; exact hS1_card
        calc 1792 = 2 * 512 + 4 * 192 := by norm_num
          _ ≤ S3.card * 512 + S2.card * 192 := by omega
          _ = ∑ _z ∈ S3, 512 + ∑ _z ∈ S2, 192 := by simp [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ z ∈ S3, wt (eS ((u, v), z)) + ∑ z ∈ S2, wt (eS ((u, v), z)) :=
              Nat.add_le_add (Finset.sum_le_sum hwt_S3) (Finset.sum_le_sum hwt_S2)
          _ = ∑ z ∈ S3 ∪ S2, wt (eS ((u, v), z)) := (Finset.sum_union hdisj).symm
          _ ≤ ∑ z : H₀, wt (eS ((u, v), z)) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have hnz_uv : (Finset.univ.erase ((0 : ZMod 2), (0 : ZMod 2))).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
          ZMod.card]
      calc 2 ^ (s + 7) = 4096 := by rw [hs_eq5]; norm_num
        _ ≤ 3 * 1792 := by norm_num
        _ = ∑ _uv ∈ Finset.univ.erase ((0 : ZMod 2), (0 : ZMod 2)), 1792 := by
            rw [Finset.sum_const, smul_eq_mul, hnz_uv]
        _ ≤ ∑ uv ∈ Finset.univ.erase ((0 : ZMod 2), (0 : ZMod 2)),
              ∑ z : H₀, wt (eS (uv, z)) :=
            Finset.sum_le_sum fun uv huv => hslice uv (Finset.mem_erase.mp huv).1
        _ ≤ ∑ uv : ZMod 2 × ZMod 2, ∑ z : H₀, wt (eS (uv, z)) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  · -- `3 ≤ p ∨ 6 ≤ s`: `(p² - 1)³ * p^(2s - 3) ≥ p^(s + 7)` using `ρ ≥ 2` points from `χ₁`!
    have hbig : 3 ≤ p ∨ 6 ≤ s := by have := hp.two_le; omega
    let wt : L → ℕ := fun y =>
      let uv := (eS.symm y).1
      if uv = (0, 0) then 0
      else if 2 ≤ Module.finrank (ZMod p) (LinearMap.range (β y)) then
        (p ^ 2 - 1) * p ^ (s + 1)
      else 0
    refine ⟨wt, fun y => ?_, ?_⟩
    · by_cases huv0 : (eS.symm y).1 = (0, 0)
      · left; simp [wt, huv0]
      · have huv : (eS.symm y).1.1 ≠ 0 ∨ (eS.symm y).1.2 ≠ 0 := by
          by_contra hall; push Not at hall; exact huv0 (Prod.ext hall.1 hall.2)
        obtain ⟨hy0, S, hS, hd2⟩ := hvalid_d2 (eS.symm y).1.1 (eS.symm y).1.2 (eS.symm y).2 huv
        rw [eS.apply_symm_apply] at hy0 hS
        by_cases hge2 : 2 ≤ Module.finrank (ZMod p) (LinearMap.range (β y))
        · have hle3 : Module.finrank (ZMod p) (LinearMap.range (β y)) ≤ 3 :=
            (Submodule.finrank_le _).trans (le_of_eq hP)
          right
          by_cases h3 : Module.finrank (ZMod p) (LinearMap.range (β y)) = 3
          · refine ⟨hy0, S, hS, Or.inl ⟨by rw [h3, hP], ?_⟩⟩
            simp only [wt, huv0, hge2, ite_false, ite_true]
            calc (p ^ 2 - 1) * p ^ (s + 1)
                ≤ p ^ 2 * p ^ (s + 1) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
              _ = p ^ (s + 3) := by rw [← pow_add]; congr 1; omega
              _ ≤ p ^ (m + s + 3 - _) := Nat.pow_le_pow_right hp.pos (by omega)
          · refine ⟨hy0, S, hS, Or.inr ⟨by omega, ?_⟩⟩
            simp only [wt, huv0, hge2, ite_false, ite_true]
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos (by omega))
        · left; simp [wt, huv0, hge2]
    · rw [sum_via_eS]
      have hslice : ∀ uv : ZMod p × ZMod p, uv ≠ (0, 0) →
          (p ^ 2 - 1) * p ^ (s - 4) * ((p ^ 2 - 1) * p ^ (s + 1)) ≤
            ∑ z : H₀, wt (eS (uv, z)) := by
        intro ⟨u, v⟩ huv0
        have huv : u ≠ 0 ∨ v ≠ 0 := by
          by_contra hall; push Not at hall; exact huv0 (Prod.ext hall.1 hall.2)
        let e0 := u • e₁ + v • e₂
        let bad1 := Finset.univ.filter fun z : H₀ =>
          (pullForm β χ₁ e0).comp H₀.subtype + resH χ₁ z = 0
        have hb1 : bad1.card ≤ p ^ (s - 4) := by
          have hrk1 : 2 ≤ Module.finrank (ZMod p) (LinearMap.range (resH χ₁)) := by
            have h := hres_rk2 1 0 (Or.inl one_ne_zero)
            rw [one_smul, zero_smul, add_zero] at h; exact h
          have hle := card_affine_preimage_le (resH χ₁) ⊥
            ((pullForm β χ₁ e0).comp H₀.subtype) hrk1 (by rw [finrank_bot])
          have heq : bad1 = Finset.univ.filter fun z : H₀ =>
              (pullForm β χ₁ e0).comp H₀.subtype + resH χ₁ z ∈ (⊥ : Submodule (ZMod p) _) := by
            ext z; simp [bad1]
          rw [heq]; refine hle.trans (Nat.pow_le_pow_right hp.pos (by omega))
        have hgood : (p ^ 2 - 1) * p ^ (s - 4) ≤ (Finset.univ \ bad1).card := by
          rw [Finset.card_sdiff, Finset.inter_univ, hcardH0]
          have heq : (p ^ 2 - 1) * p ^ (s - 4) + p ^ (s - 4) = p ^ (s - 2) := by
            have hp2 : 1 ≤ p ^ 2 := by nlinarith [hp.two_le]
            calc (p ^ 2 - 1) * p ^ (s - 4) + p ^ (s - 4)
                = ((p ^ 2 - 1) + 1) * p ^ (s - 4) := by ring
              _ = p ^ 2 * p ^ (s - 4) := by rw [Nat.sub_add_cancel hp2]
              _ = p ^ (s - 2) := by rw [← pow_add]; congr 1; omega
          omega
        have hwt_g : ∀ z ∈ Finset.univ \ bad1,
            (p ^ 2 - 1) * p ^ (s + 1) ≤ wt (eS ((u, v), z)) := fun z hz => by
          have hz1 : z ∉ bad1 := (Finset.mem_sdiff.mp hz).2
          have hy : a (eS ((u, v), z)) ≠ 0 ∨ b (eS ((u, v), z)) ≠ 0 := by
            have h1 : a (eS ((u, v), z)) = u :=
              congrArg (fun p => p.1.1) (eS.symm_apply_apply ((u, v), z))
            have h2 : b (eS ((u, v), z)) = v :=
              congrArg (fun p => p.1.2) (eS.symm_apply_apply ((u, v), z))
            rw [h1, h2]; exact huv
          have hge := rho_ge_one_add_finrank_H0 β χ₀ a b hab_ind hη hy (fun _ : Fin 1 => χ₁)
          have hne : (pullForm β χ₁ (eS ((u, v), z))).comp H₀.subtype ≠ 0 := by
            intro h0; apply hz1; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            ext w; have hw := LinearMap.congr_fun h0 w
            simpa [eS, slopeEquiv, e0, pullForm, resH, map_add] using hw
          have h1 : 1 ≤ Module.finrank (ZMod p) (Submodule.span (ZMod p)
              (Set.range fun _ : Fin 1 => (pullForm β χ₁ (eS ((u, v), z))).comp H₀.subtype)) := by
            rw [finrank_span_eq_card (linearIndependent_unique_iff.mpr hne), Fintype.card_fin]
          have hge2 : 2 ≤ Module.finrank (ZMod p) (LinearMap.range (β (eS ((u, v), z)))) := by
            dsimp only [H₀] at hge h1; omega
          simp only [wt, eS.symm_apply_apply, huv0, hge2, ite_false, ite_true]
          exact le_rfl
        calc (p ^ 2 - 1) * p ^ (s - 4) * ((p ^ 2 - 1) * p ^ (s + 1))
            ≤ (Finset.univ \ bad1).card * ((p ^ 2 - 1) * p ^ (s + 1)) :=
              Nat.mul_le_mul_right _ hgood
          _ = ∑ _z ∈ Finset.univ \ bad1, (p ^ 2 - 1) * p ^ (s + 1) := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ z ∈ Finset.univ \ bad1, wt (eS ((u, v), z)) := Finset.sum_le_sum hwt_g
          _ ≤ ∑ z : H₀, wt (eS ((u, v), z)) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have hnz_uv : (Finset.univ.erase ((0 : ZMod p), (0 : ZMod p))).card = p ^ 2 - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
          ZMod.card, sq]
      have harith : p ^ (s + 7) ≤ (p ^ 2 - 1) ^ 3 * p ^ (2 * s - 3) := by
        rcases hbig with hp3 | hs6
        · have hc : p ^ 5 ≤ (p ^ 2 - 1) ^ 3 := by
            have h1 : 1 ≤ p ^ 2 := by nlinarith
            zify [h1]
            nlinarith [sq_nonneg ((p : ℤ) - 3), sq_nonneg ((p : ℤ) ^ 2)]
          calc p ^ (s + 7) ≤ p ^ 5 * p ^ (2 * s - 3) := by
                rw [← pow_add]; exact Nat.pow_le_pow_right hp.pos (by omega)
            _ ≤ (p ^ 2 - 1) ^ 3 * p ^ (2 * s - 3) := Nat.mul_le_mul_right _ hc
        · have hc : p ^ 4 ≤ (p ^ 2 - 1) ^ 3 := by
            have hp2 := hp.two_le
            have h1 : 1 ≤ p ^ 2 := by nlinarith
            zify [h1]
            nlinarith [sq_nonneg ((p : ℤ) - 2), sq_nonneg ((p : ℤ) ^ 2)]
          calc p ^ (s + 7) ≤ p ^ 4 * p ^ (2 * s - 3) := by
                rw [← pow_add]; exact Nat.pow_le_pow_right hp.pos (by omega)
            _ ≤ (p ^ 2 - 1) ^ 3 * p ^ (2 * s - 3) := Nat.mul_le_mul_right _ hc
      calc p ^ (s + 7) ≤ (p ^ 2 - 1) ^ 3 * p ^ (2 * s - 3) := harith
        _ = (p ^ 2 - 1) * ((p ^ 2 - 1) * p ^ (s - 4) * ((p ^ 2 - 1) * p ^ (s + 1))) := by
            rw [show (p ^ 2 - 1) * ((p ^ 2 - 1) * p ^ (s - 4) * ((p ^ 2 - 1) * p ^ (s + 1))) =
              (p ^ 2 - 1) ^ 3 * (p ^ (s - 4) * p ^ (s + 1)) by ring, ← pow_add,
              show (s - 4) + (s + 1) = 2 * s - 3 by omega]
        _ = ∑ _uv ∈ Finset.univ.erase ((0 : ZMod p), (0 : ZMod p)),
              (p ^ 2 - 1) * p ^ (s - 4) * ((p ^ 2 - 1) * p ^ (s + 1)) := by
            rw [Finset.sum_const, smul_eq_mul, hnz_uv]
        _ ≤ ∑ uv ∈ Finset.univ.erase ((0 : ZMod p), (0 : ZMod p)),
              ∑ z : H₀, wt (eS (uv, z)) :=
            Finset.sum_le_sum fun uv huv => hslice uv (Finset.mem_erase.mp huv).1
        _ ≤ ∑ uv : ZMod p × ZMod p, ∑ z : H₀, wt (eS (uv, z)) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

private theorem avg_three_forms_r1 {p : ℕ} [Fact p.Prime] {L P : Type*}
    [AddCommGroup L] [Module (ZMod p) L] [Finite L]
    [AddCommGroup P] [Module (ZMod p) P] [Finite P]
    (β : L →ₗ[ZMod p] L →ₗ[ZMod p] P) (hβ : ∀ x, β x x = 0)
    (hspan : Submodule.span (ZMod p) {w : P | ∃ x y, β x y = w} = ⊤)
    (hL : 4 ≤ Module.finrank (ZMod p) L) (hP : Module.finrank (ZMod p) P = 3)
    {m : ℕ} (hm : 3 ≤ m)
    (χ₀ χ₁ χ₂ : P →ₗ[ZMod p] ZMod p) (hχ₀_ne : χ₀ ≠ 0)
    (a b : L →ₗ[ZMod p] ZMod p)
    (hab_ind : ∀ c₁ c₂ : ZMod p, c₁ • a + c₂ • b = 0 → c₁ = 0 ∧ c₂ = 0)
    (hηp : ∀ x y : L, pullForm β χ₀ x y = a x * b y - a y * b x)
    (hres1_ne0 : ¬ ∀ u ∈ LinearMap.ker a ⊓ LinearMap.ker b,
      ∀ v ∈ LinearMap.ker a ⊓ LinearMap.ker b, pullForm β χ₁ u v = 0)
    (hχ2_H0 : ∀ u ∈ LinearMap.ker a ⊓ LinearMap.ker b,
      ∀ v ∈ LinearMap.ker a ⊓ LinearMap.ker b, pullForm β χ₂ u v = 0)
    (hχ2_not : χ₂ ∉ (ZMod p ∙ χ₀)) :
    letI : Fintype L := Fintype.ofFinite L
    ∃ wt : L → ℕ, (∀ y, validWeight β m (wt y) y) ∧
      p ^ (Module.finrank (ZMod p) L + 7) ≤ ∑ y : L, wt y := by
  classical
  let : Fintype L := Fintype.ofFinite L
  let : Fintype P := Fintype.ofFinite P
  have hp : p.Prime := Fact.out
  set s := Module.finrank (ZMod p) L
  have hpull_inj := pullForm_injective β hspan
  have hη : ∀ x y : L, χ₀ (β x y) = a x * b y - a y * b x := hηp
  obtain ⟨e₁, e₂, ha1, hb1, ha2, hb2⟩ := exists_dual_pair_of_indep a b hab_ind
  let H₀ : Submodule (ZMod p) L := LinearMap.ker a ⊓ LinearMap.ker b
  have : Finite (H₀ →ₗ[ZMod p] ZMod p) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let eS := slopeEquiv a b ha1 hb1 ha2 hb2
  have hdimH0 : Module.finrank (ZMod p) H₀ + 2 = s := by
    have h := LinearEquiv.finrank_eq eS
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at h
    dsimp only [H₀]
    omega
  have hcardH0 : (Finset.univ : Finset H₀).card = p ^ (s - 2) := by
    rw [card_univ_eq_pow_finrank (p := p), show Module.finrank (ZMod p) H₀ = s - 2 by omega]
  let resH : (P →ₗ[ZMod p] ZMod p) →ₗ[ZMod p] (H₀ →ₗ[ZMod p] H₀ →ₗ[ZMod p] ZMod p) :=
    { toFun := fun χ =>
        { toFun := fun u => (pullForm β χ u.1).comp H₀.subtype
          map_add' := fun _ _ => LinearMap.ext fun _ => by simp
          map_smul' := fun _ _ => LinearMap.ext fun _ => by simp }
      map_add' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => rfl }
  have hdualP : Module.finrank (ZMod p) (P →ₗ[ZMod p] ZMod p) = 3 := by
    rw [finrank_dual_eq, hP]
  have hvalid_d2 : ∀ (u v : ZMod p) (z : H₀), (u ≠ 0 ∨ v ≠ 0) →
      let y := eS ((u, v), z)
      y ≠ 0 ∧ ∃ S : Submodule (ZMod p) L, IsCompl (ZMod p ∙ y) S ∧
        Module.finrank (ZMod p)
          (Submodule.span (ZMod p) {w : P | ∃ x ∈ S, ∃ x' ∈ S, β x x' = w}) ≤ 2 := by
    intro u v z huv
    let y := eS ((u, v), z)
    have hay : a y = u := by
      have := congrArg (fun p => p.1.1) (eS.symm_apply_apply ((u, v), z)); exact this
    have hby : b y = v := by
      have := congrArg (fun p => p.1.2) (eS.symm_apply_apply ((u, v), z)); exact this
    have hy0 : y ≠ 0 := by
      rintro h0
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
      ∑ y : L, wt y = ∑ uv : ZMod p × ZMod p, ∑ z : H₀, wt (eS (uv, z)) := fun wt => by
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv eS (fun p => wt (eS p)) wt fun _ => rfl).symm

  have hres1_ne : resH χ₁ ≠ 0 := fun h0 => hres1_ne0 fun u hu v hv =>
    congrArg (fun f => f ⟨u, hu⟩ ⟨v, hv⟩) h0
  have hres1_rk2 : 2 ≤ Module.finrank (ZMod p) (LinearMap.range (resH χ₁)) := by
    have hpos : 0 < Module.finrank (ZMod p) (LinearMap.range (resH χ₁)) := by
      by_contra h0; push Not at h0
      have hbot : LinearMap.range (resH χ₁) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      apply hres1_ne; refine LinearMap.ext fun z => ?_
      exact (Submodule.mem_bot _).mp (hbot ▸ LinearMap.mem_range_self _ z)
    obtain ⟨k, hk⟩ := alt_even_rank (Module.finrank (ZMod p) H₀) rfl (resH χ₁)
      (fun z => by simp [resH, pullForm, hβ])
    omega
  have hχ02_ind : LinearIndependent (ZMod p) ![χ₀, χ₂] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    rw [Fin.sum_univ_two] at hg
    by_cases hg1 : g 1 = 0
    · rw [hg1, zero_smul, add_zero] at hg
      have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right hχ₀_ne
      intro i; fin_cases i; exact hg0; exact hg1
    · exfalso; apply hχ2_not
      have hχ2_eq : χ₂ = (-((g 1)⁻¹ * g 0)) • χ₀ := by
        ext x; have hx := LinearMap.congr_fun hg x
        simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at hx ⊢
        have hinv : (g 1)⁻¹ * g 1 = 1 := inv_mul_cancel₀ hg1
        linear_combination (g 1)⁻¹ * hx - χ₂ x * hinv
      rw [hχ2_eq]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self χ₀)
  -- Define the constant-row map `c₂ : ZMod p × ZMod p → (H₀ →ₗ ZMod p)`.
  let c₂ : ZMod p × ZMod p → (H₀ →ₗ[ZMod p] ZMod p) := fun uv =>
    (pullForm β χ₂ (uv.1 • e₁ + uv.2 • e₂)).comp H₀.subtype
  -- Combined injectivity: `c₂ (1, 0) = 0 ∧ c₂ (0, 1) = 0` is IMPOSSIBLE!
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
  -- Helper: for any nonzero `uv` with `c₂ uv ≠ 0`, `z ∈ H₀` has `ρ ≥ 2` always, and `ρ = 3`
  -- outside an affine preimage of `span {c₂ uv}` of size `≤ p ^ (s - 3)`!
  have hactive_count : ∀ uv : ZMod p × ZMod p, uv ≠ (0, 0) → c₂ uv ≠ 0 →
      ∃ S3 : Finset H₀, (p - 1) * p ^ (s - 3) ≤ S3.card ∧
        (∀ z ∈ S3, Module.finrank (ZMod p) (LinearMap.range (β (eS (uv, z)))) = 3) ∧
        (∀ z : H₀, 2 ≤ Module.finrank (ZMod p) (LinearMap.range (β (eS (uv, z))))) := by
    intro ⟨u, v⟩ huv0 hc2_ne
    have huv : u ≠ 0 ∨ v ≠ 0 := by
      by_contra hall; push Not at hall; exact huv0 (Prod.ext hall.1 hall.2)
    let e0 := u • e₁ + v • e₂
    have h2_eq : ∀ z : H₀, (pullForm β χ₂ (eS ((u, v), z))).comp H₀.subtype = c₂ (u, v) := by
      intro z; ext w
      change pullForm β χ₂ (e0 + z.1) w.1 = pullForm β χ₂ e0 w.1
      rw [map_add, LinearMap.add_apply, hχ2_H0 z.1 z.2 w.1 w.2, add_zero]
    have h1_eq : ∀ z : H₀, (pullForm β χ₁ (eS ((u, v), z))).comp H₀.subtype =
        (pullForm β χ₁ e0).comp H₀.subtype + resH χ₁ z := by
      intro z; ext w; simp [eS, slopeEquiv, e0, pullForm, resH, map_add]
    have hge2_all : ∀ z : H₀,
        2 ≤ Module.finrank (ZMod p) (LinearMap.range (β (eS ((u, v), z)))) := fun z => by
      have hy : a (eS ((u, v), z)) ≠ 0 ∨ b (eS ((u, v), z)) ≠ 0 := by
        have h1 : a (eS ((u, v), z)) = u :=
          congrArg (fun p => p.1.1) (eS.symm_apply_apply ((u, v), z))
        have h2 : b (eS ((u, v), z)) = v :=
          congrArg (fun p => p.1.2) (eS.symm_apply_apply ((u, v), z))
        rw [h1, h2]; exact huv
      have hge := rho_ge_one_add_finrank_H0 β χ₀ a b hab_ind hη hy (fun _ : Fin 1 => χ₂)
      have h1 : 1 ≤ Module.finrank (ZMod p) (Submodule.span (ZMod p)
          (Set.range fun _ : Fin 1 => (pullForm β χ₂ (eS ((u, v), z))).comp H₀.subtype)) := by
        rw [finrank_span_eq_card (linearIndependent_unique_iff.mpr (by rw [h2_eq]; exact hc2_ne)),
          Fintype.card_fin]
      dsimp only [H₀] at hge h1; omega
    let bad := Finset.univ.filter fun z : H₀ =>
      (pullForm β χ₁ e0).comp H₀.subtype + resH χ₁ z ∈ (ZMod p ∙ c₂ (u, v))
    have hbad_le : bad.card ≤ p ^ (s - 3) := by
      have hle := card_affine_preimage_le (resH χ₁) (ZMod p ∙ c₂ (u, v))
        ((pullForm β χ₁ e0).comp H₀.subtype) hres1_rk2 (by rw [finrank_span_singleton hc2_ne])
      refine hle.trans (Nat.pow_le_pow_right hp.pos (by omega))
    refine ⟨Finset.univ \ bad, ?_, fun z hz => ?_, hge2_all⟩
    · rw [Finset.card_sdiff, Finset.inter_univ, hcardH0]
      have hmul : (p - 1) * p ^ (s - 3) + p ^ (s - 3) = p ^ (s - 2) := by
        calc (p - 1) * p ^ (s - 3) + p ^ (s - 3)
            = ((p - 1) + 1) * p ^ (s - 3) := by ring
          _ = p * p ^ (s - 3) := by rw [Nat.sub_add_cancel hp.one_le]
          _ = p ^ (s - 2) := by rw [← pow_succ']; congr 1; omega
      omega
    · have hz' : (pullForm β χ₁ (eS ((u, v), z))).comp H₀.subtype ∉ (ZMod p ∙ c₂ (u, v)) := by
        rw [h1_eq]; simpa [bad] using (Finset.mem_sdiff.mp hz).2
      have hy : a (eS ((u, v), z)) ≠ 0 ∨ b (eS ((u, v), z)) ≠ 0 := by
        have h1 : a (eS ((u, v), z)) = u :=
          congrArg (fun p => p.1.1) (eS.symm_apply_apply ((u, v), z))
        have h2 : b (eS ((u, v), z)) = v :=
          congrArg (fun p => p.1.2) (eS.symm_apply_apply ((u, v), z))
        rw [h1, h2]; exact huv
      have hge := rho_ge_one_add_finrank_H0 β χ₀ a b hab_ind hη hy ![χ₁, χ₂]
      have hli : LinearIndependent (ZMod p) (fun i : Fin 2 =>
          (pullForm β (![χ₁, χ₂] i) (eS ((u, v), z))).comp H₀.subtype) := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        rw [Fin.sum_univ_two] at hg
        change g 0 • (pullForm β χ₁ (eS ((u, v), z))).comp H₀.subtype +
          g 1 • (pullForm β χ₂ (eS ((u, v), z))).comp H₀.subtype = 0 at hg
        rw [h2_eq] at hg
        by_cases hg0 : g 0 = 0
        · rw [hg0, zero_smul, zero_add] at hg
          have hg1 : g 1 = 0 := (smul_eq_zero.mp hg).resolve_right hc2_ne
          intro i; fin_cases i; exact hg0; exact hg1
        · exfalso; apply hz'
          have heq : (pullForm β χ₁ (eS ((u, v), z))).comp H₀.subtype =
              (-((g 0)⁻¹ * g 1)) • c₂ (u, v) := by
            ext x; have hx := LinearMap.congr_fun hg x
            simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
              smul_eq_mul] at hx ⊢
            have hinv : (g 0)⁻¹ * g 0 = 1 := inv_mul_cancel₀ hg0
            linear_combination (g 0)⁻¹ * hx -
              (((pullForm β χ₁ (eS ((u, v), z))).comp H₀.subtype) x) * hinv
          rw [heq]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      have h2 : Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range fun i : Fin 2 =>
          (pullForm β (![χ₁, χ₂] i) (eS ((u, v), z))).comp H₀.subtype)) = 2 := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      have hle3 : Module.finrank (ZMod p) (LinearMap.range (β (eS ((u, v), z)))) ≤ 3 :=
        (Submodule.finrank_le _).trans (le_of_eq hP)
      dsimp only at hge; dsimp only [H₀] at h2; rw [h2] at hge
      omega
  -- Split: either `c₂` never vanishes on nonzero `uv` (Case 1a),
  -- or `c₂ (u₀, v₀) = 0` for some nonzero `(u₀, v₀)` (Case 1b).
  by_cases hall_act : ∀ uv : ZMod p × ZMod p, uv ≠ (0, 0) → c₂ uv ≠ 0
  · let wt : L → ℕ := fun y =>
      if (eS.symm y).1 = (0, 0) then 0
      else if Module.finrank (ZMod p) (LinearMap.range (β y)) = 3 then p ^ (s + 4)
      else if Module.finrank (ZMod p) (LinearMap.range (β y)) = 2 then (p ^ 2 - 1) * p ^ (s + 1)
      else 0
    refine ⟨wt, fun y => ?_, ?_⟩
    · by_cases huv0 : (eS.symm y).1 = (0, 0)
      · left; simp [wt, huv0]
      · have huv : (eS.symm y).1.1 ≠ 0 ∨ (eS.symm y).1.2 ≠ 0 := by
          by_contra hall; push Not at hall; exact huv0 (Prod.ext hall.1 hall.2)
        obtain ⟨hy0, S, hS, hd2⟩ := hvalid_d2 (eS.symm y).1.1 (eS.symm y).1.2 (eS.symm y).2 huv
        rw [eS.apply_symm_apply] at hy0 hS
        by_cases h3 : Module.finrank (ZMod p) (LinearMap.range (β y)) = 3
        · right; refine ⟨hy0, S, hS, Or.inl ⟨by rw [h3, hP], ?_⟩⟩
          simp only [wt, huv0, h3, ite_false, ite_true]
          exact Nat.pow_le_pow_right hp.pos (by omega)
        · by_cases h2 : Module.finrank (ZMod p) (LinearMap.range (β y)) = 2
          · right; refine ⟨hy0, S, hS, Or.inr ⟨by rw [h2, hP], ?_⟩⟩
            simp only [wt, huv0, h2, ite_false, ite_true]
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos (by omega))
          · left; simp [wt, huv0, h3, h2]
    · rw [sum_via_eS]
      have hslice : ∀ uv : ZMod p × ZMod p, uv ≠ (0, 0) →
          ((p - 1) * p ^ 3 + (p ^ 2 - 1)) * p ^ (2 * s - 2) ≤ ∑ z : H₀, wt (eS (uv, z)) := by
        intro uv huv0
        obtain ⟨S3, hS3_card, hS3_rho, hall_ge2⟩ := hactive_count uv huv0 (hall_act uv huv0)
        have hwt_S3 : ∀ z ∈ S3, p ^ (s + 4) ≤ wt (eS (uv, z)) := fun z hz => by
          simp only [wt, eS.symm_apply_apply, huv0, hS3_rho z hz, ite_false, ite_true]
          exact le_rfl
        have hwt_rest : ∀ z ∈ Finset.univ \ S3, (p ^ 2 - 1) * p ^ (s + 1) ≤ wt (eS (uv, z)) := by
          intro z _
          have hge2 := hall_ge2 z
          have hle3 : Module.finrank (ZMod p) (LinearMap.range (β (eS (uv, z)))) ≤ 3 :=
            (Submodule.finrank_le _).trans (le_of_eq hP)
          by_cases h3 : Module.finrank (ZMod p) (LinearMap.range (β (eS (uv, z)))) = 3
          · simp only [wt, eS.symm_apply_apply, huv0, h3, ite_false, ite_true]
            calc (p ^ 2 - 1) * p ^ (s + 1) ≤ p ^ 2 * p ^ (s + 1) :=
                  Nat.mul_le_mul_right _ (Nat.sub_le _ _)
              _ = p ^ (s + 3) := by rw [← pow_add]; congr 1; omega
              _ ≤ p ^ (s + 4) := Nat.pow_le_pow_right hp.pos (by omega)
          · have h2 : Module.finrank (ZMod p) (LinearMap.range (β (eS (uv, z)))) = 2 := by omega
            simp only [wt, eS.symm_apply_apply, huv0, h2, ite_false, ite_true]
            exact le_rfl
        have hS3_le : S3.card ≤ p ^ (s - 2) := (Finset.card_le_univ S3).trans (le_of_eq hcardH0)
        have hcomp : (Finset.univ \ S3).card = p ^ (s - 2) - S3.card := by
          rw [Finset.card_sdiff, Finset.inter_univ, hcardH0]
        have hstep : (p ^ 2 - 1) * p ^ (s + 1) ≤ p ^ (s + 4) := by
          calc (p ^ 2 - 1) * p ^ (s + 1) ≤ p ^ 2 * p ^ (s + 1) :=
                Nat.mul_le_mul_right _ (Nat.sub_le _ _)
            _ = p ^ (s + 3) := by rw [← pow_add]; congr 1; omega
            _ ≤ p ^ (s + 4) := Nat.pow_le_pow_right hp.pos (by omega)
        have hmono : ((p - 1) * p ^ (s - 3)) * p ^ (s + 4) +
            p ^ (s - 3) * ((p ^ 2 - 1) * p ^ (s + 1)) ≤
            S3.card * p ^ (s + 4) + (p ^ (s - 2) - S3.card) * ((p ^ 2 - 1) * p ^ (s + 1)) := by
          have hsplit : (p - 1) * p ^ (s - 3) + p ^ (s - 3) = p ^ (s - 2) := by
            calc (p - 1) * p ^ (s - 3) + p ^ (s - 3)
                = ((p - 1) + 1) * p ^ (s - 3) := by ring
              _ = p * p ^ (s - 3) := by rw [Nat.sub_add_cancel hp.one_le]
              _ = p ^ (s - 2) := by rw [← pow_succ']; congr 1; omega
          have h1 : 1 ≤ p := hp.one_le
          have h2 : 1 ≤ p ^ 2 := by nlinarith [hp.two_le]
          zify [hS3_le, hS3_card, h1, h2]
          have hstep' : (((p ^ 2 - 1) * p ^ (s + 1) : ℕ) : ℤ) ≤ (p ^ (s + 4) : ℤ) := by
            exact_mod_cast hstep
          have hsplit' : (((p - 1) * p ^ (s - 3) : ℕ) : ℤ) + (p ^ (s - 3) : ℤ) =
              (p ^ (s - 2) : ℤ) := by exact_mod_cast hsplit
          have hcard' : (((p - 1) * p ^ (s - 3) : ℕ) : ℤ) ≤ (S3.card : ℤ) := by
            exact_mod_cast hS3_card
          zify [h1, h2] at hstep' hsplit' hcard'
          have hprod := mul_nonneg (sub_nonneg.mpr hcard') (sub_nonneg.mpr hstep')
          rw [← hsplit']; linarith [hprod]
        have heq_lhs : ((p - 1) * p ^ 3 + (p ^ 2 - 1)) * p ^ (2 * s - 2) =
            ((p - 1) * p ^ (s - 3)) * p ^ (s + 4) +
            p ^ (s - 3) * ((p ^ 2 - 1) * p ^ (s + 1)) := by
          have h1 : p ^ (s - 3) * p ^ (s + 4) = p ^ 3 * p ^ (2 * s - 2) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          have h2 : p ^ (s - 3) * p ^ (s + 1) = p ^ (2 * s - 2) := by
            rw [← pow_add]; congr 1; omega
          calc ((p - 1) * p ^ 3 + (p ^ 2 - 1)) * p ^ (2 * s - 2)
              = (p - 1) * (p ^ 3 * p ^ (2 * s - 2)) + (p ^ 2 - 1) * p ^ (2 * s - 2) := by ring
            _ = (p - 1) * (p ^ (s - 3) * p ^ (s + 4)) +
                (p ^ 2 - 1) * (p ^ (s - 3) * p ^ (s + 1)) := by rw [← h1, ← h2]
            _ = _ := by ring
        have hdisj : Disjoint S3 (Finset.univ \ S3) := disjoint_sdiff_self_right
        calc ((p - 1) * p ^ 3 + (p ^ 2 - 1)) * p ^ (2 * s - 2)
            = ((p - 1) * p ^ (s - 3)) * p ^ (s + 4) +
                p ^ (s - 3) * ((p ^ 2 - 1) * p ^ (s + 1)) := heq_lhs
          _ ≤ S3.card * p ^ (s + 4) +
                (Finset.univ \ S3).card * ((p ^ 2 - 1) * p ^ (s + 1)) := by
              rw [hcomp]; exact hmono
          _ = ∑ _z ∈ S3, p ^ (s + 4) +
                ∑ _z ∈ Finset.univ \ S3, (p ^ 2 - 1) * p ^ (s + 1) := by
              simp [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ z ∈ S3, wt (eS (uv, z)) + ∑ z ∈ Finset.univ \ S3, wt (eS (uv, z)) :=
              Nat.add_le_add (Finset.sum_le_sum hwt_S3) (Finset.sum_le_sum hwt_rest)
          _ = ∑ z : H₀, wt (eS (uv, z)) := by
              rw [← Finset.sum_union hdisj, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      have hnz_uv : (Finset.univ.erase ((0 : ZMod p), (0 : ZMod p))).card = p ^ 2 - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
          ZMod.card, sq]
      have hcoeff : p ^ 5 ≤ (p ^ 2 - 1) * ((p - 1) * p ^ 3 + (p ^ 2 - 1)) := by
        have hp2 := hp.two_le
        have h1 : 1 ≤ p := hp.one_le
        have h2 : 1 ≤ p ^ 2 := by nlinarith
        zify [h1, h2]
        nlinarith [sq_nonneg ((p : ℤ) - 2), sq_nonneg ((p : ℤ) ^ 2)]
      calc p ^ (s + 7)
          ≤ p ^ 5 * p ^ (2 * s - 2) := by
            rw [← pow_add]; exact Nat.pow_le_pow_right hp.pos (by omega)
        _ ≤ (p ^ 2 - 1) * ((p - 1) * p ^ 3 + (p ^ 2 - 1)) * p ^ (2 * s - 2) :=
            Nat.mul_le_mul_right _ hcoeff
        _ = (p ^ 2 - 1) * (((p - 1) * p ^ 3 + (p ^ 2 - 1)) * p ^ (2 * s - 2)) := by ring
        _ = ∑ _uv ∈ Finset.univ.erase ((0 : ZMod p), (0 : ZMod p)),
              ((p - 1) * p ^ 3 + (p ^ 2 - 1)) * p ^ (2 * s - 2) := by
            rw [Finset.sum_const, smul_eq_mul, hnz_uv]
        _ ≤ ∑ uv ∈ Finset.univ.erase ((0 : ZMod p), (0 : ZMod p)),
              ∑ z : H₀, wt (eS (uv, z)) :=
            Finset.sum_le_sum fun uv huv => hslice uv (Finset.mem_erase.mp huv).1
        _ ≤ ∑ uv : ZMod p × ZMod p, ∑ z : H₀, wt (eS (uv, z)) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  · -- Case 1b: some nonzero `(u₀, v₀)` has `c₂ (u₀, v₀) = 0`!
    -- Put `α₀ = (-v₀) • a + u₀ • b`: both `χ₀` and `χ₂` vanish on `ker α₀ × ker α₀` (`d ≤ 1`).
    -- And every `(u, v)` with `α₀ (u e₁ + v e₂) ≠ 0` (`p(p - 1)` of them) has `c₂ (u, v) ≠ 0`,
    -- giving `≥ (p - 1) p^(s - 3)` points with `ρ = 3, d ≤ 1`,
    -- total `≥ (p - 1)² p^(2s + 3) ≥ p^(s + 7)`.
    push Not at hall_act
    obtain ⟨⟨u₀, v₀⟩, huv0_ne, hc2_zero⟩ := hall_act
    have huv0 : u₀ ≠ 0 ∨ v₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact huv0_ne (Prod.ext hall.1 hall.2)
    let α₀ : L →ₗ[ZMod p] ZMod p := (-v₀) • a + u₀ • b
    have hd1 : Module.finrank (ZMod p) (Submodule.span (ZMod p)
        {w : P | ∃ x ∈ LinearMap.ker α₀, ∃ x' ∈ LinearMap.ker α₀, β x x' = w}) ≤ 1 := by
      have hd := d_add_le_of_indep_ann β (LinearMap.ker α₀) ![χ₀, χ₂] hχ02_ind
        fun i x hx x' hx' => by
        fin_cases i
        · change χ₀ (β x x') = 0
          rw [hη]
          exact wedge_eq_zero_on_ker_comb a b
            (huv0.elim Or.inr (Or.inl ∘ neg_ne_zero.mpr))
            (LinearMap.mem_ker.mp hx) (LinearMap.mem_ker.mp hx')
        · exact vanish_on_ker_slope a b ha1 hb1 ha2 hb2 huv0 (pullForm β χ₂)
            (fun w => by simp [pullForm, hβ]) hχ2_H0
            (fun z hz => by simpa [c₂] using LinearMap.congr_fun hc2_zero ⟨z, hz⟩)
            x hx x' hx'
      rw [hP] at hd; omega
    have hα_nz_c2 : ∀ u v : ZMod p, -v₀ * u + u₀ * v ≠ 0 → c₂ (u, v) ≠ 0 := by
      intro u v hdet h0
      -- Since `(u₀, v₀)` and `(u, v)` are independent in `𝔽_p²`, `c₂ (1, 0) = c₂ (0, 1) = 0`.
      have hc2_lin : ∀ r₁ r₂ : ZMod p, c₂ (r₁ * u₀ + r₂ * u, r₁ * v₀ + r₂ * v) = 0 := by
        intro r₁ r₂; ext z
        have hlin : (r₁ * u₀ + r₂ * u) • e₁ + (r₁ * v₀ + r₂ * v) • e₂ =
            r₁ • (u₀ • e₁ + v₀ • e₂) + r₂ • (u • e₁ + v • e₂) := by
          simp only [add_smul, smul_add, smul_smul]; abel
        change pullForm β χ₂ ((r₁ * u₀ + r₂ * u) • e₁ + (r₁ * v₀ + r₂ * v) • e₂) z.1 = 0
        rw [hlin, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          LinearMap.smul_apply]
        have h1 := LinearMap.congr_fun hc2_zero z
        have h2 := LinearMap.congr_fun h0 z
        change pullForm β χ₂ (u₀ • e₁ + v₀ • e₂) z.1 = 0 at h1
        change pullForm β χ₂ (u • e₁ + v • e₂) z.1 = 0 at h2
        rw [h1, h2, smul_zero, smul_zero, add_zero]
      apply hc2_not_both
      constructor
      · have h := hc2_lin (v * (-v₀ * u + u₀ * v)⁻¹) (-v₀ * (-v₀ * u + u₀ * v)⁻¹)
        have hx1 : v * (-v₀ * u + u₀ * v)⁻¹ * u₀ + -v₀ * (-v₀ * u + u₀ * v)⁻¹ * u = 1 := by
          have h1 : v * (-v₀ * u + u₀ * v)⁻¹ * u₀ + -v₀ * (-v₀ * u + u₀ * v)⁻¹ * u =
              (-v₀ * u + u₀ * v) * (-v₀ * u + u₀ * v)⁻¹ := by ring
          rw [h1, mul_inv_cancel₀ hdet]
        have hx2 : v * (-v₀ * u + u₀ * v)⁻¹ * v₀ + -v₀ * (-v₀ * u + u₀ * v)⁻¹ * v = 0 := by
          ring
        rwa [hx1, hx2] at h
      · have h := hc2_lin (-u * (-v₀ * u + u₀ * v)⁻¹) (u₀ * (-v₀ * u + u₀ * v)⁻¹)
        have hx1 : -u * (-v₀ * u + u₀ * v)⁻¹ * u₀ + u₀ * (-v₀ * u + u₀ * v)⁻¹ * u = 0 := by
          ring
        have hx2 : -u * (-v₀ * u + u₀ * v)⁻¹ * v₀ + u₀ * (-v₀ * u + u₀ * v)⁻¹ * v = 1 := by
          have h1 : -u * (-v₀ * u + u₀ * v)⁻¹ * v₀ + u₀ * (-v₀ * u + u₀ * v)⁻¹ * v =
              (-v₀ * u + u₀ * v) * (-v₀ * u + u₀ * v)⁻¹ := by ring
          rw [h1, mul_inv_cancel₀ hdet]
        rwa [hx1, hx2] at h
    let wt : L → ℕ := fun y =>
      if α₀ y = 0 then 0
      else if Module.finrank (ZMod p) (LinearMap.range (β y)) = 3 then p ^ (s + 5)
      else 0
    refine ⟨wt, fun y => ?_, ?_⟩
    · by_cases hα : α₀ y = 0
      · left; simp [wt, hα]
      · by_cases h3 : Module.finrank (ZMod p) (LinearMap.range (β y)) = 3
        · right
          have hy0 : y ≠ 0 := fun h0 => hα (by rw [h0, map_zero])
          refine ⟨hy0, LinearMap.ker α₀, isCompl_ker_of_ne_zero α₀ hα,
            Or.inl ⟨by rw [h3, hP], ?_⟩⟩
          simp only [wt, hα, h3, ite_false, ite_true]
          exact Nat.pow_le_pow_right hp.pos (by omega)
        · left; simp [wt, hα, h3]
    · rw [sum_via_eS]
      let goodUV := Finset.univ.filter fun uv : ZMod p × ZMod p => -v₀ * uv.1 + u₀ * uv.2 ≠ 0
      have hgoodUV_card : p * (p - 1) ≤ goodUV.card := by
        let f : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p :=
          (-v₀) • LinearMap.fst _ _ _ + u₀ • LinearMap.snd _ _ _
        have hf_ne : f ≠ 0 := fun h0 => by
          rcases huv0 with hu | hv
          · exact hu (by have h1 := LinearMap.congr_fun h0 (0, 1); simpa [f] using h1)
          · exact hv (neg_eq_zero.mp (by
              have h1 := LinearMap.congr_fun h0 (1, 0); simpa [f] using h1))
        have hker_card : (Finset.univ.filter fun uv : ZMod p × ZMod p => f uv = 0).card = p := by
          have hEq : (Finset.univ.filter fun uv : ZMod p × ZMod p => f uv = 0).card =
              Nat.card (LinearMap.ker f) := by
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
            congr 1; ext uv; simp [LinearMap.mem_ker]
          have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker f)
          rw [LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange f)] at h1
          have hrg : Module.finrank (ZMod p) (LinearMap.range f) = 1 := by
            have hle : Module.finrank (ZMod p) (LinearMap.range f) ≤ 1 :=
              (Submodule.finrank_le _).trans (by simp)
            have hpos : 0 < Module.finrank (ZMod p) (LinearMap.range f) := by
              by_contra h0; push Not at h0
              have hbot : LinearMap.range f = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
              apply hf_ne; refine LinearMap.ext fun uv =>
                (Submodule.mem_bot _).mp (hbot ▸ LinearMap.mem_range_self f uv)
            omega
          have hdim2 : Module.finrank (ZMod p) (ZMod p × ZMod p) = 2 := by
            rw [Module.finrank_prod, Module.finrank_self]
          rw [hEq, natCard_eq_pow_finrank (p := p),
            show Module.finrank (ZMod p) (LinearMap.ker f) = 1 by omega, pow_one]
        have hcomp : goodUV = Finset.univ \ (Finset.univ.filter fun uv => f uv = 0) := by
          ext ⟨u, v⟩; simp [goodUV, f]
        rw [hcomp, Finset.card_sdiff, Finset.inter_univ, hker_card, Finset.card_univ,
          Fintype.card_prod, ZMod.card]
        have hp1 := hp.one_le
        have hid : p * (p - 1) + p = p * p := by zify [hp1]; ring
        omega
      have hslice : ∀ uv ∈ goodUV,
          (p - 1) * p ^ (s - 3) * p ^ (s + 5) ≤ ∑ z : H₀, wt (eS (uv, z)) := by
        intro ⟨u, v⟩ huv
        have hdet : -v₀ * u + u₀ * v ≠ 0 := (Finset.mem_filter.mp huv).2
        have huv0 : (u, v) ≠ (0, 0) := by rintro ⟨rfl, rfl⟩; simp at hdet
        obtain ⟨S3, hS3_card, hS3_rho, _⟩ := hactive_count (u, v) huv0 (hα_nz_c2 u v hdet)
        have hwt_S3 : ∀ z ∈ S3, p ^ (s + 5) ≤ wt (eS ((u, v), z)) := fun z hz => by
          have hαy : α₀ (eS ((u, v), z)) ≠ 0 := by
            have h1 : a (eS ((u, v), z)) = u :=
              congrArg (fun p => p.1.1) (eS.symm_apply_apply ((u, v), z))
            have h2 : b (eS ((u, v), z)) = v :=
              congrArg (fun p => p.1.2) (eS.symm_apply_apply ((u, v), z))
            simpa [α₀, h1, h2] using hdet
          simp only [wt, hαy, hS3_rho z hz, ite_false, ite_true]; exact le_rfl
        calc (p - 1) * p ^ (s - 3) * p ^ (s + 5)
            ≤ S3.card * p ^ (s + 5) := Nat.mul_le_mul_right _ hS3_card
          _ = ∑ _z ∈ S3, p ^ (s + 5) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ z ∈ S3, wt (eS ((u, v), z)) := Finset.sum_le_sum hwt_S3
          _ ≤ ∑ z : H₀, wt (eS ((u, v), z)) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
      calc p ^ (s + 7)
          ≤ 1 * p ^ (2 * s + 3) := by
            rw [one_mul]; exact Nat.pow_le_pow_right hp.pos (by omega)
        _ ≤ (p - 1) * (p - 1) * p ^ (2 * s + 3) :=
            Nat.mul_le_mul_right _ (by nlinarith)
        _ = (p * (p - 1)) * ((p - 1) * p ^ (s - 3) * p ^ (s + 5)) := by
            have hpow : p * (p ^ (s - 3) * p ^ (s + 5)) = p ^ (2 * s + 3) := by
              rw [← pow_add, ← pow_succ']; congr 1; omega
            calc (p - 1) * (p - 1) * p ^ (2 * s + 3)
                = (p - 1) * (p - 1) * (p * (p ^ (s - 3) * p ^ (s + 5))) := by rw [hpow]
              _ = _ := by ring
        _ ≤ goodUV.card * ((p - 1) * p ^ (s - 3) * p ^ (s + 5)) :=
            Nat.mul_le_mul_right _ hgoodUV_card
        _ = ∑ _uv ∈ goodUV, (p - 1) * p ^ (s - 3) * p ^ (s + 5) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ uv ∈ goodUV, ∑ z : H₀, wt (eS (uv, z)) := Finset.sum_le_sum hslice
        _ ≤ ∑ uv : ZMod p × ZMod p, ∑ z : H₀, wt (eS (uv, z)) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

private theorem avg_three_forms_r0_wedge3 {p : ℕ} [Fact p.Prime] {L P : Type*}
    [AddCommGroup L] [Module (ZMod p) L] [Finite L]
    [AddCommGroup P] [Module (ZMod p) P] [Finite P]
    (β : L →ₗ[ZMod p] L →ₗ[ZMod p] P)
    (hL : 4 ≤ Module.finrank (ZMod p) L)
    (hP : Module.finrank (ZMod p) P = 3)
    {m : ℕ} (hm : 3 ≤ m)
    (a b c : L →ₗ[ZMod p] ZMod p)
    (e₁ e₂ e₃ : L)
    (ha1 : a e₁ = 1) (hb1 : b e₁ = 0) (hc_e1 : c e₁ = 0)
    (ha2 : a e₂ = 0) (hb2 : b e₂ = 1) (hc_e2 : c e₂ = 0)
    (ha3 : a e₃ = 0) (hb3 : b e₃ = 0) (hc3 : c e₃ = 1)
    (χ₀ ξ_ac ξ_bc : P →ₗ[ZMod p] ZMod p)
    (hη : ∀ x y : L, χ₀ (β x y) = a x * b y - a y * b x)
    (hξ_ac : ∀ x y : L, pullForm β ξ_ac x y = a x * c y - a y * c x)
    (hξ_bc : ∀ x y : L, pullForm β ξ_bc x y = b x * c y - b y * c x)
    (hξ_ind : LinearIndependent (ZMod p) ![χ₀, ξ_ac, ξ_bc]) :
    letI : Fintype L := Fintype.ofFinite L
    ∃ wt : L → ℕ, (∀ y, validWeight β m (wt y) y) ∧
      p ^ (Module.finrank (ZMod p) L + 7) ≤ ∑ y : L, wt y := by
  classical
  let : Fintype L := Fintype.ofFinite L
  let : Fintype P := Fintype.ofFinite P
  have hp : p.Prime := Fact.out
  set s := Module.finrank (ZMod p) L
  have hηp : ∀ x y : L, pullForm β χ₀ x y = a x * b y - a y * b x := hη
  have hdualP : Module.finrank (ZMod p) (P →ₗ[ZMod p] ZMod p) = 3 := by
    rw [finrank_dual_eq, hP]
  let proj3 : L →ₗ[ZMod p] (ZMod p × ZMod p × ZMod p) := a.prod (b.prod c)
  have hproj3_surj : Function.Surjective proj3 := fun ⟨u, v, w⟩ =>
    ⟨u • e₁ + v • e₂ + w • e₃, by
      ext <;> simp [proj3, ha1, hb1, hc_e1, ha2, hb2, hc_e2, ha3, hb3, hc3]⟩
  have hker3_card : (Finset.univ.filter fun y : L => proj3 y = 0).card = p ^ (s - 3) := by
    have hEq : (Finset.univ.filter fun y : L => proj3 y = 0).card =
        Nat.card (LinearMap.ker proj3) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext y; simp [LinearMap.mem_ker]
    have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker proj3)
    rw [LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange proj3),
      LinearMap.range_eq_top.mpr hproj3_surj, finrank_top, Module.finrank_prod,
      Module.finrank_prod, Module.finrank_self] at h1
    rw [hEq, natCard_eq_pow_finrank (p := p),
      show Module.finrank (ZMod p) (LinearMap.ker proj3) = s - 3 by omega]
  let wt : L → ℕ := fun y => if proj3 y = 0 then 0 else (p ^ 2 - 1) * p ^ (s + 2)
  refine ⟨wt, fun y => ?_, ?_⟩
  · by_cases hp0 : proj3 y = 0
    · left; simp [wt, hp0]
    · right
      have hy0 : y ≠ 0 := fun h0 => hp0 (by rw [h0, map_zero])
      have h3or : a y ≠ 0 ∨ b y ≠ 0 ∨ c y ≠ 0 := by
        by_contra hall; push Not at hall
        exact hp0 (Prod.ext hall.1 (Prod.ext hall.2.1 hall.2.2))
      have hrho2 : Module.finrank (ZMod p) (LinearMap.range (β y)) = 2 := by
        rw [rho_eq_finrank_eval_pull]
        let ev : (P →ₗ[ZMod p] ZMod p) →ₗ[ZMod p] (L →ₗ[ZMod p] ZMod p) :=
          LinearMap.flip (pullForm β) y
        have hker_eq : LinearMap.ker ev =
            ZMod p ∙ (c y • χ₀ - b y • ξ_ac + a y • ξ_bc) := by
          ext χ
          have hspan_top : Submodule.span (ZMod p) (Set.range ![χ₀, ξ_ac, ξ_bc]) = ⊤ :=
            Submodule.eq_top_of_finrank_eq (by
              rw [finrank_span_eq_card hξ_ind, Fintype.card_fin, hdualP])
          let bξ := Module.Basis.mk hξ_ind (le_of_eq hspan_top.symm)
          have hχ_eq : χ = bξ.repr χ 0 • χ₀ + bξ.repr χ 1 • ξ_ac + bξ.repr χ 2 • ξ_bc := by
            have h := (bξ.sum_repr χ).symm; rw [Fin.sum_univ_three] at h
            simpa [bξ] using h
          set r₀ := bξ.repr χ 0; set r₁ := bξ.repr χ 1; set r₂ := bξ.repr χ 2
          have heval : ∀ z : L, pullForm β χ y z =
              (-r₀ * b y - r₁ * c y) * a z + (r₀ * a y - r₂ * c y) * b z +
              (r₁ * a y + r₂ * b y) * c z := fun z => by
            rw [hχ_eq]
            simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
              smul_eq_mul, hηp, hξ_ac, hξ_bc]
            ring
          constructor
          · intro hker
            have hz : ∀ z, pullForm β χ y z = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hker)
            have hz1 : -r₀ * b y - r₁ * c y = 0 := by
              simpa [ha1, hb1, hc_e1] using (heval e₁).symm.trans (hz e₁)
            have hz2 : r₀ * a y - r₂ * c y = 0 := by
              simpa [ha2, hb2, hc_e2] using (heval e₂).symm.trans (hz e₂)
            have hz3 : r₁ * a y + r₂ * b y = 0 := by
              simpa [ha3, hb3, hc3] using (heval e₃).symm.trans (hz e₃)
            rw [Submodule.mem_span_singleton]
            rcases h3or with ha | hb | hc
            · refine ⟨r₂ * (a y)⁻¹, ?_⟩
              have hr0 : r₀ = r₂ * (a y)⁻¹ * c y := mul_left_cancel₀ ha (by
                have : a y * r₀ = c y * r₂ := by linear_combination hz2
                rw [this]; field_simp [ha])
              have hr1 : r₁ = -(r₂ * (a y)⁻¹ * b y) := mul_left_cancel₀ ha (by
                have : a y * r₁ = -(b y * r₂) := by linear_combination hz3
                rw [this]; field_simp [ha])
              rw [hχ_eq, hr0, hr1]; ext w
              simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
                smul_eq_mul]
              have hinv : (a y)⁻¹ * a y = 1 := inv_mul_cancel₀ ha
              linear_combination r₂ * ξ_bc w * hinv
            · refine ⟨-r₁ * (b y)⁻¹, ?_⟩
              have hr0 : r₀ = (-r₁ * (b y)⁻¹) * c y := mul_left_cancel₀ hb (by
                have : b y * r₀ = -(c y * r₁) := by linear_combination -hz1
                rw [this]; field_simp [hb])
              have hr2 : r₂ = (-r₁ * (b y)⁻¹) * a y := mul_left_cancel₀ hb (by
                have : b y * r₂ = -(a y * r₁) := by linear_combination hz3
                rw [this]; field_simp [hb])
              rw [hχ_eq, hr0, hr2]; ext w
              simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
                smul_eq_mul]
              have hinv : (b y)⁻¹ * b y = 1 := inv_mul_cancel₀ hb
              linear_combination r₁ * ξ_ac w * hinv
            · refine ⟨r₀ * (c y)⁻¹, ?_⟩
              have hr1 : r₁ = -(r₀ * (c y)⁻¹ * b y) := mul_left_cancel₀ hc (by
                have : c y * r₁ = -(b y * r₀) := by linear_combination -hz1
                rw [this]; field_simp [hc])
              have hr2 : r₂ = r₀ * (c y)⁻¹ * a y := mul_left_cancel₀ hc (by
                have : c y * r₂ = a y * r₀ := by linear_combination -hz2
                rw [this]; field_simp [hc])
              rw [hχ_eq, hr1, hr2]; ext w
              simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
                smul_eq_mul]
              have hinv : (c y)⁻¹ * c y = 1 := inv_mul_cancel₀ hc
              linear_combination r₀ * χ₀ w * hinv
          · intro hmem'
            obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hmem'
            refine LinearMap.mem_ker.mpr (LinearMap.ext fun z => ?_)
            change t * (c y * pullForm β χ₀ y z - b y * pullForm β ξ_ac y z +
              a y * pullForm β ξ_bc y z) = 0
            rw [hηp, hξ_ac, hξ_bc]; ring
        have hgen_ne : c y • χ₀ - b y • ξ_ac + a y • ξ_bc ≠ 0 := by
          intro h0
          rw [Fintype.linearIndependent_iff] at hξ_ind
          have h := hξ_ind ![c y, -b y, a y] (by
            rw [Fin.sum_univ_three]; simpa [neg_smul, sub_eq_add_neg] using h0)
          rcases h3or with ha | hb | hc
          · exact ha (h 2)
          · exact hb (neg_eq_zero.mp (h 1))
          · exact hc (h 0)
        have h1 := LinearMap.finrank_range_add_finrank_ker ev
        rw [hker_eq, finrank_span_singleton hgen_ne, hdualP] at h1
        dsimp only [ev] at h1; omega
      have hS1 : ∃ S : Submodule (ZMod p) L, IsCompl (ZMod p ∙ y) S ∧
          Module.finrank (ZMod p) (Submodule.span (ZMod p)
            {w : P | ∃ u ∈ S, ∃ v ∈ S, β u v = w}) ≤ 1 := by
        rcases h3or with ha | hb | hc
        · refine ⟨LinearMap.ker a, isCompl_ker_of_ne_zero a ha, ?_⟩
          have hli2 : LinearIndependent (ZMod p) ![χ₀, ξ_ac] := by
            rw [Fintype.linearIndependent_iff]; intro g hg
            rw [Fin.sum_univ_two] at hg
            rw [Fintype.linearIndependent_iff] at hξ_ind
            have h0 := hξ_ind ![g 0, g 1, 0] (by rw [Fin.sum_univ_three]; simpa using hg)
            intro i; fin_cases i; exact h0 0; exact h0 1
          have hd := d_add_le_of_indep_ann β (LinearMap.ker a) ![χ₀, ξ_ac] hli2
            fun i u hu v hv => by
              fin_cases i
              · change χ₀ (β u v) = 0
                rw [hη, LinearMap.mem_ker.mp hu, LinearMap.mem_ker.mp hv]; ring
              · change pullForm β ξ_ac u v = 0
                rw [hξ_ac, LinearMap.mem_ker.mp hu, LinearMap.mem_ker.mp hv]; ring
          rw [hP] at hd; omega
        · refine ⟨LinearMap.ker b, isCompl_ker_of_ne_zero b hb, ?_⟩
          have hli2 : LinearIndependent (ZMod p) ![χ₀, ξ_bc] := by
            rw [Fintype.linearIndependent_iff]; intro g hg
            rw [Fin.sum_univ_two] at hg
            rw [Fintype.linearIndependent_iff] at hξ_ind
            have h0 := hξ_ind ![g 0, 0, g 1] (by rw [Fin.sum_univ_three]; simpa using hg)
            intro i; fin_cases i; exact h0 0; exact h0 2
          have hd := d_add_le_of_indep_ann β (LinearMap.ker b) ![χ₀, ξ_bc] hli2
            fun i u hu v hv => by
              fin_cases i
              · change χ₀ (β u v) = 0
                rw [hη, LinearMap.mem_ker.mp hu, LinearMap.mem_ker.mp hv]; ring
              · change pullForm β ξ_bc u v = 0
                rw [hξ_bc, LinearMap.mem_ker.mp hu, LinearMap.mem_ker.mp hv]; ring
          rw [hP] at hd; omega
        · refine ⟨LinearMap.ker c, isCompl_ker_of_ne_zero c hc, ?_⟩
          have hli2 : LinearIndependent (ZMod p) ![ξ_ac, ξ_bc] := by
            rw [Fintype.linearIndependent_iff]; intro g hg
            rw [Fin.sum_univ_two] at hg
            rw [Fintype.linearIndependent_iff] at hξ_ind
            have h0 := hξ_ind ![0, g 0, g 1] (by rw [Fin.sum_univ_three]; simpa using hg)
            intro i; fin_cases i; exact h0 1; exact h0 2
          have hd := d_add_le_of_indep_ann β (LinearMap.ker c) ![ξ_ac, ξ_bc] hli2
            fun i u hu v hv => by
              fin_cases i
              · change pullForm β ξ_ac u v = 0
                rw [hξ_ac, LinearMap.mem_ker.mp hu, LinearMap.mem_ker.mp hv]; ring
              · change pullForm β ξ_bc u v = 0
                rw [hξ_bc, LinearMap.mem_ker.mp hu, LinearMap.mem_ker.mp hv]; ring
          rw [hP] at hd; omega
      obtain ⟨S, hS, hd1⟩ := hS1
      refine ⟨hy0, S, hS, Or.inr ⟨by rw [hrho2, hP], ?_⟩⟩
      simp only [wt, hp0, ite_false]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos (by omega))
  · have hgood_card : (p ^ 3 - 1) * p ^ (s - 3) =
        (Finset.univ \ Finset.univ.filter fun y : L => proj3 y = 0).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, hker3_card,
        card_univ_eq_pow_finrank (p := p)]
      change (p ^ 3 - 1) * p ^ (s - 3) = p ^ s - p ^ (s - 3)
      have h1 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
      have hpow : p ^ 3 * p ^ (s - 3) = p ^ s := by rw [← pow_add]; congr 1; omega
      have hle : p ^ (s - 3) ≤ p ^ s := Nat.pow_le_pow_right hp.pos (by omega)
      zify [h1, hle]
      have hpow' : (p : ℤ) ^ 3 * (p : ℤ) ^ (s - 3) = (p : ℤ) ^ s := by exact_mod_cast hpow
      linear_combination hpow'
    have hcoeff : p ^ 4 ≤ (p ^ 3 - 1) * (p ^ 2 - 1) := by
      have hp2 := hp.two_le
      have h1 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
      have h2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
      zify [h1, h2]
      nlinarith [sq_nonneg ((p : ℤ) - 2), sq_nonneg ((p : ℤ) ^ 2)]
    calc p ^ (s + 7)
        ≤ p ^ 4 * p ^ (2 * s - 1) := by
          rw [← pow_add]; exact Nat.pow_le_pow_right hp.pos (by omega)
      _ ≤ (p ^ 3 - 1) * (p ^ 2 - 1) * p ^ (2 * s - 1) :=
          Nat.mul_le_mul_right _ hcoeff
      _ = (p ^ 3 - 1) * p ^ (s - 3) * ((p ^ 2 - 1) * p ^ (s + 2)) := by
          have hpow : p ^ (s - 3) * p ^ (s + 2) = p ^ (2 * s - 1) := by
            rw [← pow_add]; congr 1; omega
          rw [← hpow]; ring
      _ = (Finset.univ \ Finset.univ.filter fun y : L => proj3 y = 0).card *
            ((p ^ 2 - 1) * p ^ (s + 2)) := by rw [hgood_card]
      _ = ∑ _y ∈ Finset.univ \ Finset.univ.filter (fun y : L => proj3 y = 0),
            (p ^ 2 - 1) * p ^ (s + 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ y ∈ Finset.univ \ Finset.univ.filter (fun y : L => proj3 y = 0), wt y :=
          Finset.sum_congr rfl fun y hy => by
            have hne : proj3 y ≠ 0 := by
              simpa using (Finset.mem_sdiff.mp hy).2
            simp [wt, hne]
      _ ≤ ∑ y : L, wt y := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

private theorem avg_three_forms_r0 {p : ℕ} [Fact p.Prime] {L P : Type*}
    [AddCommGroup L] [Module (ZMod p) L] [Finite L]
    [AddCommGroup P] [Module (ZMod p) P] [Finite P]
    (β : L →ₗ[ZMod p] L →ₗ[ZMod p] P) (hβ : ∀ x, β x x = 0)
    (hspan : Submodule.span (ZMod p) {w : P | ∃ x y, β x y = w} = ⊤)
    (hL : 4 ≤ Module.finrank (ZMod p) L) (hP : Module.finrank (ZMod p) P = 3)
    {m : ℕ} (hm : 3 ≤ m)
    (χ₀ : P →ₗ[ZMod p] ZMod p) (hχ₀_ne : χ₀ ≠ 0)
    (a b : L →ₗ[ZMod p] ZMod p)
    (hab_ind : ∀ c₁ c₂ : ZMod p, c₁ • a + c₂ • b = 0 → c₁ = 0 ∧ c₂ = 0)
    (hηp : ∀ x y : L, pullForm β χ₀ x y = a x * b y - a y * b x)
    (hres0 : ∀ χ : P →ₗ[ZMod p] ZMod p, ∀ u ∈ LinearMap.ker a ⊓ LinearMap.ker b,
      ∀ v ∈ LinearMap.ker a ⊓ LinearMap.ker b, pullForm β χ u v = 0) :
    letI : Fintype L := Fintype.ofFinite L
    ∃ wt : L → ℕ, (∀ y, validWeight β m (wt y) y) ∧
      p ^ (Module.finrank (ZMod p) L + 7) ≤ ∑ y : L, wt y := by
  classical
  let : Fintype L := Fintype.ofFinite L
  let : Fintype P := Fintype.ofFinite P
  have hp : p.Prime := Fact.out
  set s := Module.finrank (ZMod p) L
  have hpull_inj := pullForm_injective β hspan
  have hη : ∀ x y : L, χ₀ (β x y) = a x * b y - a y * b x := hηp
  obtain ⟨e₁, e₂, ha1, hb1, ha2, hb2⟩ := exists_dual_pair_of_indep a b hab_ind
  let H₀ : Submodule (ZMod p) L := LinearMap.ker a ⊓ LinearMap.ker b
  have : Finite (H₀ →ₗ[ZMod p] ZMod p) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let eS := slopeEquiv a b ha1 hb1 ha2 hb2
  have hdimH0 : Module.finrank (ZMod p) H₀ + 2 = s := by
    have h := LinearEquiv.finrank_eq eS
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at h
    dsimp only [H₀]
    omega
  have hcardH0 : (Finset.univ : Finset H₀).card = p ^ (s - 2) := by
    rw [card_univ_eq_pow_finrank (p := p), show Module.finrank (ZMod p) H₀ = s - 2 by omega]
  let resH : (P →ₗ[ZMod p] ZMod p) →ₗ[ZMod p] (H₀ →ₗ[ZMod p] H₀ →ₗ[ZMod p] ZMod p) :=
    { toFun := fun χ =>
        { toFun := fun u => (pullForm β χ u.1).comp H₀.subtype
          map_add' := fun _ _ => LinearMap.ext fun _ => by simp
          map_smul' := fun _ _ => LinearMap.ext fun _ => by simp }
      map_add' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => rfl }
  have hdualP : Module.finrank (ZMod p) (P →ₗ[ZMod p] ZMod p) = 3 := by
    rw [finrank_dual_eq, hP]
  have hvalid_d2 : ∀ (u v : ZMod p) (z : H₀), (u ≠ 0 ∨ v ≠ 0) →
      let y := eS ((u, v), z)
      y ≠ 0 ∧ ∃ S : Submodule (ZMod p) L, IsCompl (ZMod p ∙ y) S ∧
        Module.finrank (ZMod p)
          (Submodule.span (ZMod p) {w : P | ∃ x ∈ S, ∃ x' ∈ S, β x x' = w}) ≤ 2 := by
    intro u v z huv
    let y := eS ((u, v), z)
    have hay : a y = u := by
      have := congrArg (fun p => p.1.1) (eS.symm_apply_apply ((u, v), z)); exact this
    have hby : b y = v := by
      have := congrArg (fun p => p.1.2) (eS.symm_apply_apply ((u, v), z)); exact this
    have hy0 : y ≠ 0 := by
      rintro h0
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
      ∑ y : L, wt y = ∑ uv : ZMod p × ZMod p, ∑ z : H₀, wt (eS (uv, z)) := fun wt => by
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv eS (fun p => wt (eS p)) wt fun _ => rfl).symm

  -- Complete `χ₀` to a basis `(χ₀, χ₁, χ₂)` of `P*`.
  obtain ⟨χs, _, hχs_ind⟩ := exists_dual_subspace_compl_basis (⊤ : Submodule (ZMod p) _)
    (by rw [finrank_top, hdualP]) χ₀ trivial hχ₀_ne
  let χ₁ := χs 0; let χ₂ := χs 1
  have hχ_ind : LinearIndependent (ZMod p) ![χ₀, χ₁, χ₂] := by
    convert hχs_ind using 1
    funext i; fin_cases i <;> rfl
  -- Define `M : ZMod p × ZMod p → Fin 2 → (H₀ →ₗ ZMod p)` (constant across `z ∈ H₀`!).
  let M : ZMod p × ZMod p → Fin 2 → (H₀ →ₗ[ZMod p] ZMod p) := fun uv i =>
    (pullForm β (![χ₁, χ₂] i) (uv.1 • e₁ + uv.2 • e₂)).comp H₀.subtype
  -- Combined injectivity: NO nonzero `(c₁, c₂)` kills both `M (1, 0)` and `M (0, 1)`!
  have hcomb_inj : ∀ c₁ c₂ : ZMod p, (c₁ ≠ 0 ∨ c₂ ≠ 0) →
      ¬ (c₁ • M (1, 0) 0 + c₂ • M (1, 0) 1 = 0 ∧ c₁ • M (0, 1) 0 + c₂ • M (0, 1) 1 = 0) := by
    rintro c₁ c₂ hne ⟨h1, h2⟩
    let χ := c₁ • χ₁ + c₂ • χ₂
    have hEq := eq_smul_wedge_of_vanish_H0 a b ha1 hb1 ha2 hb2 (pullForm β χ)
      (fun x => by simp [pullForm, hβ]) (hres0 χ)
      (fun z hz => by
        have := LinearMap.congr_fun h1 ⟨z, hz⟩
        simpa [χ, M, pullForm, map_add, map_smul] using this)
      (fun z hz => by
        have := LinearMap.congr_fun h2 ⟨z, hz⟩
        simpa [χ, M, pullForm, map_add, map_smul] using this)
    have hpull_eq : pullForm β χ = (pullForm β χ e₁ e₂) • pullForm β χ₀ :=
      LinearMap.ext fun x => LinearMap.ext fun y => by
        change pullForm β χ x y = pullForm β χ e₁ e₂ * χ₀ (β x y)
        rw [hη]; exact hEq x y
    have hχ_eq : χ = (pullForm β χ e₁ e₂) • χ₀ :=
      hpull_inj (by rw [map_smul]; exact hpull_eq)
    rw [Fintype.linearIndependent_iff] at hχ_ind
    have h0 := hχ_ind ![-(pullForm β χ e₁ e₂), c₁, c₂] (by
      rw [Fin.sum_univ_three]
      change (-(pullForm β χ e₁ e₂)) • χ₀ + c₁ • χ₁ + c₂ • χ₂ = 0
      ext x; have hx := LinearMap.congr_fun hχ_eq x
      simp only [χ, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
        smul_eq_mul] at hx ⊢
      linear_combination hx)
    rcases hne with h | h
    · exact h (h0 1)
    · exact h (h0 2)
  -- Helper: for any nonzero `uv` and `z : H₀`, `ρ(eS (uv, z)) ≥ 1 + dim span {M uv 0, M uv 1}`.
  have hrho_M : ∀ uv : ZMod p × ZMod p, uv ≠ (0, 0) → ∀ z : H₀,
      1 + Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range (M uv))) ≤
        Module.finrank (ZMod p) (LinearMap.range (β (eS (uv, z)))) := by
    intro ⟨u, v⟩ huv0 z
    have huv : u ≠ 0 ∨ v ≠ 0 := by
      by_contra hall; push Not at hall; exact huv0 (Prod.ext hall.1 hall.2)
    have hy : a (eS ((u, v), z)) ≠ 0 ∨ b (eS ((u, v), z)) ≠ 0 := by
      have h1 : a (eS ((u, v), z)) = u :=
        congrArg (fun p => p.1.1) (eS.symm_apply_apply ((u, v), z))
      have h2 : b (eS ((u, v), z)) = v :=
        congrArg (fun p => p.1.2) (eS.symm_apply_apply ((u, v), z))
      rw [h1, h2]; exact huv
    have hge := rho_ge_one_add_finrank_H0 β χ₀ a b hab_ind hη hy ![χ₁, χ₂]
    have hrange_eq : (Set.range fun i : Fin 2 =>
        (pullForm β (![χ₁, χ₂] i) (eS ((u, v), z))).comp H₀.subtype) = Set.range (M (u, v)) := by
      congr 1; funext i; ext w
      change pullForm β (![χ₁, χ₂] i) (u • e₁ + v • e₂ + z.1) w.1 =
        pullForm β (![χ₁, χ₂] i) (u • e₁ + v • e₂) w.1
      rw [map_add, LinearMap.add_apply, hres0 _ z.1 z.2 w.1 w.2, add_zero]
    dsimp only [H₀] at hge; rwa [hrange_eq] at hge
  -- Split into 3 clean cases on `M`:
  -- (A) EVERY nonzero `uv` has `LinearIndependent (M uv)` (`ρ = 3` everywhere outside `H₀`!)
  -- (B) Some nonzero `uv₁` has `LinearIndependent (M uv₁)` and some `uv₀` does not.
  -- (C) Every nonzero `uv` has `¬ LinearIndependent (M uv)` (shared 1-dim image line).
  by_cases hall_rk2 : ∀ uv : ZMod p × ZMod p, uv ≠ (0, 0) → LinearIndependent (ZMod p) (M uv)
  · -- Case (A): `ρ = 3, d ≤ 2` on ALL `(p² - 1) p^(s - 2)` vectors outside `H₀`!
    let wt : L → ℕ := fun y => if (eS.symm y).1 = (0, 0) then 0 else p ^ (s + 4)
    refine ⟨wt, fun y => ?_, ?_⟩
    · by_cases huv0 : (eS.symm y).1 = (0, 0)
      · left; simp [wt, huv0]
      · have huv : (eS.symm y).1.1 ≠ 0 ∨ (eS.symm y).1.2 ≠ 0 := by
          by_contra hall; push Not at hall; exact huv0 (Prod.ext hall.1 hall.2)
        obtain ⟨hy0, S, hS, hd2⟩ := hvalid_d2 (eS.symm y).1.1 (eS.symm y).1.2 (eS.symm y).2 huv
        have hge := hrho_M (eS.symm y).1 huv0 (eS.symm y).2
        rw [eS.apply_symm_apply] at hy0 hS hge
        rw [finrank_span_eq_card (hall_rk2 _ huv0), Fintype.card_fin] at hge
        have hle3 : Module.finrank (ZMod p) (LinearMap.range (β y)) ≤ 3 :=
          (Submodule.finrank_le _).trans (le_of_eq hP)
        right; refine ⟨hy0, S, hS, Or.inl ⟨by omega, ?_⟩⟩
        simp only [wt, huv0, ite_false]
        exact Nat.pow_le_pow_right hp.pos (by omega)
    · rw [sum_via_eS]
      have hnz_uv : (Finset.univ.erase ((0 : ZMod p), (0 : ZMod p))).card = p ^ 2 - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
          ZMod.card, sq]
      have hp_le : p ≤ p ^ 2 - 1 := Nat.le_sub_of_add_le (by have := hp.two_le; nlinarith)
      calc p ^ (s + 7)
          ≤ p * p ^ (2 * s + 2) := by
            rw [← pow_succ']; exact Nat.pow_le_pow_right hp.pos (by omega)
        _ ≤ (p ^ 2 - 1) * p ^ (2 * s + 2) := Nat.mul_le_mul_right _ hp_le
        _ = (p ^ 2 - 1) * (p ^ (s - 2) * p ^ (s + 4)) := by
            rw [← pow_add, show (s - 2) + (s + 4) = 2 * s + 2 by omega]
        _ = ∑ _uv ∈ Finset.univ.erase ((0 : ZMod p), (0 : ZMod p)),
              ∑ _z : H₀, p ^ (s + 4) := by
            simp [Finset.sum_const, smul_eq_mul, hnz_uv, hcardH0]
        _ = ∑ uv ∈ Finset.univ.erase ((0 : ZMod p), (0 : ZMod p)),
              ∑ z : H₀, wt (eS (uv, z)) :=
            Finset.sum_congr rfl fun uv huv => Finset.sum_congr rfl fun z _ => by
              simp [wt, (Finset.mem_erase.mp huv).1]
        _ ≤ ∑ uv : ZMod p × ZMod p, ∑ z : H₀, wt (eS (uv, z)) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  · push Not at hall_rk2
    obtain ⟨⟨u₀, v₀⟩, huv0_ne, hnot_li0⟩ := hall_rk2
    have huv0 : u₀ ≠ 0 ∨ v₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact huv0_ne (Prod.ext hall.1 hall.2)
    by_cases hex_rk2 : ∃ uv₁ : ZMod p × ZMod p, uv₁ ≠ (0, 0) ∧ LinearIndependent (ZMod p) (M uv₁)
    · -- Case (B): `uv₀` has a dependent combination `c₁ χ₁ + c₂ χ₂`, giving `d(ker α₀) ≤ 1`,
      -- AND the `p - 1` scalar multiples of `uv₁` are outside `ker α₀` with `ρ = 3, d ≤ 1`!
      -- Total `≥ (p - 1) * p^(s - 2) * p^(s + 5) = (p - 1) * p^(2s + 3) ≥ p^(s + 7)`!
      obtain ⟨⟨u₁, v₁⟩, huv1_ne, hli1⟩ := hex_rk2
      rw [Fintype.linearIndependent_iff] at hnot_li0
      push Not at hnot_li0
      obtain ⟨g, hg, idx, hidx⟩ := hnot_li0
      rw [Fin.sum_univ_two] at hg
      let χ_bad : P →ₗ[ZMod p] ZMod p := g 0 • χ₁ + g 1 • χ₂
      have hχ_bad_ind : LinearIndependent (ZMod p) ![χ₀, χ_bad] := by
        rw [Fintype.linearIndependent_iff]; intro h hh
        rw [Fin.sum_univ_two] at hh
        rw [Fintype.linearIndependent_iff] at hχ_ind
        have h0 := hχ_ind ![h 0, h 1 * g 0, h 1 * g 1] (by
          rw [Fin.sum_univ_three]
          change h 0 • χ₀ + (h 1 * g 0) • χ₁ + (h 1 * g 1) • χ₂ = 0
          have : h 0 • χ₀ + h 1 • (g 0 • χ₁ + g 1 • χ₂) = 0 := hh
          simpa [smul_add, smul_smul, add_assoc] using this)
        have hh0 : h 0 = 0 := h0 0
        have hh1 : h 1 = 0 := by
          fin_cases idx
          · exact (mul_eq_zero.mp (h0 1)).resolve_right hidx
          · exact (mul_eq_zero.mp (h0 2)).resolve_right hidx
        intro i; fin_cases i; exact hh0; exact hh1
      let α₀ : L →ₗ[ZMod p] ZMod p := (-v₀) • a + u₀ • b
      have hd1 : Module.finrank (ZMod p) (Submodule.span (ZMod p)
          {w : P | ∃ x ∈ LinearMap.ker α₀, ∃ x' ∈ LinearMap.ker α₀, β x x' = w}) ≤ 1 := by
        have hd := d_add_le_of_indep_ann β (LinearMap.ker α₀) ![χ₀, χ_bad] hχ_bad_ind
          fun i x hx x' hx' => by
            fin_cases i
            · change χ₀ (β x x') = 0
              rw [hη]
              exact wedge_eq_zero_on_ker_comb a b
                (huv0.elim Or.inr (Or.inl ∘ neg_ne_zero.mpr)) (LinearMap.mem_ker.mp hx)
                (LinearMap.mem_ker.mp hx')
            · exact vanish_on_ker_slope a b ha1 hb1 ha2 hb2 huv0 (pullForm β χ_bad)
                (fun w => by simp [pullForm, hβ]) (hres0 χ_bad)
                (fun z hz => by
                  have h := LinearMap.congr_fun hg ⟨z, hz⟩
                  simp only [χ_bad, M, pullForm, map_add, map_smul, LinearMap.add_apply,
                    LinearMap.smul_apply, LinearMap.comp_apply, Submodule.coe_subtype,
                    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Matrix.cons_val_zero,
                    Matrix.cons_val_one, smul_eq_mul] at h ⊢
                  linear_combination h)
                x hx x' hx'
        rw [hP] at hd; omega
      -- `α₀ (u₁ e₁ + v₁ e₂) ≠ 0`, else `(u₁, v₁)` is a scalar multiple of `(u₀, v₀)`.
      have hdet1 : -v₀ * u₁ + u₀ * v₁ ≠ 0 := by
        intro hdet
        -- Then `(u₁, v₁) = lam • (u₀, v₀)`, so `g 0 • M (u₁, v₁) 0 + g 1 • M (u₁, v₁) 1 = 0`!
        have hprop : ∃ lam : ZMod p, u₁ = lam * u₀ ∧ v₁ = lam * v₀ := by
          rcases huv0 with hu | hv
          · refine ⟨u₁ * u₀⁻¹, by field_simp [hu], mul_left_cancel₀ hu ?_⟩
            have h1 : u₀ * v₁ = v₀ * u₁ := by linear_combination hdet
            rw [h1]; field_simp [hu]
          · refine ⟨v₁ * v₀⁻¹, mul_left_cancel₀ hv ?_, by field_simp [hv]⟩
            have h1 : v₀ * u₁ = u₀ * v₁ := by linear_combination -hdet
            rw [h1]; field_simp [hv]
        obtain ⟨lam, rfl, rfl⟩ := hprop
        rw [Fintype.linearIndependent_iff] at hli1
        have h0 := hli1 g (by
          rw [Fin.sum_univ_two]
          ext z
          have hlin : (lam * u₀) • e₁ + (lam * v₀) • e₂ = lam • (u₀ • e₁ + v₀ • e₂) := by
            simp only [smul_add, smul_smul]
          have hz := LinearMap.congr_fun hg z
          change g 0 * pullForm β χ₁ ((lam * u₀) • e₁ + (lam * v₀) • e₂) z.1 +
            g 1 * pullForm β χ₂ ((lam * u₀) • e₁ + (lam * v₀) • e₂) z.1 = 0
          rw [hlin, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
            smul_eq_mul, smul_eq_mul]
          change g 0 * pullForm β χ₁ (u₀ • e₁ + v₀ • e₂) z.1 +
            g 1 * pullForm β χ₂ (u₀ • e₁ + v₀ • e₂) z.1 = 0 at hz
          linear_combination lam * hz)
        exact hidx (h0 idx)
      let wt : L → ℕ := fun y =>
        if α₀ y = 0 then 0
        else if Module.finrank (ZMod p) (LinearMap.range (β y)) = 3 then p ^ (s + 5)
        else 0
      refine ⟨wt, fun y => ?_, ?_⟩
      · by_cases hα : α₀ y = 0
        · left; simp [wt, hα]
        · by_cases h3 : Module.finrank (ZMod p) (LinearMap.range (β y)) = 3
          · right
            have hy0 : y ≠ 0 := fun h0 => hα (by rw [h0, map_zero])
            refine ⟨hy0, LinearMap.ker α₀, isCompl_ker_of_ne_zero α₀ hα,
              Or.inl ⟨by rw [h3, hP], ?_⟩⟩
            simp only [wt, hα, h3, ite_false, ite_true]
            exact Nat.pow_le_pow_right hp.pos (by omega)
          · left; simp [wt, hα, h3]
      · rw [sum_via_eS]
        let line1 : Finset (ZMod p × ZMod p) :=
          (Finset.univ.erase (0 : ZMod p)).image fun c : ZMod p => (c * u₁, c * v₁)
        have hline1_card : line1.card = p - 1 := by
          rw [Finset.card_image_of_injective _ fun c₁ c₂ heq => ?_,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
          have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
          have huv1 : u₁ ≠ 0 ∨ v₁ ≠ 0 := by
            by_contra hall; push Not at hall; exact huv1_ne (Prod.ext hall.1 hall.2)
          rcases huv1 with hu | hv
          · exact mul_right_cancel₀ hu h1
          · exact mul_right_cancel₀ hv h2
        have hslice : ∀ uv ∈ line1, p ^ (s - 2) * p ^ (s + 5) ≤ ∑ z : H₀, wt (eS (uv, z)) := by
          intro uv huv
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp huv
          have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
          have hα_ne : ∀ z : H₀, α₀ (eS ((c * u₁, c * v₁), z)) ≠ 0 := fun z => by
            have h1 : a (eS ((c * u₁, c * v₁), z)) = c * u₁ :=
              congrArg (fun p => p.1.1) (eS.symm_apply_apply ((c * u₁, c * v₁), z))
            have h2 : b (eS ((c * u₁, c * v₁), z)) = c * v₁ :=
              congrArg (fun p => p.1.2) (eS.symm_apply_apply ((c * u₁, c * v₁), z))
            have hval : α₀ (eS ((c * u₁, c * v₁), z)) = c * (-v₀ * u₁ + u₀ * v₁) := by
              simp only [α₀, LinearMap.add_apply, LinearMap.smul_apply, h1, h2, smul_eq_mul]
              ring
            rw [hval]; exact mul_ne_zero hc0 hdet1
          have hli_c : LinearIndependent (ZMod p) (M (c * u₁, c * v₁)) := by
            have heq : M (c * u₁, c * v₁) = fun i => c • M (u₁, v₁) i := by
              funext i; ext z
              have hlin : (c * u₁) • e₁ + (c * v₁) • e₂ = c • (u₁ • e₁ + v₁ • e₂) := by
                simp only [smul_add, smul_smul]
              change pullForm β (![χ₁, χ₂] i) ((c * u₁) • e₁ + (c * v₁) • e₂) z.1 = _
              rw [hlin, map_smul]; rfl
            rw [heq, Fintype.linearIndependent_iff]; intro g hg
            rw [Fintype.linearIndependent_iff] at hli1
            have h0 := hli1 (fun i => g i * c) (by
              simpa [mul_smul] using hg)
            intro i; exact (mul_eq_zero.mp (h0 i)).resolve_right hc0
          have huv_c_ne : (c * u₁, c * v₁) ≠ (0, 0) := by
            intro h; apply hα_ne 0
            have h1 : a (eS ((c * u₁, c * v₁), 0)) = 0 := by
              rw [h]; exact congrArg (fun p => p.1.1) (eS.symm_apply_apply ((0, 0), 0))
            have h2 : b (eS ((c * u₁, c * v₁), 0)) = 0 := by
              rw [h]; exact congrArg (fun p => p.1.2) (eS.symm_apply_apply ((0, 0), 0))
            simp [α₀, h1, h2]
          have hwt_all : ∀ z : H₀, p ^ (s + 5) ≤ wt (eS ((c * u₁, c * v₁), z)) := fun z => by
            have hge := hrho_M (c * u₁, c * v₁) huv_c_ne z
            rw [finrank_span_eq_card hli_c, Fintype.card_fin] at hge
            have hle3 : Module.finrank (ZMod p)
                (LinearMap.range (β (eS ((c * u₁, c * v₁), z)))) ≤ 3 :=
              (Submodule.finrank_le _).trans (le_of_eq hP)
            have h3 : Module.finrank (ZMod p)
                (LinearMap.range (β (eS ((c * u₁, c * v₁), z)))) = 3 := by omega
            simp only [wt, hα_ne z, h3, ite_false, ite_true]; exact le_rfl
          calc p ^ (s - 2) * p ^ (s + 5)
              = ∑ _z : H₀, p ^ (s + 5) := by rw [Finset.sum_const, smul_eq_mul, hcardH0]
            _ ≤ ∑ z : H₀, wt (eS ((c * u₁, c * v₁), z)) := Finset.sum_le_sum fun z _ => hwt_all z
        have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
        calc p ^ (s + 7)
            ≤ 1 * p ^ (2 * s + 3) := by
              rw [one_mul]; exact Nat.pow_le_pow_right hp.pos (by omega)
          _ ≤ (p - 1) * p ^ (2 * s + 3) := Nat.mul_le_mul_right _ hp1
          _ = line1.card * (p ^ (s - 2) * p ^ (s + 5)) := by
              rw [hline1_card, ← pow_add, show (s - 2) + (s + 5) = 2 * s + 3 by omega]
          _ = ∑ _uv ∈ line1, p ^ (s - 2) * p ^ (s + 5) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ uv ∈ line1, ∑ z : H₀, wt (eS (uv, z)) := Finset.sum_le_sum hslice
          _ ≤ ∑ uv : ZMod p × ZMod p, ∑ z : H₀, wt (eS (uv, z)) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    · -- Case (C): EVERY nonzero `uv` has `¬ LinearIndependent (M uv)`!
      -- By `two_rank1_pencils_common_ker_or_line` + `hcomb_inj`, `M (1, 0)` and `M (0, 1)` share
      -- a 1-dim image line `span {f₀}` in `H₀*` (`f₀ ≠ 0`)!
      push Not at hex_rk2
      have hrk_all : ∀ u v : ZMod p,
          ¬ LinearIndependent (ZMod p) (fun i : Fin 2 => u • M (1, 0) i + v • M (0, 1) i) := by
        intro u v
        have heq : (fun i : Fin 2 => u • M (1, 0) i + v • M (0, 1) i) = M (u, v) := by
          funext i; ext z
          simp [M, pullForm, map_add, map_smul]
        rw [heq]
        by_cases huv : (u, v) = (0, 0)
        · rw [huv]; intro hli
          have h0 := hli.ne_zero 0
          apply h0; ext z; simp [M]
        · exact hex_rk2 (u, v) huv
      rcases two_rank1_pencils_common_ker_or_line (M (1, 0)) (M (0, 1)) hrk_all with
        ⟨c₀, c₁, hne, h1, h2⟩ | ⟨f₀, hf₀⟩
      · exact absurd ⟨h1, h2⟩ (hcomb_inj c₀ c₁ hne)
      · -- Extend `f₀ : H₀ →ₗ ZMod p` to `c : L →ₗ ZMod p` (`c e₁ = c e₂ = 0`, `c|_{H₀} = f₀`).
        -- Then `U = Λ² T` where `T = span(a, b, c)` (3-dim, `a, b, c` linearly independent)!
        -- Every `y ∉ ker a ⊓ ker b ⊓ ker c` (`(p³ - 1) p^(s - 3)` vectors) has `ρ = 2, d ≤ 1`.
        have hf0_ne : f₀ ≠ 0 := by
          intro h0
          apply hcomb_inj 1 0 (Or.inl one_ne_zero)
          obtain ⟨⟨a0, ha0⟩, ⟨b0, hb0⟩⟩ := hf₀ 0
          simp [ha0, hb0, h0]
        let c : L →ₗ[ZMod p] ZMod p :=
          f₀.comp ((LinearMap.snd (ZMod p) (ZMod p × ZMod p) H₀).comp eS.symm.toLinearMap)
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
        -- Express `pullForm β χ₁` and `pullForm β χ₂` explicitly in terms of `a, b, c`:
        -- `pullForm β χ₁ = d₁ (a ∧ b) + k10 (a ∧ c) + k20 (b ∧ c)`
        -- `pullForm β χ₂ = d₂ (a ∧ b) + k11 (a ∧ c) + k21 (b ∧ c)`
        let d₁ := pullForm β χ₁ e₁ e₂
        let d₂ := pullForm β χ₂ e₁ e₂
        have hχ1_form : ∀ x y : L, pullForm β χ₁ x y =
            d₁ * (a x * b y - a y * b x) +
            k10 * (a x * c y - a y * c x) +
            k20 * (b x * c y - b y * c x) := by
          intro x y
          have hx : x = a x • e₁ + b x • e₂ + (eS.symm x).2.1 := (eS.apply_symm_apply x).symm
          have hy : y = a y • e₁ + b y • e₂ + (eS.symm y).2.1 := (eS.apply_symm_apply y).symm
          have he1z : ∀ z : H₀, pullForm β χ₁ e₁ z.1 = k10 * c z.1 := fun z => by
            rw [hc_H0 z]; have := LinearMap.congr_fun hk10 z
            simpa [M, pullForm] using this
          have he2z : ∀ z : H₀, pullForm β χ₁ e₂ z.1 = k20 * c z.1 := fun z => by
            rw [hc_H0 z]; have := LinearMap.congr_fun hk20 z
            simpa [M, pullForm] using this
          have hze1 : ∀ z : H₀, pullForm β χ₁ z.1 e₁ = -(k10 * c z.1) := fun z => by
            rw [alt_skew (pullForm β χ₁) (fun w => by simp [pullForm, hβ]), he1z z]
          have hze2 : ∀ z : H₀, pullForm β χ₁ z.1 e₂ = -(k20 * c z.1) := fun z => by
            rw [alt_skew (pullForm β χ₁) (fun w => by simp [pullForm, hβ]), he2z z]
          have h21 : pullForm β χ₁ e₂ e₁ = -d₁ :=
            alt_skew (pullForm β χ₁) (fun w => by simp [pullForm, hβ]) e₁ e₂
          have hcx : c x = c (eS.symm x).2.1 := by
            conv_lhs => rw [hx]; simp [map_add, map_smul, hc_e1, hc_e2]
          have hcy : c y = c (eS.symm y).2.1 := by
            conv_lhs => rw [hy]; simp [map_add, map_smul, hc_e1, hc_e2]
          conv_lhs => rw [hx, hy]
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            show pullForm β χ₁ e₁ e₁ = 0 from by simp [pullForm, hβ],
            show pullForm β χ₁ e₂ e₂ = 0 from by simp [pullForm, hβ],
            h21, he1z, he2z, hze1, hze2, hres0 χ₁ _ (eS.symm x).2.2 _ (eS.symm y).2.2,
            smul_eq_mul, mul_zero, add_zero, zero_add]
          rw [hcx, hcy]
          dsimp only [d₁]
          ring
        have hχ2_form : ∀ x y : L, pullForm β χ₂ x y =
            d₂ * (a x * b y - a y * b x) +
            k11 * (a x * c y - a y * c x) +
            k21 * (b x * c y - b y * c x) := by
          intro x y
          have hx : x = a x • e₁ + b x • e₂ + (eS.symm x).2.1 := (eS.apply_symm_apply x).symm
          have hy : y = a y • e₁ + b y • e₂ + (eS.symm y).2.1 := (eS.apply_symm_apply y).symm
          have he1z : ∀ z : H₀, pullForm β χ₂ e₁ z.1 = k11 * c z.1 := fun z => by
            rw [hc_H0 z]; have := LinearMap.congr_fun hk11 z
            simpa [M, pullForm] using this
          have he2z : ∀ z : H₀, pullForm β χ₂ e₂ z.1 = k21 * c z.1 := fun z => by
            rw [hc_H0 z]; have := LinearMap.congr_fun hk21 z
            simpa [M, pullForm] using this
          have hze1 : ∀ z : H₀, pullForm β χ₂ z.1 e₁ = -(k11 * c z.1) := fun z => by
            rw [alt_skew (pullForm β χ₂) (fun w => by simp [pullForm, hβ]), he1z z]
          have hze2 : ∀ z : H₀, pullForm β χ₂ z.1 e₂ = -(k21 * c z.1) := fun z => by
            rw [alt_skew (pullForm β χ₂) (fun w => by simp [pullForm, hβ]), he2z z]
          have h21 : pullForm β χ₂ e₂ e₁ = -d₂ :=
            alt_skew (pullForm β χ₂) (fun w => by simp [pullForm, hβ]) e₁ e₂
          have hcx : c x = c (eS.symm x).2.1 := by
            conv_lhs => rw [hx]; simp [map_add, map_smul, hc_e1, hc_e2]
          have hcy : c y = c (eS.symm y).2.1 := by
            conv_lhs => rw [hy]; simp [map_add, map_smul, hc_e1, hc_e2]
          conv_lhs => rw [hx, hy]
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            show pullForm β χ₂ e₁ e₁ = 0 from by simp [pullForm, hβ],
            show pullForm β χ₂ e₂ e₂ = 0 from by simp [pullForm, hβ],
            h21, he1z, he2z, hze1, hze2, hres0 χ₂ _ (eS.symm x).2.2 _ (eS.symm y).2.2,
            smul_eq_mul, mul_zero, add_zero, zero_add]
          rw [hcx, hcy]
          dsimp only [d₂]
          ring
        -- The `2 × 2` matrix `[[k10, k20], [k11, k21]]` is INVERTIBLE (by `hcomb_inj`)!
        have hdetK : k10 * k21 - k20 * k11 ≠ 0 := by
          intro hdet
          by_cases h1 : k10 ≠ 0 ∨ k20 ≠ 0
          · -- `(-k11, k10)` or `(-k21, k20)` kills both rows!
            rcases h1 with hk10_ne | hk20_ne
            · apply hcomb_inj (-k11) k10 (Or.inr hk10_ne)
              constructor
              · rw [hk10, hk11, smul_smul, smul_smul, ← add_smul]
                have : -k11 * k10 + k10 * k11 = 0 := by ring
                rw [this, zero_smul]
              · rw [hk20, hk21, smul_smul, smul_smul, ← add_smul]
                have : -k11 * k20 + k10 * k21 = 0 := by linear_combination hdet
                rw [this, zero_smul]
            · apply hcomb_inj (-k21) k20 (Or.inr hk20_ne)
              constructor
              · rw [hk10, hk11, smul_smul, smul_smul, ← add_smul]
                have : -k21 * k10 + k20 * k11 = 0 := by linear_combination -hdet
                rw [this, zero_smul]
              · rw [hk20, hk21, smul_smul, smul_smul, ← add_smul]
                have : -k21 * k20 + k20 * k21 = 0 := by ring
                rw [this, zero_smul]
          · push Not at h1
            apply hcomb_inj 1 0 (Or.inl one_ne_zero)
            simp [hk10, hk20, h1.1, h1.2]
        -- So `a ∧ b, a ∧ c, b ∧ c` are ALL in `span {pullForm β χ₀, pullForm β χ₁, pullForm β χ₂}`!
        -- Construct the 3 linearly independent forms `ξ_ab = χ₀`, `ξ_ac`, `ξ_bc` in `P*`!
        let ξ_ac : P →ₗ[ZMod p] ZMod p :=
          (k21 * (k10 * k21 - k20 * k11)⁻¹) • (χ₁ - d₁ • χ₀) -
          (k20 * (k10 * k21 - k20 * k11)⁻¹) • (χ₂ - d₂ • χ₀)
        let ξ_bc : P →ₗ[ZMod p] ZMod p :=
          (-k11 * (k10 * k21 - k20 * k11)⁻¹) • (χ₁ - d₁ • χ₀) +
          (k10 * (k10 * k21 - k20 * k11)⁻¹) • (χ₂ - d₂ • χ₀)
        have hξ_ac : ∀ x y : L, pullForm β ξ_ac x y = a x * c y - a y * c x := fun x y => by
          change (k21 * (k10 * k21 - k20 * k11)⁻¹) * (pullForm β χ₁ x y - d₁ * pullForm β χ₀ x y) -
            (k20 * (k10 * k21 - k20 * k11)⁻¹) * (pullForm β χ₂ x y - d₂ * pullForm β χ₀ x y) = _
          rw [hχ1_form, hχ2_form]
          have h0 : pullForm β χ₀ x y = a x * b y - a y * b x := hη x y
          rw [h0]
          have h1 : (k21 * (k10 * k21 - k20 * k11)⁻¹) *
                (d₁ * (a x * b y - a y * b x) + k10 * (a x * c y - a y * c x) +
                  k20 * (b x * c y - b y * c x) - d₁ * (a x * b y - a y * b x)) -
              (k20 * (k10 * k21 - k20 * k11)⁻¹) *
                (d₂ * (a x * b y - a y * b x) + k11 * (a x * c y - a y * c x) +
                  k21 * (b x * c y - b y * c x) - d₂ * (a x * b y - a y * b x)) =
              ((k10 * k21 - k20 * k11) * (k10 * k21 - k20 * k11)⁻¹) *
                (a x * c y - a y * c x) := by ring
          rw [h1, mul_inv_cancel₀ hdetK, one_mul]
        have hξ_bc : ∀ x y : L, pullForm β ξ_bc x y = b x * c y - b y * c x := fun x y => by
          change (-k11 * (k10 * k21 - k20 * k11)⁻¹) * (pullForm β χ₁ x y - d₁ * pullForm β χ₀ x y) +
            (k10 * (k10 * k21 - k20 * k11)⁻¹) * (pullForm β χ₂ x y - d₂ * pullForm β χ₀ x y) = _
          rw [hχ1_form, hχ2_form]
          have h0 : pullForm β χ₀ x y = a x * b y - a y * b x := hη x y
          rw [h0]
          have h1 : (-k11 * (k10 * k21 - k20 * k11)⁻¹) *
                (d₁ * (a x * b y - a y * b x) + k10 * (a x * c y - a y * c x) +
                  k20 * (b x * c y - b y * c x) - d₁ * (a x * b y - a y * b x)) +
              (k10 * (k10 * k21 - k20 * k11)⁻¹) *
                (d₂ * (a x * b y - a y * b x) + k11 * (a x * c y - a y * c x) +
                  k21 * (b x * c y - b y * c x) - d₂ * (a x * b y - a y * b x)) =
              ((k10 * k21 - k20 * k11) * (k10 * k21 - k20 * k11)⁻¹) *
                (b x * c y - b y * c x) := by ring
          rw [h1, mul_inv_cancel₀ hdetK, one_mul]
        obtain ⟨z₀, hz₀⟩ : ∃ z₀ : H₀, f₀ z₀ ≠ 0 := by
          by_contra h; push Not at h; exact hf0_ne (LinearMap.ext h)
        let e₃ : L := (f₀ z₀)⁻¹ • z₀.1
        have ha3 : a e₃ = 0 := by simp [e₃, LinearMap.mem_ker.mp z₀.2.1]
        have hb3 : b e₃ = 0 := by simp [e₃, LinearMap.mem_ker.mp z₀.2.2]
        have hc3 : c e₃ = 1 := by simp [e₃, hc_H0, inv_mul_cancel₀ hz₀]
        have hξ_ind : LinearIndependent (ZMod p) ![χ₀, ξ_ac, ξ_bc] := by
          rw [Fintype.linearIndependent_iff]; intro g hg
          rw [Fin.sum_univ_three] at hg
          have h0 : ∀ x y : L, g 0 * (a x * b y - a y * b x) +
              g 1 * (a x * c y - a y * c x) + g 2 * (b x * c y - b y * c x) = 0 := by
            intro x y
            have h := congrArg (fun f => pullForm β f x y) hg
            change g 0 * pullForm β χ₀ x y + g 1 * pullForm β ξ_ac x y +
              g 2 * pullForm β ξ_bc x y = 0 at h
            rwa [hηp, hξ_ac, hξ_bc] at h
          have hg0 : g 0 = 0 := by simpa [ha1, hb1, hc_e1, ha2, hb2, hc_e2] using h0 e₁ e₂
          have hg1 : g 1 = 0 := by simpa [ha1, hb1, hc_e1, ha3, hb3, hc3] using h0 e₁ e₃
          have hg2 : g 2 = 0 := by simpa [ha2, hb2, hc_e2, ha3, hb3, hc3] using h0 e₂ e₃
          intro i; fin_cases i; exact hg0; exact hg1; exact hg2
        exact avg_three_forms_r0_wedge3 β hL hP hm a b c e₁ e₂ e₃ ha1 hb1 hc_e1 ha2 hb2 hc_e2
          ha3 hb3 hc3 χ₀ ξ_ac ξ_bc hη hξ_ac hξ_bc hξ_ind

/-- **Complete §27.4 Three-Forms Averaging Theorem (`t = 3`, `4 ≤ s`, `3 ≤ m`, all `p ≥ 2`):**
for any spanning alternating `β : L →ₗ L →ₗ P` with `dim L ≥ 4`, `dim P = 3`, and `3 ≤ m`,
there exists a valid weight assignment `wt : L → ℕ` with `∑ y, wt y ≥ p ^ (s + 7)`. -/
theorem avg_three_forms {p : ℕ} [Fact p.Prime] {L P : Type*}
    [AddCommGroup L] [Module (ZMod p) L] [Finite L]
    [AddCommGroup P] [Module (ZMod p) P] [Finite P]
    (β : L →ₗ[ZMod p] L →ₗ[ZMod p] P) (hβ : ∀ x, β x x = 0)
    (hspan : Submodule.span (ZMod p) {w : P | ∃ x y, β x y = w} = ⊤)
    (hL : 4 ≤ Module.finrank (ZMod p) L) (hP : Module.finrank (ZMod p) P = 3)
    {m : ℕ} (hm : 3 ≤ m) :
    letI : Fintype L := Fintype.ofFinite L
    ∃ wt : L → ℕ, (∀ y, validWeight β m (wt y) y) ∧
      p ^ (Module.finrank (ZMod p) L + 7) ≤ ∑ y : L, wt y := by
  classical
  let : Fintype L := Fintype.ofFinite L
  let : Fintype P := Fintype.ofFinite P
  have hp : p.Prime := Fact.out
  set s := Module.finrank (ZMod p) L
  have hpull_inj := pullForm_injective β hspan
  by_cases hrank2 : ∃ χ₀ : P →ₗ[ZMod p] ZMod p, χ₀ ≠ 0 ∧
      Module.finrank (ZMod p) (LinearMap.range (pullForm β χ₀)) = 2
  · obtain ⟨χ₀, hχ₀_ne, hχ₀_rk⟩ := hrank2
    obtain ⟨a, b, hab_ind, hηp⟩ :=
      alt_rank_two_of_eq_two (pullForm β χ₀) (fun x => by simp [pullForm, hβ]) hχ₀_rk
    have hη : ∀ x y : L, χ₀ (β x y) = a x * b y - a y * b x := hηp
    let H₀ : Submodule (ZMod p) L := LinearMap.ker a ⊓ LinearMap.ker b
    let eH0 := Module.finBasis (ZMod p) H₀
    let resMat : (P →ₗ[ZMod p] ZMod p) →ₗ[ZMod p]
        (Fin (Module.finrank (ZMod p) H₀) → Fin (Module.finrank (ZMod p) H₀) → ZMod p) :=
      { toFun := fun χ i j => pullForm β χ (eH0 i).1 (eH0 j).1
        map_add' := fun _ _ => funext fun _ => funext fun _ => rfl
        map_smul' := fun _ _ => funext fun _ => funext fun _ => rfl }
    have hresMat_zero : ∀ χ, resMat χ = 0 ↔
        (∀ u ∈ H₀, ∀ v ∈ H₀, pullForm β χ u v = 0) := fun χ => by
      constructor
      · intro h0 u hu v hv
        have hlin : (⟨u, hu⟩ : H₀) = ∑ i, eH0.repr ⟨u, hu⟩ i • eH0 i := (eH0.sum_repr _).symm
        have hlin' : (⟨v, hv⟩ : H₀) = ∑ j, eH0.repr ⟨v, hv⟩ j • eH0 j := (eH0.sum_repr _).symm
        have hfun : ∀ x y : H₀, pullForm β χ x.1 y.1 = 0 := by
          let f : H₀ →ₗ[ZMod p] H₀ →ₗ[ZMod p] ZMod p :=
            { toFun := fun x => (pullForm β χ x.1).comp H₀.subtype
              map_add' := fun _ _ => LinearMap.ext fun _ => by simp
              map_smul' := fun _ _ => LinearMap.ext fun _ => by simp }
          have hf0 : f = 0 := eH0.ext fun i => eH0.ext fun j => congrFun (congrFun h0 i) j
          exact fun x y => congrArg (fun g => g x y) hf0
        exact hfun ⟨u, hu⟩ ⟨v, hv⟩
      · intro h0; funext i j; exact h0 (eH0 i).1 (eH0 i).2 (eH0 j).1 (eH0 j).2
    have hχ₀_ker : χ₀ ∈ LinearMap.ker resMat := LinearMap.mem_ker.mpr ((hresMat_zero χ₀).mpr
      fun u hu v hv => by
        change χ₀ (β u v) = 0
        rw [hη, LinearMap.mem_ker.mp hu.1, LinearMap.mem_ker.mp hu.2, zero_mul, mul_zero,
          sub_self])
    have hdualP : Module.finrank (ZMod p) (P →ₗ[ZMod p] ZMod p) = 3 := by
      rw [finrank_dual_eq, hP]
    set r₀ := Module.finrank (ZMod p) (LinearMap.range resMat)
    have hr0_le : r₀ ≤ 2 := by
      have h1 := LinearMap.finrank_range_add_finrank_ker resMat
      rw [hdualP] at h1
      have hkp : 1 ≤ Module.finrank (ZMod p) (LinearMap.ker resMat) := by
        have hle : (ZMod p ∙ χ₀) ≤ LinearMap.ker resMat :=
          (Submodule.span_singleton_le_iff_mem _ _).mpr hχ₀_ker
        have h1' : Module.finrank (ZMod p) (ZMod p ∙ χ₀) = 1 := finrank_span_singleton hχ₀_ne
        have := Submodule.finrank_mono hle; omega
      dsimp only [r₀]; omega
    have hr0_cases : r₀ = 2 ∨ r₀ = 1 ∨ r₀ = 0 := by omega
    rcases hr0_cases with hr2 | hr1 | hr0
    · let bR := (Module.finBasis (ZMod p) (LinearMap.range resMat)).reindex (finCongr hr2)
      obtain ⟨χ₁, hχ1⟩ := (bR 0).2
      obtain ⟨χ₂, hχ2⟩ := (bR 1).2
      refine avg_three_forms_r2 β hβ hspan hL hP hm χ₀ χ₁ χ₂ hχ₀_ne a b hab_ind hηp ?_
      intro c₁ c₂ hvan
      have hmat : c₁ • resMat χ₁ + c₂ • resMat χ₂ = 0 := by
        rw [← map_smul, ← map_smul, ← map_add, hresMat_zero]
        intro u hu v hv
        simpa [pullForm] using hvan u hu v hv
      have h0 : c₁ • bR 0 + c₂ • bR 1 = 0 := Subtype.ext (by
        change c₁ • (bR 0).1 + c₂ • (bR 1).1 = 0; rw [← hχ1, ← hχ2]; exact hmat)
      have hli := bR.linearIndependent
      rw [Fintype.linearIndependent_iff] at hli
      have h' := hli ![c₁, c₂] (by rw [Fin.sum_univ_two]; exact h0)
      exact ⟨h' 0, h' 1⟩
    · have hker_dim2 : Module.finrank (ZMod p) (LinearMap.ker resMat) = 2 := by
        have h1 := LinearMap.finrank_range_add_finrank_ker resMat
        rw [hdualP] at h1; change r₀ + _ = 3 at h1; omega
      let bR := (Module.finBasis (ZMod p) (LinearMap.range resMat)).reindex (finCongr hr1)
      obtain ⟨χ₁, hχ1⟩ := (bR 0).2
      have hres1_ne0 : ¬ ∀ u ∈ H₀, ∀ v ∈ H₀, pullForm β χ₁ u v = 0 := fun h0 =>
        bR.ne_zero 0 (Subtype.ext (hχ1.symm.trans ((hresMat_zero χ₁).mpr h0)))
      have hspan_lt : (ZMod p ∙ χ₀) < LinearMap.ker resMat := by
        refine lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem _ _).mpr hχ₀_ker) fun heq => ?_
        have h1 : Module.finrank (ZMod p) (ZMod p ∙ χ₀) = 1 := finrank_span_singleton hχ₀_ne
        rw [heq, hker_dim2] at h1; omega
      obtain ⟨χ₂, hχ2_ker, hχ2_not⟩ := IsConcreteLE.exists_of_lt hspan_lt
      have hχ2_H0 : ∀ u ∈ H₀, ∀ v ∈ H₀, pullForm β χ₂ u v = 0 :=
        (hresMat_zero χ₂).mp (LinearMap.mem_ker.mp hχ2_ker)
      exact avg_three_forms_r1 β hβ hspan hL hP hm χ₀ χ₁ χ₂ hχ₀_ne a b hab_ind hηp
        hres1_ne0 hχ2_H0 hχ2_not
    · have hres0 : ∀ χ : P →ₗ[ZMod p] ZMod p, ∀ u ∈ H₀, ∀ v ∈ H₀, pullForm β χ u v = 0 := by
        intro χ
        have hbot : LinearMap.range resMat = ⊥ := Submodule.finrank_eq_zero.mp hr0
        exact (hresMat_zero χ).mp
          ((Submodule.mem_bot _).mp (hbot ▸ LinearMap.mem_range_self resMat χ))
      exact avg_three_forms_r0 β hβ hspan hL hP hm χ₀ hχ₀_ne a b hab_ind hηp hres0
  · push Not at hrank2
    by_cases hs4 : s = 4
    · exfalso
      obtain ⟨χ, hχ_ne, hrk2⟩ := exists_rank_two_of_dim4_dim3 β hβ hspan hs4 hP
      exact hrank2 χ hχ_ne hrk2
    · refine avg_three_forms_no_rank2 β (by omega) hP hm fun χ hχ_ne => ?_
      have hne0 : pullForm β χ ≠ 0 := fun h0 => hχ_ne (hpull_inj (by rw [h0, map_zero]))
      have hpos : 0 < Module.finrank (ZMod p) (LinearMap.range (pullForm β χ)) := by
        by_contra h0; push Not at h0
        have hbot : LinearMap.range (pullForm β χ) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
        apply hne0; refine LinearMap.ext fun u =>
          (Submodule.mem_bot _).mp (hbot ▸ LinearMap.mem_range_self _ u)
      obtain ⟨k, hk⟩ := alt_even_rank s rfl (pullForm β χ) (fun x => by simp [pullForm, hβ])
      have hne2 := hrank2 χ hχ_ne
      omega

end AmitClass3Rank2
