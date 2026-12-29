/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.IntermSlice
public import Mathlib.GroupTheory.Exponent
public import Mathlib.LinearAlgebra.BilinearMap

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Branch 3, §27.1 and Theorem 23.4(3): intermediate unit-row compensation and single-pair cost

Establishes three main results for finite `p`-groups of class at most three with elementary
abelian rank-two third layer `D = [[G, G], G] ≅ C_p × C_p` (all primes `p ≥ 2`):

1. `exists_surj_alt_pair_of_indep` (and `exists_surj_gamma1_beta1_of_weff_ge_two`): two linearly
   independent alternating bilinear forms `A₁, A₂ : V × V → K` have a vector `u` where
   `g ↦ (A₁ u g, A₂ u g)` is surjective onto `K × K`. Hence `w_eff ≥ 2` produces `(vB, vu)`
   with `g ↦ Γ₁(vB)(β₁(vu, g))` surjective onto `𝔽_p²`.
2. `cost_single_pair` (Theorem 23.4(3)). For `r ≥ 1`, when only pair `(0, 1)` may carry a nonzero
   residual commutator exponent (`pʳ ∣ e₀₁`), `b₁ = 0`, `p ∣ b_k` for all spares `k ≥ 2`, and
   `pʳ⁺¹ ∣ n`, sampling `x ∈ H` loses at most `|pʳW| · p ^ 6`.
3. `fibreBoundWF_interm_unit_row` (§27.1): whenever `w_eff ≥ 2`, `1 ≤ r = v_p(e₀) < min(v_p(n),
   v_p(exp A))`, `4 ≤ mI + sI`, and some `x`-row coefficient `W.b j` is not divisible by `p`,
   `FibreBoundWF G h3 W` holds unconditionally (no hypothesis on `tI`).
-/

public section

namespace AmitClass3Rank2

open Multiplicative
open scoped commutatorElement

/-! ### 1. Linear algebra: alternating-form pair surjectivity -/

private theorem surj_pair_linear {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {f₁ f₂ : V →ₗ[K] K} (hf₁ : f₁ ≠ 0) (hnot : ¬ ∃ c : K, f₂ = c • f₁) :
    Function.Surjective (fun g : V => (f₁ g, f₂ g)) := by
  have hker_not : ¬ LinearMap.ker f₁ ≤ LinearMap.ker f₂ := by
    intro hle
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, f₁ v₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hf₁ (LinearMap.ext hall)
    refine hnot ⟨f₂ v₀ * (f₁ v₀)⁻¹, LinearMap.ext fun v => ?_⟩
    have hm : v - (f₁ v * (f₁ v₀)⁻¹) • v₀ ∈ LinearMap.ker f₁ := by
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv₀,
        mul_one, sub_self]
    have hm2 : f₂ (v - (f₁ v * (f₁ v₀)⁻¹) • v₀) = 0 := hle hm
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hm2
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [hm2]; ring
  have hex₂ : ∃ v₂ : V, f₁ v₂ = 0 ∧ f₂ v₂ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hker_not fun v hv => LinearMap.mem_ker.mpr (hall v (LinearMap.mem_ker.mp hv))
  obtain ⟨v₂, hv₂1, hv₂2⟩ := hex₂
  obtain ⟨v₁, hv₁⟩ : ∃ v₁ : V, f₁ v₁ ≠ 0 := by
    by_contra hall; push Not at hall; exact hf₁ (LinearMap.ext hall)
  let e₂ : V := (f₂ v₂)⁻¹ • v₂
  let e₁ : V := (f₁ v₁)⁻¹ • (v₁ - f₂ v₁ • e₂)
  have he₂1 : f₁ e₂ = 0 := by simp [e₂, hv₂1]
  have he₂2 : f₂ e₂ = 1 := by simp [e₂, inv_mul_cancel₀ hv₂2]
  have he₁1 : f₁ e₁ = 1 := by simp [e₁, he₂1, inv_mul_cancel₀ hv₁]
  have he₁2 : f₂ e₁ = 0 := by simp [e₁, he₂2]
  rintro ⟨a, b⟩
  refine ⟨a • e₁ + b • e₂, Prod.ext ?_ ?_⟩
  · simp [he₁1, he₂1]
  · simp [he₁2, he₂2]

/-- Two linearly independent alternating bilinear forms over any field `K` (including char `2`)
have a vector `u` where the contraction `g ↦ (A₁ u g, A₂ u g)` surjects onto `K × K`. -/
theorem exists_surj_alt_pair_of_indep {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (A₁ A₂ : V →ₗ[K] V →ₗ[K] K)
    (hA₁ : ∀ v, A₁ v v = 0) (hA₂ : ∀ v, A₂ v v = 0)
    (hindep : ∀ c₁ c₂ : K, c₁ • A₁ + c₂ • A₂ = 0 → c₁ = 0 ∧ c₂ = 0) :
    ∃ u : V, Function.Surjective (fun g : V => (A₁ u g, A₂ u g)) := by
  by_contra hall
  push Not at hall
  have hA₁_ne : A₁ ≠ 0 := fun h0 => by
    have h := (hindep 1 0 (by rw [h0, smul_zero, zero_smul, add_zero])).1
    exact one_ne_zero h
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : V, A₁ u₀ ≠ 0 := by
    by_contra h0; push Not at h0; exact hA₁_ne (LinearMap.ext h0)
  have hdep0 : ∃ lam : K, A₂ u₀ = lam • A₁ u₀ := by
    by_contra hnot
    exact hall u₀ (surj_pair_linear hu₀ hnot)
  obtain ⟨lam, hlam⟩ := hdep0
  let B : V →ₗ[K] V →ₗ[K] K := A₂ - lam • A₁
  have hB_alt : ∀ v, B v v = 0 := fun v => by
    change A₂ v v - lam * A₁ v v = 0
    rw [hA₁ v, hA₂ v, mul_zero, sub_zero]
  have hB_ne : B ≠ 0 := fun h0 => by
    have hsum : (-lam) • A₁ + (1 : K) • A₂ = 0 := by
      ext v w
      have hvw : B v w = 0 := by rw [h0]; rfl
      change (-lam) * A₁ v w + 1 * A₂ v w = 0
      change A₂ v w - lam * A₁ v w = 0 at hvw
      linear_combination hvw
    exact one_ne_zero (hindep (-lam) 1 hsum).2
  have hB_u0 : B u₀ = 0 := by
    change A₂ u₀ - lam • A₁ u₀ = 0
    rw [hlam, sub_self]
  have hB_nsurj : ∀ v : V, ¬ Function.Surjective (fun g : V => (B v g, A₁ v g)) := by
    intro v hsurj
    refine hall v fun ⟨a, b⟩ => ?_
    obtain ⟨g, hg⟩ := hsurj (b - lam * a, a)
    have h1 : B v g = b - lam * a := congrArg Prod.fst hg
    have h2 : A₁ v g = a := congrArg Prod.snd hg
    refine ⟨g, Prod.ext h2 ?_⟩
    change A₂ v g - lam * A₁ v g = b - lam * a at h1
    rw [h2] at h1
    linear_combination h1
  let f : V →ₗ[K] K := A₁ u₀
  have hB_span : ∀ v : V, ∃ α : K, B v = α • f := by
    intro v
    by_cases hBv : B v = 0
    · exact ⟨0, by rw [hBv, zero_smul]⟩
    · have hμ : ∃ μ : K, A₁ v = μ • B v := by
        by_contra hnot; exact hB_nsurj v (surj_pair_linear hBv hnot)
      obtain ⟨μ, hμ⟩ := hμ
      have hBuv : B (u₀ + v) = B v := by rw [map_add, hB_u0, zero_add]
      have hν : ∃ ν : K, A₁ (u₀ + v) = ν • B v := by
        by_contra hnot
        have hnot' : ¬ ∃ ν : K, A₁ (u₀ + v) = ν • B (u₀ + v) := by rwa [hBuv]
        exact hB_nsurj (u₀ + v) (surj_pair_linear (hBuv.symm ▸ hBv) hnot')
      obtain ⟨ν, hν⟩ := hν
      have hf_eq : f = (ν - μ) • B v := by
        ext w
        have h1 : A₁ (u₀ + v) w = ν * B v w := by rw [hν]; rfl
        have h2 : A₁ v w = μ * B v w := by rw [hμ]; rfl
        rw [map_add, LinearMap.add_apply, h2] at h1
        change A₁ u₀ w = (ν - μ) * B v w
        linear_combination h1
      have hne : ν - μ ≠ 0 := fun h0 => hu₀ (by
        change f = 0; rw [hf_eq, h0, zero_smul])
      refine ⟨(ν - μ)⁻¹, ?_⟩
      rw [hf_eq, smul_smul, inv_mul_cancel₀ hne, one_smul]
  choose α hα using hB_span
  obtain ⟨x, hBx⟩ : ∃ x : V, B x ≠ 0 := by
    by_contra h0; push Not at h0; exact hB_ne (LinearMap.ext h0)
  have hαx : α x ≠ 0 := fun h0 => hBx (by rw [hα x, h0, zero_smul])
  obtain ⟨y, hfy⟩ : ∃ y : V, f y ≠ 0 := by
    by_contra h0; push Not at h0; exact hu₀ (LinearMap.ext h0)
  have hα_add : α (x + y) = α x + α y := by
    have h1 : B (x + y) y = B x y + B y y := by rw [map_add, LinearMap.add_apply]
    rw [hα (x + y), hα x, hα y, LinearMap.smul_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← add_mul] at h1
    exact mul_right_cancel₀ hfy h1
  have hfx : f x = 0 := by
    have h0 := hB_alt x
    rw [hα x, LinearMap.smul_apply, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left hαx
  have hαy : α y = 0 := by
    have h0 := hB_alt y
    rw [hα y, LinearMap.smul_apply, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_right hfy
  have hxy := hB_alt (x + y)
  rw [hα (x + y), LinearMap.smul_apply, smul_eq_mul, hα_add, map_add, hαy, hfx,
    add_zero, zero_add] at hxy
  exact mul_ne_zero hαx hfy hxy

/-- Corollary for `D ≅ C_p × C_p`: when `w_eff ≥ 2`, there exist `vB, vu ∈ V₁` such that
`g ↦ Γ₁(vB)(β₁(vu, g))` surjects onto `ZMod p × ZMod p`. -/
theorem exists_surj_gamma1_beta1_of_weff_ge_two {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    (hweff : 2 ≤ weff (p := p) h3 eD) :
    ∃ vB vu : V1Space p G,
      Function.Surjective (fun g : V1Space p G =>
        gamma1Lin (p := p) h3 eD vB (beta1Lin (p := p) h3 vu g)) := by
  obtain ⟨vB, hvB⟩ := exists_surj_of_span_top_and_weff_ge_two (gamma1Lin (p := p) h3 eD)
    (gamma1Lin_span_eq_top (p := p) h3 eD) hweff
  let Γ := gamma1Lin (p := p) h3 eD vB
  let β := beta1Lin (p := p) h3
  let A₁ : V1Space p G →ₗ[ZMod p] V1Space p G →ₗ[ZMod p] ZMod p :=
    { toFun := fun u =>
        { toFun := fun g => (Γ (β u g)).1
          map_add' := fun g₁ g₂ => by rw [map_add, map_add, Prod.fst_add]
          map_smul' := fun c g => by rw [map_smul, map_smul, Prod.smul_fst]; rfl }
      map_add' := fun u₁ u₂ => LinearMap.ext fun g => by
        change (Γ (β (u₁ + u₂) g)).1 = (Γ (β u₁ g)).1 + (Γ (β u₂ g)).1
        rw [map_add, LinearMap.add_apply, map_add, Prod.fst_add]
      map_smul' := fun c u => LinearMap.ext fun g => by
        change (Γ (β (c • u) g)).1 = c * (Γ (β u g)).1
        rw [map_smul, LinearMap.smul_apply, map_smul, Prod.smul_fst, smul_eq_mul] }
  let A₂ : V1Space p G →ₗ[ZMod p] V1Space p G →ₗ[ZMod p] ZMod p :=
    { toFun := fun u =>
        { toFun := fun g => (Γ (β u g)).2
          map_add' := fun g₁ g₂ => by rw [map_add, map_add, Prod.snd_add]
          map_smul' := fun c g => by rw [map_smul, map_smul, Prod.smul_snd]; rfl }
      map_add' := fun u₁ u₂ => LinearMap.ext fun g => by
        change (Γ (β (u₁ + u₂) g)).2 = (Γ (β u₁ g)).2 + (Γ (β u₂ g)).2
        rw [map_add, LinearMap.add_apply, map_add, Prod.snd_add]
      map_smul' := fun c u => LinearMap.ext fun g => by
        change (Γ (β (c • u) g)).2 = c * (Γ (β u g)).2
        rw [map_smul, LinearMap.smul_apply, map_smul, Prod.smul_snd, smul_eq_mul] }
  have hA₁ : ∀ v, A₁ v v = 0 := fun v => by
    change (Γ (β v v)).1 = 0; rw [beta1Lin_self, map_zero]; rfl
  have hA₂ : ∀ v, A₂ v v = 0 := fun v => by
    change (Γ (β v v)).2 = 0; rw [beta1Lin_self, map_zero]; rfl
  have hindep : ∀ c₁ c₂ : ZMod p, c₁ • A₁ + c₂ • A₂ = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ h0
    let ℓ : W1Space p h3 →ₗ[ZMod p] ZMod p :=
      { toFun := fun w => c₁ * (Γ w).1 + c₂ * (Γ w).2
        map_add' := fun w₁ w₂ => by rw [map_add, Prod.fst_add, Prod.snd_add]; ring
        map_smul' := fun a w => by
          rw [map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul]
          simp only [RingHom.id_apply, smul_eq_mul]; ring }
    have hker : (⊤ : Submodule (ZMod p) (W1Space p h3)) ≤ LinearMap.ker ℓ := by
      rw [← beta1Lin_span_eq_top (p := p) h3, Submodule.span_le]
      rintro w ⟨u, g, rfl⟩
      have h1 : (c₁ • A₁ + c₂ • A₂) u g = 0 := by rw [h0]; rfl
      exact h1
    obtain ⟨w₁, hw₁⟩ := hvB (1, 0)
    obtain ⟨w₂, hw₂⟩ := hvB (0, 1)
    have h1 : ℓ w₁ = 0 := LinearMap.mem_ker.mp (hker (Submodule.mem_top : w₁ ∈ ⊤))
    have h2 : ℓ w₂ = 0 := LinearMap.mem_ker.mp (hker (Submodule.mem_top : w₂ ∈ ⊤))
    change c₁ * (Γ w₁).1 + c₂ * (Γ w₁).2 = 0 at h1
    change c₁ * (Γ w₂).1 + c₂ * (Γ w₂).2 = 0 at h2
    rw [hw₁] at h1
    rw [hw₂] at h2
    simp only [mul_one, mul_zero, add_zero, zero_add] at h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨vu, hvu⟩ := exists_surj_alt_pair_of_indep A₁ A₂ hA₁ hA₂ hindep
  exact ⟨vB, vu, fun z => by
    obtain ⟨g, hg⟩ := hvu z
    exact ⟨g, Prod.ext (congrArg Prod.fst hg) (congrArg Prod.snd hg)⟩⟩

/-! ### 2. Theorem 23.4(3): single-pair cost `c = 6` -/

private theorem commutator_le_HSub (p : ℕ) (G : Type*) [Group G] (r : ℕ) :
    commutator G ≤ HSub p G r := by
  intro a ha
  change (a : G ⧸ commutator G) ∈ OmegaSub p G r
  rw [(QuotientGroup.eq_one_iff a).mpr ha]
  exact one_mem _

private theorem bracketHabE_zpow_mem_DInE {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) (x : Hab p G r) (v : G ⧸ commutator G) {b : ℤ} (hb : (p : ℤ) ∣ b) :
    bracketHabE h3 eD hr x v ^ b ∈ DInE p h3 r := by
  obtain ⟨x₀, rfl⟩ := QuotientGroup.mk'_surjective (commutator (HSub p G r)) x
  exact bracketHE_zpow_mem_DInE h3 eD hr x₀ v hb

private theorem pairProd_single_pair {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    {mW : ℕ} (hmW : 2 ≤ mW) (W : WordForm mW)
    (he_other : ∀ i j : Fin mW, i < j →
      (i, j) ≠ (⟨0, by omega⟩, ⟨1, by omega⟩) → W.e i j = 0)
    (y : Fin mW → G) :
    pairProd h3 W.e y =
      pairOf (y ⟨0, by omega⟩) (y ⟨1, by omega⟩) ^ W.e ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  let := derivedCommGroup h3
  change (∏ i : Fin mW, ∏ j ∈ Finset.univ.filter (fun j : Fin mW => i < j),
    pairOf (y i) (y j) ^ W.e i j) = _
  rw [Finset.prod_eq_single (⟨0, by omega⟩ : Fin mW)]
  · rw [Finset.prod_eq_single (⟨1, by omega⟩ : Fin mW)]
    · intro j hj hne
      have hlt : (⟨0, by omega⟩ : Fin mW) < j := (Finset.mem_filter.mp hj).2
      have hp : ((⟨0, by omega⟩ : Fin mW), j) ≠ (⟨0, by omega⟩, ⟨1, by omega⟩) :=
        fun h => hne (congrArg Prod.snd h)
      rw [he_other _ _ hlt hp, zpow_zero]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr Nat.zero_lt_one⟩) hnot
  · intro i _ hne
    refine Finset.prod_eq_one fun j hj => ?_
    have hlt : i < j := (Finset.mem_filter.mp hj).2
    have hp : (i, j) ≠ (⟨0, by omega⟩, ⟨1, by omega⟩) := fun h => hne (congrArg Prod.fst h)
    rw [he_other i j hlt hp, zpow_zero]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private theorem cubicTailDInE_firstLetter {p : ℕ} {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) {mW : ℕ}
    (c : Fin mW → Fin mW → Fin mW → ℤ) (u₁ : G ⧸ commutator G)
    (a : Fin mW → G ⧸ commutator G) (ha : ∀ i : Fin mW, a i = if i.val = 0 then u₁ else 1) :
    cubicTailDInE p h3 r c a a a = 1 := by
  let := thirdLayerCommGroup h3
  change (DInE_equiv_thirdLayer p h3 r).symm (cubicTail h3 c a a a) = 1
  rw [← map_one (DInE_equiv_thirdLayer p h3 r).symm]
  congr 1
  change ∏ i : Fin mW, ∏ j : Fin mW, ∏ l : Fin mW, tripleV h3 (a i) (a j) (a l) ^ c i j l = 1
  refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ =>
    Finset.prod_eq_one fun l _ => ?_
  by_cases hi : i.val = 0
  · by_cases hj : j.val = 0
    · rw [ha i, ite_eq_left hi, ha j, ite_eq_left hj, tripleV_self h3, one_zpow]
    · rw [ha j, ite_eq_right hj, map_one (tripleV h3 _), MonoidHom.one_apply, one_zpow]
  · rw [ha i, ite_eq_right hi, map_one (tripleV h3), MonoidHom.one_apply,
      MonoidHom.one_apply, one_zpow]

/-- **Theorem 23.4(3) (single-pair slice cost `c = 6`).**
For `r ≥ 1`, when only the `(0, 1)` pair may have nonzero residual exponent (`pʳ ∣ W.e 0 1`),
`W.b 1 = 0`, all spare `x`-row entries satisfy `p ∣ W.b k` (`k ≥ 2`), and `pʳ⁺¹ ∣ W.n`,
sampling `x ∈ H` loses at most `|pʳW| · p ^ 6`. -/
theorem cost_single_pair {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW : ℕ} (hmW : 2 ≤ mW) (W : WordForm mW)
    (hb1 : W.b ⟨1, by omega⟩ = 0)
    (he_other : ∀ i j : Fin mW, i < j →
      (i, j) ≠ (⟨0, by omega⟩, ⟨1, by omega⟩) → W.e i j = 0)
    (hb_spare : ∀ k : Fin mW, 2 ≤ k.val → (p : ℤ) ∣ W.b k)
    {r : ℕ} (hr : 1 ≤ r)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (hpr_e : ((p ^ r : ℕ) : ℤ) ∣ W.e ⟨0, by omega⟩ ⟨1, by omega⟩) :
    Nat.card G ^ mW * Nat.card (HSub p G r) ≤
      Nat.card (pRW p h3 r) * p ^ 6 *
        Nat.card {z : HSub p G r × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1} := by
  let := derivedCommGroup h3
  let := thirdLayerCommGroup h3
  let := commutatorQuotientCommGroup G
  let := commutatorQuotientCommGroup (HSub p G r)
  let := ESubCommGroup p h3 r
  let V := G ⧸ commutator G
  let X := Hab p G r
  let L := Fin mW → V
  let E := ESub p h3 r
  let D₁ := DInE p h3 r
  let f₀ : ℤ := W.e ⟨0, by omega⟩ ⟨1, by omega⟩ / ((p ^ r : ℕ) : ℤ)
  have hf₀ : W.e ⟨0, by omega⟩ ⟨1, by omega⟩ = ((p ^ r : ℕ) : ℤ) * f₀ :=
    (Int.mul_ediv_cancel' hpr_e).symm
  let T : L →* L →* L →* D₁ := cubicTailDInE p h3 r fun a b c => W.c (a.succ, b.succ, c.succ)
  let val : X → L → E := fun x v =>
    powNHomHab h3 eD hr hpr1_n x *
      linPart (bracketHabE h3 eD hr) W.b x v *
      pairPowE p h3 eD hr (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) ^ f₀ *
      (T v v v : E)
  have heval : ∀ (x : HSub p G r) (y : Fin mW → G),
      W.eval h3 (x : G) y =
        ((val (habMk p r x) (fun i => QuotientGroup.mk' (commutator G) (y i)) : E) : G) := by
    intro x y
    let v : L := fun i => QuotientGroup.mk' (commutator G) (y i)
    let tup : Fin (mW + 1) → G := Fin.cons (x : G) y
    have hB : ((linPart (bracketHabE h3 eD hr) W.b (habMk p r x) v : E) : commutator G) =
        ∏ i : Fin mW, pairOf (x : G) (y i) ^ W.b i := by
      change (ESub p h3 r).subtype (∏ i : Fin mW, bracketHE h3 eD hr x (v i) ^ W.b i) = _
      rw [map_prod]
      exact Finset.prod_congr rfl fun i _ => by rw [map_zpow]; exact congrArg (· ^ W.b i) rfl
    have hP : ((pairPowE p h3 eD hr (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) ^ f₀ : E) :
          commutator G) = pairProd h3 W.e y := by
      rw [pairProd_single_pair h3 hmW W he_other y, Subgroup.coe_zpow, coe_pairPowE, hf₀,
        zpow_mul, zpow_natCast]
    have hT : (((T v v v : D₁) : E) : commutator G) =
        ∏ t : Fin (mW + 1) × Fin (mW + 1) × Fin (mW + 1),
          tripleOf (tup t.1) (tup t.2.1) (tup t.2.2) ^ W.c t := by
      have h₁ : ∀ l s : Fin (mW + 1), tripleOf (tup 0) (tup l) (tup s) ^ W.c (0, l, s) = 1 :=
        fun l s => by
          rw [show tup 0 = (x : G) from rfl,
            (tripleOf_HSub_eq_one h3 eD hr x.2 _ _).1, one_zpow]
      have h₂ : ∀ a s : Fin (mW + 1), tripleOf (tup a) (tup 0) (tup s) ^ W.c (a, 0, s) = 1 :=
        fun a s => by
          rw [show tup 0 = (x : G) from rfl,
            (tripleOf_HSub_eq_one h3 eD hr x.2 _ _).2.1, one_zpow]
      have h₃ : ∀ a l : Fin (mW + 1), tripleOf (tup a) (tup l) (tup 0) ^ W.c (a, l, 0) = 1 :=
        fun a l => by
          rw [show tup 0 = (x : G) from rfl,
            (tripleOf_HSub_eq_one h3 eD hr x.2 _ _).2.2, one_zpow]
      rw [Fintype.prod_prod_type, Fin.prod_univ_succ]
      simp only [Fintype.prod_prod_type]
      rw [Finset.prod_eq_one fun l _ => Finset.prod_eq_one fun s _ => h₁ l s, one_mul]
      change Subgroup.inclusion thirdLayer_le_commutator
          (∏ a : Fin mW, ∏ l : Fin mW, ∏ s : Fin mW,
            tripleV h3 (v a) (v l) (v s) ^ W.c (a.succ, l.succ, s.succ)) = _
      rw [map_prod]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [Fin.prod_univ_succ, Finset.prod_eq_one fun s _ => h₂ a.succ s, one_mul, map_prod]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [Fin.prod_univ_succ, h₃, one_mul, map_prod]
      refine Finset.prod_congr rfl fun s _ => ?_
      rw [map_zpow]
      exact congrArg (fun z : commutator G => z ^ W.c (a.succ, l.succ, s.succ)) (Subtype.ext rfl)
    change (x : G) ^ W.n * (((∏ i : Fin mW, pairOf (x : G) (y i) ^ W.b i) * pairProd h3 W.e y *
        ∏ t : Fin (mW + 1) × Fin (mW + 1) × Fin (mW + 1),
          tripleOf (tup t.1) (tup t.2.1) (tup t.2.2) ^ W.c t : commutator G) : G) = _
    rw [← coe_powNHomH h3 eD hr hpr1_n x, ← Subgroup.coe_mul]
    refine congrArg Subtype.val ?_
    change ((powNHomH h3 eD hr hpr1_n x : E) : commutator G) * _ =
      ((val (habMk p r x) v : E) : commutator G)
    dsimp only [val]
    simp only [Subgroup.coe_mul, powNHomHab_mk]
    rw [hB, hP, hT]
    ac_rfl
  -- Transfer the density bound to `X × L = Hab × V^mW`.
  let πV : (Fin mW → G) →* L := (QuotientGroup.mk' (commutator G)).compLeft (Fin mW)
  let Ψ : HSub p G r × (Fin mW → G) →* X × L := MonoidHom.prodMap (habMk p r) πV
  have hΨ : Function.Surjective Ψ := by
    rintro ⟨x, v⟩
    obtain ⟨x₀, rfl⟩ := QuotientGroup.mk'_surjective (commutator (HSub p G r)) x
    choose y hy using fun i => QuotientGroup.mk'_surjective (commutator G) (v i)
    exact ⟨(x₀, y), Prod.ext rfl (funext hy)⟩
  have hcard_dom : Nat.card (HSub p G r × (Fin mW → G)) =
      Nat.card G ^ mW * Nat.card (HSub p G r) := by
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, mul_comm]
  have hset_eq : Nat.card {z : HSub p G r × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1} =
      Nat.card {z : HSub p G r × (Fin mW → G) // val (Ψ z).1 (Ψ z).2 = 1} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun z => ?_)
    rw [heval z.1 z.2]
    exact ⟨fun h => Subtype.ext (Subtype.ext h), fun h => congrArg (fun e : E => (e : G)) h⟩
  rw [← hcard_dom, hset_eq,
    density_of_pullback Ψ hΨ (fun z => val z.1 z.2 = 1) (Nat.card (pRW p h3 r) * p ^ 6)]
  -- Split `L` into coordinate 0 (`u₁`), coordinate 1 (`v₁`), and spares (`2 ≤ i.val`).
  let secondLetter : V →* L :=
    MonoidHom.mk' (fun v₁ i => if i.val = 1 then v₁ else 1) fun a b => funext fun i => by
      change (if i.val = 1 then a * b else 1) =
        (if i.val = 1 then a else 1) * (if i.val = 1 then b else 1)
      split_ifs
      · rfl
      · rw [mul_one]
  let spareMask : L →* L := maskHom V fun i : Fin mW => 2 ≤ i.val
  let l : V → V → L → L := fun u₁ v₁ z => firstLetter mW u₁ * secondLetter v₁ * spareMask z
  let Φ : V × ((X × V) × L) →* X × L :=
    MonoidHom.prod ((MonoidHom.fst X V).comp ((MonoidHom.fst (X × V) L).comp (MonoidHom.snd _ _)))
      ((firstLetter mW).comp (MonoidHom.fst _ _) *
        secondLetter.comp
          ((MonoidHom.snd X V).comp ((MonoidHom.fst (X × V) L).comp (MonoidHom.snd _ _))) *
        spareMask.comp ((MonoidHom.snd (X × V) L).comp (MonoidHom.snd _ _)))
  have hΦ : Function.Surjective Φ := by
    rintro ⟨x, v⟩
    refine ⟨(v ⟨0, by omega⟩, ((x, v ⟨1, by omega⟩), v)), Prod.ext rfl (funext fun i => ?_)⟩
    change (if i.val = 0 then v ⟨0, by omega⟩ else 1) *
        (if i.val = 1 then v ⟨1, by omega⟩ else 1) *
        (if 2 ≤ i.val then v i else 1) = v i
    by_cases h0 : i.val = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [hi]; simp
    · by_cases h1 : i.val = 1
      · have hi : i = ⟨1, by omega⟩ := Fin.ext h1
        rw [hi]; simp
      · have h2 : 2 ≤ i.val := by omega
        simp [h0, h1, h2]
  refine (density_of_pullback Φ hΦ (fun z => val z.1 z.2 = 1)
    (Nat.card (pRW p h3 r) * p ^ 6)).mp ?_
  -- Build the spare bilinear pairing into `D₁ = DInE`.
  let linSpare : X →* L →* D₁ :=
    MonoidHom.mk'
      (fun x => MonoidHom.mk'
        (fun z => ⟨∏ i : Fin mW, if 2 ≤ i.val then bracketHabE h3 eD hr x (z i) ^ W.b i else 1,
          Subgroup.prod_mem _ fun i _ => by
            split_ifs with hi
            · exact bracketHabE_zpow_mem_DInE h3 eD hr x (z i) (hb_spare i hi)
            · exact one_mem _⟩)
        fun z₁ z₂ => Subtype.ext (by
          simp only [Subgroup.coe_mul]
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          split_ifs
          · rw [Pi.mul_apply, map_mul, mul_zpow]
          · rw [mul_one]))
      fun x₁ x₂ => MonoidHom.ext fun z => Subtype.ext (by
        simp only [MonoidHom.mul_apply, MonoidHom.mk'_apply, Subgroup.coe_mul, map_mul, mul_zpow]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        split_ifs
        · rfl
        · rw [mul_one])
  let eD₁ : D₁ ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p) :=
    (DInE_equiv_thirdLayer p h3 r).trans eD
  let κ : Fin 2 → D₁ →* Multiplicative (ZMod p) := fun j =>
    if j = 0 then (MonoidHom.fst _ _).comp eD₁.toMonoidHom
    else (MonoidHom.snd _ _).comp eD₁.toMonoidHom
  have hκ : ∀ d : D₁, (∀ j, κ j d = 1) → d = 1 := fun d hd =>
    eD₁.injective (by rw [map_one]; exact Prod.ext (hd 0) (hd 1))
  have hX : IsPGroup p X := (hP.to_subgroup (HSub p G r)).to_quotient _
  have hV : IsPGroup p V := hP.to_quotient (commutator G)
  have hL : IsPGroup p L := isPGroup_tuple hV
  have hXV : IsPGroup p (X × V) := isPGroup_prod hX hV
  -- Fibrewise count over fixed `u₁ : V`.
  refine card_le_mul_card_of_fiberwise
    (fun u₁ (kz : (X × V) × L) => val kz.1.1 (l u₁ kz.1.2 kz.2) = 1) _ fun u₁ => ?_
  let a₀ : L := firstLetter mW u₁
  let h : X × V →* E :=
    (powNHomHab h3 eD hr hpr1_n).comp (MonoidHom.fst X V) *
      ((zpowGroupHom (W.b ⟨0, by omega⟩)).comp
        ((bracketHabE h3 eD hr).flip u₁)).comp (MonoidHom.fst X V) *
      ((zpowGroupHom f₀).comp (pairPowE p h3 eD hr u₁)).comp (MonoidHom.snd X V)
  let K : Subgroup (X × V) := D₁.comap h
  have hidx : K.index ≤ D₁.index := by
    refine Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) ?_
    rw [Subgroup.index_comap]
    exact Subgroup.relIndex_dvd_index_of_normal _ _
  let h' : K →* D₁ := (h.comp K.subtype).codRestrict D₁ fun k => k.2
  let ρ : K × L →* L :=
    (secondLetter.comp ((MonoidHom.snd X V).comp K.subtype)).comp (MonoidHom.fst K L) *
      spareMask.comp (MonoidHom.snd K L)
  have hl_eq : ∀ (k : K) (z : L), l u₁ k.1.2 z = a₀ * ρ (k, z) := fun k z => mul_assoc _ _ _
  have hval_D₁ : ∀ (k : K) (z : L),
      val k.1.1 (l u₁ k.1.2 z) =
        ((h' k * linSpare k.1.1 z * T (a₀ * ρ (k, z)) (a₀ * ρ (k, z)) (a₀ * ρ (k, z)) : D₁) :
          E) := by
    intro k z
    have hlin : linPart (bracketHabE h3 eD hr) W.b k.1.1 (l u₁ k.1.2 z) =
        bracketHabE h3 eD hr k.1.1 u₁ ^ W.b ⟨0, by omega⟩ * (linSpare k.1.1 z : E) := by
      change (∏ i : Fin mW, bracketHabE h3 eD hr k.1.1 (l u₁ k.1.2 z i) ^ W.b i) =
        bracketHabE h3 eD hr k.1.1 u₁ ^ W.b ⟨0, by omega⟩ *
          ∏ i : Fin mW, if 2 ≤ i.val then bracketHabE h3 eD hr k.1.1 (z i) ^ W.b i else 1
      rw [← Finset.mul_prod_erase Finset.univ
          (fun i : Fin mW => bracketHabE h3 eD hr k.1.1 (l u₁ k.1.2 z i) ^ W.b i)
          (Finset.mem_univ (⟨0, by omega⟩ : Fin mW)),
        ← Finset.mul_prod_erase Finset.univ
          (fun i : Fin mW => if 2 ≤ i.val then bracketHabE h3 eD hr k.1.1 (z i) ^ W.b i else 1)
          (Finset.mem_univ (⟨0, by omega⟩ : Fin mW))]
      have h0l : l u₁ k.1.2 z ⟨0, by omega⟩ = u₁ := by
        change (if (0 : ℕ) = 0 then u₁ else 1) * (if (0 : ℕ) = 1 then k.1.2 else 1) *
          (if 2 ≤ (0 : ℕ) then z ⟨0, by omega⟩ else 1) = u₁
        simp
      have h0r : (if 2 ≤ (⟨0, by omega⟩ : Fin mW).val then
          bracketHabE h3 eD hr k.1.1 (z ⟨0, by omega⟩) ^ W.b ⟨0, by omega⟩ else 1) = 1 := by simp
      rw [h0l, h0r, one_mul]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi0 : i.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hi).1 (Fin.ext h0)
      by_cases hi1 : i.val = 1
      · have hieq : i = ⟨1, by omega⟩ := Fin.ext hi1
        have hnot2 : ¬ 2 ≤ i.val := by omega
        rw [hieq, hb1, zpow_zero, ← hieq, ite_eq_right hnot2]
      · have h2 : 2 ≤ i.val := by omega
        have hli : l u₁ k.1.2 z i = z i := by
          change (if i.val = 0 then u₁ else 1) * (if i.val = 1 then k.1.2 else 1) *
            (if 2 ≤ i.val then z i else 1) = z i
          simp [hi0, hi1, h2]
        rw [hli, ite_eq_left h2]
    have hl0 : l u₁ k.1.2 z ⟨0, by omega⟩ = u₁ := by
      change (if (0 : ℕ) = 0 then u₁ else 1) * (if (0 : ℕ) = 1 then k.1.2 else 1) *
        (if 2 ≤ (0 : ℕ) then z ⟨0, by omega⟩ else 1) = u₁
      simp
    have hl1 : l u₁ k.1.2 z ⟨1, by omega⟩ = k.1.2 := by
      change (if (1 : ℕ) = 0 then u₁ else 1) * (if (1 : ℕ) = 1 then k.1.2 else 1) *
        (if 2 ≤ (1 : ℕ) then z ⟨1, by omega⟩ else 1) = k.1.2
      simp
    dsimp only [val]
    rw [hlin, hl0, hl1, hl_eq k z]
    simp only [Subgroup.coe_mul]
    let tE : E := (T (a₀ * ρ (k, z)) (a₀ * ρ (k, z)) (a₀ * ρ (k, z)) : E)
    change powNHomHab h3 eD hr hpr1_n k.1.1 *
        (bracketHabE h3 eD hr k.1.1 u₁ ^ W.b ⟨0, by omega⟩ * (linSpare k.1.1 z : E)) *
        pairPowE p h3 eD hr u₁ k.1.2 ^ f₀ * tE =
      (powNHomHab h3 eD hr hpr1_n k.1.1 * bracketHabE h3 eD hr k.1.1 u₁ ^ W.b ⟨0, by omega⟩ *
        pairPowE p h3 eD hr u₁ k.1.2 ^ f₀) * (linSpare k.1.1 z : E) * tE
    ac_rfl
  let fPoly : Fin 2 → K × L → ZMod p := fun j kz =>
    toAdd (κ j (h' kz.1)) + toAdd (κ j (linSpare kz.1.1.1 kz.2)) +
      toAdd (κ j (T (a₀ * ρ kz) (a₀ * ρ kz) (a₀ * ρ kz)))
  have hfPoly : ∀ j, IsPolyMap p ((fun _ : Fin 2 => 3) j) (fPoly j) := fun j => by
    have h1 : IsPolyMap p 3 fun kz : K × L => toAdd (κ j (h' kz.1)) :=
      (IsPolyMap.hom (((κ j).comp h').comp (MonoidHom.fst K L))).mono (by norm_num)
    have h2 : IsPolyMap p 3 fun kz : K × L => toAdd (κ j (linSpare kz.1.1.1 kz.2)) :=
      (IsPolyMap.bilin ((MonoidHom.compHom (κ j)).comp linSpare)
        (((MonoidHom.fst X V).comp K.subtype).comp (MonoidHom.fst K L))
        (MonoidHom.snd K L)).mono (by norm_num)
    have h3' : IsPolyMap p 3 fun kz : K × L =>
        toAdd (κ j (T (a₀ * ρ kz) (a₀ * ρ kz) (a₀ * ρ kz))) :=
      IsPolyMap.trilin_affine
        ((MonoidHom.compHom (MonoidHom.compHom (κ j))).comp T) a₀ a₀ a₀ ρ ρ ρ
    exact (h1.add h2).add h3'
  have hfPoly1 : ∀ j, fPoly j 1 = 0 := fun j => by
    change toAdd (κ j (h' 1)) + toAdd (κ j (linSpare 1 1)) +
      toAdd (κ j (T (a₀ * ρ 1) (a₀ * ρ 1) (a₀ * ρ 1))) = 0
    rw [map_one h', map_one linSpare, MonoidHom.one_apply, map_one ρ, mul_one,
      cubicTailDInE_firstLetter h3 r _ u₁ a₀ (firstLetter_apply u₁),
      map_one, toAdd_one, add_zero, add_zero]
  have hz := card_zeros_system_ge (isPGroup_prod (hXV.to_subgroup K) hL) hfPoly 1 hfPoly1
  have hsum6 : (∑ _ : Fin 2, (3 : ℕ)) = 6 := by rw [Fin.sum_univ_two]
  rw [hsum6] at hz
  have hinj : Nat.card {kz : K × L // ∀ j, fPoly j kz = 0} ≤
      Nat.card {kz : (X × V) × L // val kz.1.1 (l u₁ kz.1.2 kz.2) = 1} := by
    refine Nat.card_le_card_of_injective (fun kz => ⟨((kz.1.1 : X × V), kz.1.2), ?_⟩)
      fun a b hab => ?_
    · rw [hval_D₁ kz.1.1 kz.1.2]
      have hd1 : h' kz.1.1 * linSpare kz.1.1.1.1 kz.1.2 *
          T (a₀ * ρ kz.1) (a₀ * ρ kz.1) (a₀ * ρ kz.1) = 1 :=
        hκ _ fun j => by
          rw [map_mul, map_mul]
          exact toAdd.injective (by rw [toAdd_mul, toAdd_mul, toAdd_one]; exact kz.2 j)
      exact congrArg Subtype.val hd1
    · have h' : ((a.1.1 : X × V), a.1.2) = ((b.1.1 : X × V), b.1.2) := congrArg Subtype.val hab
      have h1 : (a.1.1 : X × V) = b.1.1 := congrArg (Prod.fst : (X × V) × L → X × V) h'
      have h2 : a.1.2 = b.1.2 := congrArg (Prod.snd : (X × V) × L → L) h'
      exact Subtype.ext (Prod.ext (Subtype.ext h1) h2)
  calc Nat.card ((X × V) × L)
      = Nat.card (X × V) * Nat.card L := Nat.card_prod _ _
    _ = K.index * (Nat.card K * Nat.card L) := by rw [← K.index_mul_card, mul_assoc]
    _ = K.index * Nat.card (K × L) := by rw [Nat.card_prod]
    _ ≤ D₁.index * (p ^ 6 * Nat.card {kz : K × L // ∀ j, fPoly j kz = 0}) :=
        Nat.mul_le_mul hidx hz
    _ = Nat.card (pRW p h3 r) * p ^ 6 * Nat.card {kz : K × L // ∀ j, fPoly j kz = 0} := by
        rw [index_DInE p h3 r, ← mul_assoc]
    _ ≤ Nat.card (pRW p h3 r) * p ^ 6 *
          Nat.card {kz : (X × V) × L // val kz.1.1 (l u₁ kz.1.2 kz.2) = 1} :=
        Nat.mul_le_mul_left _ hinj

/-! ### 3. Arithmetic and combinatorial helpers for §27.1 -/

private theorem exists_shift_coeff {p : ℕ} [Fact p.Prime] {A : Type*} [Group A] [Finite A]
    (hA : IsPGroup p A) {n d : ℤ} (hd_pos : 0 < d)
    (hact : ¬ (Int.gcd n (Monoid.exponent A : ℤ) : ℤ) ∣ d) :
    ∃ c : ℤ, (p : ℤ) ∣ c ∧ (Monoid.exponent A : ℤ) ∣ d * c + n := by
  have hp : p.Prime := Fact.out
  obtain ⟨kA, hkA⟩ := IsPGroup.iff_card.mp hA
  have hexp_dvd : Monoid.exponent A ∣ p ^ kA := by
    rw [← hkA]
    exact Monoid.exponent_dvd_of_forall_pow_eq_one fun a => pow_card_eq_one'
  obtain ⟨eA, -, heA⟩ := (Nat.dvd_prime_pow hp).mp hexp_dvd
  have hd_nat : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (ne_of_gt hd_pos)
  obtain ⟨r_j, u_j, hu_j_ndvd, hd_fac⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd hd_nat p hp.ne_one
  have hd_eq : d = ((p ^ r_j : ℕ) : ℤ) * (u_j : ℤ) := by
    have h1 : d = (d.natAbs : ℤ) := (Int.natAbs_of_nonneg (le_of_lt hd_pos)).symm
    rw [h1, hd_fac]
    push_cast
    ring
  have hg_dvd : Int.gcd n (Monoid.exponent A : ℤ) ∣ p ^ eA := by
    rw [← heA]
    exact Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right n (Monoid.exponent A : ℤ))
  obtain ⟨g, -, hg⟩ := (Nat.dvd_prime_pow hp).mp hg_dvd
  have hrg : r_j + 1 ≤ g := by
    by_contra hlt
    have hle : g ≤ r_j := by omega
    apply hact
    rw [hg, hd_eq]
    exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hle)) _
  have hpr1_n : ((p ^ (r_j + 1) : ℕ) : ℤ) ∣ n := by
    refine dvd_trans ?_ (Int.gcd_dvd_left n (Monoid.exponent A : ℤ))
    rw [hg]
    exact Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hrg)
  obtain ⟨n', hn'⟩ := hpr1_n
  have hcop_nat : Nat.Coprime u_j (p ^ eA) :=
    (hp.coprime_iff_not_dvd.mpr hu_j_ndvd).symm.pow_right eA
  have hgcd1 : Int.gcd (u_j : ℤ) ((p ^ eA : ℕ) : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact hcop_nat
  have hbez := Int.gcd_eq_gcd_ab (u_j : ℤ) ((p ^ eA : ℕ) : ℤ)
  rw [hgcd1, Nat.cast_one] at hbez
  refine ⟨-((p : ℤ) * n' * Int.gcdA (u_j : ℤ) ((p ^ eA : ℕ) : ℤ)),
    ⟨-(n' * Int.gcdA (u_j : ℤ) ((p ^ eA : ℕ) : ℤ)), by ring⟩, ?_⟩
  refine ⟨(p : ℤ) ^ (r_j + 1) * n' * Int.gcdB (u_j : ℤ) ((p ^ eA : ℕ) : ℤ), ?_⟩
  rw [hd_eq, hn', heA]
  push_cast at hbez ⊢
  linear_combination (p : ℤ) ^ (r_j + 1) * n' * hbez

private theorem exists_bezout_cancel {n E d : ℤ} (hdvd : (Int.gcd n E : ℤ) ∣ d) :
    ∃ dj : ℤ, E ∣ n * dj + d := by
  obtain ⟨q, hq⟩ := hdvd
  have hbez := Int.gcd_eq_gcd_ab n E
  refine ⟨-(Int.gcdA n E * q), Int.gcdB n E * q, ?_⟩
  rw [hq]
  linear_combination q * hbez

private def mergeEquiv {G H : Type*} {mW q : ℕ} (hq : 2 * q ≤ mW) :
    (Fin q → G) × (H × (Fin mW → G)) ≃ (Fin mW → G) × (H × (Fin q → G)) where
  toFun t := (mergeSecond t.2.2 t.1, (t.2.1, fun k => t.2.2 ⟨2 * k.val + 1, by omega⟩))
  invFun s := (fun k => s.1 ⟨2 * k.val + 1, by omega⟩, (s.2.1, mergeSecond s.1 s.2.2))
  left_inv t := by
    refine Prod.ext (funext fun k => ?_) (Prod.ext rfl (funext fun i => ?_))
    · dsimp only
      exact mergeSecond_odd hq t.2.2 t.1 k
    · dsimp only
      unfold mergeSecond
      by_cases h : i.val % 2 = 1 ∧ i.val / 2 < q
      · rw [dite_eq_left h]
        exact congrArg t.2.2 (Fin.ext (by dsimp only; omega))
      · rw [dite_eq_right h, dite_eq_right h]
  right_inv s := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext rfl (funext fun k => ?_))
    · dsimp only
      unfold mergeSecond
      by_cases h : i.val % 2 = 1 ∧ i.val / 2 < q
      · rw [dite_eq_left h]
        exact congrArg s.1 (Fin.ext (by dsimp only; omega))
      · rw [dite_eq_right h, dite_eq_right h]
    · dsimp only
      exact mergeSecond_odd hq s.1 s.2.2 k

private theorem mergeSecond_update {G : Type*} {mW q : ℕ} (hq : 2 * q ≤ mW)
    (u : Fin mW → G) (v : Fin q → G) (j : Fin q) (val : G) :
    mergeSecond u (Function.update v j val) =
      Function.update (mergeSecond u v) ⟨2 * j.val + 1, by omega⟩ val := by
  funext i
  unfold mergeSecond
  by_cases hi : i = ⟨2 * j.val + 1, by omega⟩
  · subst hi
    have h : (2 * j.val + 1) % 2 = 1 ∧ (2 * j.val + 1) / 2 < q := by have := j.isLt; omega
    rw [dite_eq_left h, Function.update_self]
    have hj : (⟨(2 * j.val + 1) / 2, h.2⟩ : Fin q) = j := Fin.ext (by dsimp only; omega)
    rw [hj, Function.update_self]
  · rw [Function.update_of_ne hi]
    by_cases h : i.val % 2 = 1 ∧ i.val / 2 < q
    · rw [dite_eq_left h, dite_eq_left h]
      have hne : (⟨i.val / 2, h.2⟩ : Fin q) ≠ j := fun heq => hi (Fin.ext (by
        have h1 : i.val / 2 = j.val := congrArg Fin.val heq
        dsimp only; omega))
      rw [Function.update_of_ne hne]
    · rw [dite_eq_right h, dite_eq_right h]

private theorem tripleOf_mul_zpow₃ {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {c : ℤ} (hc : (p : ℤ) ∣ c) (x₁ x₂ x₃ z₁ z₂ z₃ : G) :
    tripleOf (x₁ * z₁ ^ c) (x₂ * z₂ ^ c) (x₃ * z₃ ^ c) = tripleOf x₁ x₂ x₃ := by
  rw [tripleOf_mul_left h3, tripleOf_zpow_left h3, tripleOf_zpow_eq_one h3 eD _ _ _ hc, mul_one,
    tripleOf_mul_mid h3, tripleOf_zpow_mid h3, tripleOf_zpow_eq_one h3 eD _ _ _ hc, mul_one,
    tripleOf_mul_right h3, tripleOf_zpow_right h3, tripleOf_zpow_eq_one h3 eD _ _ _ hc, mul_one]

private theorem modPVec_mk_prod {p : ℕ} {M ι : Type*} [CommGroup M]
    (s : Finset ι) (f : ι → M) :
    ModPVec.mk p (∏ i ∈ s, f i) = ∑ i ∈ s, ModPVec.mk p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ModPVec.mk_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ModPVec.mk_mul, ih]

private theorem surj_of_det2_ne_zero {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] (L : V →ₗ[ZMod p] ZMod p × ZMod p) (g₁ g₂ : V)
    (hne : (L g₁).1 * (L g₂).2 + (-1 : ZMod p) * ((L g₂).1 * (L g₁).2) ≠ 0) :
    Function.Surjective L := by
  intro z
  let a := (L g₁).1
  let b := (L g₂).1
  let c := (L g₁).2
  let d := (L g₂).2
  have hΔ : a * d - b * c ≠ 0 := by
    have h' : a * d + (-1 : ZMod p) * (b * c) ≠ 0 := hne
    simpa only [neg_one_mul, ← sub_eq_add_neg] using h'
  let s₁ := (d * z.1 - b * z.2) * (a * d - b * c)⁻¹
  let s₂ := (-c * z.1 + a * z.2) * (a * d - b * c)⁻¹
  refine ⟨s₁ • g₁ + s₂ • g₂, Prod.ext ?_ ?_⟩
  · rw [map_add, map_smul, map_smul, Prod.fst_add, Prod.smul_fst, Prod.smul_fst,
      smul_eq_mul, smul_eq_mul]
    change s₁ * a + s₂ * b = z.1
    dsimp only [s₁, s₂]
    calc (d * z.1 - b * z.2) * (a * d - b * c)⁻¹ * a +
          (-c * z.1 + a * z.2) * (a * d - b * c)⁻¹ * b
        = z.1 * ((a * d - b * c) * (a * d - b * c)⁻¹) := by ring
      _ = z.1 := by rw [mul_inv_cancel₀ hΔ, mul_one]
  · rw [map_add, map_smul, map_smul, Prod.snd_add, Prod.smul_snd, Prod.smul_snd,
      smul_eq_mul, smul_eq_mul]
    change s₁ * c + s₂ * d = z.2
    dsimp only [s₁, s₂]
    calc (d * z.1 - b * z.2) * (a * d - b * c)⁻¹ * c +
          (-c * z.1 + a * z.2) * (a * d - b * c)⁻¹ * d
        = z.2 * ((a * d - b * c) * (a * d - b * c)⁻¹) := by ring
      _ = z.2 := by rw [mul_inv_cancel₀ hΔ, mul_one]

private theorem prod_cAdd_eq {A : Type*} [CommGroup A] {mW q : ℕ} (hq : 2 * q ≤ mW)
    (T : Fin (mW + 1) → Fin (mW + 1) → Fin (mW + 1) → A)
    (d : Fin q → ℤ) (b : Fin mW → ℤ) :
    let cAdd : Fin (mW + 1) × Fin (mW + 1) × Fin (mW + 1) → ℤ := fun t =>
      if h : 0 < t.1.val ∧ 0 < t.2.1.val ∧ 0 < t.2.2.val ∧
          (t.1.val - 1) % 2 = 0 ∧ t.2.1.val = t.1.val + 1 ∧ (t.1.val - 1) / 2 < q then
        d ⟨(t.1.val - 1) / 2, h.2.2.2.2.2⟩ * b ⟨t.2.2.val - 1, by have := t.2.2.isLt; omega⟩
      else 0
    (∏ t : Fin (mW + 1) × Fin (mW + 1) × Fin (mW + 1), T t.1 t.2.1 t.2.2 ^ cAdd t) =
      ∏ j : Fin q, ∏ i : Fin mW,
        T (⟨2 * j.val, by omega⟩ : Fin mW).succ (⟨2 * j.val + 1, by omega⟩ : Fin mW).succ i.succ ^
          (d j * b i) := by
  intro cAdd
  let emb : Fin q × Fin mW → Fin (mW + 1) × Fin (mW + 1) × Fin (mW + 1) := fun p =>
    ((⟨2 * p.1.val, by omega⟩ : Fin mW).succ,
      (⟨2 * p.1.val + 1, by omega⟩ : Fin mW).succ, p.2.succ)
  have hemb_inj : Function.Injective emb := by
    rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ h
    have h1 : 2 * j₁.val + 1 = 2 * j₂.val + 1 := by
      simpa [emb] using congrArg (fun x => x.1.val) h
    have h2 : i₁.val + 1 = i₂.val + 1 := by
      simpa [emb] using congrArg (fun x => x.2.2.val) h
    exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
  rw [← Fintype.prod_prod_type']
  rw [← Finset.prod_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
  · rw [Finset.prod_image fun a _ b _ h => hemb_inj h]
    refine Finset.prod_congr rfl fun ⟨j, i⟩ _ => ?_
    have hcond : 0 < (emb (j, i)).1.val ∧ 0 < (emb (j, i)).2.1.val ∧ 0 < (emb (j, i)).2.2.val ∧
        ((emb (j, i)).1.val - 1) % 2 = 0 ∧ (emb (j, i)).2.1.val = (emb (j, i)).1.val + 1 ∧
        ((emb (j, i)).1.val - 1) / 2 < q := by
      have hjlt : j.val < q := j.isLt
      change 0 < 2 * j.val + 1 ∧ 0 < (2 * j.val + 1) + 1 ∧ 0 < i.val + 1 ∧
        (2 * j.val + 1 - 1) % 2 = 0 ∧ (2 * j.val + 1) + 1 = (2 * j.val + 1) + 1 ∧
        (2 * j.val + 1 - 1) / 2 < q
      omega
    dsimp only [cAdd]
    rw [dite_eq_left hcond]
    have hj : (⟨((emb (j, i)).1.val - 1) / 2, hcond.2.2.2.2.2⟩ : Fin q) = j :=
      Fin.ext (by change (2 * j.val + 1 - 1) / 2 = j.val; omega)
    have hi : (⟨(emb (j, i)).2.2.val - 1, by have := (emb (j, i)).2.2.isLt; omega⟩ : Fin mW) = i :=
      Fin.ext (by change i.val + 1 - 1 = i.val; omega)
    rw [hj, hi]
  · intro t _ ht
    dsimp only [cAdd]
    split_ifs with h
    · exfalso
      apply ht
      refine Finset.mem_image.mpr
        ⟨(⟨(t.1.val - 1) / 2, h.2.2.2.2.2⟩,
          ⟨t.2.2.val - 1, by have := t.2.2.isLt; omega⟩), Finset.mem_univ _, ?_⟩
      refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
      · change 2 * ((t.1.val - 1) / 2) + 1 = t.1.val; omega
      · change 2 * ((t.1.val - 1) / 2) + 1 + 1 = t.2.1.val; omega
      · change t.2.2.val - 1 + 1 = t.2.2.val; omega
    · exact zpow_zero _

/-! ### 4. Modular pieces of §27.1 (Case 1 and Case 2) -/

/-- The `x`-row shift homomorphism `g ↦ ∏ i, [[u_idx, g], u_i]^{b_i} : G →* D`. -/
private def rowShiftHom {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    {mW : ℕ} (b : Fin mW → ℤ) (idx : Fin mW) (u : Fin mW → G) :
    G →* thirdLayer (⊤ : Subgroup G) := by
  let := thirdLayerCommGroup h3
  exact MonoidHom.mk'
    (fun g => ∏ i : Fin mW,
      tripleV h3 (QuotientGroup.mk' (commutator G) (u idx))
        (QuotientGroup.mk' (commutator G) g)
        (QuotientGroup.mk' (commutator G) (u i)) ^ b i)
    fun g₁ g₂ => by
      simp only [map_mul, MonoidHom.mul_apply, mul_zpow, Finset.prod_mul_distrib]

/-- Density `≥ p⁻⁴` of tuples `u : Fin mW → G` for which `rowShiftHom h3 b idx u` surjects onto
`D`, whenever some `k ≠ idx` has `¬ p ∣ b k` and `w_eff ≥ 2`. -/
private theorem card_surj_rowShiftHom_ge {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    (hweff : 2 ≤ weff (p := p) h3 eD) {mW : ℕ} (b : Fin mW → ℤ) {idx k : Fin mW}
    (hk_ne : k ≠ idx) (hk_ndvd : ¬ (p : ℤ) ∣ b k) :
    Nat.card (Fin mW → G) ≤
      p ^ 4 * Nat.card {u : Fin mW → G // Function.Surjective (rowShiftHom h3 b idx u)} := by
  have hp : p.Prime := Fact.out
  let := thirdLayerCommGroup h3
  let := commutatorQuotientCommGroup G
  let V := G ⧸ commutator G
  let π₂ : (Fin mW → G) →* V × V :=
    MonoidHom.mk'
      (fun u => (∏ i : Fin mW, QuotientGroup.mk' (commutator G) (u i) ^ b i,
        QuotientGroup.mk' (commutator G) (u idx)))
      fun u₁ u₂ => Prod.ext
        (by simp [map_mul, mul_zpow, Finset.prod_mul_distrib]) (map_mul _ _ _)
  have hπ₂_surj : Function.Surjective π₂ := by
    rintro ⟨w₁, w₂⟩
    obtain ⟨y₂, hy₂⟩ := QuotientGroup.mk'_surjective (commutator G) w₂
    obtain ⟨xk, hxk⟩ :=
      isPGroup_surjective_zpow (hP.to_quotient (commutator G)) hk_ndvd (w₁ * (w₂ ^ b idx)⁻¹)
    obtain ⟨yk, hyk⟩ := QuotientGroup.mk'_surjective (commutator G) xk
    let u : Fin mW → G := fun i => if i = idx then y₂ else if i = k then yk else 1
    refine ⟨u, Prod.ext ?_ ?_⟩
    · change ∏ i : Fin mW, QuotientGroup.mk' (commutator G) (u i) ^ b i = w₁
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx)]
      have hidx : QuotientGroup.mk' (commutator G) (u idx) ^ b idx = w₂ ^ b idx := by
        simp [u, hy₂]
      rw [hidx]
      have hk_mem : k ∈ Finset.univ.erase idx :=
        Finset.mem_erase.mpr ⟨hk_ne, Finset.mem_univ k⟩
      rw [Finset.prod_eq_single k]
      · have hkval : QuotientGroup.mk' (commutator G) (u k) ^ b k = w₁ * (w₂ ^ b idx)⁻¹ := by
          simp [u, hk_ne, hyk, hxk]
        rw [hkval, mul_comm (w₂ ^ b idx), inv_mul_cancel_right]
      · intro i hi hik
        have hi_idx : i ≠ idx := (Finset.mem_erase.mp hi).1
        simp [u, hi_idx, hik]
      · intro hnot; exact absurd hk_mem hnot
    · change QuotientGroup.mk' (commutator G) (u idx) = w₂
      simp [u, hy₂]
  obtain ⟨vB₀, vu₀, hsurj₀⟩ := exists_surj_gamma1_beta1_of_weff_ge_two h3 eD hweff
  obtain ⟨g₁, hg₁⟩ := hsurj₀ (1, 0)
  obtain ⟨g₂, hg₂⟩ := hsurj₀ (0, 1)
  obtain ⟨wB₀, hwB₀⟩ := ModPVec.mk_surjective p (M := V) vB₀
  obtain ⟨wu₀, hwu₀⟩ := ModPVec.mk_surjective p (M := V) vu₀
  let mkBilin (g : V1Space p G) (proj : ZMod p × ZMod p →+ ZMod p) :
      V →* V →* Multiplicative (ZMod p) :=
    MonoidHom.mk'
      (fun w₁ => MonoidHom.mk'
        (fun w₂ => ofAdd (proj (gamma1Lin (p := p) h3 eD (ModPVec.mk p w₁)
          (beta1Lin (p := p) h3 (ModPVec.mk p w₂) g))))
        fun a₁ a₂ => by
          rw [ModPVec.mk_mul, map_add, LinearMap.add_apply, map_add, map_add, ofAdd_add])
      fun a₁ a₂ => MonoidHom.ext fun w₂ => by
        change ofAdd (proj (gamma1Lin (p := p) h3 eD (ModPVec.mk p (a₁ * a₂))
            (beta1Lin (p := p) h3 (ModPVec.mk p w₂) g))) =
          ofAdd (proj (gamma1Lin (p := p) h3 eD (ModPVec.mk p a₁)
            (beta1Lin (p := p) h3 (ModPVec.mk p w₂) g))) *
          ofAdd (proj (gamma1Lin (p := p) h3 eD (ModPVec.mk p a₂)
            (beta1Lin (p := p) h3 (ModPVec.mk p w₂) g)))
        rw [ModPVec.mk_mul, map_add, LinearMap.add_apply, map_add, ofAdd_add]
  let B11 := mkBilin g₁ (AddMonoidHom.fst _ _)
  let B12 := mkBilin g₂ (AddMonoidHom.fst _ _)
  let B21 := mkBilin g₁ (AddMonoidHom.snd _ _)
  let B22 := mkBilin g₂ (AddMonoidHom.snd _ _)
  let detFn : V × V → ZMod p := fun x =>
    toAdd (B11 x.1 x.2) * toAdd (B22 x.1 x.2) +
      (-1 : ZMod p) * (toAdd (B12 x.1 x.2) * toAdd (B21 x.1 x.2))
  have hdet_poly : IsPolyMap p 4 detFn :=
    ((IsPolyMap.bilin B11 (MonoidHom.fst V V) (MonoidHom.snd V V)).mul
      (IsPolyMap.bilin B22 (MonoidHom.fst V V) (MonoidHom.snd V V))).add
      (((IsPolyMap.const (-1 : ZMod p)).mul
        ((IsPolyMap.bilin B12 (MonoidHom.fst V V) (MonoidHom.snd V V)).mul
          (IsPolyMap.bilin B21 (MonoidHom.fst V V) (MonoidHom.snd V V)))).mono (by norm_num))
  have hdet_v0 : detFn (wB₀, wu₀) ≠ 0 := by
    change (gamma1Lin (p := p) h3 eD (ModPVec.mk p wB₀)
        (beta1Lin (p := p) h3 (ModPVec.mk p wu₀) g₁)).1 *
      (gamma1Lin (p := p) h3 eD (ModPVec.mk p wB₀)
        (beta1Lin (p := p) h3 (ModPVec.mk p wu₀) g₂)).2 +
      (-1 : ZMod p) * ((gamma1Lin (p := p) h3 eD (ModPVec.mk p wB₀)
        (beta1Lin (p := p) h3 (ModPVec.mk p wu₀) g₂)).1 *
      (gamma1Lin (p := p) h3 eD (ModPVec.mk p wB₀)
        (beta1Lin (p := p) h3 (ModPVec.mk p wu₀) g₁)).2) ≠ 0
    dsimp only at hg₁ hg₂
    rw [hwB₀, hwu₀, hg₁, hg₂]
    norm_num
  have hVV : IsPGroup p (V × V) :=
    isPGroup_prod (hP.to_quotient (commutator G)) (hP.to_quotient (commutator G))
  have hVV_cnt := card_zeros_system_ne_ge (p := p) hVV
    (ι := Empty) (f := Empty.elim) (k := Empty.elim) (fun e => Empty.elim e)
    hdet_poly (r := 4) (by have := hp.two_le; omega) (wB₀, wu₀)
    (fun e => Empty.elim e) hdet_v0
  simp only [Fintype.sum_empty, add_zero] at hVV_cnt
  let goodVV : V × V → Prop := fun x =>
    Function.Surjective (fun g : V1Space p G =>
      gamma1Lin (p := p) h3 eD (ModPVec.mk p x.1)
        (beta1Lin (p := p) h3 (ModPVec.mk p x.2) g))
  have hVV_surj : Nat.card (V × V) ≤ p ^ 4 * Nat.card {x : V × V // goodVV x} :=
    hVV_cnt.trans (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective
      (fun x => ⟨x.1, surj_of_det2_ne_zero
        ((gamma1Lin (p := p) h3 eD (ModPVec.mk p x.1.1)).comp
          (beta1Lin (p := p) h3 (ModPVec.mk p x.1.2))) g₁ g₂ x.2.2⟩)
      fun _ _ h => Subtype.ext (Subtype.mk.inj h)))
  have hpull := (density_of_pullback π₂ hπ₂_surj goodVV (p ^ 4)).mpr hVV_surj
  refine hpull.trans (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective
    (fun u => ⟨u.1, ?_⟩) fun _ _ h => Subtype.ext (Subtype.mk.inj h)))
  intro d
  obtain ⟨gv, hgv⟩ := u.2 (toAdd (eDToVec eD d))
  obtain ⟨qv, rfl⟩ := ModPVec.mk_surjective p (M := V) gv
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) qv
  refine ⟨g, (eDToVec_bijective eD).1 (toAdd.injective ?_)⟩
  have hγ_eq : toAdd (eDToVec eD (rowShiftHom h3 b idx u.1 g)) =
      gamma1Lin (p := p) h3 eD (ModPVec.mk p (π₂ u.1).1)
        (beta1Lin (p := p) h3 (ModPVec.mk p (π₂ u.1).2)
          (ModPVec.mk p (QuotientGroup.mk' (commutator G) g))) := by
    have hmkB : ModPVec.mk p (π₂ u.1).1 =
        ∑ i : Fin mW, (b i : ZMod p) •
          ModPVec.mk p (QuotientGroup.mk' (commutator G) (u.1 i)) := by
      change ModPVec.mk p (∏ i : Fin mW, QuotientGroup.mk' (commutator G) (u.1 i) ^ b i) = _
      rw [modPVec_mk_prod]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ModPVec.mk_zpow, ← Int.cast_smul_eq_zsmul (ZMod p)]
    rw [hmkB, map_sum, LinearMap.sum_apply]
    change toAdd (eDToVec eD (∏ i : Fin mW,
      tripleV h3 (QuotientGroup.mk' (commutator G) (u.1 idx))
        (QuotientGroup.mk' (commutator G) g)
        (QuotientGroup.mk' (commutator G) (u.1 i)) ^ b i)) = _
    rw [map_prod, toAdd_prod]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [π₂]
    rw [map_zpow, toAdd_zpow, ← Int.cast_smul_eq_zsmul (ZMod p), map_smul,
      LinearMap.smul_apply, gamma1Lin_beta1Lin_mk]
    rfl
  exact hγ_eq.trans hgv

/-- Effect of the compensated shift `x ↦ x * [u_{2j}, g]`, `v_j ↦ v_j * g ^ c` on `W.eval`. -/
private theorem eval_unit_row_shift {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) {r : ℕ} (hr : 1 ≤ r)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (j : Fin q) (hp_diag : (p : ℤ) ∣ diag j) {c : ℤ} (hc_p : (p : ℤ) ∣ c)
    (hc_exp : (Monoid.exponent (commutator G) : ℤ) ∣ diag j * c + W.n)
    (u : Fin mW → G) (x : HSub p G r) (v : Fin q → G) (g : G) :
    W.eval h3
        ((x * ⟨(pairOf (u ⟨2 * j.val, by omega⟩) g : G),
          commutator_le_HSub p G r (pairOf _ _).2⟩ : HSub p G r) : G)
        (mergeSecond u (Function.update v j (v j * g ^ c))) =
      W.eval h3 (x : G) (mergeSecond u v) *
        (rowShiftHom h3 W.b ⟨2 * j.val, by omega⟩ u g : G) := by
  let := derivedCommGroup h3
  let := thirdLayerCommGroup h3
  let idx : Fin mW := ⟨2 * j.val, by omega⟩
  let a_g : commutator G := pairOf (u idx) g
  let aH : HSub p G r := ⟨(a_g : G), commutator_le_HSub p G r a_g.2⟩
  let x' : HSub p G r := x * aH
  let v' : Fin q → G := Function.update v j (v j * g ^ c)
  let y : Fin mW → G := mergeSecond u v
  let y' : Fin mW → G := mergeSecond u v'
  have hy' : ∀ i : Fin mW,
      y' i = y i * (if i = ⟨2 * j.val + 1, by omega⟩ then g else 1) ^ c := by
    intro i
    change mergeSecond u (Function.update v j (v j * g ^ c)) i = _
    rw [mergeSecond_update hq u v j (v j * g ^ c)]
    by_cases hi : i = ⟨2 * j.val + 1, by omega⟩
    · subst hi
      rw [Function.update_self, ite_eq_left rfl, show y ⟨2 * j.val + 1, by omega⟩ = v j from
        mergeSecond_odd hq u v j]
    · rw [Function.update_of_ne hi, ite_eq_right hi, one_zpow, mul_one]
  have hB : (∏ i : Fin mW, pairOf (x' : G) (y' i) ^ W.b i) =
      (∏ i : Fin mW, pairOf (x : G) (y i) ^ W.b i) *
        Subgroup.inclusion thirdLayer_le_commutator (rowShiftHom h3 W.b idx u g) := by
    change _ = _ * Subgroup.inclusion thirdLayer_le_commutator
      (∏ i : Fin mW, tripleV h3 (QuotientGroup.mk' (commutator G) (u idx))
        (QuotientGroup.mk' (commutator G) g)
        (QuotientGroup.mk' (commutator G) (u i)) ^ W.b i)
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : IsSecond q i
    · rw [smith_b_second_eq_zero hsmith i hi, zpow_zero, zpow_zero, zpow_zero, map_one, mul_one]
    · have hy'i : y' i = u i := mergeSecond_of_not_isSecond u v' hi
      have hyi : y i = u i := mergeSecond_of_not_isSecond u v hi
      rw [hy'i, hyi]
      change pairOf ((x : G) * (a_g : G)) (u i) ^ W.b i = _
      rw [pairOf_mul_commutator_left h3 (x : G) a_g.2 (u i), mul_zpow, map_zpow]
      exact congrArg (fun z : commutator G => pairOf (x : G) (u i) ^ W.b i * z ^ W.b i)
        (Subtype.ext rfl)
  have hP : pairProd h3 W.e y' = pairProd h3 W.e y * a_g ^ (diag j * c) := by
    rw [pairProd_of_smith h3 hsmith y', pairProd_of_smith h3 hsmith y,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ
        (fun k : Fin q =>
          pairOf (y ⟨2 * k.val, by omega⟩) (y ⟨2 * k.val + 1, by omega⟩) ^ diag k)
        (Finset.mem_univ j)]
    have hrest : (∏ k ∈ Finset.univ.erase j,
        pairOf (y' ⟨2 * k.val, by omega⟩) (y' ⟨2 * k.val + 1, by omega⟩) ^ diag k) =
        ∏ k ∈ Finset.univ.erase j,
          pairOf (y ⟨2 * k.val, by omega⟩) (y ⟨2 * k.val + 1, by omega⟩) ^ diag k := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      change pairOf (mergeSecond u v' ⟨2 * k.val, by omega⟩)
          (mergeSecond u v' ⟨2 * k.val + 1, by omega⟩) ^ diag k =
        pairOf (mergeSecond u v ⟨2 * k.val, by omega⟩)
          (mergeSecond u v ⟨2 * k.val + 1, by omega⟩) ^ diag k
      rw [mergeSecond_even hq u v' k, mergeSecond_even hq u v k,
        mergeSecond_odd hq u v' k, mergeSecond_odd hq u v k]
      dsimp only [v']; rw [Function.update_of_ne hkj]
    have hj_term : pairOf (y' ⟨2 * j.val, by omega⟩) (y' ⟨2 * j.val + 1, by omega⟩) ^ diag j =
        pairOf (y ⟨2 * j.val, by omega⟩) (y ⟨2 * j.val + 1, by omega⟩) ^ diag j *
          a_g ^ (diag j * c) := by
      change pairOf (mergeSecond u v' ⟨2 * j.val, by omega⟩)
          (mergeSecond u v' ⟨2 * j.val + 1, by omega⟩) ^ diag j =
        pairOf (mergeSecond u v ⟨2 * j.val, by omega⟩)
          (mergeSecond u v ⟨2 * j.val + 1, by omega⟩) ^ diag j * _
      rw [mergeSecond_even hq u v' j, mergeSecond_even hq u v j,
        mergeSecond_odd hq u v' j, mergeSecond_odd hq u v j]
      dsimp only [v']
      rw [Function.update_self,
        pairOf_mul_zpow_right h3, mul_zpow, mul_zpow, mul_zpow,
        ← zpow_mul, ← zpow_mul, ← zpow_mul, inv_zpow, inv_zpow,
        tripleOf_zpow_eq_one h3 eD _ _ _ (dvd_mul_of_dvd_right hp_diag c),
        tripleOf_zpow_eq_one h3 eD _ _ _ (dvd_mul_of_dvd_right hp_diag (choose2 c)),
        inv_one, mul_one, mul_one, mul_comm c (diag j)]
    rw [hrest, hj_term]
    ac_rfl
  have hT : (∏ t : Fin (mW + 1) × Fin (mW + 1) × Fin (mW + 1),
        tripleOf ((Fin.cons (x' : G) y' : Fin (mW + 1) → G) t.1)
          ((Fin.cons (x' : G) y' : Fin (mW + 1) → G) t.2.1)
          ((Fin.cons (x' : G) y' : Fin (mW + 1) → G) t.2.2) ^ W.c t) =
      ∏ t : Fin (mW + 1) × Fin (mW + 1) × Fin (mW + 1),
        tripleOf ((Fin.cons (x : G) y : Fin (mW + 1) → G) t.1)
          ((Fin.cons (x : G) y : Fin (mW + 1) → G) t.2.1)
          ((Fin.cons (x : G) y : Fin (mW + 1) → G) t.2.2) ^ W.c t := by
    refine Finset.prod_congr rfl fun ⟨t₁, t₂, t₃⟩ _ => ?_
    dsimp only
    cases t₁ using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, Fin.cons_zero,
        (tripleOf_HSub_eq_one h3 eD hr x'.2 _ _).1,
        (tripleOf_HSub_eq_one h3 eD hr x.2 _ _).1]
    | succ i₁ =>
      cases t₂ using Fin.cases with
      | zero =>
        rw [Fin.cons_zero, Fin.cons_zero,
          (tripleOf_HSub_eq_one h3 eD hr x'.2 _ _).2.1,
          (tripleOf_HSub_eq_one h3 eD hr x.2 _ _).2.1]
      | succ i₂ =>
        cases t₃ using Fin.cases with
        | zero =>
          rw [Fin.cons_zero, Fin.cons_zero,
            (tripleOf_HSub_eq_one h3 eD hr x'.2 _ _).2.2,
            (tripleOf_HSub_eq_one h3 eD hr x.2 _ _).2.2]
        | succ i₃ =>
          simp only [Fin.cons_succ]
          rw [hy' i₁, hy' i₂, hy' i₃, tripleOf_mul_zpow₃ h3 eD hc_p]
  have hcancel : a_g ^ W.n * a_g ^ (diag j * c) = 1 := by
    rw [← zpow_add, add_comm W.n]
    obtain ⟨t, ht⟩ := hc_exp
    rw [ht, zpow_mul, zpow_natCast, Monoid.pow_exponent_eq_one, one_zpow]
  let T0 : commutator G := ∏ t : Fin (mW + 1) × Fin (mW + 1) × Fin (mW + 1),
    tripleOf ((Fin.cons (x : G) y : Fin (mW + 1) → G) t.1)
      ((Fin.cons (x : G) y : Fin (mW + 1) → G) t.2.1)
      ((Fin.cons (x : G) y : Fin (mW + 1) → G) t.2.2) ^ W.c t
  let B0 : commutator G := ∏ i : Fin mW, pairOf (x : G) (y i) ^ W.b i
  let gA : commutator G := Subgroup.inclusion thirdLayer_le_commutator (rowShiftHom h3 W.b idx u g)
  change (x' : G) ^ W.n *
      (((∏ i : Fin mW, pairOf (x' : G) (y' i) ^ W.b i) * pairProd h3 W.e y' *
        ∏ t : Fin (mW + 1) × Fin (mW + 1) × Fin (mW + 1),
          tripleOf ((Fin.cons (x' : G) y' : Fin (mW + 1) → G) t.1)
            ((Fin.cons (x' : G) y' : Fin (mW + 1) → G) t.2.1)
            ((Fin.cons (x' : G) y' : Fin (mW + 1) → G) t.2.2) ^ W.c t :
        commutator G) : G) =
    (x : G) ^ W.n * ((B0 * pairProd h3 W.e y * T0 : commutator G) : G) * (gA : G)
  rw [show (x' : G) ^ W.n = (x : G) ^ W.n * ((a_g ^ W.n : commutator G) : G) by
      rw [Subgroup.coe_zpow]; exact pow_n_mul_HSub h3 eD hr hpr1_n x.2 aH.2,
    hB, hP, hT, mul_assoc ((x : G) ^ W.n), ← Subgroup.coe_mul, mul_assoc ((x : G) ^ W.n)]
  congr 1
  change ((a_g ^ W.n * ((B0 * gA) * (pairProd h3 W.e y * a_g ^ (diag j * c)) * T0) :
      commutator G) : G) =
    (((B0 * pairProd h3 W.e y * T0) * gA : commutator G) : G)
  refine congrArg Subtype.val ?_
  calc a_g ^ W.n * ((B0 * gA) * (pairProd h3 W.e y * a_g ^ (diag j * c)) * T0)
      = (a_g ^ W.n * a_g ^ (diag j * c)) * ((B0 * pairProd h3 W.e y * T0) * gA) := by ac_rfl
    _ = _ := by rw [hcancel, one_mul]

/-- Case 1 of §27.1: an active pair `j` and an independent unit `x`-row coordinate `k ≠ 2j`. -/
private theorem fibreBoundWF_interm_unit_row_case1 {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hweff : 2 ≤ weff (p := p) h3 eD)
    {r : ℕ} (hr : 1 ≤ r) (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (hpr_diag : ∀ k : Fin q, ((p ^ r : ℕ) : ℤ) ∣ diag k)
    (h4 : 4 ≤ mI p h3 r + sI p G r)
    (j : Fin q) (k : Fin mW)
    (hj_act : ¬ (Int.gcd W.n (Monoid.exponent (commutator G) : ℤ) : ℤ) ∣ diag j)
    (hk_ne : k.val ≠ 2 * j.val) (hk_ndvd : ¬ (p : ℤ) ∣ W.b k) :
    FibreBoundWF G h3 W := by
  have hp_diag : (p : ℤ) ∣ diag j :=
    dvd_trans (by push_cast; exact dvd_pow_self _ (by omega)) (hpr_diag j)
  obtain ⟨c, hc_p, hc_exp⟩ :=
    exists_shift_coeff (hP.to_subgroup (commutator G)) (hsmith.1 j) hj_act
  let idx : Fin mW := ⟨2 * j.val, by omega⟩
  have hk_ne_idx : k ≠ idx := fun h => hk_ne (congrArg Fin.val h)
  have hgood_u := card_surj_rowShiftHom_ge hP h3 eD hweff W.b hk_ne_idx hk_ndvd
  have hfib : ∀ u : Fin mW → G, Function.Surjective (rowShiftHom h3 W.b idx u) →
      Nat.card (HSub p G r × (Fin q → G)) ≤
        Nat.card (pRW p h3 r) * p ^ 2 *
          Nat.card {xv : HSub p G r × (Fin q → G) //
            W.eval h3 (xv.1 : G) (mergeSecond u xv.2) = 1} := by
    intro u hsurj
    have hker := card_le_mul_card_ker_eval_HSub_mod_D h3 eD hr hsmith hpr1_n hpr_diag u
    let Φ : G → HSub p G r × (Fin q → G) → HSub p G r × (Fin q → G) := fun g xv =>
      (xv.1 * ⟨(pairOf (u idx) g : G), commutator_le_HSub p G r (pairOf (u idx) g).2⟩,
        Function.update xv.2 j (xv.2 j * g ^ c))
    have hΦ_inj : ∀ g, Function.Injective (Φ g) := fun g ⟨x₁, v₁⟩ ⟨x₂, v₂⟩ heq => by
      have h1 := congrArg Prod.fst heq
      have hx : x₁ = x₂ := mul_right_cancel h1
      have h2 := congrArg Prod.snd heq
      have hv : v₁ = v₂ := funext fun i => by
        have hupd := congrFun h2 i
        dsimp only [Φ] at hupd
        by_cases hij : i = j
        · subst hij
          rw [Function.update_self, Function.update_self] at hupd
          exact mul_right_cancel hupd
        · rwa [Function.update_of_ne hij, Function.update_of_ne hij] at hupd
      exact Prod.ext hx hv
    choose gInv hgInv using fun d : thirdLayer (⊤ : Subgroup G) => hsurj d⁻¹
    have hfill : Nat.card {xv : HSub p G r × (Fin q → G) //
          W.eval h3 (xv.1 : G) (mergeSecond u xv.2) ∈ thirdLayer (⊤ : Subgroup G)} ≤
        p ^ 2 * Nat.card {xv : HSub p G r × (Fin q → G) //
          W.eval h3 (xv.1 : G) (mergeSecond u xv.2) = 1} := by
      rw [← elemThirdLayer_card eD, ← Nat.card_prod]
      refine Nat.card_le_card_of_injective
        (fun xv =>
          let d : thirdLayer (⊤ : Subgroup G) :=
            ⟨W.eval h3 (xv.1.1 : G) (mergeSecond u xv.1.2), xv.2⟩
          (d, ⟨Φ (gInv d) xv.1, by
            dsimp only [Φ, idx]
            rw [eval_unit_row_shift h3 eD hsmith hr hpr1_n j hp_diag hc_p hc_exp u
              xv.1.1 xv.1.2 (gInv d), hgInv d, Subgroup.coe_inv]
            exact mul_inv_cancel (d : G)⟩)) ?_
      intro z₁ z₂ h
      have hd : (⟨W.eval h3 (z₁.1.1 : G) (mergeSecond u z₁.1.2), z₁.2⟩ :
            thirdLayer (⊤ : Subgroup G)) =
          ⟨W.eval h3 (z₂.1.1 : G) (mergeSecond u z₂.1.2), z₂.2⟩ := congrArg Prod.fst h
      have hΦ : Φ (gInv ⟨W.eval h3 (z₁.1.1 : G) (mergeSecond u z₁.1.2), z₁.2⟩) z₁.1 =
          Φ (gInv ⟨W.eval h3 (z₂.1.1 : G) (mergeSecond u z₂.1.2), z₂.2⟩) z₂.1 :=
        congrArg (fun t => t.2.1) h
      rw [hd] at hΦ
      exact Subtype.ext (hΦ_inj _ hΦ)
    calc Nat.card (HSub p G r × (Fin q → G))
        ≤ Nat.card (pRW p h3 r) *
            Nat.card {xv : HSub p G r × (Fin q → G) //
              W.eval h3 (xv.1 : G) (mergeSecond u xv.2) ∈ thirdLayer (⊤ : Subgroup G)} := hker
      _ ≤ Nat.card (pRW p h3 r) *
            (p ^ 2 * Nat.card {xv : HSub p G r × (Fin q → G) //
              W.eval h3 (xv.1 : G) (mergeSecond u xv.2) = 1}) :=
          Nat.mul_le_mul_left _ hfill
      _ = Nat.card (pRW p h3 r) * p ^ 2 *
            Nat.card {xv : HSub p G r × (Fin q → G) //
              W.eval h3 (xv.1 : G) (mergeSecond u xv.2) = 1} := (mul_assoc _ _ _).symm
  have hjoint := (card_le_of_good
    (fun u : Fin mW → G => Function.Surjective (rowShiftHom h3 W.b idx u))
    (fun u (xv : HSub p G r × (Fin q → G)) => W.eval h3 (xv.1 : G) (mergeSecond u xv.2) = 1)
    (p ^ 4) (Nat.card (pRW p h3 r) * p ^ 2) hgood_u hfib).trans
    (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective
      (fun t : {t : (Fin mW → G) × (HSub p G r × (Fin q → G)) //
          Function.Surjective (rowShiftHom h3 W.b idx t.1) ∧
            W.eval h3 (t.2.1 : G) (mergeSecond t.1 t.2.2) = 1} =>
        (⟨t.1, t.2.2⟩ : {t : (Fin mW → G) × (HSub p G r × (Fin q → G)) //
          W.eval h3 (t.2.1 : G) (mergeSecond t.1 t.2.2) = 1}))
      fun a b h => by simp only [Subtype.mk.injEq] at h; exact Subtype.ext h))
  have hLHS : Nat.card ((Fin mW → G) × (HSub p G r × (Fin q → G))) =
      Nat.card G ^ q * (Nat.card G ^ mW * Nat.card (HSub p G r)) := by
    rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin]
    ring
  have hRHS : Nat.card {t : (Fin mW → G) × (HSub p G r × (Fin q → G)) //
        W.eval h3 (t.2.1 : G) (mergeSecond t.1 t.2.2) = 1} =
      Nat.card G ^ q *
        Nat.card {z : HSub p G r × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1} := by
    have hcardq : Nat.card ((Fin q → G) ×
          {z : HSub p G r × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1}) =
        Nat.card G ^ q *
          Nat.card {z : HSub p G r × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1} := by
      rw [Nat.card_prod, Nat.card_fun, Nat.card_fin]
    rw [← hcardq]
    refine (Nat.card_congr ?_).symm
    exact
      { toFun := fun t => ⟨mergeEquiv hq (t.1, t.2.1), by
          change W.eval h3 (t.2.1.1 : G)
            (mergeSecond (mergeSecond t.2.1.2 t.1)
              (fun k : Fin q => t.2.1.2 ⟨2 * k.val + 1, by omega⟩)) = 1
          have heq : mergeSecond (mergeSecond t.2.1.2 t.1)
              (fun k : Fin q => t.2.1.2 ⟨2 * k.val + 1, by omega⟩) = t.2.1.2 :=
            congrArg (fun x => x.2.2) ((mergeEquiv hq).symm_apply_apply (t.1, t.2.1))
          rw [heq]
          exact t.2.2⟩
        invFun := fun s =>
          (((mergeEquiv hq).symm s.1).1, ⟨((mergeEquiv hq).symm s.1).2, s.2⟩)
        left_inv := fun t => by
          dsimp only
          have h := (mergeEquiv hq).symm_apply_apply (t.1, t.2.1)
          have h1 : ((mergeEquiv hq).symm (mergeEquiv hq (t.1, t.2.1))).1 = t.1 :=
            congrArg Prod.fst h
          have h2 : ((mergeEquiv hq).symm (mergeEquiv hq (t.1, t.2.1))).2 = t.2.1 :=
            congrArg Prod.snd h
          exact Prod.ext h1 (Subtype.ext h2)
        right_inv := fun s => by
          dsimp only
          exact Subtype.ext ((mergeEquiv hq).apply_symm_apply s.1) }
  rw [hLHS, hRHS] at hjoint
  have hcount : Nat.card G ^ mW * Nat.card (HSub p G r) ≤
      Nat.card (pRW p h3 r) * p ^ 6 *
        Nat.card {z : HSub p G r × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1} := by
    refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (Nat.card_pos (α := G)) q)
    refine hjoint.trans (le_of_eq ?_)
    ring
  exact fibreBoundWF_of_HSub_cost hP h3 eD W r 6 (by omega) hcount

/-- Case 2 of §27.1: only pair `0` is active and every coordinate `k ≠ 0` has `p ∣ W.b k`.
A triangular shift on `H` cancels all pairs `j ≠ 0` and reduces directly to `cost_single_pair`. -/
private theorem fibreBoundWF_interm_unit_row_case2 {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    {r : ℕ} (hr : 1 ≤ r) (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (hpr_diag : ∀ k : Fin q, ((p ^ r : ℕ) : ℤ) ∣ diag k)
    (h4 : 4 ≤ mI p h3 r + sI p G r)
    (hb_ne0 : ∀ k : Fin mW, k.val ≠ 0 → (p : ℤ) ∣ W.b k)
    (hnot_act : ∀ j : Fin q, j ≠ ⟨0, hq_pos⟩ →
      (Int.gcd W.n (Monoid.exponent (commutator G) : ℤ) : ℤ) ∣ diag j) :
    FibreBoundWF G h3 W := by
  let := derivedCommGroup h3
  let := thirdLayerCommGroup h3
  have hmW : 2 ≤ mW := by omega
  let EA : ℕ := Monoid.exponent (commutator G)
  have hd_ex : ∀ j : Fin q,
      ∃ dj : ℤ, (j = ⟨0, hq_pos⟩ → dj = 0) ∧
        (j ≠ ⟨0, hq_pos⟩ → (EA : ℤ) ∣ W.n * dj + diag j) := fun j => by
    by_cases hj : j = ⟨0, hq_pos⟩
    · exact ⟨0, fun _ => rfl, fun h => absurd hj h⟩
    · obtain ⟨dj, hdj⟩ := exists_bezout_cancel (hnot_act j hj)
      exact ⟨dj, fun h => absurd h hj, fun _ => hdj⟩
  choose d hd0' hd_cancel using hd_ex
  have hd0 : d ⟨0, hq_pos⟩ = 0 := hd0' ⟨0, hq_pos⟩ rfl
  let e' : Fin mW → Fin mW → ℤ := fun i l =>
    if i.val = 0 ∧ l.val = 1 then diag ⟨0, hq_pos⟩
    else if i.val = 1 ∧ l.val = 0 then -diag ⟨0, hq_pos⟩
    else 0
  have he'_diag : ∀ i, e' i i = 0 := fun i => by
    dsimp only [e']; split_ifs with h1 h2
    · omega
    · omega
    · rfl
  have he'_skew : ∀ i l, e' l i = -e' i l := fun i l => by
    dsimp only [e']
    by_cases h1 : i.val = 0 ∧ l.val = 1 <;> by_cases h2 : i.val = 1 ∧ l.val = 0
    · omega
    · simp [h1]
    · simp [h2]
    · have h1' : ¬ (l.val = 0 ∧ i.val = 1) := fun h => h2 ⟨h.2, h.1⟩
      have h2' : ¬ (l.val = 1 ∧ i.val = 0) := fun h => h1 ⟨h.2, h.1⟩
      simp [h1, h2, h1', h2']
  let cAdd : Fin (mW + 1) × Fin (mW + 1) × Fin (mW + 1) → ℤ := fun t =>
    if h : 0 < t.1.val ∧ 0 < t.2.1.val ∧ 0 < t.2.2.val ∧
        (t.1.val - 1) % 2 = 0 ∧ t.2.1.val = t.1.val + 1 ∧ (t.1.val - 1) / 2 < q then
      d ⟨(t.1.val - 1) / 2, h.2.2.2.2.2⟩ *
        W.b ⟨t.2.2.val - 1, by have := t.2.2.isLt; omega⟩
    else 0
  let W' : WordForm mW :=
    { n := W.n
      b := W.b
      e := e'
      e_diag := he'_diag
      e_skew := he'_skew
      c := fun t => W.c t + cAdd t }
  have he'_other : ∀ i l : Fin mW, i < l →
      (i, l) ≠ (⟨0, by omega⟩, ⟨1, by omega⟩) → W'.e i l = 0 := by
    intro i l hil hne
    have hlt : i.val < l.val := hil
    change e' i l = 0
    dsimp only [e']
    split_ifs with h1 h2
    · exact absurd (Prod.ext (Fin.ext h1.1) (Fin.ext h1.2)) hne
    · omega
    · rfl
  have he'_01 : W'.e ⟨0, by omega⟩ ⟨1, by omega⟩ = diag ⟨0, hq_pos⟩ := by
    change e' ⟨0, by omega⟩ ⟨1, by omega⟩ = _
    dsimp only [e']; simp
  let shiftA : (Fin mW → G) → commutator G := fun y =>
    ∏ j : Fin q, pairOf (y ⟨2 * j.val, by omega⟩) (y ⟨2 * j.val + 1, by omega⟩) ^ d j
  let shiftH : (Fin mW → G) → HSub p G r := fun y =>
    ⟨(shiftA y : G), commutator_le_HSub p G r (shiftA y).2⟩
  have heval_shift : ∀ (x : HSub p G r) (y : Fin mW → G),
      W.eval h3 ((x * shiftH y : HSub p G r) : G) y = W'.eval h3 (x : G) y := by
    intro x y
    let x' : HSub p G r := x * shiftH y
    let tup : Fin (mW + 1) → G := Fin.cons (x : G) y
    let tup' : Fin (mW + 1) → G := Fin.cons (x' : G) y
    have hP : shiftA y ^ W.n * pairProd h3 W.e y = pairProd h3 W'.e y := by
      rw [pairProd_of_smith h3 hsmith y, pairProd_single_pair h3 hmW W' he'_other y]
      change (∏ j : Fin q,
          pairOf (y ⟨2 * j.val, by omega⟩) (y ⟨2 * j.val + 1, by omega⟩) ^ d j) ^ W.n *
        (∏ j : Fin q,
          pairOf (y ⟨2 * j.val, by omega⟩) (y ⟨2 * j.val + 1, by omega⟩) ^ diag j) = _
      rw [← Finset.prod_zpow, ← Finset.prod_mul_distrib]
      rw [Finset.prod_eq_single (⟨0, hq_pos⟩ : Fin q)]
      · rw [← zpow_mul, ← zpow_add, hd0, zero_mul, zero_add]
        exact congrArg (fun e => pairOf (y ⟨0, by omega⟩) (y ⟨1, by omega⟩) ^ e) he'_01.symm
      · intro j _ hj
        rw [← zpow_mul, mul_comm (d j) W.n, ← zpow_add]
        obtain ⟨t, ht⟩ := hd_cancel j hj
        rw [ht, zpow_mul, zpow_natCast, Monoid.pow_exponent_eq_one, one_zpow]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hB : (∏ i : Fin mW, pairOf (x' : G) (y i) ^ W.b i) =
        (∏ i : Fin mW, pairOf (x : G) (y i) ^ W.b i) *
          ∏ t : Fin (mW + 1) × Fin (mW + 1) × Fin (mW + 1),
            tripleOf (tup t.1) (tup t.2.1) (tup t.2.2) ^ cAdd t := by
      have hsplit : (∏ i : Fin mW, pairOf (x' : G) (y i) ^ W.b i) =
          (∏ i : Fin mW, pairOf (x : G) (y i) ^ W.b i) *
            ∏ i : Fin mW, pairOf (shiftA y : G) (y i) ^ W.b i := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        change pairOf ((x : G) * (shiftA y : G)) (y i) ^ W.b i = _
        rw [pairOf_mul_commutator_left h3 (x : G) (shiftA y).2 (y i), mul_zpow]
      rw [hsplit]
      congr 1
      have hrow_i : ∀ i : Fin mW,
          pairOf (shiftA y : G) (y i) ^ W.b i =
            ∏ j : Fin q,
              tripleOf (y ⟨2 * j.val, by omega⟩) (y ⟨2 * j.val + 1, by omega⟩) (y i) ^
                (d j * W.b i) := by
        intro i
        let φ : commutator G →* commutator G :=
          (Subgroup.inclusion thirdLayer_le_commutator).comp
            ((bracketAV h3).flip (QuotientGroup.mk' (commutator G) (y i)))
        have hφ_eq : ∀ a : commutator G, φ a = pairOf (a : G) (y i) :=
          fun _ => Subtype.ext rfl
        rw [← hφ_eq (shiftA y)]
        dsimp only [shiftA]
        rw [map_prod, ← Finset.prod_zpow]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_zpow, ← zpow_mul]
        exact congrArg (· ^ (d j * W.b i)) (Subtype.ext rfl)
      simp_rw [hrow_i]
      rw [Finset.prod_comm]
      exact (prod_cAdd_eq hq (fun a b s => tripleOf (tup a) (tup b) (tup s)) d W.b).symm
    have hT : (∏ t : Fin (mW + 1) × Fin (mW + 1) × Fin (mW + 1),
          tripleOf (tup' t.1) (tup' t.2.1) (tup' t.2.2) ^ W.c t) =
        ∏ t : Fin (mW + 1) × Fin (mW + 1) × Fin (mW + 1),
          tripleOf (tup t.1) (tup t.2.1) (tup t.2.2) ^ W.c t := by
      refine Finset.prod_congr rfl fun ⟨t₁, t₂, t₃⟩ _ => ?_
      dsimp only [tup', tup]
      cases t₁ using Fin.cases with
      | zero =>
        rw [Fin.cons_zero, Fin.cons_zero,
          (tripleOf_HSub_eq_one h3 eD hr x'.2 _ _).1,
          (tripleOf_HSub_eq_one h3 eD hr x.2 _ _).1]
      | succ i₁ =>
        cases t₂ using Fin.cases with
        | zero =>
          rw [Fin.cons_zero, Fin.cons_zero,
            (tripleOf_HSub_eq_one h3 eD hr x'.2 _ _).2.1,
            (tripleOf_HSub_eq_one h3 eD hr x.2 _ _).2.1]
        | succ i₂ =>
          cases t₃ using Fin.cases with
          | zero =>
            rw [Fin.cons_zero, Fin.cons_zero,
              (tripleOf_HSub_eq_one h3 eD hr x'.2 _ _).2.2,
              (tripleOf_HSub_eq_one h3 eD hr x.2 _ _).2.2]
          | succ i₃ =>
            simp only [Fin.cons_succ]
    change (x' : G) ^ W.n *
        (((∏ i : Fin mW, pairOf (x' : G) (y i) ^ W.b i) * pairProd h3 W.e y *
          ∏ t : Fin (mW + 1) × Fin (mW + 1) × Fin (mW + 1),
            tripleOf (tup' t.1) (tup' t.2.1) (tup' t.2.2) ^ W.c t : commutator G) : G) =
      (x : G) ^ W.n *
        (((∏ i : Fin mW, pairOf (x : G) (y i) ^ W.b i) * pairProd h3 W'.e y *
          ∏ t : Fin (mW + 1) × Fin (mW + 1) × Fin (mW + 1),
            tripleOf (tup t.1) (tup t.2.1) (tup t.2.2) ^ (W.c t + cAdd t) : commutator G) : G)
    rw [show (x' : G) ^ W.n = (x : G) ^ W.n * ((shiftA y ^ W.n : commutator G) : G) by
        rw [Subgroup.coe_zpow]; exact pow_n_mul_HSub h3 eD hr hpr1_n x.2 (shiftH y).2,
      hB, hT, mul_assoc ((x : G) ^ W.n), ← Subgroup.coe_mul]
    congr 1
    refine congrArg Subtype.val ?_
    have hT_add : (∏ t : Fin (mW + 1) × Fin (mW + 1) × Fin (mW + 1),
          tripleOf (tup t.1) (tup t.2.1) (tup t.2.2) ^ (W.c t + cAdd t)) =
        (∏ t : Fin (mW + 1) × Fin (mW + 1) × Fin (mW + 1),
          tripleOf (tup t.1) (tup t.2.1) (tup t.2.2) ^ W.c t) *
        (∏ t : Fin (mW + 1) × Fin (mW + 1) × Fin (mW + 1),
          tripleOf (tup t.1) (tup t.2.1) (tup t.2.2) ^ cAdd t) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun t _ => zpow_add _ _ _
    rw [hT_add, ← hP]
    ac_rfl
  have hcard_eq : Nat.card {z : HSub p G r × (Fin mW → G) // W'.eval h3 (z.1 : G) z.2 = 1} =
      Nat.card {z : HSub p G r × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1} := by
    let eShift : HSub p G r × (Fin mW → G) ≃ HSub p G r × (Fin mW → G) :=
      { toFun := fun z => (z.1 * shiftH z.2, z.2)
        invFun := fun z => (z.1 * (shiftH z.2)⁻¹, z.2)
        left_inv := fun ⟨x, y⟩ => Prod.ext (mul_inv_cancel_right x (shiftH y)) rfl
        right_inv := fun ⟨x, y⟩ => Prod.ext (inv_mul_cancel_right x (shiftH y)) rfl }
    refine Nat.card_congr (eShift.subtypeEquiv fun ⟨x, y⟩ => ?_)
    change W'.eval h3 (x : G) y = 1 ↔ W.eval h3 ((x * shiftH y : HSub p G r) : G) y = 1
    rw [heval_shift x y]
  have hcost := cost_single_pair hP h3 eD hmW W' (hsmith.2.2.2 ⟨0, hq_pos⟩) he'_other
    (fun k hk => hb_ne0 k (by omega)) hr hpr1_n (he'_01.symm ▸ hpr_diag ⟨0, hq_pos⟩)
  rw [hcard_eq] at hcost
  exact fibreBoundWF_of_HSub_cost hP h3 eD W r 6 (by omega) hcost

/-! ### 5. Main theorem: §27.1 unit-row compensation -/

/-- **§27.1 (Compensation at any independent endpoint / unit-row closure).**
For any Smith-form word with `w_eff ≥ 2`, `1 ≤ r = v_p(diag 0) < min(v_p(W.n), v_p(exp A))`,
`4 ≤ mI + sI`, and some `x`-row coefficient not divisible by `p`, the identity fibre satisfies
`FibreBoundWF G h3 W` (for all primes `p ≥ 2` and without any hypothesis on `tI`). -/
theorem fibreBoundWF_interm_unit_row {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag)
    (hweff : 2 ≤ weff (p := p) h3 eD) (hq_pos : 0 < q)
    {r : ℕ} (hr : 1 ≤ r) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u)
    (he : diag ⟨0, hq_pos⟩ = ((p ^ r : ℕ) : ℤ) * u)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (hexpA : p ^ (r + 1) ∣ Monoid.exponent (commutator G))
    (h4 : 4 ≤ mI p h3 r + sI p G r)
    (hrow : ∃ j : Fin mW, ¬ (p : ℤ) ∣ W.b j) :
    FibreBoundWF G h3 W := by
  have hp : p.Prime := Fact.out
  let EA : ℕ := Monoid.exponent (commutator G)
  have hpr_diag : ∀ k : Fin q, ((p ^ r : ℕ) : ℤ) ∣ diag k :=
    dvd_diag_of_smith hsmith hq_pos ⟨u, he⟩
  have h0_act : ¬ (Int.gcd W.n (EA : ℤ) : ℤ) ∣ diag ⟨0, hq_pos⟩ := by
    intro hdvd
    have hpr1_gcd : ((p ^ (r + 1) : ℕ) : ℤ) ∣ (Int.gcd W.n (EA : ℤ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Int.dvd_gcd hpr1_n (Int.natCast_dvd_natCast.mpr hexpA))
    have hpr1_d0 : ((p ^ (r + 1) : ℕ) : ℤ) ∣ diag ⟨0, hq_pos⟩ := dvd_trans hpr1_gcd hdvd
    rw [he] at hpr1_d0
    obtain ⟨t, ht⟩ := hpr1_d0
    have hpr_ne : ((p ^ r : ℕ) : ℤ) ≠ 0 :=
      Int.natCast_ne_zero.mpr (pow_ne_zero r hp.ne_zero)
    have hu_eq : u = (p : ℤ) * t := mul_left_cancel₀ hpr_ne (by
      rw [← mul_assoc]
      have hpow : ((p ^ (r + 1) : ℕ) : ℤ) = ((p ^ r : ℕ) : ℤ) * (p : ℤ) := by
        push_cast; rw [pow_succ]
      rw [← hpow]
      exact ht)
    exact hu ⟨t, hu_eq⟩
  by_cases hcase : ∃ (j : Fin q) (k : Fin mW),
      ¬ (Int.gcd W.n (EA : ℤ) : ℤ) ∣ diag j ∧ k.val ≠ 2 * j.val ∧ ¬ (p : ℤ) ∣ W.b k
  · obtain ⟨j, k, hj_act, hk_ne, hk_ndvd⟩ := hcase
    exact fibreBoundWF_interm_unit_row_case1 hP h3 eD hsmith hweff hr hpr1_n hpr_diag h4
      j k hj_act hk_ne hk_ndvd
  · push Not at hcase
    have hb_ne0 : ∀ k : Fin mW, k.val ≠ 0 → (p : ℤ) ∣ W.b k := fun k hk =>
      hcase ⟨0, hq_pos⟩ k h0_act (by dsimp only; omega)
    have hb0 : ¬ (p : ℤ) ∣ W.b ⟨0, by omega⟩ := by
      obtain ⟨j₀, hj₀⟩ := hrow
      by_cases h0 : j₀.val = 0
      · have hj_eq : j₀ = ⟨0, by omega⟩ := Fin.ext h0
        rwa [← hj_eq]
      · exact absurd (hb_ne0 j₀ h0) hj₀
    have hnot_act : ∀ j : Fin q, j ≠ ⟨0, hq_pos⟩ → (Int.gcd W.n (EA : ℤ) : ℤ) ∣ diag j := by
      intro j hj
      by_contra hact
      have hjv : j.val ≠ 0 := fun h => hj (Fin.ext h)
      exact hb0 (hcase j ⟨0, by omega⟩ hact (by dsimp only; omega))
    exact fibreBoundWF_interm_unit_row_case2 hP h3 eD hsmith hq_pos hr hpr1_n hpr_diag h4
      hb_ne0 hnot_act

end AmitClass3Rank2
