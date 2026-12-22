/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.IntermSlice
public import AmitClass3Rank2.NoncyclicAbsorbSetup

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Branch 3, §24: Bilinear 2-split joint count and full closure of `w₁ = 2` (divisible `x`-row)

Formalizes the divisible-row bilinear 2-split count (Theorem 24.1(1)) and the complete closure of
`w₁ = dim W₁ = 2` (Corollary 24.2a) in the intermediate range `1 ≤ r < min(v_p n, v_p exp A)`
when `w_eff ≥ 2` and `w₊ ≥ 1` (unit `x`-rows for all `w₊ ≥ 1` are closed uniformly by
`IntermUnitRow`):

1. `v1ToLspace`, `card_HSub_mul_of_sliceValueHabE`, `exists_espace_coords`: shared Branch 3
   infrastructure for `V₁ →ₗ L`, weighted `H × G^mW ↔ Hab × V^mW` transfer, and adapted bases of
   `E ⧸ pE`.
2. `exists_full_bilinear_2split_of_w1_two`: universal full bilinear 2-split `V₁ = T₀ ⊕ S₀` with
   `β₁(T₀, T₀) = 0` and `β₁(S₀, S₀) = 0` whenever `w₁ = 2` and `w_eff ≥ 2`.
3. `cost_bilinear_2split_div`: Theorem 24.1(1) via the surjective product map
   `(Fin mW → T_V) × (Fin mW → S_V) →* (Fin mW → V)`, giving
   `|G|^mW · |H| · |GoodT| ≤ |T₀| · |pʳW| · p ^ (δ + 2) · #{W.eval = 1}`.
4. `fibreBoundWF_interm_w1_two_div`: Corollary 24.2a for all `w₊ ∈ {1, 2}` and all `(m, s)` with
   divisible `x`-row, using `p⁻²` quadratic support (`card_zeros_system_ne_ge`) for `tI = 2, s ≥ 4`.
-/

public section

namespace AmitClass3Rank2

open Multiplicative
open scoped commutatorElement

/-! ### 1. Shared helpers: `ModPVec.mk` of a product, weighted transfer, and `V₁ →ₗ L` -/

private theorem modPVec_mk_prod {p : ℕ} {M ι : Type*} [CommGroup M] (s : Finset ι) (g : ι → M) :
    ModPVec.mk p (∏ i ∈ s, g i) = ∑ i ∈ s, ModPVec.mk p (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ModPVec.mk_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ModPVec.mk_mul, ih]

/-- Weighted density transfer between `H × G ^ mW` and `Hab × V ^ mW`. -/
theorem card_HSub_mul_of_sliceValueHabE {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    {f : Fin q → ℤ} (hf : ∀ k, diag k = ((p ^ r : ℕ) : ℤ) * f k) (A B : ℕ) :
    Nat.card G ^ mW * Nat.card (HSub p G r) * A ≤
        B * Nat.card {z : HSub p G r × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1} ↔
      Nat.card (Hab p G r × (Fin mW → G ⧸ commutator G)) * A ≤
        B * Nat.card {z : Hab p G r × (Fin mW → G ⧸ commutator G) //
          sliceValueHabE h3 eD hr hq W hpr1_n f z.1 z.2 = 1} := by
  classical
  have := Fintype.ofFinite G
  let πV : (Fin mW → G) →* (Fin mW → G ⧸ commutator G) :=
    (QuotientGroup.mk' (commutator G)).compLeft (Fin mW)
  let Ψ : HSub p G r × (Fin mW → G) →* Hab p G r × (Fin mW → G ⧸ commutator G) :=
    MonoidHom.prodMap (habMk p r) πV
  have hΨ : Function.Surjective Ψ := by
    rintro ⟨x, v⟩
    obtain ⟨x₀, rfl⟩ := QuotientGroup.mk'_surjective (commutator (HSub p G r)) x
    choose y hy using fun i => QuotientGroup.mk'_surjective (commutator G) (v i)
    exact ⟨(x₀, y), Prod.ext rfl (funext hy)⟩
  have hF : ∀ z : Hab p G r × (Fin mW → G ⧸ commutator G),
      Nat.card {w : HSub p G r × (Fin mW → G) // Ψ w = z} = Nat.card Ψ.ker := fun z => by
    obtain ⟨w₀, rfl⟩ := hΨ z
    refine Nat.card_congr
      { toFun := fun ⟨w, hw⟩ => ⟨w * w₀⁻¹, MonoidHom.mem_ker.mpr (by
          rw [map_mul, map_inv, hw, mul_inv_cancel])⟩
        invFun := fun ⟨k, hk⟩ => ⟨k * w₀, by rw [map_mul, MonoidHom.mem_ker.mp hk, one_mul]⟩
        left_inv := fun ⟨w, _⟩ => Subtype.ext (inv_mul_cancel_right w w₀)
        right_inv := fun ⟨k, _⟩ => Subtype.ext (mul_inv_cancel_right k w₀) }
  have hdom : Nat.card G ^ mW * Nat.card (HSub p G r) =
      Nat.card (Hab p G r × (Fin mW → G ⧸ commutator G)) * Nat.card Ψ.ker := by
    have h1 : Nat.card (HSub p G r × (Fin mW → G)) =
        Nat.card G ^ mW * Nat.card (HSub p G r) := by
      rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin mW),
        Fintype.card_fin, mul_comm]
    rw [← h1, ← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective Ψ hΨ).toEquiv]
    exact Subgroup.card_eq_card_quotient_mul_card_subgroup Ψ.ker
  have hfib : Nat.card {z : HSub p G r × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1} =
      Nat.card {z : Hab p G r × (Fin mW → G ⧸ commutator G) //
        sliceValueHabE h3 eD hr hq W hpr1_n f z.1 z.2 = 1} * Nat.card Ψ.ker := by
    let S := {z : Hab p G r × (Fin mW → G ⧸ commutator G) //
      sliceValueHabE h3 eD hr hq W hpr1_n f z.1 z.2 = 1}
    let e : {w : HSub p G r × (Fin mW → G) // W.eval h3 (w.1 : G) w.2 = 1} ≃
        (z : S) × {w : HSub p G r × (Fin mW → G) // Ψ w = z.1} :=
      { toFun := fun ⟨w, hw⟩ =>
          ⟨⟨Ψ w, by
            rw [eval_HSub_eq_sliceValueHabE h3 eD hr hsmith hpr1_n hf w.1 w.2] at hw
            exact Subtype.ext (Subtype.ext hw)⟩, ⟨w, rfl⟩⟩
        invFun := fun ⟨⟨z, hz⟩, ⟨w, hw⟩⟩ =>
          ⟨w, by
            rw [eval_HSub_eq_sliceValueHabE h3 eD hr hsmith hpr1_n hf w.1 w.2]
            change ((sliceValueHabE h3 eD hr hq W hpr1_n f (Ψ w).1 (Ψ w).2 : ESub p h3 r) : G) = 1
            rw [hw, hz]; rfl⟩
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, rfl⟩⟩ => rfl }
    rw [Nat.card_congr e, Nat.card_sigma]
    simp_rw [hF, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    rfl
  rw [hdom, hfib]
  have hpos : 0 < Nat.card Ψ.ker := Nat.card_pos
  constructor
  · intro h
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc Nat.card (Hab p G r × (Fin mW → G ⧸ commutator G)) * A * Nat.card Ψ.ker
        = Nat.card (Hab p G r × (Fin mW → G ⧸ commutator G)) * Nat.card Ψ.ker * A := by ring
      _ ≤ B * (Nat.card {z : Hab p G r × (Fin mW → G ⧸ commutator G) //
            sliceValueHabE h3 eD hr hq W hpr1_n f z.1 z.2 = 1} * Nat.card Ψ.ker) := h
      _ = _ := by ring
  · intro h
    calc Nat.card (Hab p G r × (Fin mW → G ⧸ commutator G)) * Nat.card Ψ.ker * A
        = Nat.card (Hab p G r × (Fin mW → G ⧸ commutator G)) * A * Nat.card Ψ.ker := by ring
      _ ≤ B * Nat.card {z : Hab p G r × (Fin mW → G ⧸ commutator G) //
            sliceValueHabE h3 eD hr hq W hpr1_n f z.1 z.2 = 1} * Nat.card Ψ.ker :=
          Nat.mul_le_mul_right _ h
      _ = _ := by ring

/-- Canonical `𝔽_p`-linear surjection `V₁ = V ⧸ pV →ₗ L = V ⧸ (pV + V[pʳ])`. -/
@[expose] noncomputable def v1ToLspace (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] (r : ℕ) :
    V1Space p G →ₗ[ZMod p] Lspace p G r :=
  letI := commutatorQuotientCommGroup G
  ModPVec.liftLinear
    ((ModPVec.mkHom p ((G ⧸ commutator G) ⧸ torsV p G r)).comp
      (QuotientGroup.mk' (torsV p G r)))

theorem v1ToLspace_mk (p : ℕ) [Fact p.Prime] {G : Type*} [Group G] (r : ℕ)
    (v : G ⧸ commutator G) :
    letI := commutatorQuotientCommGroup G
    v1ToLspace p G r (ModPVec.mk p v) = lspaceMk p r v := rfl

theorem v1ToLspace_surjective (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] (r : ℕ) :
    Function.Surjective (v1ToLspace p G r) := by
  let := commutatorQuotientCommGroup G
  intro x
  obtain ⟨v, rfl⟩ := lspaceMk_surjective p (G := G) r x
  exact ⟨ModPVec.mk p v, rfl⟩

/-- If `β₁(ū, v̄) = 0` in `W₁ = W ⧸ pW`, then `pairPowE u v` lies in `pE`, i.e., vanishes in
`E ⧸ pE`. -/
theorem espaceMk_pairPowE_eq_zero_of_beta1Lin_eq_zero {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) (u v : G ⧸ commutator G) :
    letI := commutatorQuotientCommGroup G
    beta1Lin (p := p) h3 (ModPVec.mk p u) (ModPVec.mk p v) = 0 →
    espaceMk p h3 r (pairPowE p h3 eD hr u v) = 0 := by
  let := commutatorQuotientCommGroup G
  let := ESubCommGroup p h3 r
  let := derivedCommGroup h3
  let := derivedThirdQuotCommGroup h3
  intro hβ
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) u
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
  have h0 : ModPVec.mk p (pairW h3 (QuotientGroup.mk' (commutator G) x)
      (QuotientGroup.mk' (commutator G) y)) = 0 := hβ
  obtain ⟨w, hw⟩ := (ModPVec.mk_eq_zero_iff p _).mp h0
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (derivedThirdLayer G) w
  have hd_mem : pairOf x y * (a ^ p)⁻¹ ∈ derivedThirdLayer G := by
    refine (QuotientGroup.eq_one_iff _).mp ?_
    change QuotientGroup.mk' (derivedThirdLayer G) (pairOf x y * (a ^ p)⁻¹) = 1
    rw [map_mul, map_inv, map_pow, ← pairW_mk h3, ← hw, mul_inv_cancel]
  let d : thirdLayer (⊤ : Subgroup G) := ⟨(pairOf x y * (a ^ p)⁻¹ : commutator G).1, hd_mem⟩
  have hd_pow : (pairOf x y * (a ^ p)⁻¹) ^ (p ^ r) = 1 := by
    refine Subtype.ext ?_
    have h1 := congrArg Subtype.val (thirdLayer_pow_eq_one eD hr d)
    simpa [d, Subgroup.coe_pow] using h1
  have hEq : pairOf x y = a ^ p * (pairOf x y * (a ^ p)⁻¹) := by
    rw [mul_comm (a ^ p), inv_mul_cancel_right]
  have hpow : pairOf x y ^ (p ^ r) = (a ^ (p ^ r)) ^ p := by
    rw [hEq, mul_pow, hd_pow, mul_one, ← pow_mul, mul_comm p, pow_mul]
  let e : ESub p h3 r := ⟨a ^ (p ^ r), Subgroup.mem_sup_left ⟨a, rfl⟩⟩
  refine (ModPVec.mk_eq_zero_iff p (pairPowE p h3 eD hr _ _)).mpr ⟨e, ?_⟩
  refine Subtype.ext ?_
  change (a ^ (p ^ r)) ^ p = pairOf x y ^ (p ^ r)
  exact hpow.symm

/-- If `β₁(ū, v̄) = 0` in `W₁`, then `β₊(π_L ū, π_L v̄) = 0` in `P`. -/
theorem betaPlus_eq_zero_of_beta1Lin_eq_zero {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) (u v : V1Space p G) (hβ : beta1Lin (p := p) h3 u v = 0) :
    betaPlus p h3 r (v1ToLspace p G r u) (v1ToLspace p G r v) = 0 := by
  let := commutatorQuotientCommGroup G
  obtain ⟨u', rfl⟩ := ModPVec.mk_surjective p (M := G ⧸ commutator G) u
  obtain ⟨v', rfl⟩ := ModPVec.mk_surjective p (M := G ⧸ commutator G) v
  rw [v1ToLspace_mk, v1ToLspace_mk, ← EspaceToPspace_pairPowE h3 eD hr u' v',
    espaceMk_pairPowE_eq_zero_of_beta1Lin_eq_zero h3 eD hr u' v' hβ, map_zero]

/-- If `β₁(ū, v̄) = 0` in `W₁`, then `tripleV h3 u v w = 1` for every `w ∈ V`. -/
theorem tripleV_eq_one_of_beta1Lin_eq_zero {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    (u v w : G ⧸ commutator G) :
    letI := commutatorQuotientCommGroup G
    beta1Lin (p := p) h3 (ModPVec.mk p u) (ModPVec.mk p v) = 0 →
    tripleV h3 u v w = 1 := by
  let := commutatorQuotientCommGroup G
  let := derivedCommGroup h3
  let := derivedThirdQuotCommGroup h3
  let := thirdLayerCommGroup h3
  intro hβ
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) u
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) w
  have h0 : ModPVec.mk p (pairW h3 (QuotientGroup.mk' (commutator G) x)
      (QuotientGroup.mk' (commutator G) y)) = 0 := hβ
  obtain ⟨q, hq⟩ := (ModPVec.mk_eq_zero_iff p _).mp h0
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (derivedThirdLayer G) q
  have hd_mem : pairOf x y * (a ^ p)⁻¹ ∈ derivedThirdLayer G := by
    refine (QuotientGroup.eq_one_iff _).mp ?_
    change QuotientGroup.mk' (derivedThirdLayer G) (pairOf x y * (a ^ p)⁻¹) = 1
    rw [map_mul, map_inv, map_pow, ← pairW_mk h3, ← hq, mul_inv_cancel]
  have hEq : pairOf x y = a ^ p * (pairOf x y * (a ^ p)⁻¹) := by
    rw [mul_comm (a ^ p), inv_mul_cancel_right]
  have hbr : bracketAV h3 (pairOf x y) (QuotientGroup.mk' (commutator G) z) = 1 := by
    rw [hEq, map_mul, MonoidHom.mul_apply, map_pow, MonoidHom.pow_apply,
      elemThirdLayer_pow_p eD, one_mul]
    refine Subtype.ext ?_
    change ⁅((pairOf x y * (a ^ p)⁻¹ : commutator G) : G), z⁆ = 1
    exact commutatorElement_eq_one_iff_commute.mpr
      ((Subgroup.mem_center_iff.mp (h3 hd_mem) z).symm)
  exact hbr

/-- **Universal full bilinear 2-split for `w₁ = 2, w_eff ≥ 2` (Lemma 24.2):**
wraps `exists_full_bilinear_2split_of_finrank_two` on `groupAbsorbAlg`. -/
theorem exists_full_bilinear_2split_of_w1_two {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    (hweff : 2 ≤ weff (p := p) h3 eD)
    (hw1 : Module.finrank (ZMod p) (W1Space p h3) = 2) :
    ∃ (T₀ S₀ : Submodule (ZMod p) (V1Space p G)), IsCompl T₀ S₀ ∧
      (∀ a ∈ T₀, ∀ b ∈ T₀, beta1Lin (p := p) h3 a b = 0) ∧
      (∀ a ∈ S₀, ∀ b ∈ S₀, beta1Lin (p := p) h3 a b = 0) := by
  have hsum := Submodule.finrank_quotient_add_finrank (weffSubspace (p := p) h3 eD)
  change weff (p := p) h3 eD + Module.finrank (ZMod p) (weffSubspace (p := p) h3 eD) =
    Module.finrank (ZMod p) (W1Space p h3) at hsum
  have hweff_eq : weff (p := p) h3 eD = 2 := by omega
  have hbot : weffSubspace (p := p) h3 eD = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  have : Finite (W1Space p h3 ⧸ weffSubspace (p := p) h3 eD) := Quotient.finite _
  obtain ⟨T₀, S₀, hcompl, hT, hS⟩ :=
    exists_full_bilinear_2split_of_finrank_two (groupAbsorbAlg h3 eD) hweff_eq
  refine ⟨T₀, S₀, hcompl, fun a ha b hb => ?_, fun a ha b hb => ?_⟩
  · have hq : (Submodule.Quotient.mk (beta1Lin (p := p) h3 a b) :
        W1Space p h3 ⧸ weffSubspace (p := p) h3 eD) = 0 := hT a ha b hb
    exact (Submodule.mem_bot _).mp (hbot ▸ (Submodule.Quotient.mk_eq_zero _).mp hq)
  · have hq : (Submodule.Quotient.mk (beta1Lin (p := p) h3 a b) :
        W1Space p h3 ⧸ weffSubspace (p := p) h3 eD) = 0 := hS a ha b hb
    exact (Submodule.mem_bot _).mp (hbot ▸ (Submodule.Quotient.mk_eq_zero _).mp hq)

/-! ### 2. Adapted basis of `E ⧸ pE` and polynomial degree helper for bilinear 2-splits -/

/-- Any `E ⧸ pE` has a linear spanning family of `tI` functionals killing `DInE` and `deltaI`
additional functionals, whose common kernel is `0`. -/
theorem exists_espace_coords {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    (r : ℕ) :
    ∃ (fP : Fin (tI p h3 r) → Espace p h3 r →ₗ[ZMod p] ZMod p)
      (fD : Fin (deltaI p h3 r) → Espace p h3 r →ₗ[ZMod p] ZMod p),
      (∀ (i : Fin (tI p h3 r)) (d : DInE p h3 r), fP i (espaceMk p h3 r (d : ESub p h3 r)) = 0) ∧
      (∀ x : Espace p h3 r, (∀ i, fP i x = 0) → (∀ j, fD j x = 0) → x = 0) := by
  let := ESubCommGroup p h3 r
  let K := LinearMap.ker (EspaceToPspace p h3 r)
  have hK_dim : Module.finrank (ZMod p) K = deltaI p h3 r := by
    have h1 := Submodule.finrank_quotient_add_finrank K
    have h2 : Module.finrank (ZMod p) (Espace p h3 r ⧸ K) = tI p h3 r := by
      have htop : LinearMap.range (EspaceToPspace p h3 r) = ⊤ :=
        LinearMap.range_eq_top.mpr (EspaceToPspace_surjective p h3 r)
      have heq := LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange (EspaceToPspace p h3 r))
      rw [htop, finrank_top] at heq
      exact heq
    have h3' := finrank_Espace h3 eD r
    omega
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl K
  let bP := Module.finBasis (ZMod p) (Pspace p h3 r)
  let bK := (Module.finBasis (ZMod p) K).reindex (finCongr hK_dim)
  let projK : Espace p h3 r →ₗ[ZMod p] K := Submodule.projectionOnto K U hU
  refine ⟨fun i => (bP.coord i).comp (EspaceToPspace p h3 r),
    fun j => (bK.coord j).comp projK, fun i d => ?_, fun x hP hD => ?_⟩
  · change bP.coord i (EspaceToPspace p h3 r (espaceMk p h3 r (d : ESub p h3 r))) = 0
    have hm : espaceMk p h3 r (d : ESub p h3 r) ∈ K :=
      (mem_ker_EspaceToPspace_iff p h3 r _).mpr ⟨d, rfl⟩
    rw [LinearMap.mem_ker.mp hm, map_zero]
  · have hPx : EspaceToPspace p h3 r x = 0 := by
      apply bP.repr.injective
      ext i
      simpa using hP i
    have hxK : x ∈ K := LinearMap.mem_ker.mpr hPx
    have hproj : projK x = ⟨x, hxK⟩ := Submodule.projectionOnto_apply_left hU ⟨x, hxK⟩
    have hKx : (⟨x, hxK⟩ : K) = 0 := by
      apply bK.repr.injective
      ext j
      have hj := hD j
      rw [LinearMap.comp_apply, hproj] at hj
      simpa using hj
    exact congrArg Subtype.val hKx

/-- Preimage of a `V₁`-subspace as a subgroup of `V = G ⧸ A`. -/
private def v1PreimageSub {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (S₀ : Submodule (ZMod p) (V1Space p G)) : Subgroup (G ⧸ commutator G) :=
  letI := commutatorQuotientCommGroup G
  { carrier := {v : G ⧸ commutator G | ModPVec.mk p v ∈ S₀}
    one_mem' := by
      change ModPVec.mk p (1 : G ⧸ commutator G) ∈ S₀
      rw [ModPVec.mk_one]; exact S₀.zero_mem
    mul_mem' := fun ha hb => by
      change ModPVec.mk p (_ * _) ∈ S₀; rw [ModPVec.mk_mul]; exact S₀.add_mem ha hb
    inv_mem' := fun ha => by
      change ModPVec.mk p _⁻¹ ∈ S₀; rw [ModPVec.mk_inv]; exact S₀.neg_mem ha }

/-- On a bilinear 2-split `V₁ = T₀ ⊕ S₀` with divisible `x`-row (`∀ i, p ∣ W.b i`), for fixed
`t : Fin mW → T_V`, every `Espace` functional killing `DInE` has degree `≤ 1` on
`Hab × (Fin mW → S_V)` and every `Espace` functional has degree `≤ 2`. -/
private theorem isPolyMap_bilinear_2split_div {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} (hq : 2 * q ≤ mW) (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i)
    {T₀ S₀ : Submodule (ZMod p) (V1Space p G)}
    (hT : ∀ a ∈ T₀, ∀ b ∈ T₀, beta1Lin (p := p) h3 a b = 0)
    (hS : ∀ a ∈ S₀, ∀ b ∈ S₀, beta1Lin (p := p) h3 a b = 0)
    (t : Fin mW → G ⧸ commutator G) :
    letI := commutatorQuotientCommGroup G
    letI := commutatorQuotientCommGroup (HSub p G r)
    (∀ i, ModPVec.mk p (t i) ∈ T₀) →
    (∀ χ : Espace p h3 r →ₗ[ZMod p] ZMod p,
      (∀ d : DInE p h3 r, χ (espaceMk p h3 r (d : ESub p h3 r)) = 0) →
      IsPolyMap p 1 fun z : Hab p G r × (Fin mW → v1PreimageSub S₀) =>
        χ (espaceMk p h3 r (sliceValueHabE h3 eD hr hq W hpr1_n f z.1
          (t * fun i => (z.2 i : G ⧸ commutator G))))) ∧
    (∀ χ : Espace p h3 r →ₗ[ZMod p] ZMod p,
      IsPolyMap p 2 fun z : Hab p G r × (Fin mW → v1PreimageSub S₀) =>
        χ (espaceMk p h3 r (sliceValueHabE h3 eD hr hq W hpr1_n f z.1
          (t * fun i => (z.2 i : G ⧸ commutator G))))) := by
  let := commutatorQuotientCommGroup G
  let := commutatorQuotientCommGroup (HSub p G r)
  let := ESubCommGroup p h3 r
  let := thirdLayerCommGroup h3
  intro ht
  let SV := v1PreimageSub S₀
  let ιS : (Fin mW → SV) →* (Fin mW → G ⧸ commutator G) :=
    { toFun := fun s i => (s i : G ⧸ commutator G)
      map_one' := funext fun _ => rfl
      map_mul' := fun _ _ => funext fun _ => rfl }
  have hSV_mem : ∀ s : Fin mW → SV, ∀ i, ModPVec.mk p (ιS s i) ∈ S₀ := fun s i => (s i).2
  have hpair_T : ∀ i j, espaceMk p h3 r (pairPowE p h3 eD hr (t i) (t j)) = 0 := fun i j =>
    espaceMk_pairPowE_eq_zero_of_beta1Lin_eq_zero h3 eD hr (t i) (t j) (hT _ (ht i) _ (ht j))
  have hpair_S : ∀ (s : Fin mW → SV) i j,
      espaceMk p h3 r (pairPowE p h3 eD hr (ιS s i) (ιS s j)) = 0 := fun s i j =>
    espaceMk_pairPowE_eq_zero_of_beta1Lin_eq_zero h3 eD hr (ιS s i) (ιS s j)
      (hS _ (hSV_mem s i) _ (hSV_mem s j))
  have hpairPart_T : espaceMk p h3 r (pairPart hq (pairPowE p h3 eD hr) f t t) = 0 := by
    change ModPVec.mk p (∏ k : Fin q,
      pairPowE p h3 eD hr (t ⟨2 * k.val, by omega⟩) (t ⟨2 * k.val + 1, by omega⟩) ^ f k) = 0
    rw [modPVec_mk_prod]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [ModPVec.mk_zpow]
    change f k • espaceMk p h3 r (pairPowE p h3 eD hr _ _) = 0
    rw [hpair_T, zsmul_zero]
  have hpairPart_S : ∀ s : Fin mW → SV,
      espaceMk p h3 r (pairPart hq (pairPowE p h3 eD hr) f (ιS s) (ιS s)) = 0 := fun s => by
    change ModPVec.mk p (∏ k : Fin q, pairPowE p h3 eD hr
      (ιS s ⟨2 * k.val, by omega⟩) (ιS s ⟨2 * k.val + 1, by omega⟩) ^ f k) = 0
    rw [modPVec_mk_prod]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [ModPVec.mk_zpow]
    change f k • espaceMk p h3 r (pairPowE p h3 eD hr _ _) = 0
    rw [hpair_S, zsmul_zero]
  have hmk_pair : ∀ (χ : Espace p h3 r →ₗ[ZMod p] ZMod p) (s : Fin mW → SV),
      χ (espaceMk p h3 r (pairPart hq (pairPowE p h3 eD hr) f (t * ιS s) (t * ιS s))) =
      χ (espaceMk p h3 r (pairPart hq (pairPowE p h3 eD hr) f t (ιS s))) +
      χ (espaceMk p h3 r (pairPart hq (pairPowE p h3 eD hr) f (ιS s) t)) := fun χ s => by
    let P := pairPart hq (pairPowE p h3 eD hr) f
    change χ (ModPVec.mk p (P (t * ιS s) (t * ιS s))) = _
    rw [map_mul P, MonoidHom.mul_apply, map_mul (P t), map_mul (P (ιS s)),
      ModPVec.mk_mul, ModPVec.mk_mul, ModPVec.mk_mul, map_add, map_add, map_add]
    change χ (espaceMk p h3 r (P t t)) + χ (espaceMk p h3 r (P t (ιS s))) +
      (χ (espaceMk p h3 r (P (ιS s) t)) + χ (espaceMk p h3 r (P (ιS s) (ιS s)))) = _
    rw [hpairPart_T, hpairPart_S s, map_zero, zero_add, add_zero]
  have hpair_hom : ∀ χ : Espace p h3 r →ₗ[ZMod p] ZMod p,
      IsPolyMap p 1 fun z : Hab p G r × (Fin mW → SV) =>
        χ (espaceMk p h3 r (pairPart hq (pairPowE p h3 eD hr) f (t * ιS z.2) (t * ιS z.2))) := by
    intro χ
    let χE : ESub p h3 r →* Multiplicative (ZMod p) :=
      MonoidHom.mk' (fun e => ofAdd (χ (espaceMk p h3 r e))) fun e₁ e₂ => by
        change ofAdd (χ (ModPVec.mk p (e₁ * e₂))) =
          ofAdd (χ (ModPVec.mk p e₁)) * ofAdd (χ (ModPVec.mk p e₂))
        rw [ModPVec.mk_mul, map_add, ofAdd_add]
    let φ₁ : (Hab p G r × (Fin mW → SV)) →* Multiplicative (ZMod p) :=
      (χE.comp ((pairPart hq (pairPowE p h3 eD hr) f t).comp ιS)).comp
        (MonoidHom.snd (Hab p G r) (Fin mW → SV))
    let φ₂ : (Hab p G r × (Fin mW → SV)) →* Multiplicative (ZMod p) :=
      (χE.comp (((pairPart hq (pairPowE p h3 eD hr) f).flip t).comp ιS)).comp
        (MonoidHom.snd (Hab p G r) (Fin mW → SV))
    have hfun : (fun z : Hab p G r × (Fin mW → SV) =>
          χ (espaceMk p h3 r (pairPart hq (pairPowE p h3 eD hr) f (t * ιS z.2) (t * ιS z.2)))) =
        fun z => toAdd (φ₁ z) + toAdd (φ₂ z) := funext fun z => hmk_pair χ z.2
    rw [hfun]
    exact (IsPolyMap.hom φ₁).add (IsPolyMap.hom φ₂)
  have hpow_hom : ∀ χ : Espace p h3 r →ₗ[ZMod p] ZMod p,
      IsPolyMap p 1 fun z : Hab p G r × (Fin mW → SV) =>
        χ (espaceMk p h3 r (powNHomHab h3 eD hr hpr1_n z.1)) := by
    intro χ
    let χE : ESub p h3 r →* Multiplicative (ZMod p) :=
      MonoidHom.mk' (fun e => ofAdd (χ (espaceMk p h3 r e))) fun e₁ e₂ => by
        change ofAdd (χ (ModPVec.mk p (e₁ * e₂))) =
          ofAdd (χ (ModPVec.mk p e₁)) * ofAdd (χ (ModPVec.mk p e₂))
        rw [ModPVec.mk_mul, map_add, ofAdd_add]
    exact IsPolyMap.hom
      ((χE.comp (powNHomHab h3 eD hr hpr1_n)).comp (MonoidHom.fst (Hab p G r) (Fin mW → SV)))
  have hlin_D : ∀ (x : Hab p G r) (v : Fin mW → G ⧸ commutator G),
      linPart (bracketHabE h3 eD hr) W.b x v ∈ DInE p h3 r := fun x v => by
    obtain ⟨xh, rfl⟩ := QuotientGroup.mk'_surjective _ x
    change (∏ i : Fin mW, bracketHE h3 eD hr xh (v i) ^ W.b i) ∈ DInE p h3 r
    exact Subgroup.prod_mem _ fun i _ => bracketHE_zpow_mem_DInE h3 eD hr xh (v i) (hdiv i)
  have hcub_T : cubicTailDInE p h3 r (fun a b c => W.c (a.succ, b.succ, c.succ)) t t t = 1 := by
    refine (DInE_equiv_thirdLayer p h3 r).injective ?_
    rw [map_one]
    change ∏ a : Fin mW, ∏ b : Fin mW, ∏ c : Fin mW,
      tripleV h3 (t a) (t b) (t c) ^ W.c (a.succ, b.succ, c.succ) = 1
    refine Finset.prod_eq_one fun a _ => Finset.prod_eq_one fun b _ =>
      Finset.prod_eq_one fun c _ => ?_
    rw [tripleV_eq_one_of_beta1Lin_eq_zero h3 eD (t a) (t b) (t c) (hT _ (ht a) _ (ht b)),
      one_zpow]
  have hcub_S : ∀ s : Fin mW → SV,
      cubicTailDInE p h3 r (fun a b c => W.c (a.succ, b.succ, c.succ))
        (ιS s) (ιS s) (ιS s) = 1 := fun s => by
    refine (DInE_equiv_thirdLayer p h3 r).injective ?_
    rw [map_one]
    change ∏ a : Fin mW, ∏ b : Fin mW, ∏ c : Fin mW,
      tripleV h3 (ιS s a) (ιS s b) (ιS s c) ^ W.c (a.succ, b.succ, c.succ) = 1
    refine Finset.prod_eq_one fun a _ => Finset.prod_eq_one fun b _ =>
      Finset.prod_eq_one fun c _ => ?_
    rw [tripleV_eq_one_of_beta1Lin_eq_zero h3 eD (ιS s a) (ιS s b) (ιS s c)
      (hS _ (hSV_mem s a) _ (hSV_mem s b)), one_zpow]
  constructor
  · intro χ hχD
    change IsPolyMap p 1 fun z : Hab p G r × (Fin mW → SV) =>
      χ (espaceMk p h3 r (sliceValueHabE h3 eD hr hq W hpr1_n f z.1 (t * ιS z.2)))
    have hfun : (fun z : Hab p G r × (Fin mW → SV) =>
          χ (espaceMk p h3 r (sliceValueHabE h3 eD hr hq W hpr1_n f z.1 (t * ιS z.2)))) =
        fun z => χ (espaceMk p h3 r (powNHomHab h3 eD hr hpr1_n z.1)) +
          χ (espaceMk p h3 r (pairPart hq (pairPowE p h3 eD hr) f (t * ιS z.2) (t * ιS z.2))) := by
      funext z
      unfold sliceValueHabE slicePoly
      change χ (ModPVec.mk p _) = _
      rw [ModPVec.mk_mul, ModPVec.mk_mul, ModPVec.mk_mul, map_add, map_add, map_add]
      have hl0 : χ (espaceMk p h3 r (linPart (bracketHabE h3 eD hr) W.b z.1 (t * ιS z.2))) = 0 :=
        hχD ⟨_, hlin_D z.1 (t * ιS z.2)⟩
      have hc0 : χ (espaceMk p h3 r (cubicTailDInE p h3 r
          (fun a b c => W.c (a.succ, b.succ, c.succ)) (t * ιS z.2) (t * ιS z.2) (t * ιS z.2) :
          ESub p h3 r)) = 0 := hχD _
      change χ (espaceMk p h3 r (powNHomHab h3 eD hr hpr1_n z.1)) +
        χ (espaceMk p h3 r (linPart (bracketHabE h3 eD hr) W.b z.1 (t * ιS z.2))) +
        χ (espaceMk p h3 r (cubicTailDInE p h3 r
          (fun a b c => W.c (a.succ, b.succ, c.succ)) (t * ιS z.2) (t * ιS z.2) (t * ιS z.2) :
          ESub p h3 r)) +
        χ (espaceMk p h3 r (pairPart hq (pairPowE p h3 eD hr) f (t * ιS z.2) (t * ιS z.2))) = _
      rw [hl0, hc0, add_zero, add_zero]
    rw [hfun]
    exact (hpow_hom χ).add (hpair_hom χ)
  · intro χ
    change IsPolyMap p 2 fun z : Hab p G r × (Fin mW → SV) =>
      χ (espaceMk p h3 r (sliceValueHabE h3 eD hr hq W hpr1_n f z.1 (t * ιS z.2)))
    let χE : ESub p h3 r →* Multiplicative (ZMod p) :=
      MonoidHom.mk' (fun e => ofAdd (χ (espaceMk p h3 r e))) fun e₁ e₂ => by
        change ofAdd (χ (ModPVec.mk p (e₁ * e₂))) =
          ofAdd (χ (ModPVec.mk p e₁)) * ofAdd (χ (ModPVec.mk p e₂))
        rw [ModPVec.mk_mul, map_add, ofAdd_add]
    let T := cubicTailDInE p h3 r (fun a b c => W.c (a.succ, b.succ, c.succ))
    let Tχ : (Fin mW → G ⧸ commutator G) →* (Fin mW → G ⧸ commutator G) →*
        (Fin mW → G ⧸ commutator G) →* Multiplicative (ZMod p) :=
      (MonoidHom.compHom (MonoidHom.compHom (χE.comp (DInE p h3 r).subtype))).comp T
    have hlin2 : IsPolyMap p 2 fun z : Hab p G r × (Fin mW → SV) =>
        χ (espaceMk p h3 r (linPart (bracketHabE h3 eD hr) W.b z.1 (t * ιS z.2))) := by
      have h0 := IsPolyMap.bilin_affine
        ((MonoidHom.compHom χE).comp (linPart (bracketHabE h3 eD hr) W.b))
        (1 : Hab p G r) t (MonoidHom.fst (Hab p G r) (Fin mW → SV))
        (ιS.comp (MonoidHom.snd (Hab p G r) (Fin mW → SV)))
      have hfun : (fun z : Hab p G r × (Fin mW → SV) =>
            χ (espaceMk p h3 r (linPart (bracketHabE h3 eD hr) W.b z.1 (t * ιS z.2)))) =
          fun z => toAdd (χE (linPart (bracketHabE h3 eD hr) W.b (1 * z.1) (t * ιS z.2))) :=
        funext fun z => by rw [one_mul]; rfl
      rw [hfun]; exact h0
    have hcub2 : IsPolyMap p 2 fun z : Hab p G r × (Fin mW → SV) =>
        χ (espaceMk p h3 r (T (t * ιS z.2) (t * ιS z.2) (t * ιS z.2) : ESub p h3 r)) := by
      let φS : (Hab p G r × (Fin mW → SV)) →* (Fin mW → G ⧸ commutator G) :=
        ιS.comp (MonoidHom.snd (Hab p G r) (Fin mW → SV))
      have hexp : ∀ z : Hab p G r × (Fin mW → SV),
          χ (espaceMk p h3 r (T (t * ιS z.2) (t * ιS z.2) (t * ιS z.2) : ESub p h3 r)) =
          toAdd (Tχ t t (φS z)) + toAdd (Tχ t (φS z) t) + toAdd (Tχ t (φS z) (φS z)) +
          toAdd (Tχ (φS z) t t) + toAdd (Tχ (φS z) t (φS z)) + toAdd (Tχ (φS z) (φS z) t) := by
        intro z
        change toAdd (Tχ (t * φS z) (t * φS z) (t * φS z)) = _
        have hT0 : toAdd (Tχ t t t) = 0 := by
          change χ (espaceMk p h3 r (T t t t : ESub p h3 r)) = 0
          rw [hcub_T]; change χ (ModPVec.mk p 1) = 0; rw [ModPVec.mk_one, map_zero]
        have hS0 : toAdd (Tχ (φS z) (φS z) (φS z)) = 0 := by
          change χ (espaceMk p h3 r (T (ιS z.2) (ιS z.2) (ιS z.2) : ESub p h3 r)) = 0
          rw [hcub_S z.2]; change χ (ModPVec.mk p 1) = 0; rw [ModPVec.mk_one, map_zero]
        simp only [map_mul, MonoidHom.mul_apply, toAdd_mul, hT0, hS0, zero_add, add_zero]
        ring
      rw [funext hexp]
      have h1 : IsPolyMap p 2 fun z => toAdd (Tχ t t (φS z)) :=
        (IsPolyMap.hom ((Tχ t t).comp φS)).mono (by norm_num)
      have h2 : IsPolyMap p 2 fun z => toAdd (Tχ t (φS z) t) :=
        (IsPolyMap.hom (((Tχ t).flip t).comp φS)).mono (by norm_num)
      have h3'' : IsPolyMap p 2 fun z => toAdd (Tχ t (φS z) (φS z)) :=
        IsPolyMap.bilin (Tχ t) φS φS
      have h4 : IsPolyMap p 2 fun z => toAdd (Tχ (φS z) t t) :=
        (IsPolyMap.hom (((Tχ.flip t).flip t).comp φS)).mono (by norm_num)
      have h5 : IsPolyMap p 2 fun z => toAdd (Tχ (φS z) t (φS z)) :=
        IsPolyMap.bilin (Tχ.flip t) φS φS
      let Tχ3 : (Fin mW → G ⧸ commutator G) →* (Fin mW → G ⧸ commutator G) →*
          Multiplicative (ZMod p) :=
        MonoidHom.mk' (fun a => MonoidHom.mk' (fun b => Tχ a b t) fun b₁ b₂ => by
            rw [map_mul, MonoidHom.mul_apply]) fun a₁ a₂ => MonoidHom.ext fun b => by
          change Tχ (a₁ * a₂) b t = Tχ a₁ b t * Tχ a₂ b t
          rw [map_mul, MonoidHom.mul_apply, MonoidHom.mul_apply]
      have h6 : IsPolyMap p 2 fun z => toAdd (Tχ (φS z) (φS z) t) :=
        IsPolyMap.bilin Tχ3 φS φS
      exact ((((h1.add h2).add h3'').add h4).add h5).add h6
    have hfun : (fun z : Hab p G r × (Fin mW → SV) =>
          χ (espaceMk p h3 r (sliceValueHabE h3 eD hr hq W hpr1_n f z.1 (t * ιS z.2)))) =
        fun z => χ (espaceMk p h3 r (powNHomHab h3 eD hr hpr1_n z.1)) +
          χ (espaceMk p h3 r (linPart (bracketHabE h3 eD hr) W.b z.1 (t * ιS z.2))) +
          χ (espaceMk p h3 r (T (t * ιS z.2) (t * ιS z.2) (t * ιS z.2) : ESub p h3 r)) +
          χ (espaceMk p h3 r (pairPart hq (pairPowE p h3 eD hr) f (t * ιS z.2) (t * ιS z.2))) := by
      funext z
      unfold sliceValueHabE slicePoly
      change χ (ModPVec.mk p _) = _
      rw [ModPVec.mk_mul, ModPVec.mk_mul, ModPVec.mk_mul, map_add, map_add, map_add]
      rfl
    rw [hfun]
    exact ((((hpow_hom χ).mono (by norm_num)).add hlin2).add hcub2).add
      ((hpair_hom χ).mono (by norm_num))

/-! ### 3. Theorem 24.1(1): Bilinear 2-split joint count (divisible `x`-row) -/

/-- **Theorem 24.1(1) (Bilinear 2-split joint count, divisible `x`-row):**
given `V₁ = T₀ ⊕ S₀` with `β₁(T₀, T₀) = 0` and `β₁(S₀, S₀) = 0` and `∀ i, p ∣ W.b i`,
`|G|^mW · |H| · #{t ∈ T₀ | β₊(t, S₀) = P} ≤ |T₀| · |pʳW| · p ^ (δ + 2) · #{W.eval = 1}`. -/
theorem cost_bilinear_2split_div {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    {r : ℕ} (hr : 1 ≤ r) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u)
    (he : diag ⟨0, hq_pos⟩ = ((p ^ r : ℕ) : ℤ) * u)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i)
    (T₀ S₀ : Submodule (ZMod p) (V1Space p G)) (hcompl : IsCompl T₀ S₀)
    (hT : ∀ a ∈ T₀, ∀ b ∈ T₀, beta1Lin (p := p) h3 a b = 0)
    (hS : ∀ a ∈ S₀, ∀ b ∈ S₀, beta1Lin (p := p) h3 a b = 0) :
    Nat.card G ^ mW * Nat.card (HSub p G r) *
      Nat.card {t : T₀ // ∀ w : Pspace p h3 r, ∃ s : S₀,
        betaPlus p h3 r (v1ToLspace p G r t.1) (v1ToLspace p G r s.1) = w} ≤
    Nat.card T₀ * Nat.card (pRW p h3 r) * p ^ (deltaI p h3 r + 2) *
      Nat.card {z : HSub p G r × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1} := by
  classical
  let := commutatorQuotientCommGroup G
  let := commutatorQuotientCommGroup (HSub p G r)
  let := ESubCommGroup p h3 r
  have := Fintype.ofFinite G
  let V := G ⧸ commutator G
  let X := Hab p G r
  let f : Fin q → ℤ := fun k => diag k / ((p ^ r : ℕ) : ℤ)
  have hpr_diag : ∀ k : Fin q, ((p ^ r : ℕ) : ℤ) ∣ diag k := fun k =>
    dvd_diag_of_smith hsmith hq_pos ⟨u, he⟩ k
  have hf : ∀ k, diag k = ((p ^ r : ℕ) : ℤ) * f k :=
    fun k => (Int.mul_ediv_cancel' (hpr_diag k)).symm
  have hf0 : f ⟨0, hq_pos⟩ = u := by
    have hne : ((p ^ r : ℕ) : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero r (Fact.out : p.Prime).ne_zero
    exact mul_left_cancel₀ hne ((hf ⟨0, hq_pos⟩).symm.trans he)
  rw [card_HSub_mul_of_sliceValueHabE h3 eD hr hsmith hpr1_n hf]
  let TV := v1PreimageSub T₀
  let SV := v1PreimageSub S₀
  let ιT : (Fin mW → TV) →* (Fin mW → V) :=
    { toFun := fun t i => (t i : V), map_one' := funext fun _ => rfl,
      map_mul' := fun _ _ => funext fun _ => rfl }
  let ιS : (Fin mW → SV) →* (Fin mW → V) :=
    { toFun := fun s i => (s i : V), map_one' := funext fun _ => rfl,
      map_mul' := fun _ _ => funext fun _ => rfl }
  let Φ : (Fin mW → TV) × (X × (Fin mW → SV)) →* X × (Fin mW → V) :=
    MonoidHom.prod ((MonoidHom.fst X _).comp (MonoidHom.snd _ _))
      (ιT.comp (MonoidHom.fst _ _) * (ιS.comp (MonoidHom.snd X _)).comp (MonoidHom.snd _ _))
  have hΦ : Function.Surjective Φ := by
    rintro ⟨x, v⟩
    have hsplit : ∀ i : Fin mW, ∃ t : TV, ∃ s : SV, (t : V) * (s : V) = v i := fun i => by
      have hm : ModPVec.mk p (v i) ∈ T₀ ⊔ S₀ := by rw [hcompl.codisjoint.eq_top]; trivial
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hm
      obtain ⟨t', ht'⟩ := ModPVec.mk_surjective p (M := V) a
      have ht'_mem : t' ∈ TV := by change ModPVec.mk p t' ∈ T₀; rw [ht']; exact ha
      have hs'_mem : v i * t'⁻¹ ∈ SV := by
        change ModPVec.mk p (v i * t'⁻¹) ∈ S₀
        rw [ModPVec.mk_mul, ModPVec.mk_inv, ht', ← hab, add_comm a b, add_neg_cancel_right]
        exact hb
      exact ⟨⟨t', ht'_mem⟩, ⟨v i * t'⁻¹, hs'_mem⟩, by rw [mul_comm t', inv_mul_cancel_right]⟩
    choose t s hts using hsplit
    exact ⟨(t, (x, s)), Prod.ext rfl (funext hts)⟩
  let GoodT : T₀ → Prop := fun t =>
    ∀ w : Pspace p h3 r, ∃ s : S₀,
      betaPlus p h3 r (v1ToLspace p G r t.1) (v1ToLspace p G r s.1) = w
  let GoodTV : TV → Prop := fun t => GoodT ⟨ModPVec.mk p t.1, t.2⟩
  have hdom_cod : Nat.card ((Fin mW → TV) × (X × (Fin mW → SV))) =
      Nat.card (X × (Fin mW → V)) * Nat.card Φ.ker := by
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective Φ hΦ).toEquiv]
    exact Subgroup.card_eq_card_quotient_mul_card_subgroup Φ.ker
  have hfib_cod : Nat.card {w : (Fin mW → TV) × (X × (Fin mW → SV)) //
        sliceValueHabE h3 eD hr hq W hpr1_n f (Φ w).1 (Φ w).2 = 1} =
      Nat.card {z : X × (Fin mW → V) //
        sliceValueHabE h3 eD hr hq W hpr1_n f z.1 z.2 = 1} * Nat.card Φ.ker := by
    have hF : ∀ z : X × (Fin mW → V),
        Nat.card {w : (Fin mW → TV) × (X × (Fin mW → SV)) // Φ w = z} = Nat.card Φ.ker := by
      intro z
      obtain ⟨w₀, rfl⟩ := hΦ z
      refine Nat.card_congr
        { toFun := fun ⟨w, hw⟩ => ⟨w * w₀⁻¹, MonoidHom.mem_ker.mpr (by
            rw [map_mul, map_inv, hw, mul_inv_cancel])⟩
          invFun := fun ⟨k, hk⟩ => ⟨k * w₀, by rw [map_mul, MonoidHom.mem_ker.mp hk, one_mul]⟩
          left_inv := fun ⟨w, _⟩ => Subtype.ext (inv_mul_cancel_right w w₀)
          right_inv := fun ⟨k, _⟩ => Subtype.ext (mul_inv_cancel_right k w₀) }
    let S := {z : X × (Fin mW → V) // sliceValueHabE h3 eD hr hq W hpr1_n f z.1 z.2 = 1}
    let e : {w // sliceValueHabE h3 eD hr hq W hpr1_n f (Φ w).1 (Φ w).2 = 1} ≃
        (z : S) × {w // Φ w = z.1} :=
      { toFun := fun ⟨w, hw⟩ => ⟨⟨Φ w, hw⟩, ⟨w, rfl⟩⟩
        invFun := fun ⟨⟨z, hz⟩, ⟨w, hw⟩⟩ => ⟨w, hw.symm ▸ hz⟩
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, rfl⟩⟩ => rfl }
    rw [Nat.card_congr e, Nat.card_sigma]
    simp_rw [hF, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    rfl
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.card_pos (α := Φ.ker))
  rw [show Nat.card (X × (Fin mW → V)) * Nat.card {t : T₀ // GoodT t} * Nat.card Φ.ker =
      Nat.card ((Fin mW → TV) × (X × (Fin mW → SV))) * Nat.card {t : T₀ // GoodT t} by
        rw [hdom_cod]; ring]
  rw [show Nat.card T₀ * Nat.card (pRW p h3 r) * p ^ (deltaI p h3 r + 2) *
        Nat.card {z : X × (Fin mW → V) //
          sliceValueHabE h3 eD hr hq W hpr1_n f z.1 z.2 = 1} * Nat.card Φ.ker =
      Nat.card T₀ * Nat.card (pRW p h3 r) * p ^ (deltaI p h3 r + 2) *
        Nat.card {w : (Fin mW → TV) × (X × (Fin mW → SV)) //
          sliceValueHabE h3 eD hr hq W hpr1_n f (Φ w).1 (Φ w).2 = 1} by
        rw [hfib_cod]; ring]
  -- Good `t` fraction: `πTV : TV →* Multiplicative T₀` is surjective.
  let πTV : TV →* Multiplicative T₀ :=
    MonoidHom.mk' (fun t => ofAdd (⟨ModPVec.mk p t.1, t.2⟩ : T₀)) fun a b => by
      change ofAdd (⟨ModPVec.mk p (a.1 * b.1), _⟩ : T₀) = _
      rw [← ofAdd_add]
      exact congrArg ofAdd (Subtype.ext (ModPVec.mk_mul p a.1 b.1))
  have hπTV : Function.Surjective πTV := fun y => by
    obtain ⟨v, hv⟩ := ModPVec.mk_surjective p (M := V) (toAdd y).1
    have hv' : v ∈ TV := by change ModPVec.mk p v ∈ T₀; rw [hv]; exact (toAdd y).2
    exact ⟨⟨v, hv'⟩, toAdd.injective (Subtype.ext hv)⟩
  have hgood_ratio : Nat.card TV * Nat.card {t : T₀ // GoodT t} =
      Nat.card T₀ * Nat.card {t : TV // GoodTV t} := by
    have h1 : Nat.card TV = Nat.card T₀ * Nat.card πTV.ker := by
      have hcardT : Nat.card (Multiplicative T₀) = Nat.card T₀ := Nat.card_congr toAdd
      rw [← hcardT,
        ← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective πTV hπTV).toEquiv]
      exact Subgroup.card_eq_card_quotient_mul_card_subgroup πTV.ker
    have h2 : Nat.card {t : TV // GoodTV t} =
        Nat.card {t : T₀ // GoodT t} * Nat.card πTV.ker := by
      have := Fintype.ofFinite {t : T₀ // GoodT t}
      have hF : ∀ y : T₀, Nat.card {t : TV // πTV t = ofAdd y} = Nat.card πTV.ker := fun y => by
        obtain ⟨t₀, ht₀⟩ := hπTV (ofAdd y)
        refine Nat.card_congr
          { toFun := fun ⟨t, ht⟩ => ⟨t * t₀⁻¹, MonoidHom.mem_ker.mpr (by
              rw [map_mul, map_inv, ht, ht₀, mul_inv_cancel])⟩
            invFun := fun ⟨k, hk⟩ => ⟨k * t₀, by
              rw [map_mul, MonoidHom.mem_ker.mp hk, one_mul, ht₀]⟩
            left_inv := fun ⟨t, _⟩ => Subtype.ext (inv_mul_cancel_right t t₀)
            right_inv := fun ⟨k, _⟩ => Subtype.ext (mul_inv_cancel_right k t₀) }
      let e : {t : TV // GoodTV t} ≃
          (y : {t : T₀ // GoodT t}) × {t : TV // πTV t = ofAdd y.1} :=
        { toFun := fun ⟨t, ht⟩ => ⟨⟨⟨ModPVec.mk p t.1, t.2⟩, ht⟩, ⟨t, rfl⟩⟩
          invFun := fun ⟨⟨y, hy⟩, ⟨t, ht⟩⟩ => ⟨t, by
            have hEq : (⟨ModPVec.mk p t.1, t.2⟩ : T₀) = y := congrArg toAdd ht
            change GoodT ⟨ModPVec.mk p t.1, t.2⟩; rw [hEq]; exact hy⟩
          left_inv := fun _ => rfl
          right_inv := fun ⟨⟨y, _⟩, ⟨t, ht⟩⟩ => by
            have hEq : (⟨ModPVec.mk p t.1, t.2⟩ : T₀) = y := congrArg toAdd ht
            rcases hEq with rfl; rfl }
      rw [Nat.card_congr e, Nat.card_sigma]
      simp_rw [hF, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    rw [h1, h2]; ring
  let GoodTuple : (Fin mW → TV) → Prop := fun t => GoodTV (t ⟨0, by omega⟩)
  have hgood_tuple : Nat.card (Fin mW → TV) * Nat.card {t : T₀ // GoodT t} =
      Nat.card T₀ * Nat.card {t : Fin mW → TV // GoodTuple t} := by
    let e0 : (Fin mW → TV) ≃ TV × ({i : Fin mW // i ≠ ⟨0, by omega⟩} → TV) :=
      { toFun := fun t => (t ⟨0, by omega⟩, fun i => t i.1)
        invFun := fun ⟨t0, rest⟩ i => if h : i = ⟨0, by omega⟩ then t0 else rest ⟨i, h⟩
        left_inv := fun t => funext fun i => by
          by_cases h : i = ⟨0, by omega⟩
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨t0, rest⟩ => Prod.ext (by simp) (funext fun ⟨i, hi⟩ => by simp [hi]) }
    let eGood : {t : Fin mW → TV // GoodTuple t} ≃
        {t0 : TV // GoodTV t0} × ({i : Fin mW // i ≠ ⟨0, by omega⟩} → TV) :=
      { toFun := fun ⟨t, ht⟩ => (⟨t ⟨0, by omega⟩, ht⟩, fun i => t i.1)
        invFun := fun ⟨⟨t0, ht0⟩, rest⟩ =>
          ⟨fun i => if h : i = ⟨0, by omega⟩ then t0 else rest ⟨i, h⟩, by simpa [GoodTuple]⟩
        left_inv := fun ⟨t, _⟩ => Subtype.ext (funext fun i => by
          by_cases h : i = ⟨0, by omega⟩
          · subst h; simp
          · simp [h])
        right_inv := fun ⟨⟨t0, _⟩, rest⟩ => Prod.ext (Subtype.ext (by simp))
          (funext fun ⟨i, hi⟩ => by simp [hi]) }
    rw [Nat.card_congr e0, Nat.card_congr eGood, Nat.card_prod, Nat.card_prod]
    calc Nat.card TV * Nat.card ({i : Fin mW // i ≠ ⟨0, by omega⟩} → TV) *
            Nat.card {t : T₀ // GoodT t}
        = (Nat.card TV * Nat.card {t : T₀ // GoodT t}) *
            Nat.card ({i : Fin mW // i ≠ ⟨0, by omega⟩} → TV) := by ring
      _ = (Nat.card T₀ * Nat.card {t : TV // GoodTV t}) *
            Nat.card ({i : Fin mW // i ≠ ⟨0, by omega⟩} → TV) := by rw [hgood_ratio]
      _ = _ := by ring
  -- For each good `t`, prove the fibre count over `X × (Fin mW → SV)`.
  have hX : IsPGroup p X := (hP.to_subgroup (HSub p G r)).to_quotient _
  have hSV : IsPGroup p (Fin mW → SV) :=
    isPGroup_tuple ((hP.to_quotient (commutator G)).to_subgroup SV)
  have hXS : IsPGroup p (X × (Fin mW → SV)) := isPGroup_prod hX hSV
  obtain ⟨fP, fD, hfP_D, hcoords⟩ := exists_espace_coords h3 eD r
  have hfibre : ∀ t : Fin mW → TV, GoodTuple t →
      Nat.card (X × (Fin mW → SV)) ≤
        Nat.card (pRW p h3 r) * p ^ (deltaI p h3 r + 2) *
          Nat.card {xs : X × (Fin mW → SV) //
            sliceValueHabE h3 eD hr hq W hpr1_n f xs.1 (ιT t * ιS xs.2) = 1} := by
    intro t ht
    have ht_mem : ∀ i, ModPVec.mk p (ιT t i) ∈ T₀ := fun i => (t i).2
    obtain ⟨hpoly1, hpoly2⟩ :=
      isPolyMap_bilinear_2split_div h3 eD hr hq W hpr1_n f hdiv hT hS (ιT t) ht_mem
    let ι := Fin (tI p h3 r) ⊕ Fin (deltaI p h3 r)
    let gFn : ι → X × (Fin mW → SV) → ZMod p := fun i xs =>
      Sum.elim fP fD i (espaceMk p h3 r
        (sliceValueHabE h3 eD hr hq W hpr1_n f xs.1 (ιT t * ιS xs.2)))
    let deg : ι → ℕ := Sum.elim (fun _ => 1) (fun _ => 2)
    have hdeg_poly : ∀ i : ι, IsPolyMap p (deg i) (gFn i) := fun i => by
      cases i with
      | inl i => exact hpoly1 (fP i) (hfP_D i)
      | inr j => exact hpoly2 (fD j)
    have hzero : espaceMk p h3 r (sliceValueHabE h3 eD hr hq W hpr1_n f 1 (ιT t * ιS 1)) = 0 := by
      rw [map_one, mul_one]
      unfold sliceValueHabE slicePoly
      rw [map_one, map_one, MonoidHom.one_apply, one_mul, one_mul]
      have hcub1 : cubicTailDInE p h3 r (fun a b c => W.c (a.succ, b.succ, c.succ))
          (ιT t) (ιT t) (ιT t) = 1 := by
        let := thirdLayerCommGroup h3
        refine (DInE_equiv_thirdLayer p h3 r).injective ?_
        rw [map_one]
        change ∏ a : Fin mW, ∏ b : Fin mW, ∏ c : Fin mW,
          tripleV h3 (ιT t a) (ιT t b) (ιT t c) ^ W.c (a.succ, b.succ, c.succ) = 1
        refine Finset.prod_eq_one fun a _ => Finset.prod_eq_one fun b _ =>
          Finset.prod_eq_one fun c _ => ?_
        rw [tripleV_eq_one_of_beta1Lin_eq_zero h3 eD (ιT t a) (ιT t b) (ιT t c)
          (hT _ (ht_mem a) _ (ht_mem b)), one_zpow]
      rw [hcub1, Subgroup.coe_one, one_mul]
      change ModPVec.mk p (∏ k : Fin q, pairPowE p h3 eD hr
        (ιT t ⟨2 * k.val, by omega⟩) (ιT t ⟨2 * k.val + 1, by omega⟩) ^ f k) = 0
      rw [modPVec_mk_prod]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [ModPVec.mk_zpow]
      change f k • espaceMk p h3 r (pairPowE p h3 eD hr _ _) = 0
      rw [espaceMk_pairPowE_eq_zero_of_beta1Lin_eq_zero h3 eD hr _ _
        (hT _ (ht_mem _) _ (ht_mem _)), zsmul_zero]
    have hwarn := card_zeros_system_ge hXS hdeg_poly (1 : X × (Fin mW → SV)) fun i => by
      dsimp only [gFn]
      change Sum.elim fP fD i (espaceMk p h3 r
        (sliceValueHabE h3 eD hr hq W hpr1_n f 1 (ιT t * ιS 1))) = 0
      rw [hzero, map_zero]
    have hsum_deg : ∑ i : ι, deg i = tI p h3 r + 2 * deltaI p h3 r := by
      rw [Fintype.sum_sum_type]
      simp [deg, mul_comm]
    rw [hsum_deg] at hwarn
    have hwarn_pE : Nat.card (X × (Fin mW → SV)) ≤
        p ^ (tI p h3 r + 2 * deltaI p h3 r) *
          Nat.card {xs : X × (Fin mW → SV) //
            espaceMk p h3 r (sliceValueHabE h3 eD hr hq W hpr1_n f xs.1 (ιT t * ιS xs.2)) = 0} :=
      hwarn.trans (Nat.mul_le_mul_left _ (le_of_eq (Nat.card_congr
        (Equiv.subtypeEquivRight fun xs =>
          ⟨fun h => hcoords _ (fun i => h (Sum.inl i)) (fun j => h (Sum.inr j)),
           fun h i => by cases i <;> simp [gFn, h]⟩))))
    -- Step 2: `pE`-fill via shifting `s 1` by `g ^ p ∈ SV`.
    let pE_sub : Subgroup (ESub p h3 r) := (powMonoidHom p : ESub p h3 r →* ESub p h3 r).range
    have hpE_card : Nat.card pE_sub = Nat.card (pESub p h3 r) := Nat.card_congr
      { toFun := fun ⟨e, he⟩ =>
          ⟨e.1, by obtain ⟨y, hy⟩ := he; exact ⟨y.1, y.2, congrArg Subtype.val hy⟩⟩
        invFun := fun ⟨a, ha⟩ =>
          ⟨⟨a, by obtain ⟨y, hy, rfl⟩ := ha; exact pow_mem hy p⟩,
           by obtain ⟨y, hy, rfl⟩ := ha; exact ⟨⟨y, hy⟩, rfl⟩⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have hfill : Nat.card {xs : X × (Fin mW → SV) //
          espaceMk p h3 r (sliceValueHabE h3 eD hr hq W hpr1_n f xs.1 (ιT t * ιS xs.2)) = 0} ≤
        Nat.card (pESub p h3 r) *
          Nat.card {xs : X × (Fin mW → SV) //
            sliceValueHabE h3 eD hr hq W hpr1_n f xs.1 (ιT t * ιS xs.2) = 1} := by
      let Z0 := {xs : X × (Fin mW → SV) //
        espaceMk p h3 r (sliceValueHabE h3 eD hr hq W hpr1_n f xs.1 (ιT t * ιS xs.2)) = 0}
      let Z1 := {xs : X × (Fin mW → SV) //
        sliceValueHabE h3 eD hr hq W hpr1_n f xs.1 (ιT t * ιS xs.2) = 1}
      have hshift_mem : ∀ (g : V), g ^ p ∈ SV := fun g => by
        change ModPVec.mk p (g ^ p) ∈ S₀
        rw [(ModPVec.mk_eq_zero_iff p (g ^ p)).mpr ⟨g, rfl⟩]
        exact S₀.zero_mem
      let sh : V → Fin mW → SV := fun g i =>
        if i.val = 1 then ⟨g ^ p, hshift_mem g⟩ else 1
      have hsh_coe : ∀ (g : V) (i : Fin mW), (ιS (sh g)) i = if i.val = 1 then g ^ p else 1 := by
        intro g i; change (sh g i : V) = _; dsimp only [sh]; split_ifs <;> rfl
      have hval_sh : ∀ (xs : X × (Fin mW → SV)) (g : V),
          sliceValueHabE h3 eD hr hq W hpr1_n f xs.1 (ιT t * ιS (xs.2 * sh g)) =
          sliceValueHabE h3 eD hr hq W hpr1_n f xs.1 (ιT t * ιS xs.2) *
            (pairPowE p h3 eD hr ((ιT t * ιS xs.2) ⟨0, by omega⟩) g ^ f ⟨0, hq_pos⟩) ^ p := by
        intro xs g
        have hv : ιT t * ιS (xs.2 * sh g) =
            (ιT t * ιS xs.2) * fun i => if i.val = 1 then g ^ p else 1 := by
          rw [map_mul, ← mul_assoc]; congr 1; funext i; exact hsh_coe g i
        rw [hv]
        exact sliceValueHabE_shift_second h3 eD hr hsmith hq_pos hpr1_n f xs.1 (ιT t * ιS xs.2) g
      have hsurj_bp : ∀ xs : X × (Fin mW → SV), Function.Surjective
          (betaPlus p h3 r (lspaceMk p r ((ιT t * ιS xs.2) ⟨0, by omega⟩))) := by
        intro xs w
        obtain ⟨s₀, hs₀⟩ := ht w
        obtain ⟨v', hv'⟩ := ModPVec.mk_surjective p (M := V) s₀.1
        have hv'_S : ModPVec.mk p v' ∈ S₀ := hv'.symm ▸ s₀.2
        refine ⟨lspaceMk p r v', ?_⟩
        have hadd : lspaceMk p r ((ιT t * ιS xs.2) ⟨0, by omega⟩) =
            lspaceMk p r (ιT t ⟨0, by omega⟩) + lspaceMk p r (ιS xs.2 ⟨0, by omega⟩) := by
          change ModPVec.mk p (QuotientGroup.mk' _
            ((ιT t ⟨0, by omega⟩) * (ιS xs.2 ⟨0, by omega⟩))) = _
          rw [map_mul, ModPVec.mk_mul]; rfl
        rw [hadd, map_add, LinearMap.add_apply]
        have hkill : betaPlus p h3 r
            (lspaceMk p r (ιS xs.2 ⟨0, by omega⟩)) (lspaceMk p r v') = 0 := by
          rw [← v1ToLspace_mk, ← v1ToLspace_mk]
          exact betaPlus_eq_zero_of_beta1Lin_eq_zero h3 eD hr _ _
            (hS _ (xs.2 ⟨0, by omega⟩).2 _ hv'_S)
        rw [hkill, add_zero, ← v1ToLspace_mk, ← v1ToLspace_mk, hv']
        exact hs₀
      have hfib_eq : ∀ xs : Z0,
          Nat.card {g : V // sliceValueHabE h3 eD hr hq W hpr1_n f xs.1.1
            (ιT t * ιS (xs.1.2 * sh g)) = 1} * Nat.card (pESub p h3 r) = Nat.card V := by
        intro xs
        let ψ : V →* pE_sub :=
          MonoidHom.codRestrict
            ((powMonoidHom p).comp ((zpowGroupHom (f ⟨0, hq_pos⟩)).comp
              (pairPowE p h3 eD hr ((ιT t * ιS xs.1.2) ⟨0, by omega⟩))))
            pE_sub fun g => ⟨_, rfl⟩
        have hψ_surj : Function.Surjective ψ := by
          rintro ⟨_, ⟨e, rfl⟩⟩
          obtain ⟨g, hg⟩ := exists_pow_pairPowE_eq_pow hP h3 eD hr hu _ (hsurj_bp xs.1) e
          rw [← hf0] at hg
          exact ⟨g, Subtype.ext hg⟩
        obtain ⟨e₀, he₀⟩ := (ModPVec.mk_eq_zero_iff p _).mp xs.2
        have hmem_inv : (sliceValueHabE h3 eD hr hq W hpr1_n f xs.1.1 (ιT t * ιS xs.1.2))⁻¹ ∈
            pE_sub := ⟨e₀⁻¹, by change e₀⁻¹ ^ p = _; rw [inv_pow, he₀]⟩
        obtain ⟨g₀, hg₀⟩ := hψ_surj ⟨_, hmem_inv⟩
        have hbij : Nat.card {g : V // sliceValueHabE h3 eD hr hq W hpr1_n f xs.1.1
            (ιT t * ιS (xs.1.2 * sh g)) = 1} = Nat.card ψ.ker := by
          refine Nat.card_congr
            { toFun := fun ⟨g, hg⟩ => ⟨g * g₀⁻¹, MonoidHom.mem_ker.mpr (Subtype.ext (by
                rw [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv]
                have h1 : (ψ g : ESub p h3 r) =
                    (sliceValueHabE h3 eD hr hq W hpr1_n f xs.1.1 (ιT t * ιS xs.1.2))⁻¹ := by
                  rw [hval_sh xs.1 g] at hg
                  exact eq_inv_of_mul_eq_one_right hg
                have h2 : (ψ g₀ : ESub p h3 r) =
                    (sliceValueHabE h3 eD hr hq W hpr1_n f xs.1.1 (ιT t * ιS xs.1.2))⁻¹ :=
                  congrArg Subtype.val hg₀
                rw [h1, h2, mul_inv_cancel]; rfl))⟩
              invFun := fun ⟨k, hk⟩ => ⟨k * g₀, by
                rw [hval_sh xs.1 (k * g₀)]
                have hk1 : (ψ (k * g₀) : ESub p h3 r) = (ψ g₀ : ESub p h3 r) := by
                  rw [map_mul, MonoidHom.mem_ker.mp hk, one_mul]
                change sliceValueHabE h3 eD hr hq W hpr1_n f xs.1.1 (ιT t * ιS xs.1.2) *
                  (ψ (k * g₀) : ESub p h3 r) = 1
                rw [hk1, congrArg Subtype.val hg₀, mul_inv_cancel]⟩
              left_inv := fun ⟨g, _⟩ => Subtype.ext (inv_mul_cancel_right g g₀)
              right_inv := fun ⟨k, _⟩ => Subtype.ext (mul_inv_cancel_right k g₀) }
        rw [hbij, ← hpE_card, mul_comm,
          ← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv]
        exact (Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker).symm
      let pairs := {p : Z0 × V //
        sliceValueHabE h3 eD hr hq W hpr1_n f p.1.1.1 (ιT t * ιS (p.1.1.2 * sh p.2)) = 1}
      have hLHS : Nat.card pairs * Nat.card (pESub p h3 r) = Nat.card Z0 * Nat.card V := by
        let e1 : pairs ≃ (xs : Z0) × {g : V //
            sliceValueHabE h3 eD hr hq W hpr1_n f xs.1.1 (ιT t * ιS (xs.1.2 * sh g)) = 1} :=
          { toFun := fun ⟨⟨xs, g⟩, h⟩ => ⟨xs, ⟨g, h⟩⟩
            invFun := fun ⟨xs, ⟨g, h⟩⟩ => ⟨⟨xs, g⟩, h⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [Nat.card_congr e1, Nat.card_sigma, Finset.sum_mul]
        simp_rw [hfib_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          ← Nat.card_eq_fintype_card]
      have hRHS : Nat.card pairs = Nat.card Z1 * Nat.card V := by
        have hmemZ0 : ∀ (xs : Z1) (g : V),
            espaceMk p h3 r (sliceValueHabE h3 eD hr hq W hpr1_n f xs.1.1
              (ιT t * ιS (xs.1.2 * (sh g)⁻¹))) = 0 := fun xs g => by
          have hsh_inv : (sh g)⁻¹ = sh g⁻¹ := by
            funext i; dsimp only [sh, Pi.inv_apply]; split_ifs
            · exact Subtype.ext (by simp [inv_pow])
            · simp
          rw [hsh_inv, hval_sh xs.1 g⁻¹, xs.2, one_mul]
          exact (ModPVec.mk_eq_zero_iff p _).mpr ⟨_, rfl⟩
        let e2 : pairs ≃ Z1 × V :=
          { toFun := fun ⟨⟨xs, g⟩, h⟩ => (⟨(xs.1.1, xs.1.2 * sh g), h⟩, g)
            invFun := fun ⟨xs, g⟩ =>
              ⟨⟨⟨(xs.1.1, xs.1.2 * (sh g)⁻¹), hmemZ0 xs g⟩, g⟩, by
                simpa [mul_assoc] using xs.2⟩
            left_inv := fun ⟨⟨⟨⟨x, s⟩, _⟩, g⟩, _⟩ =>
              Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl (by simp [mul_assoc]))) rfl)
            right_inv := fun ⟨⟨⟨x, s⟩, _⟩, g⟩ =>
              Prod.ext (Subtype.ext (Prod.ext rfl (by simp [mul_assoc]))) rfl }
        rw [Nat.card_congr e2, Nat.card_prod]
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.card_pos (α := V))
      rw [← hLHS, hRHS]
      exact le_of_eq (by ring)
    have hmul_pE : p ^ (tI p h3 r + 2 * deltaI p h3 r) * Nat.card (pESub p h3 r) =
        Nat.card (pRW p h3 r) * p ^ (deltaI p h3 r + 2) := by
      have h1 := card_pESub_mul h3 eD r
      have hpow_eq : p ^ (tI p h3 r + 2 * deltaI p h3 r) =
          p ^ (tI p h3 r + deltaI p h3 r) * p ^ deltaI p h3 r := by
        rw [← pow_add]; congr 1; omega
      calc p ^ (tI p h3 r + 2 * deltaI p h3 r) * Nat.card (pESub p h3 r)
          = (Nat.card (pESub p h3 r) * p ^ (tI p h3 r + deltaI p h3 r)) * p ^ deltaI p h3 r := by
              rw [hpow_eq]; ring
        _ = (Nat.card (pRW p h3 r) * p ^ 2) * p ^ deltaI p h3 r := by rw [h1]
        _ = Nat.card (pRW p h3 r) * p ^ (deltaI p h3 r + 2) := by
              rw [pow_add]; ring
    calc Nat.card (X × (Fin mW → SV))
        ≤ p ^ (tI p h3 r + 2 * deltaI p h3 r) *
            (Nat.card (pESub p h3 r) * Nat.card {xs : X × (Fin mW → SV) //
              sliceValueHabE h3 eD hr hq W hpr1_n f xs.1 (ιT t * ιS xs.2) = 1}) :=
          hwarn_pE.trans (Nat.mul_le_mul_left _ hfill)
      _ = (p ^ (tI p h3 r + 2 * deltaI p h3 r) * Nat.card (pESub p h3 r)) *
            Nat.card {xs : X × (Fin mW → SV) //
              sliceValueHabE h3 eD hr hq W hpr1_n f xs.1 (ιT t * ιS xs.2) = 1} := by ring
      _ = _ := by rw [hmul_pE]
  have hsum_good : Nat.card {t : Fin mW → TV // GoodTuple t} * Nat.card (X × (Fin mW → SV)) ≤
      Nat.card (pRW p h3 r) * p ^ (deltaI p h3 r + 2) *
        Nat.card {w : (Fin mW → TV) × (X × (Fin mW → SV)) //
          sliceValueHabE h3 eD hr hq W hpr1_n f (Φ w).1 (Φ w).2 = 1} := by
    let eAll : {w : (Fin mW → TV) × (X × (Fin mW → SV)) //
          sliceValueHabE h3 eD hr hq W hpr1_n f (Φ w).1 (Φ w).2 = 1} ≃
        (t : Fin mW → TV) × {xs : X × (Fin mW → SV) //
          sliceValueHabE h3 eD hr hq W hpr1_n f xs.1 (ιT t * ιS xs.2) = 1} :=
      { toFun := fun ⟨⟨t, xs⟩, h⟩ => ⟨t, ⟨xs, h⟩⟩
        invFun := fun ⟨t, ⟨xs, h⟩⟩ => ⟨⟨t, xs⟩, h⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Nat.card_congr eAll, Nat.card_sigma, Finset.mul_sum]
    calc Nat.card {t : Fin mW → TV // GoodTuple t} * Nat.card (X × (Fin mW → SV))
        = ∑ _t ∈ Finset.univ.filter GoodTuple, Nat.card (X × (Fin mW → SV)) := by
            rw [Finset.sum_const, smul_eq_mul, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      _ ≤ ∑ t ∈ Finset.univ.filter GoodTuple,
            Nat.card (pRW p h3 r) * p ^ (deltaI p h3 r + 2) *
              Nat.card {xs : X × (Fin mW → SV) //
                sliceValueHabE h3 eD hr hq W hpr1_n f xs.1 (ιT t * ιS xs.2) = 1} :=
          Finset.sum_le_sum fun t ht => hfibre t (Finset.mem_filter.mp ht).2
      _ ≤ ∑ t : Fin mW → TV,
            Nat.card (pRW p h3 r) * p ^ (deltaI p h3 r + 2) *
              Nat.card {xs : X × (Fin mW → SV) //
                sliceValueHabE h3 eD hr hq W hpr1_n f xs.1 (ιT t * ιS xs.2) = 1} :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  calc Nat.card ((Fin mW → TV) × (X × (Fin mW → SV))) * Nat.card {t : T₀ // GoodT t}
      = (Nat.card (Fin mW → TV) * Nat.card {t : T₀ // GoodT t}) *
          Nat.card (X × (Fin mW → SV)) := by rw [Nat.card_prod]; ring
    _ = Nat.card T₀ * (Nat.card {t : Fin mW → TV // GoodTuple t} *
          Nat.card (X × (Fin mW → SV))) := by rw [hgood_tuple]; ring
    _ ≤ Nat.card T₀ * (Nat.card (pRW p h3 r) * p ^ (deltaI p h3 r + 2) *
          Nat.card {w : (Fin mW → TV) × (X × (Fin mW → SV)) //
            sliceValueHabE h3 eD hr hq W hpr1_n f (Φ w).1 (Φ w).2 = 1}) :=
        Nat.mul_le_mul_left _ hsum_good
    _ = _ := by ring

/-! ### 4. Density bounds on `T₀` for `w₊ = 1` and `w₊ = 2` (`s = 3` and `s ≥ 4`) -/

/-- Pullback of a predicate cardinality along a surjective linear map. -/
private theorem card_pullback_linear_surj {K U V : Type*} [Field K]
    [AddCommGroup U] [Module K U] [Finite U] [AddCommGroup V] [Module K V] [Finite V]
    (f : U →ₗ[K] V) (hf : Function.Surjective f) (P : V → Prop) :
    Nat.card U * Nat.card {v : V // P v} = Nat.card V * Nat.card {u : U // P (f u)} := by
  classical
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  have hF : ∀ v : V, Nat.card {u : U // f u = v} = Nat.card (LinearMap.ker f) := fun v => by
    obtain ⟨u₀, hu₀⟩ := hf v
    refine Nat.card_congr
      { toFun := fun ⟨u, hu⟩ => ⟨u - u₀, LinearMap.mem_ker.mpr (by rw [map_sub, hu, hu₀, sub_self])⟩
        invFun := fun ⟨k, hk⟩ => ⟨k + u₀, by rw [map_add, LinearMap.mem_ker.mp hk, zero_add, hu₀]⟩
        left_inv := fun ⟨u, _⟩ => Subtype.ext (sub_add_cancel u u₀)
        right_inv := fun ⟨k, _⟩ => Subtype.ext (add_sub_cancel_right k u₀) }
  have hU : Nat.card U = Nat.card V * Nat.card (LinearMap.ker f) := by
    let e : U ≃ (v : V) × {u : U // f u = v} :=
      { toFun := fun u => ⟨f u, ⟨u, rfl⟩⟩, invFun := fun p => p.2.1,
        left_inv := fun _ => rfl, right_inv := fun ⟨_, ⟨_, h⟩⟩ => by subst h; rfl }
    rw [Nat.card_congr e, Nat.card_sigma]
    simp_rw [hF, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  have hP : Nat.card {u : U // P (f u)} = Nat.card {v : V // P v} * Nat.card (LinearMap.ker f) := by
    let e : {u : U // P (f u)} ≃ (v : {v : V // P v}) × {u : U // f u = v.1} :=
      { toFun := fun ⟨u, hu⟩ => ⟨⟨f u, hu⟩, ⟨u, rfl⟩⟩
        invFun := fun ⟨⟨_, hv⟩, ⟨u, hu⟩⟩ => ⟨u, hu.symm ▸ hv⟩
        left_inv := fun _ => rfl, right_inv := fun ⟨⟨_, _⟩, ⟨_, rfl⟩⟩ => rfl }
    rw [Nat.card_congr e, Nat.card_sigma]
    simp_rw [hF, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  rw [hU, hP]; ring

/-- **Existence of a surjective slice for a spanning bilinear map `B : U →ₗ V →ₗ 𝔽_p²` with
`2 ≤ dim (V ⧸ RadR B)` (Lemma 24.2a core, all `p ≥ 2`).** -/
private theorem exists_surj_of_bilin_to_prod {p : ℕ} [Fact p.Prime] {U V : Type*}
    [AddCommGroup U] [Module (ZMod p) U] [Finite U]
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    (B : U →ₗ[ZMod p] V →ₗ[ZMod p] (ZMod p × ZMod p))
    (hspan : Submodule.span (ZMod p) {w : ZMod p × ZMod p | ∃ u v, B u v = w} = ⊤)
    (hb : 2 ≤ Module.finrank (ZMod p) (V ⧸ (⨅ u : U, LinearMap.ker (B u)))) :
    ∃ u : U, Function.Surjective (B u) := by
  let B₁ : U →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p :=
    (LinearMap.llcomp (ZMod p) V (ZMod p × ZMod p) (ZMod p) (LinearMap.fst _ _ _)).comp B
  let B₂ : U →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p :=
    (LinearMap.llcomp (ZMod p) V (ZMod p × ZMod p) (ZMod p) (LinearMap.snd _ _ _)).comp B
  have hsurj_of_det : ∀ (u : U) (s₁ s₂ : V),
      B₁ u s₁ * B₂ u s₂ - B₁ u s₂ * B₂ u s₁ ≠ 0 → Function.Surjective (B u) := by
    intro u s₁ s₂ hdet ⟨x, y⟩
    let d := B₁ u s₁ * B₂ u s₂ - B₁ u s₂ * B₂ u s₁
    let a := (x * B₂ u s₂ - y * B₁ u s₂) * d⁻¹
    let b := (B₁ u s₁ * y - B₂ u s₁ * x) * d⁻¹
    refine ⟨a • s₁ + b • s₂, ?_⟩
    ext
    · simp only [map_add, map_smul, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      change a * B₁ u s₁ + b * B₁ u s₂ = x
      dsimp only [a, b]
      have hnum : (x * B₂ u s₂ - y * B₁ u s₂) * B₁ u s₁ +
          (B₁ u s₁ * y - B₂ u s₁ * x) * B₁ u s₂ = x * d := by dsimp only [d]; ring
      calc (x * B₂ u s₂ - y * B₁ u s₂) * d⁻¹ * B₁ u s₁ +
            (B₁ u s₁ * y - B₂ u s₁ * x) * d⁻¹ * B₁ u s₂
          = ((x * B₂ u s₂ - y * B₁ u s₂) * B₁ u s₁ +
              (B₁ u s₁ * y - B₂ u s₁ * x) * B₁ u s₂) * d⁻¹ := by ring
        _ = x * d * d⁻¹ := by rw [hnum]
        _ = x := mul_inv_cancel_right₀ hdet x
    · simp only [map_add, map_smul, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      change a * B₂ u s₁ + b * B₂ u s₂ = y
      dsimp only [a, b]
      have hnum : (x * B₂ u s₂ - y * B₁ u s₂) * B₂ u s₁ +
          (B₁ u s₁ * y - B₂ u s₁ * x) * B₂ u s₂ = y * d := by dsimp only [d]; ring
      calc (x * B₂ u s₂ - y * B₁ u s₂) * d⁻¹ * B₂ u s₁ +
            (B₁ u s₁ * y - B₂ u s₁ * x) * d⁻¹ * B₂ u s₂
          = ((x * B₂ u s₂ - y * B₁ u s₂) * B₂ u s₁ +
              (B₁ u s₁ * y - B₂ u s₁ * x) * B₂ u s₂) * d⁻¹ := by ring
        _ = y * d * d⁻¹ := by rw [hnum]
        _ = y := mul_inv_cancel_right₀ hdet y
  have hB1_ne : B₁ ≠ 0 := by
    intro h0
    have hle : Submodule.span (ZMod p) {w : ZMod p × ZMod p | ∃ u v, B u v = w} ≤
        LinearMap.ker (LinearMap.fst (ZMod p) (ZMod p) (ZMod p)) := by
      rw [Submodule.span_le]
      rintro _ ⟨u, v, rfl⟩
      exact LinearMap.mem_ker.mpr (by have := congrArg (fun f => f u v) h0; exact this)
    rw [hspan] at hle
    have h10 : ((1 : ZMod p), (0 : ZMod p)) ∈
        LinearMap.ker (LinearMap.fst (ZMod p) (ZMod p) (ZMod p)) := hle trivial
    exact one_ne_zero (LinearMap.mem_ker.mp h10)
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : U, B₁ t₁ ≠ 0 := by
    by_contra hall; push Not at hall; exact hB1_ne (LinearMap.ext hall)
  by_cases hs1 : Function.Surjective (B t₁)
  · exact ⟨t₁, hs1⟩
  have hdep1 : ∃ c : ZMod p, B₂ t₁ = c • B₁ t₁ := by
    have hker_ne : ∃ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 ∧ χ.comp (B t₁) = 0 := by
      have hlt : LinearMap.range (B t₁) < ⊤ :=
        lt_top_iff_ne_top.mpr fun h => hs1 (LinearMap.range_eq_top.mp h)
      obtain ⟨U', hU'⟩ := Submodule.exists_isCompl (LinearMap.range (B t₁))
      have hU'_ne : U' ≠ ⊥ := fun h => by
        have htop : LinearMap.range (B t₁) = ⊤ := by
          rw [← sup_bot_eq (LinearMap.range (B t₁)), ← h]
          exact hU'.codisjoint.eq_top
        exact hlt.ne htop
      obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU'_ne
      let bU := Module.finBasis (ZMod p) U'
      have hw_ne : ∃ i, bU.repr ⟨w, hw⟩ i ≠ 0 := by
        by_contra hall; push Not at hall
        apply hw0
        have h0 : (⟨w, hw⟩ : U') = 0 := bU.repr.injective (Finsupp.ext fun i => by simp [hall i])
        exact congrArg Subtype.val h0
      obtain ⟨i₀, hi₀⟩ := hw_ne
      let χ := (bU.coord i₀).comp
        (Submodule.projectionOnto U' (LinearMap.range (B t₁)) hU'.symm)
      refine ⟨χ, fun h => hi₀ (by
        have h0 := LinearMap.congr_fun h w
        change bU.repr (Submodule.projectionOnto U' (LinearMap.range (B t₁)) hU'.symm w) i₀ = 0
          at h0
        rw [Submodule.projectionOnto_apply_left hU'.symm ⟨w, hw⟩] at h0
        exact h0), LinearMap.ext fun v => by
        change bU.coord i₀
          (Submodule.projectionOnto U' (LinearMap.range (B t₁)) hU'.symm (B t₁ v)) = 0
        rw [Submodule.projectionOnto_apply_right hU'.symm ⟨B t₁ v, LinearMap.mem_range_self _ v⟩,
          map_zero]⟩
    obtain ⟨χ, hχ, hχ0⟩ := hker_ne
    have hχ2 : χ (0, 1) ≠ 0 := by
      intro h0
      have hχ1 : χ (1, 0) ≠ 0 := by
        intro h1; apply hχ; refine LinearMap.ext fun ⟨x, y⟩ => ?_
        have hxy : (x, y) = x • ((1 : ZMod p), 0) + y • (0, (1 : ZMod p)) := by ext <;> simp
        rw [hxy, map_add, map_smul, map_smul, h1, h0, smul_zero, smul_zero, add_zero]; rfl
      apply ht₁; refine LinearMap.ext fun v => ?_
      have hv := LinearMap.congr_fun hχ0 v
      have hxy : B t₁ v = B₁ t₁ v • ((1 : ZMod p), 0) + B₂ t₁ v • (0, (1 : ZMod p)) := by
        ext <;> simp [B₁, B₂]
      rw [LinearMap.comp_apply, hxy, map_add, map_smul, map_smul, h0, smul_zero, add_zero,
        smul_eq_mul] at hv
      exact (mul_eq_zero.mp hv).resolve_right hχ1
    refine ⟨-(χ (1, 0) * (χ (0, 1))⁻¹), LinearMap.ext fun v => ?_⟩
    have hv := LinearMap.congr_fun hχ0 v
    have hxy : B t₁ v = B₁ t₁ v • ((1 : ZMod p), 0) + B₂ t₁ v • (0, (1 : ZMod p)) := by
      ext <;> simp [B₁, B₂]
    rw [LinearMap.comp_apply, hxy, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hv
    have hsolve : B₂ t₁ v * χ (0, 1) = -(B₁ t₁ v * χ (1, 0)) := eq_neg_of_add_eq_zero_right hv
    have hmul : B₂ t₁ v * χ (0, 1) = (-(χ (1, 0) * (χ (0, 1))⁻¹) * B₁ t₁ v) * χ (0, 1) := by
      rw [hsolve]; field_simp [hχ2]
    exact mul_right_cancel₀ hχ2 hmul
  obtain ⟨c0, hc0⟩ := hdep1
  let B₂' : U →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p := B₂ - c0 • B₁
  have hB2'_t1 : B₂' t₁ = 0 := by simp [B₂', hc0]
  have hdet_eq : ∀ (u : U) (s₁ s₂ : V),
      B₁ u s₁ * B₂' u s₂ - B₁ u s₂ * B₂' u s₁ = B₁ u s₁ * B₂ u s₂ - B₁ u s₂ * B₂ u s₁ := by
    intro u s₁ s₂; simp only [B₂', LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; ring
  have hB2'_ne : B₂' ≠ 0 := by
    intro h0
    let χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p :=
      LinearMap.snd (ZMod p) (ZMod p) (ZMod p) - c0 • LinearMap.fst (ZMod p) (ZMod p) (ZMod p)
    have hle : Submodule.span (ZMod p) {w : ZMod p × ZMod p | ∃ u v, B u v = w} ≤
        LinearMap.ker χ := by
      rw [Submodule.span_le]
      rintro _ ⟨u, v, rfl⟩
      exact LinearMap.mem_ker.mpr (congrArg (fun f => f u v) h0)
    rw [hspan] at hle
    have h01 : ((0 : ZMod p), (1 : ZMod p)) ∈ LinearMap.ker χ := hle trivial
    have h1 : (1 : ZMod p) - c0 * 0 = 0 := LinearMap.mem_ker.mp h01
    simp at h1
  by_cases hall_dep : ∃ t₂ : U, ∀ μ : ZMod p, B₂' t₂ ≠ μ • B₁ t₁
  · obtain ⟨t₂, ht₂⟩ := hall_dep
    have hnot_ker : ¬ (LinearMap.ker (B₁ t₁) ≤ LinearMap.ker (B₂' t₂)) := by
      intro hle
      obtain ⟨s, hs⟩ : ∃ s : V, B₁ t₁ s ≠ 0 := by
        by_contra h; push Not at h; exact ht₁ (LinearMap.ext h)
      let μ := B₂' t₂ s * (B₁ t₁ s)⁻¹
      apply ht₂ μ
      refine LinearMap.ext fun v => ?_
      have hv_ker : v - (B₁ t₁ v * (B₁ t₁ s)⁻¹) • s ∈ LinearMap.ker (B₁ t₁) := by
        rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hs,
          mul_one, sub_self]
      have h2 := LinearMap.mem_ker.mp (hle hv_ker)
      rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h2
      rw [h2]; change _ = μ * B₁ t₁ v; dsimp only [μ]; ring
    have hnot_ker' : ¬ (LinearMap.ker (B₂' t₂) ≤ LinearMap.ker (B₁ t₁)) := by
      intro hle
      have h2ne : B₂' t₂ ≠ 0 := fun h => ht₂ 0 (by simp [h])
      obtain ⟨s, hs⟩ : ∃ s : V, B₂' t₂ s ≠ 0 := by
        by_contra h; push Not at h; exact h2ne (LinearMap.ext h)
      let ν := B₁ t₁ s * (B₂' t₂ s)⁻¹
      have hν : ν ≠ 0 := by
        intro h0
        have h1 : B₁ t₁ s = 0 := (mul_eq_zero.mp h0).resolve_right (inv_ne_zero hs)
        apply ht₁; refine LinearMap.ext fun v => ?_
        have hv : v - (B₂' t₂ v * (B₂' t₂ s)⁻¹) • s ∈ LinearMap.ker (B₂' t₂) := by
          rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hs,
            mul_one, sub_self]
        have h' := LinearMap.mem_ker.mp (hle hv)
        rw [map_sub, map_smul, h1, smul_zero, sub_zero] at h'; exact h'
      apply ht₂ ν⁻¹
      refine LinearMap.ext fun v => ?_
      have hv : v - (B₂' t₂ v * (B₂' t₂ s)⁻¹) • s ∈ LinearMap.ker (B₂' t₂) := by
        rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hs,
          mul_one, sub_self]
      have h' := LinearMap.mem_ker.mp (hle hv)
      rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h'
      have h1s : B₁ t₁ s ≠ 0 := fun h0 => hν (by simp [ν, h0])
      change B₂' t₂ v = ν⁻¹ * B₁ t₁ v
      rw [h']; dsimp only [ν]; field_simp [h1s, hs]
    obtain ⟨s₂, hs₂_1, hs₂_2⟩ := Set.not_subset.mp hnot_ker
    obtain ⟨s₁, hs₁_2, hs₁_1⟩ := Set.not_subset.mp hnot_ker'
    have h11 : B₁ t₁ s₁ ≠ 0 := hs₁_1
    have h21 : B₂' t₂ s₁ = 0 := hs₁_2
    have h22 : B₂' t₂ s₂ ≠ 0 := hs₂_2
    let x₁ : ZMod p := (1 - B₁ t₂ s₁) * (B₁ t₁ s₁)⁻¹
    refine ⟨x₁ • t₁ + t₂, hsurj_of_det _ s₁ s₂ ?_⟩
    rw [← hdet_eq]
    have hA : B₁ (x₁ • t₁ + t₂) s₁ = 1 := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, x₁]
      field_simp [h11]; ring
    have hC : B₂' (x₁ • t₁ + t₂) s₁ = 0 := by simp [hB2'_t1, h21]
    have hD : B₂' (x₁ • t₁ + t₂) s₂ = B₂' t₂ s₂ := by simp [hB2'_t1]
    rw [hA, hC, hD, one_mul, mul_zero, sub_zero]
    exact h22
  · push Not at hall_dep
    choose lam hlam using hall_dep
    obtain ⟨t₂', ht₂'⟩ : ∃ t₂' : U, B₂' t₂' ≠ 0 := by
      by_contra h; push Not at h; exact hB2'_ne (LinearMap.ext h)
    have hlam2 : lam t₂' ≠ 0 := fun h => ht₂' (by rw [hlam t₂', h, zero_smul])
    let t₂ := (lam t₂')⁻¹ • t₂'
    have hB2'_t2 : B₂' t₂ = B₁ t₁ := by
      simp only [t₂, map_smul, hlam t₂', smul_smul, inv_mul_cancel₀ hlam2, one_smul]
    -- `ker (B₁ t₁)` has codim 1, while `RadR` has codim ≥ 2, so `ker (B₁ t₁) ⊄ RadR`.
    have hnot_le : ¬ (LinearMap.ker (B₁ t₁) ≤ ⨅ u : U, LinearMap.ker (B u)) := by
      intro hle
      have h1 : Module.finrank (ZMod p) (V ⧸ (⨅ u : U, LinearMap.ker (B u))) ≤
          Module.finrank (ZMod p) (V ⧸ LinearMap.ker (B₁ t₁)) := by
        have ha := Submodule.finrank_quotient_add_finrank (LinearMap.ker (B₁ t₁))
        have hb' := Submodule.finrank_quotient_add_finrank (⨅ u : U, LinearMap.ker (B u))
        have hc := Submodule.finrank_mono hle
        omega
      have h2 : Module.finrank (ZMod p) (V ⧸ LinearMap.ker (B₁ t₁)) ≤ 1 := by
        rw [LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange (B₁ t₁))]
        exact (Submodule.finrank_le _).trans (by simp)
      omega
    obtain ⟨s₀, hs₀_ker, hs₀_not⟩ := Set.not_subset.mp hnot_le
    change s₀ ∉ (⨅ u : U, LinearMap.ker (B u)) at hs₀_not
    rw [Submodule.mem_iInf] at hs₀_not
    push Not at hs₀_not
    obtain ⟨t₃, ht₃⟩ := hs₀_not
    have hB2'_t3_s0 : B₂' t₃ s₀ = 0 := by
      rw [hlam t₃, LinearMap.smul_apply, LinearMap.mem_ker.mp hs₀_ker, smul_zero]
    have hB1_t3_s0 : B₁ t₃ s₀ ≠ 0 := by
      intro h1
      apply ht₃
      refine LinearMap.mem_ker.mpr (Prod.ext h1 ?_)
      have h2 : B₂ t₃ s₀ - c0 * B₁ t₃ s₀ = 0 := hB2'_t3_s0
      rw [h1, mul_zero, sub_zero] at h2; exact h2
    obtain ⟨s₁, hs₁⟩ : ∃ s₁ : V, B₁ t₁ s₁ ≠ 0 := by
      by_contra h; push Not at h; exact ht₁ (LinearMap.ext h)
    have hB2'_t2_s0 : B₂' t₂ s₀ = 0 := by
      rw [hB2'_t2]; exact LinearMap.mem_ker.mp hs₀_ker
    by_cases hc : B₁ t₂ s₀ ≠ 0
    · refine ⟨t₂, hsurj_of_det t₂ s₁ s₀ ?_⟩
      rw [← hdet_eq, hB2'_t2_s0, mul_zero, zero_sub, hB2'_t2]
      exact neg_ne_zero.mpr (mul_ne_zero hc hs₁)
    · push Not at hc
      let x : ZMod p := 1 - lam t₃
      refine ⟨x • t₂ + t₃, hsurj_of_det _ s₁ s₀ ?_⟩
      rw [← hdet_eq]
      have h1 : B₂' (x • t₂ + t₃) s₀ = 0 := by simp [hB2'_t2_s0, hB2'_t3_s0]
      have h2 : B₂' (x • t₂ + t₃) s₁ = B₁ t₁ s₁ := by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          hB2'_t2, hlam t₃, smul_eq_mul, x]
        ring
      have h3' : B₁ (x • t₂ + t₃) s₀ = B₁ t₃ s₀ := by simp [hc]
      rw [h1, h2, h3', mul_zero, zero_sub]
      exact neg_ne_zero.mpr (mul_ne_zero hB1_t3_s0 hs₁)

/-- **Density `|U| ≤ p ^ 2 * #{u ∈ U | B u surjective}`** for any `B : U →ₗ V →ₗ P` (`dim P = 2`)
spanning `P` with `2 ≤ dim (V ⧸ RadR B)`, via `card_zeros_system_ne_ge` (all `p ≥ 2`). -/
private theorem card_surj_of_bilin_dim2 {p : ℕ} [Fact p.Prime] {U V P : Type*}
    [AddCommGroup U] [Module (ZMod p) U] [Finite U]
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup P] [Module (ZMod p) P] [Finite P]
    (B : U →ₗ[ZMod p] V →ₗ[ZMod p] P) (hP : Module.finrank (ZMod p) P = 2)
    (hspan : Submodule.span (ZMod p) {w : P | ∃ u v, B u v = w} = ⊤)
    (hb : 2 ≤ Module.finrank (ZMod p) (V ⧸ (⨅ u : U, LinearMap.ker (B u)))) :
    Nat.card U ≤ p ^ 2 * Nat.card {u : U // Function.Surjective (B u)} := by
  classical
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  let bP := (Module.finBasis (ZMod p) P).reindex (finCongr hP)
  let eP : P ≃ₗ[ZMod p] (ZMod p × ZMod p) :=
    { toFun := fun w => (bP.coord 0 w, bP.coord 1 w)
      invFun := fun xy => xy.1 • bP 0 + xy.2 • bP 1
      left_inv := fun w => by
        have h := bP.sum_repr w
        rw [Fin.sum_univ_two] at h
        exact h
      right_inv := fun ⟨x, y⟩ => by ext <;> simp
      map_add' := fun _ _ => by ext <;> simp
      map_smul' := fun _ _ => by ext <;> simp }
  let B' : U →ₗ[ZMod p] V →ₗ[ZMod p] (ZMod p × ZMod p) :=
    (LinearMap.llcomp (ZMod p) V P (ZMod p × ZMod p) eP.toLinearMap).comp B
  have hspan' : Submodule.span (ZMod p) {w : ZMod p × ZMod p | ∃ u v, B' u v = w} = ⊤ := by
    rw [eq_top_iff]; intro w _
    have hm : eP.symm w ∈ Submodule.span (ZMod p) {x : P | ∃ u v, B u v = x} := by
      rw [hspan]; trivial
    have hmap : eP (eP.symm w) ∈ (Submodule.span (ZMod p) {x : P | ∃ u v, B u v = x}).map
        eP.toLinearMap := Submodule.mem_map_of_mem hm
    rw [eP.apply_symm_apply, Submodule.map_span] at hmap
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨_, ⟨u, v, rfl⟩, rfl⟩
    exact ⟨u, v, rfl⟩
  have hker_eq : (⨅ u : U, LinearMap.ker (B' u)) = (⨅ u : U, LinearMap.ker (B u)) := by
    congr 1; funext u; ext v; simp [B']
  obtain ⟨u₀, hu₀⟩ := exists_surj_of_bilin_to_prod B' hspan' (hker_eq.symm ▸ hb)
  obtain ⟨s₁, hs₁⟩ := hu₀ (1, 0)
  obtain ⟨s₂, hs₂⟩ := hu₀ (0, 1)
  let c11 : Multiplicative U →* Multiplicative (ZMod p) :=
    MonoidHom.mk' (fun u => ofAdd (B' (toAdd u) s₁).1) fun x y => by
      simp only [toAdd_mul, map_add, LinearMap.add_apply, Prod.fst_add, ofAdd_add]
  let c12 : Multiplicative U →* Multiplicative (ZMod p) :=
    MonoidHom.mk' (fun u => ofAdd (B' (toAdd u) s₂).1) fun x y => by
      simp only [toAdd_mul, map_add, LinearMap.add_apply, Prod.fst_add, ofAdd_add]
  let c21 : Multiplicative U →* Multiplicative (ZMod p) :=
    MonoidHom.mk' (fun u => ofAdd (B' (toAdd u) s₁).2) fun x y => by
      simp only [toAdd_mul, map_add, LinearMap.add_apply, Prod.snd_add, ofAdd_add]
  let c22 : Multiplicative U →* Multiplicative (ZMod p) :=
    MonoidHom.mk' (fun u => ofAdd (B' (toAdd u) s₂).2) fun x y => by
      simp only [toAdd_mul, map_add, LinearMap.add_apply, Prod.snd_add, ofAdd_add]
  let detFn : Multiplicative U → ZMod p := fun u =>
    toAdd (c11 u) * toAdd (c22 u) + (-1 : ZMod p) * (toAdd (c12 u) * toAdd (c21 u))
  have hdet_poly : IsPolyMap p 2 detFn :=
    ((IsPolyMap.hom c11).mul (IsPolyMap.hom c22)).add
      (((IsPolyMap.const (-1 : ZMod p)).mul
        ((IsPolyMap.hom c12).mul (IsPolyMap.hom c21))).mono (by norm_num))
  have hdet_u0 : detFn (ofAdd u₀) ≠ 0 := by
    change (B' u₀ s₁).1 * (B' u₀ s₂).2 + (-1 : ZMod p) * ((B' u₀ s₂).1 * (B' u₀ s₁).2) ≠ 0
    rw [hs₁, hs₂]; norm_num
  have hU_pg : IsPGroup p (Multiplicative U) := by
    rw [IsPGroup.iff_card]
    refine ⟨Module.finrank (ZMod p) U, ?_⟩
    rw [Nat.card_congr toAdd, Module.natCard_eq_pow_finrank (K := ZMod p) (V := U), Nat.card_zmod]
  have hp2 : 2 ≤ 2 * (p - 1) := by have := (Fact.out : p.Prime).two_le; omega
  have hsupp := card_zeros_system_ne_ge (ι := Empty) hU_pg
    (f := fun e : Empty => Empty.elim e) (k := fun e : Empty => Empty.elim e)
    (fun e => Empty.elim e) hdet_poly hp2 (ofAdd u₀) (fun e => Empty.elim e) hdet_u0
  rw [Fintype.sum_empty, add_zero] at hsupp
  have himp : ∀ u : U, detFn (ofAdd u) ≠ 0 → Function.Surjective (B u) := by
    intro u hdet w
    have hdet' : (B' u s₁).1 * (B' u s₂).2 - (B' u s₂).1 * (B' u s₁).2 ≠ 0 := by
      have : (B' u s₁).1 * (B' u s₂).2 + (-1 : ZMod p) * ((B' u s₂).1 * (B' u s₁).2) =
          (B' u s₁).1 * (B' u s₂).2 - (B' u s₂).1 * (B' u s₁).2 := by ring
      exact this ▸ hdet
    let d := (B' u s₁).1 * (B' u s₂).2 - (B' u s₂).1 * (B' u s₁).2
    let x := (eP w).1; let y := (eP w).2
    let a := (x * (B' u s₂).2 - y * (B' u s₂).1) * d⁻¹
    let b := ((B' u s₁).1 * y - (B' u s₁).2 * x) * d⁻¹
    refine ⟨a • s₁ + b • s₂, eP.injective ?_⟩
    change B' u (a • s₁ + b • s₂) = eP w
    ext
    · simp only [map_add, map_smul, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      change a * (B' u s₁).1 + b * (B' u s₂).1 = x
      dsimp only [a, b]
      have hnum : (x * (B' u s₂).2 - y * (B' u s₂).1) * (B' u s₁).1 +
          ((B' u s₁).1 * y - (B' u s₁).2 * x) * (B' u s₂).1 = x * d := by dsimp only [d]; ring
      calc (x * (B' u s₂).2 - y * (B' u s₂).1) * d⁻¹ * (B' u s₁).1 +
            ((B' u s₁).1 * y - (B' u s₁).2 * x) * d⁻¹ * (B' u s₂).1
          = ((x * (B' u s₂).2 - y * (B' u s₂).1) * (B' u s₁).1 +
              ((B' u s₁).1 * y - (B' u s₁).2 * x) * (B' u s₂).1) * d⁻¹ := by ring
        _ = x * d * d⁻¹ := by rw [hnum]
        _ = x := mul_inv_cancel_right₀ hdet' x
    · simp only [map_add, map_smul, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      change a * (B' u s₁).2 + b * (B' u s₂).2 = y
      dsimp only [a, b]
      have hnum : (x * (B' u s₂).2 - y * (B' u s₂).1) * (B' u s₁).2 +
          ((B' u s₁).1 * y - (B' u s₁).2 * x) * (B' u s₂).2 = y * d := by dsimp only [d]; ring
      calc (x * (B' u s₂).2 - y * (B' u s₂).1) * d⁻¹ * (B' u s₁).2 +
            ((B' u s₁).1 * y - (B' u s₁).2 * x) * d⁻¹ * (B' u s₂).2
          = ((x * (B' u s₂).2 - y * (B' u s₂).1) * (B' u s₁).2 +
              ((B' u s₁).1 * y - (B' u s₁).2 * x) * (B' u s₂).2) * d⁻¹ := by ring
        _ = y * d * d⁻¹ := by rw [hnum]
        _ = y := mul_inv_cancel_right₀ hdet' y
  rw [← Nat.card_congr toAdd]
  refine hsupp.trans (Nat.mul_le_mul_left _ ?_)
  refine Nat.card_le_card_of_injective (fun z => ⟨toAdd z.1, himp (toAdd z.1) z.2.2⟩) ?_
  intro a b hab
  simp only [Subtype.mk.injEq] at hab
  exact Subtype.ext (toAdd.injective hab)

/-! ### 5. Corollary 24.2a: complete closure of `w₁ = 2` (divisible `x`-row) -/

/-- `tI r ≤ finrank W1Space`: `w ↦ w ^ (p ^ r)` induces a surjection `W₁ →ₗ P`. -/
theorem tI_le_finrank_W1Space {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) :
    tI p h3 r ≤ Module.finrank (ZMod p) (W1Space p h3) := by
  let := derivedThirdQuotCommGroup h3
  let φ : W1Space p h3 →ₗ[ZMod p] Pspace p h3 r := ModPVec.liftLinear (pspaceMkHom p h3 r)
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨w, rfl⟩ := ModPVec.mk_surjective p (M := pRW p h3 r) y
    obtain ⟨x, hx⟩ := w.2
    refine ⟨ModPVec.mk p x, ?_⟩
    change ModPVec.mk p ((powMonoidHom (p ^ r)).rangeRestrict x) = ModPVec.mk p w
    congr 1; exact Subtype.ext hx
  have htop : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker φ)
  have h2 := LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange φ)
  rw [htop, finrank_top] at h2
  change Module.finrank (ZMod p) (Pspace p h3 r) ≤ _
  omega

/-- `finrank W1Space ≤ mI r` for `r ≥ 1` (`W[p] ≤ W[pʳ]`). -/
theorem finrank_W1Space_le_mI_of_pos {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    {r : ℕ} (hr : 1 ≤ r) :
    Module.finrank (ZMod p) (W1Space p h3) ≤ mI p h3 r := by
  let := derivedThirdQuotCommGroup h3
  have hp := (Fact.out : p.Prime).one_lt
  have hle : (powMonoidHom p : (commutator G ⧸ derivedThirdLayer G) →* _).ker ≤ torsW p h3 r := by
    intro w hw
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    have hwp : w ^ p = 1 := MonoidHom.mem_ker.mp hw
    change w ^ (p ^ (k + 1)) = 1
    rw [pow_succ', pow_mul, hwp, one_pow]
  have hcard : p ^ Module.finrank (ZMod p) (W1Space p h3) ≤ p ^ mI p h3 r := by
    rw [← ModPVec.card_eq_pow_finrank, ModPVec.card_eq_card_ker, ← card_torsW p hP h3 r]
    exact Subgroup.card_le_of_le hle
  exact (Nat.pow_le_pow_iff_right hp).mp hcard

/-- **Corollary 24.2a (divisible `x`-row):** for `w₁ = 2`, `w_eff ≥ 2`, `w₊ ≥ 1`, and divisible
`x`-row, every intermediate word satisfies `FibreBoundWF` at all primes `p ≥ 2` and all `(m, s)`. -/
theorem fibreBoundWF_interm_w1_two_div {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag)
    (hweff : 2 ≤ weff (p := p) h3 eD) (hq_pos : 0 < q)
    {r : ℕ} (hr : 1 ≤ r) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u)
    (he : diag ⟨0, hq_pos⟩ = ((p ^ r : ℕ) : ℤ) * u)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i)
    (ht_pos : 1 ≤ tI p h3 r)
    (hw1 : Module.finrank (ZMod p) (W1Space p h3) = 2) :
    FibreBoundWF G h3 W := by
  classical
  have hp : p.Prime := Fact.out
  have hm2 : 2 ≤ mI p h3 r := hw1 ▸ finrank_W1Space_le_mI_of_pos hP h3 hr
  have ht_le : tI p h3 r ≤ 2 := hw1 ▸ tI_le_finrank_W1Space h3 r
  have hδ : deltaI p h3 r ≤ 2 := deltaI_le_two h3 eD r
  have hchoose := tI_le_choose p h3 r
  obtain ⟨T₀, S₀, hcompl, hT, hS⟩ := exists_full_bilinear_2split_of_w1_two h3 eD hweff hw1
  let mkGood : (T S : Submodule (ZMod p) (V1Space p G)) → T → Prop := fun _ S t =>
    ∀ w : Pspace p h3 r, ∃ s : S,
      betaPlus p h3 r (v1ToLspace p G r t.1) (v1ToLspace p G r s.1) = w
  -- From a bilinear 2-split and `(p - 1) * |T| ≤ p * |Good|`, conclude `FibreBoundWF`.
  have close_of_p_sub_one : ∀ (T S : Submodule (ZMod p) (V1Space p G)),
      IsCompl T S →
      (∀ a ∈ T, ∀ b ∈ T, beta1Lin (p := p) h3 a b = 0) →
      (∀ a ∈ S, ∀ b ∈ S, beta1Lin (p := p) h3 a b = 0) →
      4 ≤ mI p h3 r + sI p G r →
      (p - 1) * Nat.card T ≤ p * Nat.card {t : T // mkGood T S t} →
      FibreBoundWF G h3 W := by
    intro T S hC hTT hSS hms hrat
    have hcost := cost_bilinear_2split_div hP h3 eD hsmith hq_pos hr hu he hpr1_n hdiv
      T S hC hTT hSS
    have hinj : Nat.card {z : HSub p G r × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1} ≤
        Nat.card {z : G × (Fin mW → G) // W.eval h3 z.1 z.2 = 1} :=
      Nat.card_le_card_of_injective (fun z => ⟨((z.1.1 : G), z.1.2), z.2⟩) fun a b h => by
        simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
        exact Subtype.ext (Prod.ext (Subtype.ext h.1) h.2)
    have hpow : p * p ^ (deltaI p h3 r + 2) ≤ (p - 1) * p ^ (mI p h3 r + sI p G r + 2) := by
      have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
      have h1 : p * p ^ (deltaI p h3 r + 2) ≤ p ^ 5 := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right hp.pos (by omega)
      have h2 : p ^ 5 ≤ (p - 1) * p ^ (mI p h3 r + sI p G r + 2) := by
        calc p ^ 5 ≤ 1 * p ^ (mI p h3 r + sI p G r + 2) := by
              rw [one_mul]; exact Nat.pow_le_pow_right hp.pos (by omega)
          _ ≤ (p - 1) * p ^ (mI p h3 r + sI p G r + 2) := Nat.mul_le_mul_right _ hp1
      exact h1.trans h2
    have hpos : 0 < p * Nat.card T * Nat.card (pRW p h3 r) * p ^ (deltaI p h3 r + 2) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp.pos Nat.card_pos) Nat.card_pos)
        (pow_pos hp.pos _)
    unfold FibreBoundWF
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc p * Nat.card T * Nat.card (pRW p h3 r) * p ^ (deltaI p h3 r + 2) * Nat.card G ^ mW
        = Nat.card T * Nat.card (pRW p h3 r) * (p * p ^ (deltaI p h3 r + 2)) *
            Nat.card G ^ mW := by ring
      _ ≤ Nat.card T * Nat.card (pRW p h3 r) * ((p - 1) * p ^ (mI p h3 r + sI p G r + 2)) *
            Nat.card G ^ mW :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
      _ = ((p - 1) * Nat.card T) * (Nat.card G ^ mW * Nat.card (HSub p G r)) := by
          rw [card_HSub hP h3 eD r]; ring
      _ ≤ (p * Nat.card {t : T // mkGood T S t}) * (Nat.card G ^ mW * Nat.card (HSub p G r)) :=
          Nat.mul_le_mul_right _ hrat
      _ = p * (Nat.card G ^ mW * Nat.card (HSub p G r) * Nat.card {t : T // mkGood T S t}) := by
          ring
      _ ≤ p * (Nat.card T * Nat.card (pRW p h3 r) * p ^ (deltaI p h3 r + 2) *
            Nat.card {z : HSub p G r × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1}) :=
          Nat.mul_le_mul_left _ hcost
      _ ≤ p * (Nat.card T * Nat.card (pRW p h3 r) * p ^ (deltaI p h3 r + 2) *
            Nat.card {z : G × (Fin mW → G) // W.eval h3 z.1 z.2 = 1}) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hinj)
      _ = _ := by ring
  let πL := v1ToLspace p G r
  let LT : Submodule (ZMod p) (Lspace p G r) := T₀.map πL
  let LS : Submodule (ZMod p) (Lspace p G r) := S₀.map πL
  have hsup : LT ⊔ LS = ⊤ := by
    rw [← Submodule.map_sup, hcompl.codisjoint.eq_top, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (v1ToLspace_surjective p G r)
  have hLT_iso : ∀ a ∈ LT, ∀ b ∈ LT, betaPlus p h3 r a b = 0 := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact betaPlus_eq_zero_of_beta1Lin_eq_zero h3 eD hr a b (hT a ha b hb)
  have hLS_iso : ∀ a ∈ LS, ∀ b ∈ LS, betaPlus p h3 r a b = 0 := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact betaPlus_eq_zero_of_beta1Lin_eq_zero h3 eD hr a b (hS a ha b hb)
  have hB_span : ∀ (A B : Submodule (ZMod p) (Lspace p G r)),
      A ⊔ B = ⊤ → (∀ a ∈ A, ∀ a' ∈ A, betaPlus p h3 r a a' = 0) →
      (∀ b ∈ B, ∀ b' ∈ B, betaPlus p h3 r b b' = 0) →
      Submodule.span (ZMod p) {w : Pspace p h3 r | ∃ a : A, ∃ b : B,
        betaPlus p h3 r a.1 b.1 = w} = ⊤ := by
    intro A B hAB hAA hBB
    rw [eq_top_iff]; intro w _
    have hw : w ∈ Submodule.span (ZMod p)
        {x : Pspace p h3 r | ∃ u v : Lspace p G r, betaPlus p h3 r u v = x} := by
      rw [betaPlus_span_eq_top]; trivial
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun _ _ _ _ => Submodule.add_mem _) (fun c _ _ => Submodule.smul_mem _ c) hw
    rintro _ ⟨u, v, rfl⟩
    have hu : u ∈ A ⊔ B := hAB.symm ▸ trivial
    have hv : v ∈ A ⊔ B := hAB.symm ▸ trivial
    obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := Submodule.mem_sup.mp hv
    have hskew : betaPlus p h3 r b₁ a₂ = -betaPlus p h3 r a₂ b₁ := by
      have h0 := betaPlus_self p h3 r (b₁ + a₂)
      rw [map_add (betaPlus p h3 r), LinearMap.add_apply, map_add, map_add, betaPlus_self,
        betaPlus_self, zero_add, add_zero] at h0
      exact eq_neg_of_add_eq_zero_left h0
    rw [map_add (betaPlus p h3 r), LinearMap.add_apply, map_add, map_add, hAA a₁ ha₁ a₂ ha₂,
      hBB b₁ hb₁ b₂ hb₂, zero_add, add_zero, hskew]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨⟨a₁, ha₁⟩, ⟨b₂, hb₂⟩, rfl⟩)
      (Submodule.neg_mem _ (Submodule.subset_span ⟨⟨a₂, ha₂⟩, ⟨b₁, hb₁⟩, rfl⟩))
  have ht_cases : tI p h3 r = 1 ∨ tI p h3 r = 2 := by omega
  rcases ht_cases with ht1 | ht2
  · have hs2 : 2 ≤ sI p G r := by
      by_contra hlt; push Not at hlt
      have : sI p G r * (sI p G r - 1) / 2 = 0 := by
        interval_cases (sI p G r) <;> norm_num
      omega
    let K : Submodule (ZMod p) T₀ :=
      { carrier := {t : T₀ | ∀ s : S₀, betaPlus p h3 r (πL t.1) (πL s.1) = 0}
        add_mem' := fun h1 h2 s => by
          rw [Submodule.coe_add, map_add, map_add, LinearMap.add_apply, h1 s, h2 s, add_zero]
        zero_mem' := fun s => by simp
        smul_mem' := fun c _ h s => by
          rw [SetLike.val_smul, map_smul, map_smul, LinearMap.smul_apply, h s, smul_zero] }
    have hK_ne : K ≠ ⊤ := by
      intro htop
      have hsp := hB_span LT LS hsup hLT_iso hLS_iso
      have hbot : Submodule.span (ZMod p)
          {w : Pspace p h3 r | ∃ a : LT, ∃ b : LS, betaPlus p h3 r a.1 b.1 = w} = ⊥ := by
        rw [Submodule.span_eq_bot]
        rintro _ ⟨⟨_, ⟨a, ha, rfl⟩⟩, ⟨_, ⟨b, hb, rfl⟩⟩, rfl⟩
        have haK : (⟨a, ha⟩ : T₀) ∈ K := htop.symm ▸ trivial
        exact haK ⟨b, hb⟩
      rw [hbot] at hsp
      have hdim0 : tI p h3 r = 0 := by
        unfold tI; rw [← finrank_top (R := ZMod p), ← hsp, finrank_bot]
      omega
    have hK_lt : Module.finrank (ZMod p) K + 1 ≤ Module.finrank (ZMod p) T₀ := by
      have h := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hK_ne)
      rw [finrank_top] at h; omega
    have hK_card : p * Nat.card K ≤ Nat.card T₀ := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := K),
        Module.natCard_eq_pow_finrank (K := ZMod p) (V := T₀), Nat.card_zmod, ← pow_succ']
      exact Nat.pow_le_pow_right hp.pos (by omega)
    have hcompl_good : ∀ t : T₀, t ∉ K → mkGood T₀ S₀ t := by
      intro t ht w
      have hex : ∃ s : S₀, betaPlus p h3 r (πL t.1) (πL s.1) ≠ 0 := by
        by_contra hall; push Not at hall; exact ht hall
      obtain ⟨s, hs⟩ := hex
      let b1 := (Module.finBasis (ZMod p) (Pspace p h3 r)).reindex (finCongr ht1)
      have hc_ne : b1.repr (betaPlus p h3 r (πL t.1) (πL s.1)) 0 ≠ 0 := fun h0 => hs (by
        apply b1.repr.injective; exact Finsupp.ext fun i => by fin_cases i; simpa using h0)
      let c := b1.repr w 0 * (b1.repr (betaPlus p h3 r (πL t.1) (πL s.1)) 0)⁻¹
      refine ⟨c • s, ?_⟩
      change betaPlus p h3 r (πL t.1) (πL (c • s.1)) = w
      rw [map_smul, map_smul]
      apply b1.repr.injective; exact Finsupp.ext fun i => by
        fin_cases i
        simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, c]
        exact inv_mul_cancel_right₀ hc_ne (b1.repr w 0)
    have hrat : (p - 1) * Nat.card T₀ ≤ p * Nat.card {t : T₀ // mkGood T₀ S₀ t} := by
      have hnotK : Nat.card T₀ = Nat.card K + Nat.card {t : T₀ // t ∉ K} := by
        have := Fintype.ofFinite T₀
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          Fintype.card_subtype_compl]
        exact (Nat.add_sub_cancel' (Fintype.card_subtype_le _)).symm
      have hle_good : Nat.card {t : T₀ // t ∉ K} ≤ Nat.card {t : T₀ // mkGood T₀ S₀ t} :=
        Nat.card_le_card_of_injective (fun x => ⟨x.1, hcompl_good x.1 x.2⟩)
          fun _ _ h => by simp only [Subtype.mk.injEq] at h; exact Subtype.ext h
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
      nlinarith
    exact close_of_p_sub_one T₀ S₀ hcompl hT hS (by omega) hrat
  · have hs3 : 3 ≤ sI p G r := by
      by_contra hlt; push Not at hlt
      have : sI p G r * (sI p G r - 1) / 2 ≤ 1 := by
        interval_cases (sI p G r) <;> norm_num
      omega
    by_cases hs_eq3 : sI p G r = 3
    · have hprop : ∀ A : Submodule (ZMod p) (Lspace p G r),
          (∀ a ∈ A, ∀ b ∈ A, betaPlus p h3 r a b = 0) → A ≠ ⊤ := by
        intro A hA htop
        have hsp := betaPlus_span_eq_top p h3 r
        have hbot : Submodule.span (ZMod p)
            {w : Pspace p h3 r | ∃ u v, betaPlus p h3 r u v = w} = ⊥ := by
          rw [Submodule.span_eq_bot]
          rintro _ ⟨u, v, rfl⟩
          exact hA u (htop.symm ▸ trivial) v (htop.symm ▸ trivial)
        rw [hbot] at hsp
        have hdim0 : tI p h3 r = 0 := by
          unfold tI; rw [← finrank_top (R := ZMod p), ← hsp, finrank_bot]
        omega
      have hLT_le : Module.finrank (ZMod p) LT ≤ 2 := by
        have h := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr (hprop LT hLT_iso))
        rw [finrank_top] at h; change Module.finrank (ZMod p) LT < sI p G r at h; omega
      have hLS_le : Module.finrank (ZMod p) LS ≤ 2 := by
        have h := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr (hprop LS hLS_iso))
        rw [finrank_top] at h; change Module.finrank (ZMod p) LS < sI p G r at h; omega
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq LT LS
      rw [hsup, finrank_top] at hadd
      change sI p G r + _ = _ at hadd
      have hor : Module.finrank (ZMod p) LS = 2 ∨ Module.finrank (ZMod p) LT = 2 := by omega
      have handle_s3 : ∀ (T S : Submodule (ZMod p) (V1Space p G)),
          IsCompl T S →
          (∀ a ∈ T, ∀ b ∈ T, beta1Lin (p := p) h3 a b = 0) →
          (∀ a ∈ S, ∀ b ∈ S, beta1Lin (p := p) h3 a b = 0) →
          Module.finrank (ZMod p) (S.map πL) = 2 →
          FibreBoundWF G h3 W := by
        intro T S hC hTT hSS hdimS
        let L_S := S.map πL
        let L_T := T.map πL
        have hdimS' : Module.finrank (ZMod p) L_S = 2 := hdimS
        have hsup' : L_T ⊔ L_S = ⊤ := by
          rw [← Submodule.map_sup, hC.codisjoint.eq_top, Submodule.map_top]
          exact LinearMap.range_eq_top.mpr (v1ToLspace_surjective p G r)
        have hS_iso : ∀ a ∈ L_S, ∀ b ∈ L_S, betaPlus p h3 r a b = 0 := by
          rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
          exact betaPlus_eq_zero_of_beta1Lin_eq_zero h3 eD hr a b (hSS a ha b hb)
        let K := L_S.comap (πL.comp T.subtype)
        have hK_ne : K ≠ ⊤ := by
          intro htop
          have hle : L_T ≤ L_S := by
            rintro _ ⟨t, ht, rfl⟩
            have hm : (⟨t, ht⟩ : T) ∈ K := by rw [htop]; trivial
            exact hm
          have hEq : L_S = ⊤ := by rw [← sup_eq_right.mpr hle, hsup']
          have h3' : Module.finrank (ZMod p) L_S = 3 := by
            rw [hEq, finrank_top]; exact hs_eq3
          omega
        have hK_card : p * Nat.card K ≤ Nat.card T := by
          have h := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hK_ne)
          rw [finrank_top] at h
          rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := K),
            Module.natCard_eq_pow_finrank (K := ZMod p) (V := T), Nat.card_zmod, ← pow_succ']
          exact Nat.pow_le_pow_right hp.pos (by omega)
        have hgood : ∀ t : T, t ∉ K → mkGood T S t := by
          intro t ht
          have ht_notS : πL t.1 ∉ L_S := ht
          have hspanL : (ZMod p ∙ πL t.1) ⊔ L_S = ⊤ := by
            have hlt : L_S < (ZMod p ∙ πL t.1) ⊔ L_S :=
              lt_of_le_of_ne le_sup_right fun h =>
                ht_notS (h ▸ Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
            have hgt := Submodule.finrank_lt_finrank_of_lt hlt
            refine Submodule.eq_top_of_finrank_eq ?_
            have hle := Submodule.finrank_le ((ZMod p ∙ πL t.1) ⊔ L_S)
            change Module.finrank (ZMod p) _ ≤ sI p G r at hle
            change Module.finrank (ZMod p) _ = sI p G r
            omega
          have hrange : LinearMap.range ((betaPlus p h3 r (πL t.1)).comp L_S.subtype) = ⊤ := by
            rw [eq_top_iff]; intro w _
            have hw : w ∈ Submodule.span (ZMod p)
                {x : Pspace p h3 r | ∃ u v, betaPlus p h3 r u v = x} := by
              rw [betaPlus_span_eq_top]; trivial
            refine Submodule.span_induction ?_ (Submodule.zero_mem _)
              (fun _ _ _ _ => Submodule.add_mem _) (fun c _ _ => Submodule.smul_mem _ c) hw
            rintro _ ⟨u, v, rfl⟩
            have huM : u ∈ (ZMod p ∙ πL t.1) ⊔ L_S := by rw [hspanL]; trivial
            have hvM : v ∈ (ZMod p ∙ πL t.1) ⊔ L_S := by rw [hspanL]; trivial
            obtain ⟨_, hu1, s₁, hs₁, rfl⟩ := Submodule.mem_sup.mp huM
            obtain ⟨_, hv1, s₂, hs₂, rfl⟩ := Submodule.mem_sup.mp hvM
            obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hu1
            obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hv1
            have hskew : betaPlus p h3 r s₁ (c₂ • πL t.1) =
                -(c₂ • betaPlus p h3 r (πL t.1) s₁) := by
              rw [map_smul]
              have h0 := betaPlus_self p h3 r (s₁ + πL t.1)
              rw [map_add (betaPlus p h3 r), LinearMap.add_apply, map_add, map_add, betaPlus_self,
                betaPlus_self, zero_add, add_zero] at h0
              rw [eq_neg_of_add_eq_zero_left h0, smul_neg]
            rw [map_add (betaPlus p h3 r), LinearMap.add_apply, map_add, map_add,
              map_smul (betaPlus p h3 r), LinearMap.smul_apply,
              map_smul, betaPlus_self, smul_zero, smul_zero, zero_add, hS_iso s₁ hs₁ s₂ hs₂,
              add_zero, hskew]
            refine Submodule.add_mem _ ?_ (Submodule.neg_mem _ ?_)
            · exact ⟨c₁ • ⟨s₂, hs₂⟩, by simp [map_smul]⟩
            · exact ⟨c₂ • ⟨s₁, hs₁⟩, by simp [map_smul]⟩
          intro w
          obtain ⟨⟨_, ⟨s, hs, rfl⟩⟩, hw⟩ := (LinearMap.range_eq_top.mp hrange) w
          exact ⟨⟨s, hs⟩, hw⟩
        have hrat : (p - 1) * Nat.card T ≤ p * Nat.card {t : T // mkGood T S t} := by
          have hnotK : Nat.card T = Nat.card K + Nat.card {t : T // t ∉ K} := by
            have := Fintype.ofFinite T
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
              Fintype.card_subtype_compl]
            exact (Nat.add_sub_cancel' (Fintype.card_subtype_le _)).symm
          have hle_good : Nat.card {t : T // t ∉ K} ≤ Nat.card {t : T // mkGood T S t} :=
            Nat.card_le_card_of_injective (fun x => ⟨x.1, hgood x.1 x.2⟩)
              fun _ _ h => by simp only [Subtype.mk.injEq] at h; exact Subtype.ext h
          have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
          nlinarith
        exact close_of_p_sub_one T S hC hTT hSS (by omega) hrat
      rcases hor with hS2 | hT2
      · exact handle_s3 T₀ S₀ hcompl hT hS hS2
      · exact handle_s3 S₀ T₀ hcompl.symm hS hT hT2
    · -- Subcase 2b: `4 ≤ sI` (`6 ≤ mI + sI`). Swap `(T₀, S₀)` if needed so `2 ≤ dim (L_S ⧸ RadR)`.
      have hs4 : 4 ≤ sI p G r := by omega
      let B0 : LT →ₗ[ZMod p] LS →ₗ[ZMod p] Pspace p h3 r :=
        { toFun := fun a => (betaPlus p h3 r a.1).comp LS.subtype
          map_add' := fun _ _ => LinearMap.ext fun _ => by simp
          map_smul' := fun _ _ => LinearMap.ext fun _ => by simp }
      let RadL := ⨅ b : LS, LinearMap.ker (B0.flip b)
      let RadR := ⨅ a : LT, LinearMap.ker (B0 a)
      have hdim_or : 2 ≤ Module.finrank (ZMod p) (LS ⧸ RadR) ∨
          2 ≤ Module.finrank (ZMod p) (LT ⧸ RadL) := by
        by_contra hboth; push Not at hboth
        have hle1 : ∀ (U : Submodule (ZMod p) (Lspace p G r))
            (R : Submodule (ZMod p) U),
            Module.finrank (ZMod p) (U ⧸ R) ≤ 1 →
            ∃ u₀ : U, ∀ u : U, ∃ c : ZMod p, u - c • u₀ ∈ R := by
          intro U R hR
          by_cases h0 : Module.finrank (ZMod p) (U ⧸ R) = 0
          · refine ⟨0, fun u => ?_⟩
            have hq : (Submodule.Quotient.mk u : U ⧸ R) = 0 := by
              have hsub : Subsingleton (U ⧸ R) := Module.finrank_zero_iff.mp h0
              exact Subsingleton.elim _ _
            exact ⟨0, by simpa using (Submodule.Quotient.mk_eq_zero R).mp hq⟩
          · have h1 : Module.finrank (ZMod p) (U ⧸ R) = 1 := by omega
            let b := (Module.finBasis (ZMod p) (U ⧸ R)).reindex (finCongr h1)
            obtain ⟨u₀, hu₀⟩ := Submodule.Quotient.mk_surjective R (b 0)
            refine ⟨u₀, fun u => ⟨b.repr (Submodule.Quotient.mk u) 0, ?_⟩⟩
            rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub,
              Submodule.Quotient.mk_smul, hu₀, sub_eq_zero]
            have hrepr := b.sum_repr (Submodule.Quotient.mk u)
            rw [Fin.sum_univ_one] at hrepr
            exact hrepr.symm
        obtain ⟨a₀, ha₀⟩ := hle1 LT RadL (by omega)
        obtain ⟨b₀, hb₀⟩ := hle1 LS RadR (by omega)
        have hle_span : Submodule.span (ZMod p)
            {w : Pspace p h3 r | ∃ a : LT, ∃ b : LS, betaPlus p h3 r a.1 b.1 = w} ≤
            ZMod p ∙ betaPlus p h3 r a₀.1 b₀.1 := by
          rw [Submodule.span_le]
          rintro _ ⟨a, b, rfl⟩
          obtain ⟨c, hc⟩ := ha₀ a
          obtain ⟨d, hd⟩ := hb₀ b
          have h1 : B0 (a - c • a₀) b = 0 := (Submodule.mem_iInf _).mp hc b
          have h2 : B0 a₀ (b - d • b₀) = 0 := (Submodule.mem_iInf _).mp hd a₀
          have heq : betaPlus p h3 r a.1 b.1 = (c * d) • betaPlus p h3 r a₀.1 b₀.1 := by
            have h1' : B0 a b = c • B0 a₀ b :=
              sub_eq_zero.mp (by simpa [map_sub, map_smul] using h1)
            have h2' : B0 a₀ b = d • B0 a₀ b₀ :=
              sub_eq_zero.mp (by simpa [map_sub, map_smul] using h2)
            change B0 a b = (c * d) • B0 a₀ b₀
            rw [h1', h2', smul_smul]
          rw [heq]
          exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
        rw [hB_span LT LS hsup hLT_iso hLS_iso, top_le_iff] at hle_span
        have hdim_le : tI p h3 r ≤ 1 := by
          unfold tI; rw [← finrank_top (R := ZMod p), ← hle_span]
          exact (finrank_span_le_card _).trans (by simp)
        omega
      have handle_s4 : ∀ (T S : Submodule (ZMod p) (V1Space p G)),
          IsCompl T S →
          (∀ a ∈ T, ∀ b ∈ T, beta1Lin (p := p) h3 a b = 0) →
          (∀ a ∈ S, ∀ b ∈ S, beta1Lin (p := p) h3 a b = 0) →
          2 ≤ Module.finrank (ZMod p)
            ((S.map πL) ⧸ (⨅ a : T.map πL,
              LinearMap.ker ((betaPlus p h3 r a.1).comp (S.map πL).subtype))) →
          FibreBoundWF G h3 W := by
        intro T S hC hTT hSS hdimR
        let L_T := T.map πL
        let L_S := S.map πL
        have hsup' : L_T ⊔ L_S = ⊤ := by
          rw [← Submodule.map_sup, hC.codisjoint.eq_top, Submodule.map_top]
          exact LinearMap.range_eq_top.mpr (v1ToLspace_surjective p G r)
        have hT_iso : ∀ a ∈ L_T, ∀ b ∈ L_T, betaPlus p h3 r a b = 0 := by
          rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
          exact betaPlus_eq_zero_of_beta1Lin_eq_zero h3 eD hr a b (hTT a ha b hb)
        have hS_iso : ∀ a ∈ L_S, ∀ b ∈ L_S, betaPlus p h3 r a b = 0 := by
          rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
          exact betaPlus_eq_zero_of_beta1Lin_eq_zero h3 eD hr a b (hSS a ha b hb)
        let B : L_T →ₗ[ZMod p] L_S →ₗ[ZMod p] Pspace p h3 r :=
          { toFun := fun a => (betaPlus p h3 r a.1).comp L_S.subtype
            map_add' := fun _ _ => LinearMap.ext fun _ => by simp
            map_smul' := fun _ _ => LinearMap.ext fun _ => by simp }
        have hdens_L : Nat.card L_T ≤ p ^ 2 * Nat.card {a : L_T // Function.Surjective (B a)} :=
          card_surj_of_bilin_dim2 B ht2 (hB_span L_T L_S hsup' hT_iso hS_iso) hdimR
        let qT : T →ₗ[ZMod p] L_T := (πL.comp T.subtype).codRestrict L_T fun t =>
          Submodule.mem_map_of_mem t.2
        have hqT_surj : Function.Surjective qT := by
          rintro ⟨_, ⟨t, ht, rfl⟩⟩; exact ⟨⟨t, ht⟩, rfl⟩
        have hpullT := card_pullback_linear_surj qT hqT_surj
          (fun a : L_T => Function.Surjective (B a))
        have hgood_eq : Nat.card {t : T // Function.Surjective (B (qT t))} =
            Nat.card {t : T // mkGood T S t} := Nat.card_congr (Equiv.subtypeEquivRight fun t =>
          ⟨fun hs w => by
              obtain ⟨⟨_, ⟨s, hs', rfl⟩⟩, hw⟩ := hs w; exact ⟨⟨s, hs'⟩, hw⟩,
           fun hs w => by
              obtain ⟨⟨s, hs'⟩, hw⟩ := hs w; exact ⟨⟨πL s, Submodule.mem_map_of_mem hs'⟩, hw⟩⟩)
        have hdens_T : Nat.card T ≤ p ^ 2 * Nat.card {t : T // mkGood T S t} := by
          rw [← hgood_eq]
          refine Nat.le_of_mul_le_mul_left ?_ (Nat.card_pos (α := L_T))
          calc Nat.card L_T * Nat.card T
              = Nat.card T * Nat.card L_T := mul_comm _ _
            _ ≤ Nat.card T * (p ^ 2 * Nat.card {a : L_T // Function.Surjective (B a)}) :=
                Nat.mul_le_mul_left _ hdens_L
            _ = p ^ 2 * (Nat.card T * Nat.card {a : L_T // Function.Surjective (B a)}) := by ring
            _ = p ^ 2 * (Nat.card L_T * Nat.card {t : T // Function.Surjective (B (qT t))}) := by
                rw [hpullT]
            _ = _ := by ring
        have hcost := cost_bilinear_2split_div hP h3 eD hsmith hq_pos hr hu he hpr1_n hdiv
          T S hC hTT hSS
        refine fibreBoundWF_of_HSub_cost hP h3 eD W r (deltaI p h3 r + 4) (by omega) ?_
        refine Nat.le_of_mul_le_mul_right ?_ (Nat.card_pos (α := T))
        calc Nat.card G ^ mW * Nat.card (HSub p G r) * Nat.card T
            ≤ Nat.card G ^ mW * Nat.card (HSub p G r) *
                (p ^ 2 * Nat.card {t : T // mkGood T S t}) :=
              Nat.mul_le_mul_left _ hdens_T
          _ = p ^ 2 * (Nat.card G ^ mW * Nat.card (HSub p G r) *
                Nat.card {t : T // mkGood T S t}) := by ring
          _ ≤ p ^ 2 * (Nat.card T * Nat.card (pRW p h3 r) * p ^ (deltaI p h3 r + 2) *
                Nat.card {z : HSub p G r × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1}) :=
              Nat.mul_le_mul_left _ hcost
          _ = Nat.card (pRW p h3 r) * p ^ (deltaI p h3 r + 4) *
                Nat.card {z : HSub p G r × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1} *
                Nat.card T := by
              rw [show deltaI p h3 r + 4 = (deltaI p h3 r + 2) + 2 by omega, pow_add]; ring
      rcases hdim_or with hR | hL
      · exact handle_s4 T₀ S₀ hcompl hT hS hR
      · refine handle_s4 S₀ T₀ hcompl.symm hS hT ?_
        have hker_eq : (⨅ b : LS, LinearMap.ker ((betaPlus p h3 r b.1).comp LT.subtype)) =
            RadL := by
          congr 1; funext b; ext a
          simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
            LinearMap.flip_apply, B0, LinearMap.coe_mk, AddHom.coe_mk]
          have hskew : betaPlus p h3 r b.1 a.1 = -betaPlus p h3 r a.1 b.1 := by
            have h0 := betaPlus_self p h3 r (b.1 + a.1)
            rw [map_add (betaPlus p h3 r), LinearMap.add_apply, map_add, map_add, betaPlus_self,
              betaPlus_self, zero_add, add_zero] at h0
            exact eq_neg_of_add_eq_zero_left h0
          rw [hskew, neg_eq_zero]
        exact hker_eq.symm ▸ hL

end AmitClass3Rank2
