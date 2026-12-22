/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.IntermBilinear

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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Branch 3, §26: Common-factor projected pairing and residual `(1, 3, 2)` / `(2, 3, 3)` closures

Formalizes §26.1 (`cost_common_factor_div`, divisible `x`-row) and §26.3's two residual tuples
`(w₊, m, s) = (1, 3, 2)` and `(2, 3, 3)` (all unit `x`-rows for `w₊ ≥ 1` are closed uniformly by
`IntermUnitRow`):

1. `cost_common_factor_div`: if `β₊(u, v) = a(u) • b(v) - a(v) • b(u)` (`a ≠ 0`) and the `x`-row
   is divisible (`∀ i, p ∣ W.b i`), then
   `|G|^mW · |H| · (p - 1) ≤ p · |pʳW| · p ^ (2 δ + 2) · #{W.eval = 1}`.
2. `fibreBoundWF_interm_common_factor_div`: direct closure whenever `5 ≤ mI + sI`.
3. `exists_common_factor_of_dim2`: every alternating pairing on a 2-dim `L` has a common factor.
4. `exists_common_factor_of_dim3`: every alternating pairing `L × L → P` with `dim L = 3` and
   `dim P = 2` has a common factor (3-dim bivector decomposability).
5. `fibreBoundWF_interm_t1_s2_div` and `fibreBoundWF_interm_t2_s3_div`: closures for `(1, 3, 2)`
   and `(2, 3, 3)` (any `m ≥ 3`, divisible `x`-row).
-/

public section

namespace AmitClass3Rank2

open Multiplicative
open scoped commutatorElement

/-! ### 1. Section 26.1: Common-factor projected pairing (divisible `x`-row) -/

private theorem modPVec_mk_prod' {p : ℕ} {M ι : Type*} [CommGroup M] (s : Finset ι) (g : ι → M) :
    ModPVec.mk p (∏ i ∈ s, g i) = ∑ i ∈ s, ModPVec.mk p (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ModPVec.mk_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ModPVec.mk_mul, ih]

/-- If `β₊(x, y) = a(x) • b(y) - a(y) • b(x)` with `a ≠ 0`, then `b` maps `ker a` onto `P`. -/
theorem common_factor_surj_ker {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ)
    (a : Lspace p G r →ₗ[ZMod p] ZMod p) (ha : a ≠ 0)
    (b : Lspace p G r →ₗ[ZMod p] Pspace p h3 r)
    (hβ : ∀ x y : Lspace p G r, betaPlus p h3 r x y = a x • b y - a y • b x) :
    ∀ w : Pspace p h3 r, ∃ s : Lspace p G r, a s = 0 ∧ b s = w := by
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : Lspace p G r, a e₀ ≠ 0 := by
    by_contra h; push Not at h; exact ha (LinearMap.ext h)
  let e := (a e₀)⁻¹ • e₀
  have hae : a e = 1 := by simp [e, inv_mul_cancel₀ he₀]
  have hrange : LinearMap.range (b.comp (LinearMap.ker a).subtype) = ⊤ := by
    rw [eq_top_iff]; intro w _
    have hw : w ∈ Submodule.span (ZMod p)
        {z : Pspace p h3 r | ∃ x y, betaPlus p h3 r x y = z} := by
      rw [betaPlus_span_eq_top]; trivial
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun _ _ _ _ => Submodule.add_mem _) (fun c _ _ => Submodule.smul_mem _ c) hw
    rintro _ ⟨x, y, rfl⟩
    have hx' : x - a x • e ∈ LinearMap.ker a := by
      rw [LinearMap.mem_ker, map_sub, map_smul, hae, smul_eq_mul, mul_one, sub_self]
    have hy' : y - a y • e ∈ LinearMap.ker a := by
      rw [LinearMap.mem_ker, map_sub, map_smul, hae, smul_eq_mul, mul_one, sub_self]
    have heq : betaPlus p h3 r x y =
        a x • b (y - a y • e) - a y • b (x - a x • e) := by
      simp only [hβ, map_sub, map_smul, smul_sub, smul_smul,
        show a x * a y = a y * a x from mul_comm _ _]
      abel
    rw [heq]
    exact Submodule.sub_mem _
      ⟨a x • ⟨y - a y • e, hy'⟩, by simp [map_smul]⟩
      ⟨a y • ⟨x - a x • e, hx'⟩, by simp [map_smul]⟩
  intro w
  obtain ⟨⟨s, hs⟩, hw⟩ := (LinearMap.range_eq_top.mp hrange) w
  exact ⟨s, LinearMap.mem_ker.mp hs, hw⟩

/-- Preimage of `ker a ≤ Lspace` as a subgroup of `V = G ⧸ A`. -/
private def kerASub {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] (r : ℕ)
    (a : Lspace p G r →ₗ[ZMod p] ZMod p) : Subgroup (G ⧸ commutator G) :=
  letI := commutatorQuotientCommGroup G
  { carrier := {v : G ⧸ commutator G | a (lspaceMk p r v) = 0}
    one_mem' := by
      change a (ModPVec.mk p (QuotientGroup.mk' (torsV p G r) (1 : G ⧸ commutator G))) = 0
      rw [map_one, ModPVec.mk_one, map_zero]
    mul_mem' := fun hx hy => by
      change a (ModPVec.mk p (QuotientGroup.mk' (torsV p G r) (_ * _))) = 0
      rw [map_mul, ModPVec.mk_mul, map_add]
      change a (lspaceMk p r _) + a (lspaceMk p r _) = 0
      rw [hx, hy, add_zero]
    inv_mem' := fun hx => by
      change a (ModPVec.mk p (QuotientGroup.mk' (torsV p G r) _⁻¹)) = 0
      rw [map_inv, ModPVec.mk_inv, map_neg]
      change -a (lspaceMk p r _) = 0
      rw [hx, neg_zero] }

/-- **§26.1 Common-factor projected pairing count (divisible `x`-row, `ε = 0`):**
if `β₊(x, y) = a(x) • b(y) - a(y) • b(x)` with `a ≠ 0` and `∀ i, p ∣ W.b i`, then
`|G|^mW · |H| · (p - 1) ≤ p · |pʳW| · p ^ (2 δ + 2) · #{W.eval = 1}`. -/
theorem cost_common_factor_div {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    {r : ℕ} (hr : 1 ≤ r) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u)
    (he : diag ⟨0, hq_pos⟩ = ((p ^ r : ℕ) : ℤ) * u)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i)
    (a : Lspace p G r →ₗ[ZMod p] ZMod p) (ha : a ≠ 0)
    (b : Lspace p G r →ₗ[ZMod p] Pspace p h3 r)
    (hβ : ∀ x y : Lspace p G r, betaPlus p h3 r x y = a x • b y - a y • b x) :
    Nat.card G ^ mW * Nat.card (HSub p G r) * (p - 1) ≤
      p * Nat.card (pRW p h3 r) * p ^ (2 * deltaI p h3 r + 2) *
        Nat.card {z : HSub p G r × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1} := by
  classical
  let := commutatorQuotientCommGroup G
  let := commutatorQuotientCommGroup (HSub p G r)
  let := ESubCommGroup p h3 r
  let := thirdLayerCommGroup h3
  have := Fintype.ofFinite G
  have hp : p.Prime := Fact.out
  let V := G ⧸ commutator G
  let X := Hab p G r
  let f : Fin q → ℤ := fun k => diag k / ((p ^ r : ℕ) : ℤ)
  have hpr_diag : ∀ k : Fin q, ((p ^ r : ℕ) : ℤ) ∣ diag k := fun k =>
    dvd_diag_of_smith hsmith hq_pos ⟨u, he⟩ k
  have hf : ∀ k, diag k = ((p ^ r : ℕ) : ℤ) * f k :=
    fun k => (Int.mul_ediv_cancel' (hpr_diag k)).symm
  have hf0 : f ⟨0, hq_pos⟩ = u := by
    have hne : ((p ^ r : ℕ) : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero r hp.ne_zero
    exact mul_left_cancel₀ hne ((hf ⟨0, hq_pos⟩).symm.trans he)
  rw [card_HSub_mul_of_sliceValueHabE h3 eD hr hsmith hpr1_n hf]
  -- Pick `e ∈ Lspace` with `a e = 1` and lift to `e₀ ∈ V`.
  obtain ⟨e', he'⟩ : ∃ e' : Lspace p G r, a e' ≠ 0 := by
    by_contra h; push Not at h; exact ha (LinearMap.ext h)
  let e := (a e')⁻¹ • e'
  have hae : a e = 1 := by simp [e, inv_mul_cancel₀ he']
  obtain ⟨e₀, he₀⟩ := lspaceMk_surjective p (G := G) r e
  let TV : Subgroup V := Subgroup.zpowers e₀
  let SV : Subgroup V := kerASub r a
  let ιT : (Fin mW → TV) →* (Fin mW → V) :=
    { toFun := fun t i => (t i : V), map_one' := funext fun _ => rfl,
      map_mul' := fun _ _ => funext fun _ => rfl }
  let ιS : (Fin mW → SV) →* (Fin mW → V) :=
    { toFun := fun s i => (s i : V), map_one' := funext fun _ => rfl,
      map_mul' := fun _ _ => funext fun _ => rfl }
  let Φ : (Fin mW → TV) × (X × (Fin mW → SV)) →* X × (Fin mW → V) :=
    MonoidHom.prod ((MonoidHom.fst X _).comp (MonoidHom.snd _ _))
      (ιT.comp (MonoidHom.fst _ _) * (ιS.comp (MonoidHom.snd X _)).comp (MonoidHom.snd _ _))
  have hlspace_zpow : ∀ (v : V) (k : ℤ), lspaceMk p r (v ^ k) = k • lspaceMk p r v := fun v k => by
    change ModPVec.mk p (QuotientGroup.mk' (torsV p G r) (v ^ k)) = _
    rw [map_zpow, ModPVec.mk_zpow]; rfl
  have hlspace_mul : ∀ v w : V, lspaceMk p r (v * w) = lspaceMk p r v + lspaceMk p r w :=
    fun v w => by
      change ModPVec.mk p (QuotientGroup.mk' (torsV p G r) (v * w)) = _
      rw [map_mul, ModPVec.mk_mul]; rfl
  have hlspace_inv : ∀ v : V, lspaceMk p r v⁻¹ = -lspaceMk p r v := fun v => by
    change ModPVec.mk p (QuotientGroup.mk' (torsV p G r) v⁻¹) = _
    rw [map_inv, ModPVec.mk_inv]; rfl
  have hΦ : Function.Surjective Φ := by
    rintro ⟨x, v⟩
    have hsplit : ∀ i : Fin mW, ∃ t : TV, ∃ s : SV, (t : V) * (s : V) = v i := fun i => by
      let c : ℕ := (a (lspaceMk p r (v i))).val
      let t' : V := e₀ ^ (c : ℤ)
      have ht' : t' ∈ TV := Subgroup.mem_zpowers_iff.mpr ⟨(c : ℤ), rfl⟩
      have hs' : v i * t'⁻¹ ∈ SV := by
        change a (lspaceMk p r (v i * (e₀ ^ (c : ℤ))⁻¹)) = 0
        rw [hlspace_mul, hlspace_inv, hlspace_zpow, he₀, map_add, map_neg, map_zsmul, hae,
          zsmul_eq_mul, mul_one]
        have hc : ((c : ℤ) : ZMod p) = a (lspaceMk p r (v i)) := by
          simp [c]
        rw [hc, add_neg_cancel]
      exact ⟨⟨t', ht'⟩, ⟨v i * t'⁻¹, hs'⟩, by rw [mul_comm t', inv_mul_cancel_right]⟩
    choose t s hts using hsplit
    exact ⟨(t, (x, s)), Prod.ext rfl (funext hts)⟩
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
    let eEq : {w // sliceValueHabE h3 eD hr hq W hpr1_n f (Φ w).1 (Φ w).2 = 1} ≃
        (z : S) × {w // Φ w = z.1} :=
      { toFun := fun ⟨w, hw⟩ => ⟨⟨Φ w, hw⟩, ⟨w, rfl⟩⟩
        invFun := fun ⟨⟨z, hz⟩, ⟨w, hw⟩⟩ => ⟨w, hw.symm ▸ hz⟩
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, rfl⟩⟩ => rfl }
    rw [Nat.card_congr eEq, Nat.card_sigma]
    simp_rw [hF, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    rfl
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.card_pos (α := Φ.ker))
  rw [show Nat.card (X × (Fin mW → V)) * (p - 1) * Nat.card Φ.ker =
      Nat.card ((Fin mW → TV) × (X × (Fin mW → SV))) * (p - 1) by rw [hdom_cod]; ring]
  rw [show p * Nat.card (pRW p h3 r) * p ^ (2 * deltaI p h3 r + 2) *
        Nat.card {z : X × (Fin mW → V) //
          sliceValueHabE h3 eD hr hq W hpr1_n f z.1 z.2 = 1} * Nat.card Φ.ker =
      p * Nat.card (pRW p h3 r) * p ^ (2 * deltaI p h3 r + 2) *
        Nat.card {w : (Fin mW → TV) × (X × (Fin mW → SV)) //
          sliceValueHabE h3 eD hr hq W hpr1_n f (Φ w).1 (Φ w).2 = 1} by rw [hfib_cod]; ring]
  -- Fraction of `t ∈ TV` with `a (lspaceMk t) ≠ 0` is `(p - 1) / p`.
  let GoodTV : TV → Prop := fun t => a (lspaceMk p r t.1) ≠ 0
  let πa : TV →* Multiplicative (ZMod p) :=
    MonoidHom.mk' (fun t => ofAdd (a (lspaceMk p r t.1))) fun x y => by
      change ofAdd (a (lspaceMk p r (x.1 * y.1))) = _
      rw [hlspace_mul, map_add, ofAdd_add]
  have hπa : Function.Surjective πa := fun y => by
    let c : ℕ := (toAdd y).val
    refine ⟨⟨e₀ ^ (c : ℤ), Subgroup.mem_zpowers_iff.mpr ⟨(c : ℤ), rfl⟩⟩, toAdd.injective ?_⟩
    change a (lspaceMk p r (e₀ ^ (c : ℤ))) = toAdd y
    rw [hlspace_zpow, he₀, map_zsmul, hae, zsmul_eq_mul, mul_one]
    simp [c]
  have hgood_TV : Nat.card TV * (p - 1) = p * Nat.card {t : TV // GoodTV t} := by
    have hTV : Nat.card TV = p * Nat.card πa.ker := by
      have hq' : Nat.card (TV ⧸ πa.ker) = p := by
        rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective πa hπa).toEquiv,
          Nat.card_congr toAdd, Nat.card_zmod]
      calc Nat.card TV = Nat.card (TV ⧸ πa.ker) * Nat.card πa.ker :=
            Subgroup.card_eq_card_quotient_mul_card_subgroup πa.ker
        _ = p * Nat.card πa.ker := by rw [hq']
    have hbad : Nat.card {t : TV // ¬ GoodTV t} = Nat.card πa.ker :=
      Nat.card_congr (Equiv.subtypeEquivRight fun t => by
        simp only [GoodTV, not_not, MonoidHom.mem_ker]
        exact ⟨fun h => toAdd.injective h, fun h => congrArg toAdd h⟩)
    have hsplit_TV : Nat.card TV =
        Nat.card {t : TV // ¬ GoodTV t} + Nat.card {t : TV // GoodTV t} := by
      have := Fintype.ofFinite TV
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_subtype_compl, add_comm]
      exact (Nat.add_sub_cancel' (Fintype.card_subtype_le _)).symm
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
    rw [hbad] at hsplit_TV
    nlinarith
  let GoodTuple : (Fin mW → TV) → Prop := fun t => GoodTV (t ⟨0, by omega⟩)
  have hgood_tuple : Nat.card (Fin mW → TV) * (p - 1) =
      p * Nat.card {t : Fin mW → TV // GoodTuple t} := by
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
    calc Nat.card TV * Nat.card ({i : Fin mW // i ≠ ⟨0, by omega⟩} → TV) * (p - 1)
        = (Nat.card TV * (p - 1)) * Nat.card ({i : Fin mW // i ≠ ⟨0, by omega⟩} → TV) := by ring
      _ = (p * Nat.card {t : TV // GoodTV t}) *
            Nat.card ({i : Fin mW // i ≠ ⟨0, by omega⟩} → TV) := by rw [hgood_TV]
      _ = _ := by ring
  -- Fibre count for each good `t : Fin mW → TV`.
  have hX : IsPGroup p X := (hP.to_subgroup (HSub p G r)).to_quotient _
  have hSV : IsPGroup p (Fin mW → SV) :=
    isPGroup_tuple ((hP.to_quotient (commutator G)).to_subgroup SV)
  have hXS : IsPGroup p (X × (Fin mW → SV)) := isPGroup_prod hX hSV
  obtain ⟨fP, fD, hfP_D, hcoords⟩ := exists_espace_coords h3 eD r
  have hsurj_ker := common_factor_surj_ker h3 r a ha b hβ
  have hpair_TV : ∀ x y : TV, pairPowE p h3 eD hr x.1 y.1 = 1 := fun x y => by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp x.2
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp y.2
    rw [← hm, ← hn, map_zpow (pairPowE p h3 eD hr), MonoidHom.zpow_apply, map_zpow, pairPowE_self,
      one_zpow, one_zpow]
  have htriple_TV : ∀ x y z : TV, tripleV h3 x.1 y.1 z.1 = 1 := fun x y z => by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp x.2
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp y.2
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp z.2
    rw [← hm, ← hn, ← hk, map_zpow (tripleV h3), MonoidHom.zpow_apply, MonoidHom.zpow_apply,
      map_zpow (tripleV h3 e₀), MonoidHom.zpow_apply, map_zpow]
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) e₀
    have h1 : tripleV h3 (QuotientGroup.mk' (commutator G) g)
        (QuotientGroup.mk' (commutator G) g) (QuotientGroup.mk' (commutator G) g) = 1 :=
      Subtype.ext (by change ⁅⁅g, g⁆, g⁆ = 1; simp)
    rw [h1, one_zpow, one_zpow, one_zpow]
  have hfibre : ∀ t : Fin mW → TV, GoodTuple t →
      Nat.card (X × (Fin mW → SV)) ≤
        Nat.card (pRW p h3 r) * p ^ (2 * deltaI p h3 r + 2) *
          Nat.card {xs : X × (Fin mW → SV) //
            sliceValueHabE h3 eD hr hq W hpr1_n f xs.1 (ιT t * ιS xs.2) = 1} := by
    intro t ht
    -- Degree ≤ 1 on `fP i`, degree ≤ 3 on `fD j`.
    have hpair_T : pairPart hq (pairPowE p h3 eD hr) f (ιT t) (ιT t) = 1 := by
      change ∏ k : Fin q,
        pairPowE p h3 eD hr (t ⟨2 * k.val, by omega⟩).1 (t ⟨2 * k.val + 1, by omega⟩).1 ^ f k = 1
      exact Finset.prod_eq_one fun k _ => by rw [hpair_TV, one_zpow]
    have hpair_S_P : ∀ (s : Fin mW → SV) (χ : Espace p h3 r →ₗ[ZMod p] ZMod p),
        (∀ d : DInE p h3 r, χ (espaceMk p h3 r (d : ESub p h3 r)) = 0) →
        χ (espaceMk p h3 r (pairPart hq (pairPowE p h3 eD hr) f (ιS s) (ιS s))) = 0 := by
      intro s χ hχD
      change χ (ModPVec.mk p (∏ k : Fin q, pairPowE p h3 eD hr
        (ιS s ⟨2 * k.val, by omega⟩) (ιS s ⟨2 * k.val + 1, by omega⟩) ^ f k)) = 0
      rw [modPVec_mk_prod', map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [ModPVec.mk_zpow, map_zsmul]
      have hkerP : espaceMk p h3 r (pairPowE p h3 eD hr
          (ιS s ⟨2 * k.val, by omega⟩) (ιS s ⟨2 * k.val + 1, by omega⟩)) ∈
          LinearMap.ker (EspaceToPspace p h3 r) := by
        rw [LinearMap.mem_ker, EspaceToPspace_pairPowE, hβ]
        have h1 : a (lspaceMk p r (ιS s ⟨2 * k.val, by omega⟩)) = 0 :=
          (s ⟨2 * k.val, by omega⟩).2
        have h2 : a (lspaceMk p r (ιS s ⟨2 * k.val + 1, by omega⟩)) = 0 :=
          (s ⟨2 * k.val + 1, by omega⟩).2
        rw [h1, h2, zero_smul, zero_smul, sub_self]
      obtain ⟨d, hd⟩ := (mem_ker_EspaceToPspace_iff p h3 r _).mp hkerP
      change f k • χ (espaceMk p h3 r (pairPowE p h3 eD hr
        (ιS s ⟨2 * k.val, by omega⟩) (ιS s ⟨2 * k.val + 1, by omega⟩))) = 0
      rw [← hd, hχD d, zsmul_zero]
    have hlin_D : ∀ (x : X) (v : Fin mW → V),
        linPart (bracketHabE h3 eD hr) W.b x v ∈ DInE p h3 r := fun x v => by
      obtain ⟨xh, rfl⟩ := QuotientGroup.mk'_surjective _ x
      change (∏ i : Fin mW, bracketHE h3 eD hr xh (v i) ^ W.b i) ∈ DInE p h3 r
      exact Subgroup.prod_mem _ fun i _ => bracketHE_zpow_mem_DInE h3 eD hr xh (v i) (hdiv i)
    have hpoly1 : ∀ i : Fin (tI p h3 r), IsPolyMap p 1 fun xs : X × (Fin mW → SV) =>
        fP i (espaceMk p h3 r (sliceValueHabE h3 eD hr hq W hpr1_n f xs.1 (ιT t * ιS xs.2))) := by
      intro i
      let χ := fP i
      have hχD := hfP_D i
      let χE : ESub p h3 r →* Multiplicative (ZMod p) :=
        MonoidHom.mk' (fun e => ofAdd (χ (espaceMk p h3 r e))) fun e₁ e₂ => by
          change ofAdd (χ (ModPVec.mk p (e₁ * e₂))) =
            ofAdd (χ (ModPVec.mk p e₁)) * ofAdd (χ (ModPVec.mk p e₂))
          rw [ModPVec.mk_mul, map_add, ofAdd_add]
      let φ₀ : (X × (Fin mW → SV)) →* Multiplicative (ZMod p) :=
        (χE.comp (powNHomHab h3 eD hr hpr1_n)).comp (MonoidHom.fst X (Fin mW → SV))
      let φ₁ : (X × (Fin mW → SV)) →* Multiplicative (ZMod p) :=
        (χE.comp ((pairPart hq (pairPowE p h3 eD hr) f (ιT t)).comp ιS)).comp
          (MonoidHom.snd X (Fin mW → SV))
      let φ₂ : (X × (Fin mW → SV)) →* Multiplicative (ZMod p) :=
        (χE.comp (((pairPart hq (pairPowE p h3 eD hr) f).flip (ιT t)).comp ιS)).comp
          (MonoidHom.snd X (Fin mW → SV))
      have hfun : (fun xs : X × (Fin mW → SV) =>
            χ (espaceMk p h3 r (sliceValueHabE h3 eD hr hq W hpr1_n f xs.1 (ιT t * ιS xs.2)))) =
          fun xs => toAdd (φ₀ xs) + (toAdd (φ₁ xs) + toAdd (φ₂ xs)) := by
        funext xs
        unfold sliceValueHabE slicePoly
        change χ (ModPVec.mk p _) = _
        rw [ModPVec.mk_mul, ModPVec.mk_mul, ModPVec.mk_mul, map_add, map_add, map_add]
        have hl0 : χ (espaceMk p h3 r (linPart (bracketHabE h3 eD hr) W.b xs.1
            (ιT t * ιS xs.2))) = 0 := hχD ⟨_, hlin_D xs.1 (ιT t * ιS xs.2)⟩
        have hc0 : χ (espaceMk p h3 r (cubicTailDInE p h3 r
            (fun a b c => W.c (a.succ, b.succ, c.succ))
            (ιT t * ιS xs.2) (ιT t * ιS xs.2) (ιT t * ιS xs.2) : ESub p h3 r)) = 0 := hχD _
        change χ (espaceMk p h3 r (powNHomHab h3 eD hr hpr1_n xs.1)) +
          χ (espaceMk p h3 r (linPart (bracketHabE h3 eD hr) W.b xs.1 (ιT t * ιS xs.2))) +
          χ (espaceMk p h3 r (cubicTailDInE p h3 r
            (fun a b c => W.c (a.succ, b.succ, c.succ))
            (ιT t * ιS xs.2) (ιT t * ιS xs.2) (ιT t * ιS xs.2) : ESub p h3 r)) +
          χ (espaceMk p h3 r (pairPart hq (pairPowE p h3 eD hr) f
            (ιT t * ιS xs.2) (ιT t * ιS xs.2))) = _
        rw [hl0, hc0, add_zero, add_zero]
        congr 1
        let P := pairPart hq (pairPowE p h3 eD hr) f
        change χ (ModPVec.mk p (P (ιT t * ιS xs.2) (ιT t * ιS xs.2))) = _
        rw [map_mul P, MonoidHom.mul_apply, map_mul (P (ιT t)), map_mul (P (ιS xs.2)),
          hpair_T, one_mul, ModPVec.mk_mul, ModPVec.mk_mul, map_add, map_add]
        change toAdd (φ₁ xs) + (toAdd (φ₂ xs) + χ (espaceMk p h3 r (P (ιS xs.2) (ιS xs.2)))) = _
        rw [hpair_S_P xs.2 χ hχD, add_zero]
      rw [hfun]
      exact (IsPolyMap.hom φ₀).add ((IsPolyMap.hom φ₁).add (IsPolyMap.hom φ₂))
    have hpoly3 : ∀ j : Fin (deltaI p h3 r), IsPolyMap p 3 fun xs : X × (Fin mW → SV) =>
        fD j (espaceMk p h3 r (sliceValueHabE h3 eD hr hq W hpr1_n f xs.1 (ιT t * ιS xs.2))) := by
      intro j
      have h0 := isPolyMap_sliceValueHabE_cubic h3 eD hr hq W hpr1_n f (fD j)
        (1 : X) (ιT t) (MonoidHom.fst X (Fin mW → SV)) (ιS.comp (MonoidHom.snd X (Fin mW → SV)))
      have hfun : (fun xs : X × (Fin mW → SV) =>
            fD j (espaceMk p h3 r
              (sliceValueHabE h3 eD hr hq W hpr1_n f xs.1 (ιT t * ιS xs.2)))) =
          fun xs => fD j (espaceMk p h3 r
            (sliceValueHabE h3 eD hr hq W hpr1_n f (1 * xs.1) (ιT t * ιS xs.2))) :=
        funext fun xs => by rw [one_mul]
      rw [hfun]; exact h0
    let ι := Fin (tI p h3 r) ⊕ Fin (deltaI p h3 r)
    let gFn : ι → X × (Fin mW → SV) → ZMod p := fun i xs =>
      Sum.elim fP fD i (espaceMk p h3 r
        (sliceValueHabE h3 eD hr hq W hpr1_n f xs.1 (ιT t * ιS xs.2)))
    let deg : ι → ℕ := Sum.elim (fun _ => 1) (fun _ => 3)
    have hdeg_poly : ∀ i : ι, IsPolyMap p (deg i) (gFn i) := fun i => by
      cases i with
      | inl i => exact hpoly1 i
      | inr j => exact hpoly3 j
    have hzero : sliceValueHabE h3 eD hr hq W hpr1_n f 1 (ιT t * ιS 1) = 1 := by
      rw [map_one, mul_one]
      unfold sliceValueHabE slicePoly
      rw [map_one, map_one, MonoidHom.one_apply, one_mul, one_mul, hpair_T, mul_one]
      refine Subtype.ext ?_
      have h1 : cubicTailDInE p h3 r (fun a b c => W.c (a.succ, b.succ, c.succ))
          (ιT t) (ιT t) (ιT t) = 1 := by
        refine (DInE_equiv_thirdLayer p h3 r).injective ?_
        rw [map_one]
        change ∏ a' : Fin mW, ∏ b' : Fin mW, ∏ c' : Fin mW,
          tripleV h3 (t a').1 (t b').1 (t c').1 ^ W.c (a'.succ, b'.succ, c'.succ) = 1
        refine Finset.prod_eq_one fun a' _ => Finset.prod_eq_one fun b' _ =>
          Finset.prod_eq_one fun c' _ => by rw [htriple_TV, one_zpow]
      rw [h1]; rfl
    have hwarn := card_zeros_system_ge hXS hdeg_poly (1 : X × (Fin mW → SV)) fun i => by
      dsimp only [gFn]
      change Sum.elim fP fD i (espaceMk p h3 r
        (sliceValueHabE h3 eD hr hq W hpr1_n f 1 (ιT t * ιS 1))) = 0
      rw [hzero]; change Sum.elim fP fD i (ModPVec.mk p 1) = 0
      rw [ModPVec.mk_one, map_zero]
    have hsum_deg : ∑ i : ι, deg i = tI p h3 r + 3 * deltaI p h3 r := by
      rw [Fintype.sum_sum_type]; simp [deg, mul_comm]
    rw [hsum_deg] at hwarn
    have hwarn_pE : Nat.card (X × (Fin mW → SV)) ≤
        p ^ (tI p h3 r + 3 * deltaI p h3 r) *
          Nat.card {xs : X × (Fin mW → SV) //
            espaceMk p h3 r (sliceValueHabE h3 eD hr hq W hpr1_n f xs.1 (ιT t * ιS xs.2)) = 0} :=
      hwarn.trans (Nat.mul_le_mul_left _ (le_of_eq (Nat.card_congr
        (Equiv.subtypeEquivRight fun xs =>
          ⟨fun h => hcoords _ (fun i => h (Sum.inl i)) (fun j => h (Sum.inr j)),
           fun h i => by cases i <;> simp [gFn, h]⟩))))
    -- Step 2: `pE`-fill via shifting `s 1` by `g ^ p ∈ SV`.
    let pE_sub : Subgroup (ESub p h3 r) := (powMonoidHom p : ESub p h3 r →* ESub p h3 r).range
    have hpE_card : Nat.card pE_sub = Nat.card (pESub p h3 r) := Nat.card_congr
      { toFun := fun ⟨e', he''⟩ =>
          ⟨e'.1, by obtain ⟨y, hy⟩ := he''; exact ⟨y.1, y.2, congrArg Subtype.val hy⟩⟩
        invFun := fun ⟨a', ha'⟩ =>
          ⟨⟨a', by obtain ⟨y, hy, rfl⟩ := ha'; exact pow_mem hy p⟩,
           by obtain ⟨y, hy, rfl⟩ := ha'; exact ⟨⟨y, hy⟩, rfl⟩⟩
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
      have hshift_mem : ∀ g : V, g ^ p ∈ SV := fun g => by
        change a (lspaceMk p r (g ^ p)) = 0
        have h0 : lspaceMk p r (g ^ p) = 0 := by
          change ModPVec.mk p (QuotientGroup.mk' (torsV p G r) (g ^ p)) = 0
          rw [map_pow]
          exact (ModPVec.mk_eq_zero_iff p _).mpr ⟨QuotientGroup.mk' (torsV p G r) g, rfl⟩
        rw [h0, map_zero]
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
        have ha_ne : a (lspaceMk p r ((ιT t * ιS xs.2) ⟨0, by omega⟩)) ≠ 0 := by
          change a (lspaceMk p r ((t ⟨0, by omega⟩).1 * (xs.2 ⟨0, by omega⟩).1)) ≠ 0
          rw [hlspace_mul, map_add, (xs.2 ⟨0, by omega⟩).2, add_zero]
          exact ht
        obtain ⟨s, has, hbs⟩ := hsurj_ker
          ((a (lspaceMk p r ((ιT t * ιS xs.2) ⟨0, by omega⟩)))⁻¹ • w)
        refine ⟨s, ?_⟩
        rw [hβ, has, zero_smul, sub_zero, hbs, smul_smul, mul_inv_cancel₀ ha_ne, one_smul]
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
          rintro ⟨_, ⟨e', rfl⟩⟩
          obtain ⟨g, hg⟩ := exists_pow_pairPowE_eq_pow hP h3 eD hr hu _ (hsurj_bp xs.1) e'
          rw [← hf0] at hg
          exact ⟨g, Subtype.ext hg⟩
        obtain ⟨e₁, he₁⟩ := (ModPVec.mk_eq_zero_iff p _).mp xs.2
        have hmem_inv : (sliceValueHabE h3 eD hr hq W hpr1_n f xs.1.1 (ιT t * ιS xs.1.2))⁻¹ ∈
            pE_sub := ⟨e₁⁻¹, by change e₁⁻¹ ^ p = _; rw [inv_pow, he₁]⟩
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
    have hmul_pE : p ^ (tI p h3 r + 3 * deltaI p h3 r) * Nat.card (pESub p h3 r) =
        Nat.card (pRW p h3 r) * p ^ (2 * deltaI p h3 r + 2) := by
      have h1 := card_pESub_mul h3 eD r
      have hpow_eq : p ^ (tI p h3 r + 3 * deltaI p h3 r) =
          p ^ (tI p h3 r + deltaI p h3 r) * p ^ (2 * deltaI p h3 r) := by
        rw [← pow_add]; congr 1; omega
      calc p ^ (tI p h3 r + 3 * deltaI p h3 r) * Nat.card (pESub p h3 r)
          = (Nat.card (pESub p h3 r) * p ^ (tI p h3 r + deltaI p h3 r)) *
              p ^ (2 * deltaI p h3 r) := by rw [hpow_eq]; ring
        _ = (Nat.card (pRW p h3 r) * p ^ 2) * p ^ (2 * deltaI p h3 r) := by rw [h1]
        _ = Nat.card (pRW p h3 r) * p ^ (2 * deltaI p h3 r + 2) := by rw [pow_add]; ring
    calc Nat.card (X × (Fin mW → SV))
        ≤ p ^ (tI p h3 r + 3 * deltaI p h3 r) *
            (Nat.card (pESub p h3 r) * Nat.card {xs : X × (Fin mW → SV) //
              sliceValueHabE h3 eD hr hq W hpr1_n f xs.1 (ιT t * ιS xs.2) = 1}) :=
          hwarn_pE.trans (Nat.mul_le_mul_left _ hfill)
      _ = (p ^ (tI p h3 r + 3 * deltaI p h3 r) * Nat.card (pESub p h3 r)) *
            Nat.card {xs : X × (Fin mW → SV) //
              sliceValueHabE h3 eD hr hq W hpr1_n f xs.1 (ιT t * ιS xs.2) = 1} := by ring
      _ = _ := by rw [hmul_pE]
  have hsum_good : Nat.card {t : Fin mW → TV // GoodTuple t} * Nat.card (X × (Fin mW → SV)) ≤
      Nat.card (pRW p h3 r) * p ^ (2 * deltaI p h3 r + 2) *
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
            Nat.card (pRW p h3 r) * p ^ (2 * deltaI p h3 r + 2) *
              Nat.card {xs : X × (Fin mW → SV) //
                sliceValueHabE h3 eD hr hq W hpr1_n f xs.1 (ιT t * ιS xs.2) = 1} :=
          Finset.sum_le_sum fun t ht => hfibre t (Finset.mem_filter.mp ht).2
      _ ≤ ∑ t : Fin mW → TV,
            Nat.card (pRW p h3 r) * p ^ (2 * deltaI p h3 r + 2) *
              Nat.card {xs : X × (Fin mW → SV) //
                sliceValueHabE h3 eD hr hq W hpr1_n f xs.1 (ιT t * ιS xs.2) = 1} :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  calc Nat.card ((Fin mW → TV) × (X × (Fin mW → SV))) * (p - 1)
      = (Nat.card (Fin mW → TV) * (p - 1)) * Nat.card (X × (Fin mW → SV)) := by
          rw [Nat.card_prod]; ring
    _ = p * (Nat.card {t : Fin mW → TV // GoodTuple t} * Nat.card (X × (Fin mW → SV))) := by
          rw [hgood_tuple]; ring
    _ ≤ p * (Nat.card (pRW p h3 r) * p ^ (2 * deltaI p h3 r + 2) *
          Nat.card {w : (Fin mW → TV) × (X × (Fin mW → SV)) //
            sliceValueHabE h3 eD hr hq W hpr1_n f (Φ w).1 (Φ w).2 = 1}) :=
        Nat.mul_le_mul_left _ hsum_good
    _ = _ := by ring

/-- **Direct closure from a common factor (divisible `x`-row, `5 ≤ mI + sI`):**
since `2 * δ + 2 ≤ 6` and `p * p^6 = p^7 ≤ (p - 1) * p^(m + s + 2)`. -/
theorem fibreBoundWF_interm_common_factor_div {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    {r : ℕ} (hr : 1 ≤ r) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u)
    (he : diag ⟨0, hq_pos⟩ = ((p ^ r : ℕ) : ℤ) * u)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i)
    (h5 : 5 ≤ mI p h3 r + sI p G r)
    (a : Lspace p G r →ₗ[ZMod p] ZMod p) (ha : a ≠ 0)
    (b : Lspace p G r →ₗ[ZMod p] Pspace p h3 r)
    (hβ : ∀ x y : Lspace p G r, betaPlus p h3 r x y = a x • b y - a y • b x) :
    FibreBoundWF G h3 W := by
  have hp : p.Prime := Fact.out
  have hδ : deltaI p h3 r ≤ 2 := deltaI_le_two h3 eD r
  have hcost := cost_common_factor_div hP h3 eD hsmith hq_pos hr hu he hpr1_n hdiv a ha b hβ
  have hinj : Nat.card {z : HSub p G r × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1} ≤
      Nat.card {z : G × (Fin mW → G) // W.eval h3 z.1 z.2 = 1} :=
    Nat.card_le_card_of_injective (fun z => ⟨((z.1.1 : G), z.1.2), z.2⟩) fun x y h => by
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
      exact Subtype.ext (Prod.ext (Subtype.ext h.1) h.2)
  have hpow : p * p ^ (2 * deltaI p h3 r + 2) ≤ (p - 1) * p ^ (mI p h3 r + sI p G r + 2) := by
    have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
    have h1 : p * p ^ (2 * deltaI p h3 r + 2) ≤ p ^ 7 := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right hp.pos (by omega)
    have h2 : p ^ 7 ≤ (p - 1) * p ^ (mI p h3 r + sI p G r + 2) := by
      calc p ^ 7 ≤ 1 * p ^ (mI p h3 r + sI p G r + 2) := by
            rw [one_mul]; exact Nat.pow_le_pow_right hp.pos (by omega)
        _ ≤ (p - 1) * p ^ (mI p h3 r + sI p G r + 2) := Nat.mul_le_mul_right _ hp1
    exact h1.trans h2
  have hpos : 0 < p * Nat.card (pRW p h3 r) * p ^ (2 * deltaI p h3 r + 2) :=
    Nat.mul_pos (Nat.mul_pos hp.pos Nat.card_pos) (pow_pos hp.pos _)
  unfold FibreBoundWF
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc p * Nat.card (pRW p h3 r) * p ^ (2 * deltaI p h3 r + 2) * Nat.card G ^ mW
      = Nat.card (pRW p h3 r) * (p * p ^ (2 * deltaI p h3 r + 2)) * Nat.card G ^ mW := by ring
    _ ≤ Nat.card (pRW p h3 r) * ((p - 1) * p ^ (mI p h3 r + sI p G r + 2)) * Nat.card G ^ mW :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
    _ = Nat.card G ^ mW * Nat.card (HSub p G r) * (p - 1) := by
        rw [card_HSub hP h3 eD r]; ring
    _ ≤ p * Nat.card (pRW p h3 r) * p ^ (2 * deltaI p h3 r + 2) *
          Nat.card {z : HSub p G r × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1} := hcost
    _ ≤ p * Nat.card (pRW p h3 r) * p ^ (2 * deltaI p h3 r + 2) *
          Nat.card {z : G × (Fin mW → G) // W.eval h3 z.1 z.2 = 1} :=
        Nat.mul_le_mul_left _ hinj

/-! ### 2. Common factor on 2-dim `L` and 3-dim `L → 2-dim P` (bivector decomposability) -/

/-- Every alternating bilinear map `B : L →ₗ L →ₗ P` on a 2-dim space `L` has a common factor
`B x y = a x • b y - a y • b x` with `a ≠ 0`. -/
theorem exists_common_factor_of_dim2 {K L P : Type*} [Field K]
    [AddCommGroup L] [Module K L] [Module.Finite K L]
    [AddCommGroup P] [Module K P]
    (B : L →ₗ[K] L →ₗ[K] P) (hB : ∀ x, B x x = 0) (hL : Module.finrank K L = 2) :
    ∃ (a : L →ₗ[K] K) (b : L →ₗ[K] P), a ≠ 0 ∧ ∀ x y, B x y = a x • b y - a y • b x := by
  let e := (Module.finBasis K L).reindex (finCongr hL)
  have hskew : B (e 1) (e 0) = -B (e 0) (e 1) := by
    have h := hB (e 1 + e 0)
    rw [map_add B, LinearMap.add_apply, map_add, map_add, hB, hB, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  let a : L →ₗ[K] K := e.coord 0
  let b : L →ₗ[K] P := (e.coord 1).smulRight (B (e 0) (e 1))
  refine ⟨a, b, fun h0 => (one_ne_zero (α := K)) (by
      have := LinearMap.congr_fun h0 (e 0); simp [a] at this), fun x y => ?_⟩
  have hx : x = e.coord 0 x • e 0 + e.coord 1 x • e 1 := by
    have h := (e.sum_repr x).symm; rw [Fin.sum_univ_two] at h; exact h
  have hy : y = e.coord 0 y • e 0 + e.coord 1 y • e 1 := by
    have h := (e.sum_repr y).symm; rw [Fin.sum_univ_two] at h; exact h
  conv_lhs => rw [hx, hy]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hB, smul_zero,
    zero_add, add_zero, hskew, smul_neg, a, b, LinearMap.smulRight_apply, smul_smul,
    mul_comm (e.coord 1 y) (e.coord 0 x)]
  abel

/-- **Bivector decomposability in dimension 3 (§26.3):** every alternating bilinear map
`B : L →ₗ L →ₗ P` with `dim L = 3` and `dim P = 2` vanishes on a hyperplane `ker a` (`a ≠ 0`),
and therefore factors as `B x y = a x • b y - a y • b x`. -/
theorem exists_common_factor_of_dim3 {K L P : Type*} [Field K]
    [AddCommGroup L] [Module K L] [Module.Finite K L]
    [AddCommGroup P] [Module K P] [Module.Finite K P]
    (B : L →ₗ[K] L →ₗ[K] P) (hB : ∀ x, B x x = 0)
    (hL : Module.finrank K L = 3) (hP : Module.finrank K P = 2) :
    ∃ (a : L →ₗ[K] K) (b : L →ₗ[K] P), a ≠ 0 ∧ ∀ x y, B x y = a x • b y - a y • b x := by
  let e := (Module.finBasis K L).reindex (finCongr hL)
  have hskew : ∀ x y, B y x = -B x y := fun x y => by
    have h := hB (y + x)
    rw [map_add B, LinearMap.add_apply, map_add, map_add, hB, hB, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  -- The 3 vectors `B (e 0) (e 1), B (e 0) (e 2), B (e 1) (e 2)` in 2-dim `P` are dependent.
  let φ : (Fin 3 → K) →ₗ[K] P :=
    { toFun := fun c => c 2 • B (e 0) (e 1) - c 1 • B (e 0) (e 2) + c 0 • B (e 1) (e 2)
      map_add' := fun x y => by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_sub, smul_smul] }
  have hker_ne : LinearMap.ker φ ≠ ⊥ := by
    intro hbot
    have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker φ)
    rw [LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange φ), hbot, finrank_bot, add_zero] at h1
    have hle : Module.finrank K (LinearMap.range φ) ≤ Module.finrank K P := Submodule.finrank_le _
    have h3 : Module.finrank K (Fin 3 → K) = 3 := by simp
    omega
  obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hrel : c 2 • B (e 0) (e 1) - c 1 • B (e 0) (e 2) + c 0 • B (e 1) (e 2) = 0 :=
    LinearMap.mem_ker.mp hc_ker
  let a : L →ₗ[K] K := c 0 • e.coord 0 + c 1 • e.coord 1 + c 2 • e.coord 2
  have ha_ne : a ≠ 0 := by
    intro h0
    apply hc_ne; ext i; fin_cases i
    · have := LinearMap.congr_fun h0 (e 0); simpa [a] using this
    · have := LinearMap.congr_fun h0 (e 1); simpa [a] using this
    · have := LinearMap.congr_fun h0 (e 2); simpa [a] using this
  -- Expansion of `B u v` in basis `e`.
  have hexp : ∀ u v : L, B u v =
      (e.coord 0 u * e.coord 1 v - e.coord 1 u * e.coord 0 v) • B (e 0) (e 1) +
      (e.coord 0 u * e.coord 2 v - e.coord 2 u * e.coord 0 v) • B (e 0) (e 2) +
      (e.coord 1 u * e.coord 2 v - e.coord 2 u * e.coord 1 v) • B (e 1) (e 2) := by
    intro u v
    have hu : u = e.coord 0 u • e 0 + e.coord 1 u • e 1 + e.coord 2 u • e 2 := by
      have h := (e.sum_repr u).symm; rw [Fin.sum_univ_three] at h; exact h
    have hv : v = e.coord 0 v • e 0 + e.coord 1 v • e 1 + e.coord 2 v • e 2 := by
      have h := (e.sum_repr v).symm; rw [Fin.sum_univ_three] at h; exact h
    conv_lhs => rw [hu, hv]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hB, smul_zero,
      zero_add, add_zero, hskew (e 0) (e 1), hskew (e 0) (e 2), hskew (e 1) (e 2), smul_add,
      smul_neg, sub_smul, smul_smul, mul_comm (e.coord 0 v), mul_comm (e.coord 1 v),
      mul_comm (e.coord 2 v)]
    abel
  -- Show `B u v = 0` for all `u, v ∈ ker a`.
  have hvanish : ∀ u v : L, a u = 0 → a v = 0 → B u v = 0 := by
    intro u v hu hv
    set u0 := e.coord 0 u; set u1 := e.coord 1 u; set u2 := e.coord 2 u
    set v0 := e.coord 0 v; set v1 := e.coord 1 v; set v2 := e.coord 2 v
    have hu' : c 0 * u0 + c 1 * u1 + c 2 * u2 = 0 := by
      simpa [a, u0, u1, u2] using hu
    have hv' : c 0 * v0 + c 1 * v1 + c 2 * v2 = 0 := by
      simpa [a, v0, v1, v2] using hv
    rw [hexp u v]
    change (u0 * v1 - u1 * v0) • B (e 0) (e 1) + (u0 * v2 - u2 * v0) • B (e 0) (e 2) +
      (u1 * v2 - u2 * v1) • B (e 1) (e 2) = 0
    have hc_or : c 2 ≠ 0 ∨ c 1 ≠ 0 ∨ c 0 ≠ 0 := by
      by_contra hall; push Not at hall
      apply hc_ne; ext i; fin_cases i
      · exact hall.2.2
      · exact hall.2.1
      · exact hall.1
    rcases hc_or with hc2 | hc1 | hc0
    · have hu2 : u2 = -(c 0 * u0 + c 1 * u1) * (c 2)⁻¹ := by
        have h : c 2 * u2 = -(c 0 * u0 + c 1 * u1) := eq_neg_of_add_eq_zero_right hu'
        exact mul_left_cancel₀ hc2 (by rw [h]; field_simp [hc2])
      have hv2 : v2 = -(c 0 * v0 + c 1 * v1) * (c 2)⁻¹ := by
        have h : c 2 * v2 = -(c 0 * v0 + c 1 * v1) := eq_neg_of_add_eq_zero_right hv'
        exact mul_left_cancel₀ hc2 (by rw [h]; field_simp [hc2])
      have hd1 : u0 * v2 - u2 * v0 = -((u0 * v1 - u1 * v0) * (c 2)⁻¹ * c 1) := by
        rw [hu2, hv2]; ring
      have hd2 : u1 * v2 - u2 * v1 = (u0 * v1 - u1 * v0) * (c 2)⁻¹ * c 0 := by
        rw [hu2, hv2]; ring
      have hd0 : (u0 * v1 - u1 * v0) * (c 2)⁻¹ * c 2 = u0 * v1 - u1 * v0 := by
        field_simp [hc2]
      calc (u0 * v1 - u1 * v0) • B (e 0) (e 1) + (u0 * v2 - u2 * v0) • B (e 0) (e 2) +
            (u1 * v2 - u2 * v1) • B (e 1) (e 2)
          = ((u0 * v1 - u1 * v0) * (c 2)⁻¹) •
              (c 2 • B (e 0) (e 1) - c 1 • B (e 0) (e 2) + c 0 • B (e 1) (e 2)) := by
            rw [hd1, hd2, smul_add, smul_sub, smul_smul, smul_smul, smul_smul, hd0, neg_smul]
            abel
        _ = 0 := by rw [hrel, smul_zero]
    · have hu1 : u1 = -(c 0 * u0 + c 2 * u2) * (c 1)⁻¹ := by
        have h : c 1 * u1 = -(c 0 * u0 + c 2 * u2) := by
          have : c 0 * u0 + c 2 * u2 + c 1 * u1 = 0 := by linear_combination hu'
          exact eq_neg_of_add_eq_zero_right this
        exact mul_left_cancel₀ hc1 (by rw [h]; field_simp [hc1])
      have hv1 : v1 = -(c 0 * v0 + c 2 * v2) * (c 1)⁻¹ := by
        have h : c 1 * v1 = -(c 0 * v0 + c 2 * v2) := by
          have : c 0 * v0 + c 2 * v2 + c 1 * v1 = 0 := by linear_combination hv'
          exact eq_neg_of_add_eq_zero_right this
        exact mul_left_cancel₀ hc1 (by rw [h]; field_simp [hc1])
      have hd0 : u0 * v1 - u1 * v0 = -((u0 * v2 - u2 * v0) * (c 1)⁻¹ * c 2) := by
        rw [hu1, hv1]; ring
      have hd2 : u1 * v2 - u2 * v1 = -((u0 * v2 - u2 * v0) * (c 1)⁻¹ * c 0) := by
        rw [hu1, hv1]; ring
      have hd1 : (u0 * v2 - u2 * v0) * (c 1)⁻¹ * c 1 = u0 * v2 - u2 * v0 := by
        field_simp [hc1]
      calc (u0 * v1 - u1 * v0) • B (e 0) (e 1) + (u0 * v2 - u2 * v0) • B (e 0) (e 2) +
            (u1 * v2 - u2 * v1) • B (e 1) (e 2)
          = (-((u0 * v2 - u2 * v0) * (c 1)⁻¹)) •
              (c 2 • B (e 0) (e 1) - c 1 • B (e 0) (e 2) + c 0 • B (e 1) (e 2)) := by
            rw [hd0, hd2, smul_add, smul_sub, smul_smul, smul_smul, smul_smul]
            simp only [neg_mul, neg_smul, hd1]; abel
        _ = 0 := by rw [hrel, smul_zero]
    · have hu0 : u0 = -(c 1 * u1 + c 2 * u2) * (c 0)⁻¹ := by
        have h : c 0 * u0 = -(c 1 * u1 + c 2 * u2) := by
          have : c 1 * u1 + c 2 * u2 + c 0 * u0 = 0 := by linear_combination hu'
          exact eq_neg_of_add_eq_zero_right this
        exact mul_left_cancel₀ hc0 (by rw [h]; field_simp [hc0])
      have hv0 : v0 = -(c 1 * v1 + c 2 * v2) * (c 0)⁻¹ := by
        have h : c 0 * v0 = -(c 1 * v1 + c 2 * v2) := by
          have : c 1 * v1 + c 2 * v2 + c 0 * v0 = 0 := by linear_combination hv'
          exact eq_neg_of_add_eq_zero_right this
        exact mul_left_cancel₀ hc0 (by rw [h]; field_simp [hc0])
      have hd0 : u0 * v1 - u1 * v0 = (u1 * v2 - u2 * v1) * (c 0)⁻¹ * c 2 := by
        rw [hu0, hv0]; ring
      have hd1 : u0 * v2 - u2 * v0 = -((u1 * v2 - u2 * v1) * (c 0)⁻¹ * c 1) := by
        rw [hu0, hv0]; ring
      have hd2 : (u1 * v2 - u2 * v1) * (c 0)⁻¹ * c 0 = u1 * v2 - u2 * v1 := by
        field_simp [hc0]
      calc (u0 * v1 - u1 * v0) • B (e 0) (e 1) + (u0 * v2 - u2 * v0) • B (e 0) (e 2) +
            (u1 * v2 - u2 * v1) • B (e 1) (e 2)
          = ((u1 * v2 - u2 * v1) * (c 0)⁻¹) •
              (c 2 • B (e 0) (e 1) - c 1 • B (e 0) (e 2) + c 0 • B (e 1) (e 2)) := by
            rw [hd0, hd1, smul_add, smul_sub, smul_smul, smul_smul, smul_smul, hd2, neg_smul]
            abel
        _ = 0 := by rw [hrel, smul_zero]
  -- Pick `w₀` with `a w₀ = 1` and put `b := B w₀`.
  obtain ⟨w', hw'⟩ : ∃ w' : L, a w' ≠ 0 := by
    by_contra h; push Not at h; exact ha_ne (LinearMap.ext h)
  let w₀ := (a w')⁻¹ • w'
  have haw₀ : a w₀ = 1 := by simp [w₀, inv_mul_cancel₀ hw']
  refine ⟨a, B w₀, ha_ne, fun u v => ?_⟩
  let u' := u - a u • w₀
  let v' := v - a v • w₀
  have hau' : a u' = 0 := by simp [u', haw₀]
  have hav' : a v' = 0 := by simp [v', haw₀]
  have hu_eq : u = a u • w₀ + u' := by simp [u']
  have hv_eq : v = a v • w₀ + v' := by simp [v']
  conv_lhs => rw [hu_eq, hv_eq]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hB, smul_zero,
    zero_add, hvanish u' v' hau' hav', add_zero, hskew w₀ u', smul_neg]
  have hv'_eq : B w₀ v' = B w₀ v := by simp [v', hB]
  have hu'_eq : B w₀ u' = B w₀ u := by simp [u', hB]
  rw [hv'_eq, hu'_eq]
  abel

/-! ### 3. Direct closures for `(1, 3, 2)` and `(2, 3, 3)` (divisible `x`-row) -/

/-- Closure for `tI = 1, sI = 2, 3 ≤ mI` (divisible `x`-row). -/
theorem fibreBoundWF_interm_t1_s2_div {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    {r : ℕ} (hr : 1 ≤ r) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u)
    (he : diag ⟨0, hq_pos⟩ = ((p ^ r : ℕ) : ℤ) * u)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i)
    (hm3 : 3 ≤ mI p h3 r) (hs2 : sI p G r = 2) :
    FibreBoundWF G h3 W := by
  obtain ⟨a, b, ha, hβ⟩ :=
    exists_common_factor_of_dim2 (betaPlus p h3 r) (betaPlus_self p h3 r) hs2
  exact fibreBoundWF_interm_common_factor_div hP h3 eD hsmith hq_pos hr hu he hpr1_n hdiv
    (by omega) a ha b hβ

/-- Closure for `tI = 2, sI = 3, 3 ≤ mI` (divisible `x`-row). -/
theorem fibreBoundWF_interm_t2_s3_div {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    {r : ℕ} (hr : 1 ≤ r) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u)
    (he : diag ⟨0, hq_pos⟩ = ((p ^ r : ℕ) : ℤ) * u)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i)
    (hm3 : 3 ≤ mI p h3 r) (hs3 : sI p G r = 3) (ht2 : tI p h3 r = 2) :
    FibreBoundWF G h3 W := by
  obtain ⟨a, b, ha, hβ⟩ :=
    exists_common_factor_of_dim3 (betaPlus p h3 r) (betaPlus_self p h3 r) hs3 ht2
  exact fibreBoundWF_interm_common_factor_div hP h3 eD hsmith hq_pos hr hu he hpr1_n hdiv
    (by omega) a ha b hβ

end AmitClass3Rank2
