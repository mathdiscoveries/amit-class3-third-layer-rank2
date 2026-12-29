/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.PolyMap
public import AmitClass3Rank2.UnitRowShift

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 22.1: Unit `x`-row at arbitrary rank

Let `G` be a finite `p`-group of class at most three with cyclic third layer `D` and
`|D / D ^ e| = p ^ t`, `t ≥ 1`. In items 2, 3 and 5 take a Smith form with `q > 0`, first
pair exponent `e = p ^ r * u` dividing all pair exponents, and a unit in the `x`-row.
Items 2 and 3 require `p ∤ u`. In items 2, 3, 5 and 6 assume `p ^ (r + 1) ∣ n`, with
`n = W.n` for the word bounds and `A₀ = {a ∈ A | a ^ n ∈ D}`.

1. `exists_tripleV_not_mem_pow_p`: some triple `tripleV h3 y₁ z₀ v₀` lies outside `D ^ p`.
2. `cyclicUnitRow_subcase11`: if `∃ i ≠ 0, ¬ p ∣ W.b i` and `p ^ 3 ≤ |W[p ^ r]|`, then
   `FibreBoundWF G h3 W` holds via `UnitRowShift`.
3. `cyclicUnitRow_subcase12`: if `¬ p ∣ W.b 0`, `∀ i ≠ 0, p ∣ W.b i`, some `tripleV h3 y₀ z₀ y₀`
   lies outside `D ^ p`, and `p ^ 2 ≤ |W[p ^ r]|`, then `FibreBoundWF G h3 W` holds.
4. `prime_eq_three_of_tripleV_alt`: if `∀ y z, tripleV h3 y z y ∈ D ^ p` and `t ≥ 1`, then `p = 3`.
5. `cyclicUnitRow_subcase13a`: at `p = 3`, assume `0` is the only index with `3 ∤ W.b i`.
   If `∃ a₀ ∈ A₀, ∃ y₀, bracketAV h3 a₀ y₀ ∉ D ^ 3` and
   `3 ≤ |W[3 ^ r]|`, then `FibreBoundWF G h3 W` holds via `UnitRowShift` and the `y ↦ y⁻¹`
   involution.
6. `card_torsion_ge_cube_of_alt_ker`: at `p = 3`, if `T₁` is totally alternating and
   `[A₀, G] ≤ D ^ 3`, then `3 ^ (3 * r) ≤ |W[3 ^ r]|`.
-/

public section

namespace AmitClass3Rank2

open scoped commutatorElement
open Multiplicative

section CyclicUnitRowAux

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
  (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
include hP h3

/-- Projection `D →* Multiplicative (ZMod p)` with kernel `D ^ p` when `D` is a nontrivial cyclic
`p`-group. -/
private theorem exists_mod_p_char_of_cyclic (hcyc : IsCyclic (thirdLayer (⊤ : Subgroup G)))
    {e : ℤ} {t : ℕ} (ht : 1 ≤ t) (ht_card : Nat.card (thirdLayerMod h3 e).range = p ^ t) :
    letI := thirdLayerCommGroup h3
    ∃ π : thirdLayer (⊤ : Subgroup G) →* Multiplicative (ZMod p),
      Function.Surjective π ∧
      ∀ d : thirdLayer (⊤ : Subgroup G),
        π d = 1 ↔ ∃ d' : thirdLayer (⊤ : Subgroup G), d' ^ p = d := by
  have hp : p.Prime := Fact.out
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  have hDP : IsPGroup p (thirdLayer (⊤ : Subgroup G)) := hP.to_subgroup _
  obtain ⟨d, hdcard, ⟨eD⟩⟩ := exists_mulEquiv_zmod_pow_of_isCyclic hDP hcyc
  have hd_pos : 1 ≤ d := by
    have hle : p ^ t ≤ p ^ d := by
      rw [← ht_card, ← hdcard]
      exact Nat.card_le_card_of_surjective (thirdLayerMod h3 e).rangeRestrict
        (thirdLayerMod h3 e).rangeRestrict_surjective
    have htd : t ≤ d := (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
    omega
  have : NeZero (p ^ d) := ⟨pow_ne_zero d hp.ne_zero⟩
  have hdvd_pd : p ∣ p ^ d := dvd_pow_self p (show d ≠ 0 by omega)
  let π : thirdLayer (⊤ : Subgroup G) →* Multiplicative (ZMod p) :=
    { toFun := fun x => ofAdd (ZMod.castHom hdvd_pd (ZMod p) (toAdd (eD x)))
      map_one' := by rw [map_one, toAdd_one, map_zero, ofAdd_zero]
      map_mul' := fun x y => by rw [map_mul, toAdd_mul, map_add, ofAdd_add] }
  refine ⟨π, ?_, ?_⟩
  · intro z
    refine ⟨eD.symm (ofAdd (toAdd z).val), ?_⟩
    change ofAdd (ZMod.castHom hdvd_pd (ZMod p) (toAdd (eD (eD.symm (ofAdd (toAdd z).val))))) = z
    rw [MulEquiv.apply_symm_apply, toAdd_ofAdd, map_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd]
  · intro x
    constructor
    · intro hx
      have h0 : ZMod.castHom hdvd_pd (ZMod p) (toAdd (eD x)) = 0 := ofAdd.injective hx
      have hp_dvd : p ∣ (toAdd (eD x)).val := by
        have h1 : ((toAdd (eD x)).val : ZMod p) = 0 := by
          rw [← map_natCast (ZMod.castHom hdvd_pd (ZMod p)), ZMod.natCast_zmod_val]
          exact h0
        exact (ZMod.natCast_eq_zero_iff _ _).mp h1
      obtain ⟨k, hk⟩ := hp_dvd
      refine ⟨eD.symm (ofAdd (k : ZMod (p ^ d))), eD.injective (toAdd.injective ?_)⟩
      rw [map_pow, MulEquiv.apply_symm_apply, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul,
        ← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]
    · rintro ⟨y, rfl⟩
      change ofAdd (ZMod.castHom hdvd_pd (ZMod p) (toAdd (eD (y ^ p)))) = 1
      rw [map_pow, toAdd_pow, nsmul_eq_mul, map_mul, map_natCast, ZMod.natCast_self, zero_mul,
        ofAdd_zero]

/-- If `D` is cyclic and `|D / D ^ e| = p ^ t` (`t ≥ 1`), then some triple commutator lies
outside `D ^ p`. -/
theorem exists_tripleV_not_mem_pow_p (hcyc : IsCyclic (thirdLayer (⊤ : Subgroup G)))
    {e : ℤ} {t : ℕ} (ht : 1 ≤ t) (ht_card : Nat.card (thirdLayerMod h3 e).range = p ^ t) :
    letI := thirdLayerCommGroup h3
    ∃ y₁ z₀ v₀ : G ⧸ commutator G,
      ¬ ∃ d : thirdLayer (⊤ : Subgroup G), d ^ p = tripleV h3 y₁ z₀ v₀ := by
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  obtain ⟨π, hπ_surj, hπ_iff⟩ := exists_mod_p_char_of_cyclic hP h3 hcyc ht ht_card
  by_contra hall
  push Not at hall
  have htr1 : ∀ x y z : G ⧸ commutator G, π (tripleV h3 x y z) = 1 := fun x y z =>
    (hπ_iff _).mpr (hall x y z)
  let S : Subgroup (commutator G) :=
    { carrier := {a | ∀ v : G ⧸ commutator G, π (bracketAV h3 a v) = 1}
      one_mem' := fun v => by rw [map_one, MonoidHom.one_apply, map_one]
      mul_mem' := fun ha hb v => by
        rw [map_mul, MonoidHom.mul_apply, map_mul, ha v, hb v, mul_one]
      inv_mem' := fun ha v => by
        rw [map_inv, MonoidHom.inv_apply, map_inv, ha v, inv_one] }
  have hS_top : S = ⊤ := by
    rw [eq_top_iff]
    intro a _
    have hle : commutator G ≤ S.map (commutator G).subtype := by
      change ⁅(⊤ : Subgroup G), ⊤⁆ ≤ S.map (commutator G).subtype
      refine Subgroup.commutator_le.mpr fun g₁ _ g₂ _ => ?_
      refine ⟨pairOf g₁ g₂, fun v => ?_, coe_pairOf g₁ g₂⟩
      rw [← tripleV_eq_bracketAV h3 g₁ g₂ v]
      exact htr1 _ _ _
    obtain ⟨a', ha', heq⟩ := hle a.2
    rwa [Subtype.ext heq] at ha'
  have hK_top : π.ker = ⊤ := by
    rw [eq_top_iff]
    intro d _
    have hle : thirdLayer (⊤ : Subgroup G) ≤ π.ker.map (thirdLayer (⊤ : Subgroup G)).subtype := by
      unfold thirdLayer
      refine Subgroup.commutator_le.mpr fun a ha g _ => ?_
      refine ⟨bracketAV h3 ⟨a, ha⟩ (QuotientGroup.mk' (commutator G) g), ?_,
        coe_bracketAV h3 ⟨a, ha⟩ g⟩
      have haS : (⟨a, ha⟩ : commutator G) ∈ S := hS_top.symm ▸ Subgroup.mem_top _
      exact haS (QuotientGroup.mk' (commutator G) g)
    obtain ⟨d', hd', heq⟩ := hle d.2
    rwa [Subtype.ext heq] at hd'
  obtain ⟨d₀, hd₀⟩ := hπ_surj (ofAdd (1 : ZMod p))
  have h1 : π d₀ = 1 := by
    rw [← MonoidHom.mem_ker, hK_top]
    exact Subgroup.mem_top d₀
  have h01 : (1 : ZMod p) = 0 := ofAdd.injective (hd₀.symm.trans h1)
  exact one_ne_zero h01

/-- If `D` is cyclic and `|D / D ^ e| = p ^ t` (`t ≥ 1`), then `y` with `bracketAV h3 a y ∉ D ^ p`
for some `a` pairs `[G, G]` onto `D`. -/
private theorem surj_bracketAV_of_not_mem_pow_D (hcyc : IsCyclic (thirdLayer (⊤ : Subgroup G)))
    {e : ℤ} {t : ℕ} (ht : 1 ≤ t) (ht_card : Nat.card (thirdLayerMod h3 e).range = p ^ t)
    {a : commutator G} {y : G ⧸ commutator G}
    (ha : letI := thirdLayerCommGroup h3
      ¬ ∃ d : thirdLayer (⊤ : Subgroup G), d ^ p = bracketAV h3 a y) :
    Function.Surjective (fun x => bracketAV h3 x y) :=
  surj_bracketAV_of_not_mem_pow_Dt hP h3 hcyc
    (not_mem_pow_Dt_of_not_mem_pow_D hP h3 hcyc ht ht_card ha)

/-- **Section 22.1, Subcase 1.1.** Use the off-zero unit entry for the shift. -/
theorem cyclicUnitRow_subcase11 (hcyc : IsCyclic (thirdLayer (⊤ : Subgroup G)))
    {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {W : WordForm m}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    {e u_e : ℤ} {f : Fin q → ℤ} {r t : ℕ}
    (he_eq : e = diag ⟨0, hq_pos⟩) (hf : ∀ k, diag k = e * f k)
    (he : e = ((p ^ r : ℕ) : ℤ) * u_e) (hu_e : ¬ (p : ℤ) ∣ u_e)
    (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (ht : 1 ≤ t)
    (ht_card : Nat.card (thirdLayerMod h3 e).range = p ^ t)
    {i₀ : Fin m} (hi₀_ne : i₀.val ≠ 0) (hi₀_ndvd : ¬ (p : ℤ) ∣ W.b i₀)
    (hWker : letI := derivedThirdQuotCommGroup h3
      p ^ 3 ≤ Nat.card (powMonoidHom (p ^ r) : (commutator G ⧸ derivedThirdLayer G) →*
        commutator G ⧸ derivedThirdLayer G).ker) :
    FibreBoundWF G h3 W := by
  classical
  have hp : p.Prime := Fact.out
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  let : CommGroup (commutator G ⧸ derivedThirdLayer G) := derivedThirdQuotCommGroup h3
  let V := G ⧸ commutator G
  let NonSec := {i : Fin m // ¬ IsSecond q i}
  let idx0 : NonSec := ⟨⟨0, by omega⟩, not_isSecond_even hq ⟨0, hq_pos⟩⟩
  have hi₀_notsec : ¬ IsSecond q i₀ := fun hsec =>
    hi₀_ndvd (by rw [smith_b_second_eq_zero hsmith i₀ hsec]; exact dvd_zero _)
  let idxI : NonSec := ⟨i₀, hi₀_notsec⟩
  have hidx_ne : idxI ≠ idx0 := fun h => hi₀_ne (congrArg (fun x : NonSec => x.1.val) h)
  obtain ⟨π, _, hπ_iff⟩ := exists_mod_p_char_of_cyclic hP h3 hcyc ht ht_card
  obtain ⟨y₁, z₀, v₀, hy₁⟩ := exists_tripleV_not_mem_pow_p hP h3 hcyc ht ht_card
  have hy₁_ne : π (tripleV h3 y₁ z₀ v₀) ≠ 1 := fun h => hy₁ ((hπ_iff _).mp h)
  -- Find `y₀ : V` and `w₀ : commutator G` with both `π(bracketAV w₀ y₀) ≠ 1` and
  -- `π(tripleV y₀ z₀ v₀) ≠ 1`.
  have hex_y₀ : ∃ (y₀ : V) (w₀ : commutator G),
      π (bracketAV h3 w₀ y₀) ≠ 1 ∧ π (tripleV h3 y₀ z₀ v₀) ≠ 1 := by
    by_cases h1 : ∃ w₀ : commutator G, π (bracketAV h3 w₀ y₁) ≠ 1
    · obtain ⟨w₀, hw₀⟩ := h1
      exact ⟨y₁, w₀, hw₀, hy₁_ne⟩
    · push Not at h1
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) y₁
      obtain ⟨g₂, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) z₀
      let w₀ : commutator G := pairOf g₁ g₂
      have hw₀_v₀ : π (bracketAV h3 w₀ v₀) ≠ 1 := by
        rw [← tripleV_eq_bracketAV h3 g₁ g₂ v₀]
        exact hy₁_ne
      by_cases h2 : π (tripleV h3 v₀ (QuotientGroup.mk' (commutator G) g₂) v₀) ≠ 1
      · exact ⟨v₀, w₀, hw₀_v₀, h2⟩
      · push Not at h2
        refine ⟨QuotientGroup.mk' (commutator G) g₁ * v₀, w₀, ?_, ?_⟩
        · rw [map_mul (bracketAV h3 w₀), map_mul, h1 w₀, one_mul]
          exact hw₀_v₀
        · rw [map_mul (tripleV h3), MonoidHom.mul_apply, MonoidHom.mul_apply, map_mul, h2, mul_one]
          exact hy₁_ne
  obtain ⟨y₀, w₀, hy₀_w, hy₀_t⟩ := hex_y₀
  let φ₁ : V →* Multiplicative (ZMod p) := π.comp (bracketAV h3 w₀)
  let φ₂ : V →* Multiplicative (ZMod p) :=
    { toFun := fun y => π (tripleV h3 y z₀ v₀)
      map_one' := by rw [map_one (tripleV h3), MonoidHom.one_apply, MonoidHom.one_apply, map_one]
      map_mul' := fun a b => by
        rw [map_mul (tripleV h3), MonoidHom.mul_apply, MonoidHom.mul_apply, map_mul] }
  let goodY : V → Prop := fun y => φ₁ y ≠ 1 ∧ φ₂ y ≠ 1
  -- Density of `goodY` is at least `1 / p ^ 2` via the single coset `y₀ * (φ₁.ker ⊓ φ₂.ker)`.
  have hdens_Y : Nat.card V ≤ p ^ 2 * Nat.card {y : V // goodY y} := by
    let ψ : V →* Multiplicative (ZMod p) × Multiplicative (ZMod p) := φ₁.prod φ₂
    have hcard_range : Nat.card ψ.range ≤ p ^ 2 := by
      have h1 : Nat.card ψ.range ≤ Nat.card (Multiplicative (ZMod p) × Multiplicative (ZMod p)) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Multiplicative (ZMod p)),
        Fintype.card_multiplicative, ZMod.card, ← sq] at h1
      exact h1
    have hcoset : Nat.card ψ.ker ≤ Nat.card {y : V // goodY y} := by
      refine Nat.card_le_card_of_injective
        (fun k => ⟨y₀ * (k : V), ?_, ?_⟩)
        (fun k₁ k₂ h => Subtype.ext (mul_left_cancel (congrArg Subtype.val h)))
      · have hk1 : φ₁ k = 1 := congrArg Prod.fst k.2
        rw [map_mul φ₁, hk1, mul_one]; exact hy₀_w
      · have hk2 : φ₂ k = 1 := congrArg Prod.snd k.2
        rw [map_mul φ₂, hk2, mul_one]; exact hy₀_t
    calc Nat.card V = Nat.card ψ.ker * Nat.card ψ.range := (Subgroup.card_ker_mul_card_range ψ).symm
      _ = Nat.card ψ.range * Nat.card ψ.ker := mul_comm _ _
      _ ≤ p ^ 2 * Nat.card {y : V // goodY y} := Nat.mul_le_mul hcard_range hcoset
  let B : (NonSec → V) → V := fun u => ∏ i : NonSec, u i ^ W.b i.1
  let good : (NonSec → V) → Prop := fun u => goodY (u idx0) ∧ π (tripleV h3 (u idx0) z₀ (B u)) ≠ 1
  -- Density of `good` on `NonSec → V` is at least `1 / p ^ 3`.
  have hdens : Nat.card (NonSec → V) ≤ p ^ 3 * Nat.card {u : NonSec → V // good u} := by
    let Rest2 := {i : NonSec // i ≠ idx0 ∧ i ≠ idxI}
    let eU : V × (Rest2 → V) × V ≃ (NonSec → V) :=
      { toFun := fun q i =>
          if h0 : i = idx0 then q.1
          else if hI : i = idxI then q.2.2
          else q.2.1 ⟨i, h0, hI⟩
        invFun := fun u => (u idx0, (fun i => u i.1, u idxI))
        left_inv := fun ⟨y, ⟨r, v⟩⟩ => Prod.ext (by dsimp only; exact dite_eq_left rfl) (Prod.ext
          (funext fun ⟨i, h0, hI⟩ => by dsimp only; rw [dite_eq_right h0, dite_eq_right hI])
          (by dsimp only; rw [dite_eq_right hidx_ne, dite_eq_left rfl]))
        right_inv := fun u => funext fun i => by
          dsimp only
          split_ifs with h0 hI
          · rw [h0]
          · rw [hI]
          · rfl }
    have hV_P : IsPGroup p V := hP.to_quotient (commutator G)
    have hpow_bij : Function.Bijective (fun v : V => v ^ W.b i₀) := by
      have hsurj : Function.Surjective (fun v : V => v ^ W.b i₀) :=
        isPGroup_surjective_zpow hV_P hi₀_ndvd
      exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
    -- For fixed good `y` and fixed `r : Rest2 → V`, at least `1 / p` of `v : V` work.
    have hfib_v : ∀ (y : {y : V // goodY y}) (r : Rest2 → V),
        Nat.card V ≤ p * Nat.card {v : V // π (tripleV h3 y.1 z₀ (B (eU (y.1, (r, v))))) ≠ 1} := by
      intro y r
      let χ : V →* Multiplicative (ZMod p) := π.comp (tripleV h3 y.1 z₀)
      have hχ_surj : Function.Surjective χ := by
        have hne : toAdd (χ v₀) ≠ 0 := fun h => y.2.2 (toAdd.injective h)
        intro z
        obtain ⟨k, hk⟩ := ZMod.intCast_surjective (toAdd z * (toAdd (χ v₀))⁻¹)
        refine ⟨v₀ ^ k, toAdd.injective ?_⟩
        rw [map_zpow, toAdd_zpow, zsmul_eq_mul, hk, mul_assoc, inv_mul_cancel₀ hne, mul_one]
      let c₀ : Multiplicative (ZMod p) :=
        χ (∏ i ∈ (Finset.univ : Finset NonSec).erase idxI, (eU (y.1, (r, 1)) i) ^ W.b i.1)
      have hB_eq : ∀ v : V, χ (B (eU (y.1, (r, v)))) = c₀ * χ (v ^ W.b i₀) := fun v => by
        have h1 : B (eU (y.1, (r, v))) =
            (eU (y.1, (r, v)) idxI) ^ W.b i₀ *
            ∏ i ∈ (Finset.univ : Finset NonSec).erase idxI, (eU (y.1, (r, v)) i) ^ W.b i.1 :=
          (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idxI)).symm
        have hI_val : eU (y.1, (r, v)) idxI = v := by
          change (if h0 : idxI = idx0 then y.1 else if hI : idxI = idxI then v else _) = v
          rw [dite_eq_right hidx_ne, dite_eq_left rfl]
        have hrest : (∏ i ∈ (Finset.univ : Finset NonSec).erase idxI,
              (eU (y.1, (r, v)) i) ^ W.b i.1) =
            ∏ i ∈ (Finset.univ : Finset NonSec).erase idxI,
              (eU (y.1, (r, 1)) i) ^ W.b i.1 := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ idxI := Finset.ne_of_mem_erase hi
          congr 1
          change (if h0 : i = idx0 then y.1 else if hI : i = idxI then v else _) =
            (if h0 : i = idx0 then y.1 else if hI : i = idxI then 1 else _)
          by_cases h0 : i = idx0
          · rw [dite_eq_left h0, dite_eq_left h0]
          · rw [dite_eq_right h0, dite_eq_right h0, dite_eq_right hne, dite_eq_right hne]
        rw [h1, hI_val, hrest, map_mul, mul_comm]
      let ePow : V ≃ V := Equiv.ofBijective _ hpow_bij
      have hcnt : Nat.card {v : V // χ (B (eU (y.1, (r, v)))) ≠ 1} =
          Nat.card {w : V // c₀ * χ w ≠ 1} :=
        Nat.card_congr (ePow.subtypeEquiv fun v => by rw [hB_eq v]; rfl)
      change Nat.card V ≤ p * Nat.card {v : V // χ (B (eU (y.1, (r, v)))) ≠ 1}
      rw [hcnt]
      have hker_card : Nat.card V = p * Nat.card χ.ker := by
        have hq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective χ hχ_surj).toEquiv
        rw [Nat.card_eq_fintype_card (α := Multiplicative (ZMod p)),
          Fintype.card_multiplicative, ZMod.card] at hq
        rw [Subgroup.card_eq_card_quotient_mul_card_subgroup χ.ker, hq]
      obtain ⟨w₁, hw₁⟩ := hχ_surj c₀⁻¹
      have hbad_eq : Nat.card {w : V // c₀ * χ w = 1} = Nat.card χ.ker := by
        refine Nat.card_congr
          { toFun := fun w => ⟨w₁⁻¹ * w.1, by
              change χ (w₁⁻¹ * w.1) = 1
              rw [map_mul, map_inv, hw₁, inv_inv]; exact w.2⟩
            invFun := fun k => ⟨w₁ * k.1, by
              rw [map_mul, hw₁, k.2, mul_one, mul_inv_cancel]⟩
            left_inv := fun w => Subtype.ext (mul_inv_cancel_left w₁ w.1)
            right_inv := fun k => Subtype.ext (inv_mul_cancel_left w₁ k.1) }
      have hcompl : Nat.card {w : V // c₀ * χ w = 1} + Nat.card {w : V // c₀ * χ w ≠ 1} =
          Nat.card V := by
        have : Fintype V := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          Fintype.card_subtype, Fintype.card_subtype]
        exact Finset.card_filter_add_card_filter_not _
      rw [hbad_eq] at hcompl
      have hp2 := hp.two_le
      nlinarith
    have hfib_rv := card_le_mul_card_of_fiberwise
      (fun (s : {y : V // goodY y} × (Rest2 → V)) (v : V) =>
        π (tripleV h3 s.1.1 z₀ (B (eU (s.1.1, (s.2, v))))) ≠ 1)
      p fun s => hfib_v s.1 s.2
    have hinj : Nat.card {q : ({y : V // goodY y} × (Rest2 → V)) × V //
          π (tripleV h3 q.1.1.1 z₀ (B (eU (q.1.1.1, (q.1.2, q.2))))) ≠ 1} ≤
        Nat.card {u : NonSec → V // good u} := by
      refine Nat.card_le_card_of_injective
        (fun q => ⟨eU (q.1.1.1.1, (q.1.1.2, q.1.2)), ?_, ?_⟩) ?_
      · have h0 : eU (q.1.1.1.1, (q.1.1.2, q.1.2)) idx0 = q.1.1.1.1 := by dsimp [eU]
        rw [h0]; exact q.1.1.1.2
      · have h0 : eU (q.1.1.1.1, (q.1.1.2, q.1.2)) idx0 = q.1.1.1.1 := by dsimp [eU]
        rw [h0]; exact q.2
      · intro q₁ q₂ h
        have h' := eU.injective (congrArg Subtype.val h)
        obtain ⟨h1, h2⟩ := Prod.mk.inj h'
        obtain ⟨h21, h22⟩ := Prod.mk.inj h2
        exact Subtype.ext (Prod.ext (Prod.ext (Subtype.ext h1) h21) h22)
    calc Nat.card (NonSec → V)
        = Nat.card (V × (Rest2 → V) × V) := (Nat.card_congr eU).symm
      _ = Nat.card V * (Nat.card (Rest2 → V) * Nat.card V) := by rw [Nat.card_prod, Nat.card_prod]
      _ ≤ (p ^ 2 * Nat.card {y : V // goodY y}) * (Nat.card (Rest2 → V) * Nat.card V) :=
          Nat.mul_le_mul_right _ hdens_Y
      _ = p ^ 2 * Nat.card (({y : V // goodY y} × (Rest2 → V)) × V) := by
          rw [Nat.card_prod, Nat.card_prod]; ring
      _ ≤ p ^ 2 * (p * Nat.card {q : ({y : V // goodY y} × (Rest2 → V)) × V //
            π (tripleV h3 q.1.1.1 z₀ (B (eU (q.1.1.1, (q.1.2, q.2))))) ≠ 1}) :=
          Nat.mul_le_mul_left _ hfib_rv
      _ ≤ p ^ 2 * (p * Nat.card {u : NonSec → V // good u}) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hinj)
      _ = p ^ 3 * Nat.card {u : NonSec → V // good u} := by ring
  refine fibreBoundWF_of_good_first_shift h3 hsmith hq_pos he_eq hf ht_card good ?_ ?_ hdens
    hWker
  · intro u hu
    exact surj_bracketAV_of_not_mem_pow_D hP h3 hcyc ht ht_card
      fun h => hu.1.1 ((hπ_iff _).mpr h)
  · dsimp only
    intro u hu
    exact card_sliceValue_for_fixed_u_of_triple hP h3 hcyc hsmith hq_pos he_eq hf he hu_e hn
      ht_card u z₀ (not_mem_pow_Dt_of_not_mem_pow_D hP h3 hcyc ht ht_card
        fun h => hu.2 ((hπ_iff _).mpr h))

/-- **Section 22.1, Subcase 1.2.** Use a repeated-endpoint triple for the shift at index `0`. -/
theorem cyclicUnitRow_subcase12 (hcyc : IsCyclic (thirdLayer (⊤ : Subgroup G)))
    {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {W : WordForm m}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    {e u_e : ℤ} {f : Fin q → ℤ} {r t : ℕ}
    (he_eq : e = diag ⟨0, hq_pos⟩) (hf : ∀ k, diag k = e * f k)
    (he : e = ((p ^ r : ℕ) : ℤ) * u_e) (hu_e : ¬ (p : ℤ) ∣ u_e)
    (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (ht : 1 ≤ t)
    (ht_card : Nat.card (thirdLayerMod h3 e).range = p ^ t)
    (hb0 : ¬ (p : ℤ) ∣ W.b ⟨0, by omega⟩)
    (hb_rest : ∀ i : Fin m, i.val ≠ 0 → (p : ℤ) ∣ W.b i)
    (hR1 : letI := thirdLayerCommGroup h3
      ∃ y₀ z₀ : G ⧸ commutator G,
        ¬ ∃ d : thirdLayer (⊤ : Subgroup G), d ^ p = tripleV h3 y₀ z₀ y₀)
    (hWker : letI := derivedThirdQuotCommGroup h3
      p ^ 2 ≤ Nat.card (powMonoidHom (p ^ r) : (commutator G ⧸ derivedThirdLayer G) →*
        commutator G ⧸ derivedThirdLayer G).ker) :
    FibreBoundWF G h3 W := by
  classical
  have hp : p.Prime := Fact.out
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  let : CommGroup (commutator G ⧸ derivedThirdLayer G) := derivedThirdQuotCommGroup h3
  let V := G ⧸ commutator G
  let NonSec := {i : Fin m // ¬ IsSecond q i}
  let idx0 : NonSec := ⟨⟨0, by omega⟩, not_isSecond_even hq ⟨0, hq_pos⟩⟩
  obtain ⟨π, _, hπ_iff⟩ := exists_mod_p_char_of_cyclic hP h3 hcyc ht ht_card
  obtain ⟨y₀, z₀, hy₀⟩ := hR1
  have hy₀_ne : toAdd (π (tripleV h3 y₀ z₀ y₀)) ≠ 0 :=
    fun h => hy₀ ((hπ_iff _).mp (toAdd.injective h))
  let Bz : V →* V →* Multiplicative (ZMod p) :=
    { toFun := fun a => π.comp (tripleV h3 a z₀)
      map_one' := MonoidHom.ext fun b => by
        change π (tripleV h3 1 z₀ b) = 1
        rw [map_one (tripleV h3), MonoidHom.one_apply, MonoidHom.one_apply, map_one]
      map_mul' := fun a₁ a₂ => MonoidHom.ext fun b => by
        change π (tripleV h3 (a₁ * a₂) z₀ b) = π (tripleV h3 a₁ z₀ b) * π (tripleV h3 a₂ z₀ b)
        rw [map_mul (tripleV h3), MonoidHom.mul_apply, MonoidHom.mul_apply, map_mul] }
  let Q : V → ZMod p := fun y => toAdd (Bz y y)
  have hQ_poly : IsPolyMap p 2 Q := IsPolyMap.bilin Bz (MonoidHom.id V) (MonoidHom.id V)
  have hdens_Y : Nat.card V ≤ p ^ 2 * Nat.card {y : V // Q y ≠ 0} := by
    have hsys := card_zeros_system_ne_ge (p := p) (hP.to_quotient (commutator G))
      (ι := Empty) (f := Empty.elim) (k := Empty.elim) (fun e => Empty.elim e)
      hQ_poly (r := 2) (by have := hp.two_le; omega) y₀ (fun e => Empty.elim e) hy₀_ne
    simp only [Fintype.sum_empty, add_zero] at hsys
    refine hsys.trans (Nat.mul_le_mul_left _ (le_of_eq ?_))
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ =>
      ⟨fun h => h.2, fun h => ⟨fun e => Empty.elim e, h⟩⟩)
  let good : (NonSec → V) → Prop := fun u => Q (u idx0) ≠ 0
  have hdens : Nat.card (NonSec → V) ≤ p ^ 2 * Nat.card {u : NonSec → V // good u} := by
    let Rest1 := {i : NonSec // i ≠ idx0}
    let eU : V × (Rest1 → V) ≃ (NonSec → V) :=
      { toFun := fun q i => if h0 : i = idx0 then q.1 else q.2 ⟨i, h0⟩
        invFun := fun u => (u idx0, fun i => u i.1)
        left_inv := fun ⟨y, r⟩ => Prod.ext (by dsimp only; exact dite_eq_left rfl)
          (funext fun ⟨i, hi⟩ => by dsimp only; exact dite_eq_right hi)
        right_inv := fun u => funext fun i => by
          dsimp only; by_cases h0 : i = idx0 <;> simp [h0] }
    have heq : Nat.card {u : NonSec → V // good u} =
        Nat.card {y : V // Q y ≠ 0} * Nat.card (Rest1 → V) := by
      rw [← Nat.card_prod]
      refine Nat.card_congr
        { toFun := fun u => (⟨u.1 idx0, u.2⟩, fun i => u.1 i.1)
          invFun := fun q => ⟨eU (q.1.1, q.2), by
            change Q (eU (q.1.1, q.2) idx0) ≠ 0
            rw [show eU (q.1.1, q.2) idx0 = q.1.1 by dsimp [eU]]
            exact q.1.2⟩
          left_inv := fun u => Subtype.ext (eU.right_inv u.1)
          right_inv := fun ⟨⟨y, hy⟩, r⟩ => Prod.ext
            (Subtype.ext (by dsimp [eU]))
            (funext fun ⟨i, hi⟩ => by dsimp [eU]; exact dite_eq_right hi) }
    rw [heq, ← Nat.card_congr eU, Nat.card_prod, ← mul_assoc]
    exact Nat.mul_le_mul_right _ hdens_Y
  refine fibreBoundWF_of_good_first_shift h3 hsmith hq_pos he_eq hf ht_card good ?_ ?_ hdens
    hWker
  · intro u hu
    obtain ⟨g₁, hg₁⟩ := QuotientGroup.mk'_surjective (commutator G) (u idx0)
    obtain ⟨g₂, hg₂⟩ := QuotientGroup.mk'_surjective (commutator G) z₀
    refine surj_bracketAV_of_not_mem_pow_D hP h3 hcyc ht ht_card (a := pairOf g₁ g₂) fun h => ?_
    apply hu
    have htr : bracketAV h3 (pairOf g₁ g₂) (u idx0) = tripleV h3 (u idx0) z₀ (u idx0) := by
      rw [← hg₁, ← hg₂, tripleV_eq_bracketAV h3 g₁ g₂]
    rw [htr] at h
    exact congrArg toAdd ((hπ_iff _).mpr h)
  · dsimp only
    intro u hu
    refine card_sliceValue_for_fixed_u_of_triple hP h3 hcyc hsmith hq_pos he_eq hf he hu_e hn
      ht_card u z₀ (not_mem_pow_Dt_of_not_mem_pow_D hP h3 hcyc ht ht_card ?_)
    dsimp only
    intro hpow
    have hπ0 : π (tripleV h3 (u idx0) z₀ (∏ i : NonSec, u i ^ W.b i.1)) = 1 :=
      (hπ_iff _).mpr hpow
    rw [map_prod (tripleV h3 (u idx0) z₀), map_prod π,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx0)] at hπ0
    have hrest1 : (∏ i ∈ (Finset.univ : Finset NonSec).erase idx0,
        π (tripleV h3 (u idx0) z₀ (u i ^ W.b i.1))) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hne : i.1.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Subtype.ext (Fin.ext h))
      obtain ⟨bi, hbi⟩ := hb_rest i.1 hne
      rw [hbi, map_zpow, map_zpow, zpow_mul, zpow_natCast]
      have hp1 : π (tripleV h3 (u idx0) z₀ (u i)) ^ p = 1 := by
        rw [← map_pow]; exact (hπ_iff _).mpr ⟨_, rfl⟩
      rw [hp1, one_zpow]
    rw [hrest1, mul_one, map_zpow, map_zpow] at hπ0
    have hz0 : ((W.b ⟨0, by omega⟩ : ZMod p) * Q (u idx0)) = 0 := by
      have h1 := congrArg toAdd hπ0
      rw [toAdd_zpow, zsmul_eq_mul, toAdd_one] at h1
      exact h1
    have hbnz : (W.b ⟨0, by omega⟩ : ZMod p) ≠ 0 := fun h =>
      hb0 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    exact (mul_ne_zero hbnz hu) hz0

/-- If `∀ y z, tripleV h3 y z y ∈ D ^ p` and `t ≥ 1`, then `p = 3`. -/
theorem prime_eq_three_of_tripleV_alt (hcyc : IsCyclic (thirdLayer (⊤ : Subgroup G)))
    {e : ℤ} {t : ℕ} (ht : 1 ≤ t) (ht_card : Nat.card (thirdLayerMod h3 e).range = p ^ t)
    (halt : letI := thirdLayerCommGroup h3
      ∀ y z : G ⧸ commutator G,
        ∃ d : thirdLayer (⊤ : Subgroup G), d ^ p = tripleV h3 y z y) :
    p = 3 := by
  have hp : p.Prime := Fact.out
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  obtain ⟨π, _, hπ_iff⟩ := exists_mod_p_char_of_cyclic hP h3 hcyc ht ht_card
  obtain ⟨x, y, z, hxyz⟩ := exists_tripleV_not_mem_pow_p hP h3 hcyc ht ht_card
  let T₁ : (G ⧸ commutator G) → (G ⧸ commutator G) → (G ⧸ commutator G) → ZMod p :=
    fun a b c => toAdd (π (tripleV h3 a b c))
  have h13 : ∀ a b : G ⧸ commutator G, T₁ a b a = 0 := fun a b =>
    congrArg toAdd ((hπ_iff _).mpr (halt a b))
  have hswap12 : ∀ a b c, T₁ b a c = -T₁ a b c := fun a b c => by
    have h1 := tripleV_self h3 (a * b) c
    rw [map_mul (tripleV h3), MonoidHom.mul_apply, MonoidHom.mul_apply,
      map_mul, MonoidHom.mul_apply, map_mul, MonoidHom.mul_apply,
      tripleV_self h3, tripleV_self h3, one_mul, mul_one] at h1
    have h2 := congrArg (fun d => toAdd (π d)) h1
    rw [map_mul, map_one, toAdd_mul, toAdd_one] at h2
    exact eq_neg_of_add_eq_zero_right h2
  have hswap13 : ∀ a b c, T₁ c b a = -T₁ a b c := fun a b c => by
    have h1 := h13 (a * c) b
    have hexp : T₁ (a * c) b (a * c) = T₁ a b a + T₁ a b c + T₁ c b a + T₁ c b c := by
      dsimp only [T₁]
      rw [map_mul (tripleV h3), MonoidHom.mul_apply, MonoidHom.mul_apply,
        map_mul (tripleV h3 a b), map_mul (tripleV h3 c b),
        map_mul π, map_mul π, map_mul π, toAdd_mul, toAdd_mul, toAdd_mul]
      ring
    rw [hexp, h13 a b, h13 c b, zero_add, add_zero] at h1
    exact eq_neg_of_add_eq_zero_right h1
  have hcyc2 : T₁ z x y = T₁ x y z := by
    rw [hswap13 y x z, hswap12 x y z, neg_neg]
  have hcyc1 : T₁ y z x = T₁ x y z := by
    rw [hswap13 x z y, hswap12 z x y, neg_neg, hcyc2]
  have hjac : T₁ x y z + T₁ y z x + T₁ z x y = 0 := by
    have h1 := congrArg (fun d => toAdd (π d)) (tripleV_jacobi h3 x y z)
    rw [map_mul π, map_mul π, map_one π, toAdd_mul, toAdd_mul, toAdd_one] at h1
    exact h1
  rw [hcyc1, hcyc2] at hjac
  have h3T : (3 : ZMod p) * T₁ x y z = 0 := by
    calc (3 : ZMod p) * T₁ x y z = T₁ x y z + T₁ x y z + T₁ x y z := by ring
      _ = 0 := hjac
  have hTne : T₁ x y z ≠ 0 := fun h => hxyz ((hπ_iff _).mp (toAdd.injective h))
  have h30 : (3 : ZMod p) = 0 := (mul_eq_zero.mp h3T).resolve_right hTne
  have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h30
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdvd

/-- **Section 22.1, Subcase 1.3 (first bullet).** Use the pairing with `A₀` and inversion. -/
theorem cyclicUnitRow_subcase13a (hp3 : p = 3)
    (hcyc : IsCyclic (thirdLayer (⊤ : Subgroup G)))
    {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {W : WordForm m}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    {e u_e : ℤ} {f : Fin q → ℤ} {r t : ℕ}
    (he_eq : e = diag ⟨0, hq_pos⟩) (hf : ∀ k, diag k = e * f k)
    (he : e = ((p ^ r : ℕ) : ℤ) * u_e)
    (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (ht : 1 ≤ t)
    (ht_card : Nat.card (thirdLayerMod h3 e).range = p ^ t)
    (hb0 : ¬ (p : ℤ) ∣ W.b ⟨0, by omega⟩)
    (hb_rest : ∀ i : Fin m, i.val ≠ 0 → (p : ℤ) ∣ W.b i)
    (hA0 : letI := thirdLayerCommGroup h3
      ∃ a₀ : commutator G, a₀ ^ W.n ∈ derivedThirdLayer G ∧
        ∃ y₀ : G ⧸ commutator G,
          ¬ ∃ d : thirdLayer (⊤ : Subgroup G), d ^ p = bracketAV h3 a₀ y₀)
    (hWker : letI := derivedThirdQuotCommGroup h3
      p ≤ Nat.card (powMonoidHom (p ^ r) : (commutator G ⧸ derivedThirdLayer G) →*
        commutator G ⧸ derivedThirdLayer G).ker) :
    FibreBoundWF G h3 W := by
  classical
  have hp : p.Prime := Fact.out
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
  let : CommGroup (commutator G ⧸ derivedThirdLayer G) := derivedThirdQuotCommGroup h3
  let V := G ⧸ commutator G
  let NonSec := {i : Fin m // ¬ IsSecond q i}
  let idx0 : NonSec := ⟨⟨0, by omega⟩, not_isSecond_even hq ⟨0, hq_pos⟩⟩
  obtain ⟨π, _, hπ_iff⟩ := exists_mod_p_char_of_cyclic hP h3 hcyc ht ht_card
  obtain ⟨a₀, ha₀_D, y₀, hy₀⟩ := hA0
  let d₀ : thirdLayer (⊤ : Subgroup G) := ⟨(a₀ ^ W.n : commutator G).1, ha₀_D⟩
  have hd₀_mk : QuotientGroup.mk' (endpointPower h3 e) (a₀ ^ W.n) = thirdLayerMod h3 e d₀ := rfl
  let w₀ : Fin q → V := fun _ => 1
  have hΔ₀_one : endpointToDerivedQuot h3 e
      (QuotientGroup.mk' (endpointPower h3 e) (a₀ ^ W.n) *
        ∏ k : Fin q, pairPow h3 e (1 : V) (w₀ k ^ p) ^ f k) = 1 := by
    have hprod : (∏ k : Fin q, pairPow h3 e (1 : V) (w₀ k ^ p) ^ f k) = 1 :=
      Finset.prod_eq_one fun k _ => by simp [w₀]
    rw [hprod, mul_one, hd₀_mk, ← MonoidHom.mem_ker, ker_endpointToDerivedQuot h3 e]
    exact ⟨d₀, rfl⟩
  let good : (NonSec → V) → Prop := fun u =>
    π (bracketAV h3 a₀ (u idx0)) ≠ 1 ∧
    π (d₀ * linTail h3 W.b a₀ (combineFS hq u 1)) ≠ 1
  -- Density of `good` is at least `1 / 3` using the involution `u idx0 ↦ (u idx0)⁻¹`.
  have hdens : Nat.card (NonSec → V) ≤ p * Nat.card {u : NonSec → V // good u} := by
    have := Fintype.ofFinite (NonSec → V)
    let S₁ : Finset (NonSec → V) := Finset.univ.filter fun u => π (bracketAV h3 a₀ (u idx0)) ≠ 1
    let S₂ : Finset (NonSec → V) := Finset.univ.filter good
    let ι : (NonSec → V) ≃ (NonSec → V) :=
      { toFun := fun u i => if i = idx0 then (u idx0)⁻¹ else u i
        invFun := fun u i => if i = idx0 then (u idx0)⁻¹ else u i
        left_inv := fun u => funext fun i => by
          dsimp only; by_cases h : i = idx0
          · rw [ite_eq_left h, ite_eq_left rfl, inv_inv, h]
          · rw [ite_eq_right h, ite_eq_right h]
        right_inv := fun u => funext fun i => by
          dsimp only; by_cases h : i = idx0
          · rw [ite_eq_left h, ite_eq_left rfl, inv_inv, h]
          · rw [ite_eq_right h, ite_eq_right h] }
    have hS₁_card : 2 * Nat.card (NonSec → V) ≤ 3 * S₁.card := by
      let χ : (NonSec → V) →* Multiplicative (ZMod p) :=
        { toFun := fun u => π (bracketAV h3 a₀ (u idx0))
          map_one' := by change π (bracketAV h3 a₀ 1) = 1; rw [map_one, map_one]
          map_mul' := fun u₁ u₂ => by
            change π (bracketAV h3 a₀ (u₁ idx0 * u₂ idx0)) = _
            rw [map_mul, map_mul] }
      have hχ_surj : Function.Surjective χ := by
        have hne : toAdd (π (bracketAV h3 a₀ y₀)) ≠ 0 :=
          fun h => hy₀ ((hπ_iff _).mp (toAdd.injective h))
        intro z
        obtain ⟨k, hk⟩ := ZMod.intCast_surjective (toAdd z * (toAdd (π (bracketAV h3 a₀ y₀)))⁻¹)
        refine ⟨fun _ => y₀ ^ k, toAdd.injective ?_⟩
        change toAdd (π (bracketAV h3 a₀ (y₀ ^ k))) = toAdd z
        rw [map_zpow, map_zpow, toAdd_zpow, zsmul_eq_mul, hk, mul_assoc, inv_mul_cancel₀ hne,
          mul_one]
      have hU_eq : Nat.card (NonSec → V) = 3 * Nat.card χ.ker := by
        have hq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective χ hχ_surj).toEquiv
        rw [Nat.card_eq_fintype_card (α := Multiplicative (ZMod p)),
          Fintype.card_multiplicative, ZMod.card] at hq
        have hq3 : Nat.card ((NonSec → V) ⧸ χ.ker) = 3 := hq.trans hp3
        rw [Subgroup.card_eq_card_quotient_mul_card_subgroup χ.ker, hq3]
      have hcompl : Nat.card χ.ker + S₁.card = Nat.card (NonSec → V) := by
        have h1 : Nat.card χ.ker = (Finset.univ.filter fun u : NonSec → V =>
            π (bracketAV h3 a₀ (u idx0)) = 1).card := by
          have := Fintype.ofFinite χ.ker
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
        rw [h1, Nat.card_eq_fintype_card]
        exact Finset.card_filter_add_card_filter_not _
      omega
    have hι_mem : ∀ u ∈ S₁, u ∈ S₂ ∨ ι u ∈ S₂ := fun u hu => by
      have hu1 : π (bracketAV h3 a₀ (u idx0)) ≠ 1 := (Finset.mem_filter.mp hu).2
      have hlin_mod : ∀ v : NonSec → V,
          π (linTail h3 W.b a₀ (combineFS hq v 1)) =
            π (bracketAV h3 a₀ (v idx0)) ^ W.b ⟨0, by omega⟩ := fun v => by
        change π (∏ i : Fin m, bracketAV h3 a₀ (combineFS hq v 1 i) ^ W.b i) = _
        rw [map_prod π,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin m))]
        have h0 : combineFS hq v 1 ⟨0, by omega⟩ = v idx0 :=
          combineFS_even hq v 1 ⟨0, hq_pos⟩
        have hrest : (∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m),
            π (bracketAV h3 a₀ (combineFS hq v 1 i) ^ W.b i)) = 1 := by
          refine Finset.prod_eq_one fun i hi => ?_
          have hne : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
          obtain ⟨bi, hbi⟩ := hb_rest i hne
          rw [hbi, zpow_mul, zpow_natCast, map_zpow]
          have hp1 : π (bracketAV h3 a₀ (combineFS hq v 1 i) ^ p) = 1 :=
            (hπ_iff _).mpr ⟨_, rfl⟩
          rw [hp1, one_zpow]
        rw [h0, hrest, mul_one, map_zpow]
      by_cases hg : π (d₀ * linTail h3 W.b a₀ (combineFS hq u 1)) ≠ 1
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1, hg⟩)
      · push Not at hg
        right
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · change π (bracketAV h3 a₀ (if idx0 = idx0 then (u idx0)⁻¹ else u idx0)) ≠ 1
          rw [ite_eq_left rfl, map_inv, map_inv, inv_ne_one]; exact hu1
        · intro hbad
          rw [map_mul, hlin_mod] at hg hbad
          have hι0 : ι u idx0 = (u idx0)⁻¹ := by dsimp [ι]
          rw [hι0, map_inv, map_inv, inv_zpow] at hbad
          have hsq : (π (bracketAV h3 a₀ (u idx0)) ^ W.b ⟨0, by omega⟩) ^ 2 = 1 := by
            have h1 : (π d₀ * π (bracketAV h3 a₀ (u idx0)) ^ W.b ⟨0, by omega⟩) *
                (π d₀ * (π (bracketAV h3 a₀ (u idx0)) ^ W.b ⟨0, by omega⟩)⁻¹)⁻¹ = 1 := by
              rw [hg, hbad, inv_one, mul_one]
            rw [mul_inv, inv_inv] at h1
            calc (π (bracketAV h3 a₀ (u idx0)) ^ W.b ⟨0, by omega⟩) ^ 2
                = π d₀ * π (bracketAV h3 a₀ (u idx0)) ^ W.b ⟨0, by omega⟩ *
                    ((π d₀)⁻¹ * π (bracketAV h3 a₀ (u idx0)) ^ W.b ⟨0, by omega⟩) := by
                      rw [mul_mul_mul_comm, mul_inv_cancel, one_mul, sq]
              _ = 1 := h1
          have hz0 : (2 : ZMod p) * ((W.b ⟨0, by omega⟩ : ZMod p) *
              toAdd (π (bracketAV h3 a₀ (u idx0)))) = 0 := by
            have h1 := congrArg toAdd hsq
            rw [toAdd_pow, toAdd_zpow, nsmul_eq_mul, zsmul_eq_mul, toAdd_one] at h1
            exact h1
          have h2ne : (2 : ZMod p) ≠ 0 := by
            intro h
            have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
            rw [hp3] at hd; omega
          have hbne : (W.b ⟨0, by omega⟩ : ZMod p) ≠ 0 := fun h =>
            hb0 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
          have hune : toAdd (π (bracketAV h3 a₀ (u idx0))) ≠ 0 :=
            fun h => hu1 (toAdd.injective h)
          exact mul_ne_zero h2ne (mul_ne_zero hbne hune) hz0
    have hS₁_le : S₁.card ≤ 2 * S₂.card := by
      have hsub : S₁ ⊆ S₂ ∪ S₂.image ι := fun u hu => by
        rcases hι_mem u hu with h | h
        · exact Finset.mem_union_left _ h
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ι u, h, ?_⟩)
          exact ι.left_inv u
      calc S₁.card ≤ (S₂ ∪ S₂.image ι).card := Finset.card_le_card hsub
        _ ≤ S₂.card + (S₂.image ι).card := Finset.card_union_le _ _
        _ ≤ S₂.card + S₂.card := Nat.add_le_add_left Finset.card_image_le _
        _ = 2 * S₂.card := by ring
    have hS₂_eq : Nat.card {u : NonSec → V // good u} = S₂.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hp3, hS₂_eq]
    omega
  have hNe : ((p ^ r : ℕ) : ℤ) ∣ e := ⟨u_e, he⟩
  have hNn : ((p ^ r : ℕ) : ℤ) ∣ W.n := by
    obtain ⟨k, hk⟩ := hn
    exact ⟨(p : ℤ) * k, by rw [hk, pow_succ]; push_cast; ring⟩
  refine fibreBoundWF_of_good_first_shift h3 hsmith hq_pos he_eq hf ht_card good ?_ ?_ hdens
    hWker
  · intro u hu
    exact surj_bracketAV_of_not_mem_pow_D hP h3 hcyc ht ht_card
      fun h => hu.1 ((hπ_iff _).mpr h)
  · dsimp only
    intro u hu
    refine card_sliceValue_for_fixed_u_of_shift hP h3 hcyc hsmith hNe hNn ht_card u a₀ w₀ ?_ ?_
    · dsimp only
      have hprod : (∏ k : Fin q, pairPow h3 e
          (u ⟨⟨2 * k.val, by omega⟩, not_isSecond_even hq k⟩) (w₀ k ^ p) ^ f k) = 1 :=
        Finset.prod_eq_one fun k _ => by simp [w₀]
      rw [hprod, mul_one, hd₀_mk, ← MonoidHom.mem_ker, ker_endpointToDerivedQuot h3 e]
      exact ⟨d₀, rfl⟩
    · dsimp only
      have hprod : (∏ k : Fin q, pairPow h3 e
          (u ⟨⟨2 * k.val, by omega⟩, not_isSecond_even hq k⟩) (w₀ k ^ p) ^ f k) = 1 :=
        Finset.prod_eq_one fun k _ => by simp [w₀]
      rw [hprod, mul_one, hd₀_mk, ← map_mul]
      exact not_mem_pow_Dt_of_not_mem_pow_D hP h3 hcyc ht ht_card fun h => hu.2 ((hπ_iff _).mpr h)

/-- **Section 22.1, Subcase 1.3 (second bullet arithmetic):** at `p = 3`, if `T₁` is totally
alternating modulo `3` and `[A₀, G] ≤ D ^ 3` (where `A₀ = {a ∈ A | a ^ W.n ∈ D}`), with
`3 ^ (r + 1) ∣ W.n`, then `3 ^ (3 * r) ≤ |W[3 ^ r]|`. -/
theorem card_torsion_ge_cube_of_alt_ker
    (hcyc : IsCyclic (thirdLayer (⊤ : Subgroup G)))
    {e n : ℤ} {r t : ℕ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n)
    (ht : 1 ≤ t) (ht_card : Nat.card (thirdLayerMod h3 e).range = p ^ t)
    (halt : letI := thirdLayerCommGroup h3
      ∀ y z : G ⧸ commutator G,
        ∃ d : thirdLayer (⊤ : Subgroup G), d ^ p = tripleV h3 y z y)
    (hker : letI := thirdLayerCommGroup h3
      ∀ a : commutator G, a ^ n ∈ derivedThirdLayer G → ∀ v : G ⧸ commutator G,
        ∃ d : thirdLayer (⊤ : Subgroup G), d ^ p = bracketAV h3 a v) :
    letI := derivedThirdQuotCommGroup h3
    p ^ (3 * r) ≤ Nat.card (powMonoidHom (p ^ r) : (commutator G ⧸ derivedThirdLayer G) →*
      commutator G ⧸ derivedThirdLayer G).ker := by
  classical
  have hp : p.Prime := Fact.out
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  let : CommGroup (commutator G ⧸ derivedThirdLayer G) := derivedThirdQuotCommGroup h3
  let Wg := commutator G ⧸ derivedThirdLayer G
  obtain ⟨π, _, hπ_iff⟩ := exists_mod_p_char_of_cyclic hP h3 hcyc ht ht_card
  obtain ⟨v₁, v₂, v₃, hv123⟩ := exists_tripleV_not_mem_pow_p hP h3 hcyc ht ht_card
  -- For any `v : V`, `a ↦ π(bracketAV a v)` descends to `Wg →* Multiplicative (ZMod p)`.
  let γ : (G ⧸ commutator G) → Wg →* Multiplicative (ZMod p) := fun v =>
    QuotientGroup.lift (derivedThirdLayer G) (π.comp ((bracketAV h3).flip v)) fun a ha => by
      change π (bracketAV h3 a v) = 1
      have h1 : bracketAV h3 a v = 1 := by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
        refine Subtype.ext ?_
        rw [coe_bracketAV, Subgroup.coe_one, commutatorElement_eq_one_iff_mul_comm]
        exact (Subgroup.mem_center_iff.mp (h3 ha) g).symm
      rw [h1, map_one]
  have hγ_mk : ∀ (v : G ⧸ commutator G) (a : commutator G),
      γ v (QuotientGroup.mk' (derivedThirdLayer G) a) = π (bracketAV h3 a v) := fun _ _ => rfl
  let Φ : Wg →* Multiplicative (ZMod p) × Multiplicative (ZMod p) × Multiplicative (ZMod p) :=
    (γ v₃).prod ((γ v₁).prod (γ v₂))
  have hΦ_surj : Function.Surjective Φ := by
    obtain ⟨g₁, hg₁⟩ := QuotientGroup.mk'_surjective (commutator G) v₁
    obtain ⟨g₂, hg₂⟩ := QuotientGroup.mk'_surjective (commutator G) v₂
    obtain ⟨g₃, hg₃⟩ := QuotientGroup.mk'_surjective (commutator G) v₃
    let pW : G → G → Wg := fun a b => QuotientGroup.mk' (derivedThirdLayer G) (pairOf a b)
    let T₁ : (G ⧸ commutator G) → (G ⧸ commutator G) → (G ⧸ commutator G) → ZMod p :=
      fun a b c => toAdd (π (tripleV h3 a b c))
    have h13 : ∀ a b : G ⧸ commutator G, T₁ a b a = 0 := fun a b =>
      congrArg toAdd ((hπ_iff _).mpr (halt a b))
    have hswap12 : ∀ a b c, T₁ b a c = -T₁ a b c := fun a b c => by
      have h1 := tripleV_self h3 (a * b) c
      rw [map_mul (tripleV h3), MonoidHom.mul_apply, MonoidHom.mul_apply,
        map_mul, MonoidHom.mul_apply, map_mul, MonoidHom.mul_apply,
        tripleV_self h3, tripleV_self h3, one_mul, mul_one] at h1
      have h2 := congrArg (fun d => toAdd (π d)) h1
      rw [map_mul π, map_one π, toAdd_mul, toAdd_one] at h2
      exact eq_neg_of_add_eq_zero_right h2
    have hswap13 : ∀ a b c, T₁ c b a = -T₁ a b c := fun a b c => by
      have h1 := h13 (a * c) b
      have hexp : T₁ (a * c) b (a * c) = T₁ a b a + T₁ a b c + T₁ c b a + T₁ c b c := by
        dsimp only [T₁]
        rw [map_mul (tripleV h3), MonoidHom.mul_apply, MonoidHom.mul_apply,
          map_mul (tripleV h3 a b), map_mul (tripleV h3 c b),
          map_mul π, map_mul π, map_mul π, toAdd_mul, toAdd_mul, toAdd_mul]
        ring
      rw [hexp, h13 a b, h13 c b, zero_add, add_zero] at h1
      exact eq_neg_of_add_eq_zero_right h1
    have hcyc2 : ∀ a b c, T₁ c a b = T₁ a b c := fun a b c => by
      rw [hswap13 b a c, hswap12 a b c, neg_neg]
    have hcyc1 : ∀ a b c, T₁ b c a = T₁ a b c := fun a b c => by
      rw [hswap13 a c b, hswap12 c a b, neg_neg, hcyc2]
    have hdiag : ∀ a b : G,
        γ (QuotientGroup.mk' (commutator G) b) (pW a b) = 1 ∧
        γ (QuotientGroup.mk' (commutator G) a) (pW a b) = 1 := fun a b => by
      constructor
      · rw [show pW a b = QuotientGroup.mk' (derivedThirdLayer G) (pairOf a b) from rfl, hγ_mk,
          ← tripleV_eq_bracketAV h3 a b]
        apply toAdd.injective
        change T₁ _ _ _ = 0
        rw [hswap12, h13, neg_zero]
      · rw [show pW a b = QuotientGroup.mk' (derivedThirdLayer G) (pairOf a b) from rfl, hγ_mk,
          ← tripleV_eq_bracketAV h3 a b]
        exact (hπ_iff _).mpr (halt _ _)
    let c₀ : ZMod p := T₁ v₁ v₂ v₃
    have hc₀ : c₀ ≠ 0 := fun h => hv123 ((hπ_iff _).mp (toAdd.injective h))
    have h12 : Φ (pW g₁ g₂) = (ofAdd c₀, (1, 1)) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change γ v₃ (QuotientGroup.mk' (derivedThirdLayer G) (pairOf g₁ g₂)) = ofAdd c₀
        rw [hγ_mk, ← tripleV_eq_bracketAV h3 g₁ g₂ v₃, hg₁, hg₂]
        exact (ofAdd_toAdd _).symm
      · change γ v₁ (pW g₁ g₂) = 1
        rw [← hg₁]; exact (hdiag g₁ g₂).2
      · change γ v₂ (pW g₁ g₂) = 1
        rw [← hg₂]; exact (hdiag g₁ g₂).1
    have h23 : Φ (pW g₂ g₃) = (1, (ofAdd c₀, 1)) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change γ v₃ (pW g₂ g₃) = 1
        rw [← hg₃]; exact (hdiag g₂ g₃).1
      · change γ v₁ (QuotientGroup.mk' (derivedThirdLayer G) (pairOf g₂ g₃)) = ofAdd c₀
        rw [hγ_mk, ← tripleV_eq_bracketAV h3 g₂ g₃ v₁, hg₂, hg₃]
        apply toAdd.injective
        rw [toAdd_ofAdd]
        exact hcyc1 v₁ v₂ v₃
      · change γ v₂ (pW g₂ g₃) = 1
        rw [← hg₂]; exact (hdiag g₂ g₃).2
    have h31 : Φ (pW g₃ g₁) = (1, (1, ofAdd c₀)) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change γ v₃ (pW g₃ g₁) = 1
        rw [← hg₃]; exact (hdiag g₃ g₁).2
      · change γ v₁ (pW g₃ g₁) = 1
        rw [← hg₁]; exact (hdiag g₃ g₁).1
      · change γ v₂ (QuotientGroup.mk' (derivedThirdLayer G) (pairOf g₃ g₁)) = ofAdd c₀
        rw [hγ_mk, ← tripleV_eq_bracketAV h3 g₃ g₁ v₂, hg₃, hg₁]
        apply toAdd.injective
        rw [toAdd_ofAdd]
        exact hcyc2 v₁ v₂ v₃
    rintro ⟨z₁, z₂, z₃⟩
    obtain ⟨k₁, hk₁⟩ := ZMod.intCast_surjective (toAdd z₁ * c₀⁻¹)
    obtain ⟨k₂, hk₂⟩ := ZMod.intCast_surjective (toAdd z₂ * c₀⁻¹)
    obtain ⟨k₃, hk₃⟩ := ZMod.intCast_surjective (toAdd z₃ * c₀⁻¹)
    refine ⟨pW g₁ g₂ ^ k₁ * pW g₂ g₃ ^ k₂ * pW g₃ g₁ ^ k₃, ?_⟩
    rw [map_mul, map_mul, map_zpow, map_zpow, map_zpow, h12, h23, h31]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change ofAdd c₀ ^ k₁ * 1 ^ k₂ * 1 ^ k₃ = z₁
      rw [one_zpow, one_zpow, mul_one, mul_one]
      exact toAdd.injective (by rw [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, hk₁, mul_assoc,
        inv_mul_cancel₀ hc₀, mul_one])
    · change 1 ^ k₁ * ofAdd c₀ ^ k₂ * 1 ^ k₃ = z₂
      rw [one_zpow, one_zpow, one_mul, mul_one]
      exact toAdd.injective (by rw [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, hk₂, mul_assoc,
        inv_mul_cancel₀ hc₀, mul_one])
    · change 1 ^ k₁ * 1 ^ k₂ * ofAdd c₀ ^ k₃ = z₃
      rw [one_zpow, one_zpow, one_mul, one_mul]
      exact toAdd.injective (by rw [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, hk₃, mul_assoc,
        inv_mul_cancel₀ hc₀, mul_one])
  -- `W[p ^ (r + 1)] ≤ Φ.ker`, so `W ^ (p ^ k)` has `|W ^ (p ^ k) / W ^ (p ^ (k + 1))| ≥ p ^ 3`
  -- for every `k < r`, hence `|W[p ^ r]| ≥ p ^ (3 * r)`.
  have hker_le : (powMonoidHom (p ^ (r + 1)) : Wg →* Wg).ker ≤ Φ.ker := by
    intro w hw
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (derivedThirdLayer G) w
    have ha_pr1 : a ^ (p ^ (r + 1)) ∈ derivedThirdLayer G := by
      have h1 : QuotientGroup.mk' (derivedThirdLayer G) (a ^ (p ^ (r + 1))) = 1 := by
        rw [map_pow]; exact hw
      exact (QuotientGroup.eq_one_iff _).mp h1
    obtain ⟨kn, hkn⟩ := hn
    have ha_n : a ^ n ∈ derivedThirdLayer G := by
      rw [hkn, zpow_mul, zpow_natCast]
      exact zpow_mem ha_pr1 kn
    have hγ1 : ∀ v, γ v (QuotientGroup.mk' (derivedThirdLayer G) a) = 1 := fun v =>
      (hπ_iff _).mpr (hker a ha_n v)
    exact Prod.ext (hγ1 v₃) (Prod.ext (hγ1 v₁) (hγ1 v₂))
  -- For `k < r`, `Φ` factors through the `p ^ k` power map.
  -- The kernel of the `p`-power map on its image has order `|(W ^ (p ^ k))[p]| ≥ p ^ 3`.
  have hstep : ∀ k : ℕ, k < r →
      p ^ 3 * Nat.card (powMonoidHom (p ^ k) : Wg →* Wg).ker ≤
        Nat.card (powMonoidHom (p ^ (k + 1)) : Wg →* Wg).ker := by
    intro k hk
    let P_k : Subgroup Wg := (powMonoidHom (p ^ k) : Wg →* Wg).range
    let ψ_k : (powMonoidHom (p ^ (k + 1)) : Wg →* Wg).ker →*
        (powMonoidHom p : P_k →* P_k).ker :=
      { toFun := fun x => ⟨⟨x.1 ^ (p ^ k), ⟨x.1, rfl⟩⟩, Subtype.ext (by
          change (x.1 ^ (p ^ k)) ^ p = 1
          rw [← pow_mul, ← pow_succ]; exact x.2)⟩
        map_one' := Subtype.ext (Subtype.ext (one_pow _))
        map_mul' := fun x y => Subtype.ext (Subtype.ext (mul_pow x.1 y.1 _)) }
    have hψ_surj : Function.Surjective ψ_k := by
      rintro ⟨⟨_, x, rfl⟩, hx⟩
      refine ⟨⟨x, ?_⟩, Subtype.ext (Subtype.ext rfl)⟩
      change x ^ (p ^ (k + 1)) = 1
      rw [pow_succ, pow_mul]
      exact congrArg Subtype.val hx
    have hψ_ker : Nat.card ψ_k.ker = Nat.card (powMonoidHom (p ^ k) : Wg →* Wg).ker := by
      refine Nat.card_congr
        { toFun := fun x => ⟨x.1.1, congrArg Subtype.val (congrArg Subtype.val x.2)⟩
          invFun := fun x => ⟨⟨x.1, by
            have hx : x.1 ^ (p ^ k) = 1 := x.2
            change x.1 ^ (p ^ (k + 1)) = 1
            rw [pow_succ, pow_mul, hx, one_pow]⟩, Subtype.ext (Subtype.ext x.2)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hcard_mul : Nat.card (powMonoidHom (p ^ (k + 1)) : Wg →* Wg).ker =
        Nat.card (powMonoidHom p : P_k →* P_k).ker *
          Nat.card (powMonoidHom (p ^ k) : Wg →* Wg).ker := by
      have hq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ_k hψ_surj).toEquiv
      rw [Subgroup.card_eq_card_quotient_mul_card_subgroup ψ_k.ker, hq, hψ_ker]
    -- Show `p ^ 3 ≤ Nat.card (powMonoidHom p : P_k →* P_k).ker = [P_k : P_k ^ p]`.
    have hPk_tor : Nat.card (powMonoidHom p : P_k →* P_k).ker =
        Nat.card (P_k ⧸ (powMonoidHom p : P_k →* P_k).range) := by
      have h1 := Subgroup.card_ker_mul_card_range (powMonoidHom p : P_k →* P_k)
      have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup
        (powMonoidHom p : P_k →* P_k).range
      rw [mul_comm] at h1 h2
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h1.trans h2)
    -- Define surjective hom `P_k ⧸ P_k ^ p →* (ZMod p)^3`: lift `x ∈ P_k` to `w ∈ Wg` with
    -- `w ^ (p ^ k) = x` and send to `Φ w` (well-defined because `w ^ (p ^ k) = 1 ⇒ w ∈ Φ.ker`!).
    have hstep_surj : ∃ η : P_k →*
        Multiplicative (ZMod p) × Multiplicative (ZMod p) × Multiplicative (ZMod p),
        Function.Surjective η ∧ (powMonoidHom p : P_k →* P_k).range ≤ η.ker := by
      let π_k : Wg →* P_k := (powMonoidHom (p ^ k) : Wg →* Wg).rangeRestrict
      have hker_sub : π_k.ker ≤ Φ.ker := fun w hw => by
        have hw1 : w ^ (p ^ k) = 1 := congrArg Subtype.val hw
        apply hker_le
        change w ^ (p ^ (r + 1)) = 1
        rw [show r + 1 = k + (r + 1 - k) by omega, pow_add, pow_mul, hw1, one_pow]
      let eIso := QuotientGroup.quotientKerEquivOfSurjective π_k
        (powMonoidHom (p ^ k) : Wg →* Wg).rangeRestrict_surjective
      let η : P_k →* Multiplicative (ZMod p) × Multiplicative (ZMod p) × Multiplicative (ZMod p) :=
        (QuotientGroup.lift π_k.ker Φ hker_sub).comp eIso.symm.toMonoidHom
      refine ⟨η, fun z => ?_, ?_⟩
      · obtain ⟨w, rfl⟩ := hΦ_surj z
        refine ⟨π_k w, ?_⟩
        change QuotientGroup.lift π_k.ker Φ hker_sub (eIso.symm (π_k w)) = Φ w
        have heq : eIso.symm (π_k w) = QuotientGroup.mk' π_k.ker w := by
          apply eIso.injective; rw [eIso.apply_symm_apply]; rfl
        rw [heq]; rfl
      · rintro _ ⟨x, rfl⟩
        obtain ⟨w, hw⟩ := (powMonoidHom (p ^ k) : Wg →* Wg).rangeRestrict_surjective x
        have heq : eIso.symm (x ^ p) = QuotientGroup.mk' π_k.ker (w ^ p) := by
          apply eIso.injective; rw [eIso.apply_symm_apply]
          change x ^ p = π_k (w ^ p)
          rw [map_pow, hw]
        change QuotientGroup.lift π_k.ker Φ hker_sub (eIso.symm (x ^ p)) = 1
        rw [heq]
        change Φ (w ^ p) = 1
        rw [map_pow]
        have h3p : ∀ z : Multiplicative (ZMod p), z ^ p = 1 := fun z =>
          toAdd.injective (by rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul])
        exact Prod.ext (h3p _) (Prod.ext (h3p _) (h3p _))
    obtain ⟨η, hη_surj, hη_ker⟩ := hstep_surj
    let ηQ := QuotientGroup.lift (powMonoidHom p : P_k →* P_k).range η hη_ker
    have hηQ_surj : Function.Surjective ηQ := fun z => by
      obtain ⟨x, rfl⟩ := hη_surj z
      exact ⟨QuotientGroup.mk' _ x, rfl⟩
    have hp3_le : p ^ 3 ≤ Nat.card (P_k ⧸ (powMonoidHom p : P_k →* P_k).range) := by
      have h1 := Nat.card_le_card_of_surjective ηQ hηQ_surj
      rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
        ZMod.card] at h1
      calc p ^ 3 = p * (p * p) := by ring
        _ ≤ _ := h1
    rw [hcard_mul, hPk_tor]
    exact Nat.mul_le_mul_right _ hp3_le
  -- Induct `k` from `0` to `r`.
  have hind : ∀ k : ℕ, k ≤ r →
      p ^ (3 * k) ≤ Nat.card (powMonoidHom (p ^ k) : Wg →* Wg).ker := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [mul_zero, pow_zero]
      exact Nat.card_pos
    | succ k ih =>
      intro hkr
      calc p ^ (3 * (k + 1)) = p ^ 3 * p ^ (3 * k) := by rw [← pow_add]; congr 1; ring
        _ ≤ p ^ 3 * Nat.card (powMonoidHom (p ^ k) : Wg →* Wg).ker :=
            Nat.mul_le_mul_left _ (ih (by omega))
        _ ≤ Nat.card (powMonoidHom (p ^ (k + 1)) : Wg →* Wg).ker := hstep k (by omega)
  exact hind r le_rfl

end CyclicUnitRowAux

end AmitClass3Rank2
