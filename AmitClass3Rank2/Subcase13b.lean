/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.ProportionalCount

import AmitClass3Rank2.CyclicAction
import AmitClass3Rank2.OneDigitForms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 22.1, Subcase 1.3b: Totally alternating `T₁` with `[A₀, G] ≤ D ^ 3`

Closes the final subcase of the unit `x`-row regime (`p = 3`, `¬ 3 ∣ W.b 0`, `3 ∣ W.b i` for
`i ≠ 0`, `T₁` totally alternating mod `3`, `[A₀, G] ≤ D ^ 3`):

1. `card_KW_eq_nine_mul_of_affine_shift`: double-counting lemma on `K_W(X)` for an affine-linear
   `ZMod 9` shift with unit slope (no `s ^ 9 = 1` requirement).
2. `card_slicePoly_subcase13b_t2_a1`: abstract opaque counting engine at `p = 3, t = 2, a = 1`,
   counting two disjoint subsets of `{X | X 0 ∉ K}`. `E₁` has full pair image and uses inversion
   and a cube-partner shift. `E₂` has proper pair image and `C₀ = 0` and uses
   `card_KW_zeros_of_propVal_eq_pred`. Together they contain at least `1/81` of all `X`.
3. `fibreBoundWF_of_subcase13b_t2_a1`: group-level lift on the unmoved word (`L = []`,
   `H = commutator G`).
4. `cyclicUnitRow_subcase13b`: combines `t ≥ 3`, `t = 2, a ∈ {0, 2}`, and `t = 2, a = 1`.
-/

public section

namespace AmitClass3Rank2

open scoped commutatorElement
open Multiplicative

section Subcase13bEngine

private theorem cast3_ne_zero_isUnit :
    ∀ u : ZMod 9, ZMod.castHom (by norm_num : 3 ∣ 9) (ZMod 3) u ≠ 0 → IsUnit u := by
  decide

private theorem zmod3_three : (3 : ZMod 3) = 0 := by decide

private theorem zmod3_nat_int_three : (((3 : ℕ) : ℤ) : ZMod 3) = 0 := by decide

private theorem zmod3_two_ne : (2 : ZMod 3) ≠ 0 := by decide

private theorem card_fin9_affine_zero (α β : ZMod 9) (hβ : IsUnit β) :
    (Finset.univ.filter fun j : Fin 9 => α + β * (j.val : ZMod 9) = 0).card = 1 := by
  obtain ⟨u, rfl⟩ := hβ
  let z₀ : ZMod 9 := -(u⁻¹ : (ZMod 9)ˣ).val * α
  let j₀ : Fin 9 := ⟨z₀.val, z₀.val_lt⟩
  have hj₀_val : (j₀.val : ZMod 9) = z₀ := ZMod.natCast_zmod_val z₀
  have hmem :
      j₀ ∈ Finset.univ.filter fun j : Fin 9 => α + (u : ZMod 9) * (j.val : ZMod 9) = 0 := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hj₀_val]
    dsimp only [z₀]
    calc α + (u : ZMod 9) * (-(u⁻¹ : (ZMod 9)ˣ).val * α)
        = α - ((u : ZMod 9) * (u⁻¹ : (ZMod 9)ˣ).val) * α := by ring
      _ = α - 1 * α := by rw [Units.mul_inv]
      _ = 0 := by ring
  rw [Finset.card_eq_one]
  refine ⟨j₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, fun j hj => ?_⟩⟩
  have heq : α + (u : ZMod 9) * (j.val : ZMod 9) = 0 := (Finset.mem_filter.mp hj).2
  have hz : (j.val : ZMod 9) = z₀ := by
    have hmul := congrArg ((u⁻¹ : (ZMod 9)ˣ).val * ·) heq
    rw [mul_add, mul_zero, ← mul_assoc, Units.inv_mul, one_mul] at hmul
    dsimp only [z₀]
    linear_combination hmul
  have hv := congrArg ZMod.val hz
  rw [ZMod.val_natCast_of_lt j.isLt] at hv
  exact Fin.ext hv

/-- Double-counting on any finite group `K`: if shifting by `s ^ j` makes `Φ : K → ZMod 9`
strictly affine-linear in `j : ℕ` with unit slope at every `Y ∈ K`, then
`Nat.card K = 9 * #{Y : K | Φ Y = 0}`. -/
theorem card_KW_eq_nine_mul_of_affine_shift {K : Type*} [Group K] [Finite K]
    (Φ : K → ZMod 9) (s : K)
    (haff : ∀ Y : K, ∃ β : ZMod 9, IsUnit β ∧
      ∀ j : ℕ, Φ (Y * s ^ j) = Φ Y + β * (j : ZMod 9)) :
    Nat.card K = 9 * Nat.card {Y : K // Φ Y = 0} := by
  classical
  have := Fintype.ofFinite K
  have h1 : ∀ j : Fin 9,
      (Finset.univ.filter fun Y : K => Φ (Y * s ^ j.val) = 0).card =
        (Finset.univ.filter fun Y : K => Φ Y = 0).card := fun j => by
    refine Finset.card_nbij (fun Y => Y * s ^ j.val) (fun Y hY => ?_) (fun Y₁ _ Y₂ _ h =>
      mul_right_cancel h) (fun Y hY => ?_)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hY).2⟩
    · refine ⟨Y * (s ^ j.val)⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        inv_mul_cancel_right Y (s ^ j.val)⟩
      rw [inv_mul_cancel_right]; exact (Finset.mem_filter.mp hY).2
  have h2 : ∀ Y : K, (Finset.univ.filter fun j : Fin 9 => Φ (Y * s ^ j.val) = 0).card = 1 :=
    fun Y => by
      obtain ⟨β, hβ, heq⟩ := haff Y
      have hfilt : (Finset.univ.filter fun j : Fin 9 => Φ (Y * s ^ j.val) = 0) =
          Finset.univ.filter fun j : Fin 9 => Φ Y + β * (j.val : ZMod 9) = 0 :=
        Finset.filter_congr fun j _ => by rw [heq j.val]
      rw [hfilt]
      exact card_fin9_affine_zero (Φ Y) β hβ
  have hswap : (∑ j : Fin 9, (Finset.univ.filter fun Y : K => Φ (Y * s ^ j.val) = 0).card) =
      ∑ Y : K, (Finset.univ.filter fun j : Fin 9 => Φ (Y * s ^ j.val) = 0).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  simp_rw [h1, h2] at hswap
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hswap
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact hswap.symm

/-- Expanding `cubicEval T c (w * (u ^ 3) ^ j)` in `ZMod 9` kills the `j ^ 2` and `j ^ 3` terms
and makes the `j ^ 1` coefficient divisible by `3`. -/
theorem cubicEval_mul_cube_pow_zmod9 {m : ℕ} {V : Type*} [CommGroup V]
    (T : V →* V →* V →* Multiplicative (ZMod (3 ^ 2)))
    (c : Fin m → Fin m → Fin m → ℤ) (w u : Fin m → V) (j : ℕ) :
    cubicEval T c (fun r => w r * (u r ^ 3) ^ j) =
      cubicEval T c w +
        (3 * ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m, (c r l s : ZMod 9) *
          (tAdd T (u r) (w l) (w s) + tAdd T (w r) (u l) (w s) +
            tAdd T (w r) (w l) (u s))) * (j : ZMod 9) := by
  have h3pow : ∀ (x y z : V),
      tAdd T (x ^ (3 * j)) y z = 3 * (j : ZMod 9) * tAdd T x y z ∧
      tAdd T x (y ^ (3 * j)) z = 3 * (j : ZMod 9) * tAdd T x y z ∧
      tAdd T x y (z ^ (3 * j)) = 3 * (j : ZMod 9) * tAdd T x y z := fun x y z => by
    refine ⟨?_, ?_, ?_⟩
    · rw [← zpow_natCast, tAdd_zpow_left]; push_cast; rfl
    · rw [← zpow_natCast, tAdd_zpow_mid]; push_cast; rfl
    · rw [← zpow_natCast, tAdd_zpow_right]; push_cast; rfl
  have hterm : ∀ r l s : Fin m,
      (c r l s : ZMod 9) *
        tAdd T (w r * (u r ^ 3) ^ j) (w l * (u l ^ 3) ^ j) (w s * (u s ^ 3) ^ j) =
      (c r l s : ZMod 9) * tAdd T (w r) (w l) (w s) +
      3 * ((c r l s : ZMod 9) *
        (tAdd T (u r) (w l) (w s) + tAdd T (w r) (u l) (w s) +
          tAdd T (w r) (w l) (u s))) * (j : ZMod 9) := fun r l s => by
    simp only [← pow_mul, tAdd_mul_left, tAdd_mul_mid, tAdd_mul_right,
      (h3pow _ _ _).1, (h3pow _ _ _).2.1, (h3pow _ _ _).2.2]
    have h9 : (9 : ZMod 9) = 0 := by decide
    have h27 : (27 : ZMod 9) = 0 := by decide
    linear_combination
      (c r l s : ZMod 9) * (j : ZMod 9) ^ 2 *
        (tAdd T (u r) (u l) (w s) + tAdd T (u r) (w l) (u s) + tAdd T (w r) (u l) (u s)) * h9 +
      (c r l s : ZMod 9) * (j : ZMod 9) ^ 3 * tAdd T (u r) (u l) (u s) * h27
  change (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
      (c r l s : ZMod 9) *
        tAdd T (w r * (u r ^ 3) ^ j) (w l * (u l ^ 3) ^ j) (w s * (u s ^ 3) ^ j)) = _
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rfl

/-- **Abstract opaque counting engine for Subcase 1.3b at `p = 3, t = 2, a = 1`:**
At least `1 / (3 ^ 8 * D_t.index)` of all inputs solve the slice equation and have first letter
outside `kerLast ht1 T`. -/
theorem card_slicePoly_subcase13b_t2_a1 {m q : ℕ} {X_ab V E : Type*}
    [CommGroup X_ab] [CommGroup V] [CommGroup E] [Finite X_ab] [Finite V] [Finite E]
    (hX_P : IsPGroup 3 X_ab) (hV_P : IsPGroup 3 V) (hE_P : IsPGroup 3 E)
    {hq : 2 * q ≤ m} (hq_pos : 0 < q)
    (D_t : Subgroup E) (eDt : D_t ≃* Multiplicative (ZMod (3 ^ 2)))
    (pw : X_ab →* E) (hpw_cube : ∀ x : X_ab, ∃ b : E, b ^ 3 = pw x)
    (linD : X_ab →* (Fin m → V) →* D_t)
    (hlin_pairV : ∀ (x : X_ab) (v : Fin q → V),
      linD x (assembleVec hq (1 : Fin q → V) v 1) = 1)
    (cP : V →* V →* E) (hcP_self : ∀ v : V, cP v v = 1) (f : Fin q → ℤ)
    (T : V →* V →* V →* Multiplicative (ZMod (3 ^ 2)))
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 (by omega : 1 ≤ 2) T x y z ≠ 0)
    (c₀ : Fin m → Fin m → Fin m → ℤ) (hdiv : PropDivisible T hq c₀ 1)
    (cub : (Fin m → V) →* (Fin m → V) →* (Fin m → V) →* D_t)
    (hcub : ∀ w : Fin m → V, toAdd (eDt (cub w w w)) = cubicEval T c₀ w)
    (b0 : ℤ) (hb0 : ¬ (3 : ℤ) ∣ b0)
    (hsurj_lin : ∀ v : V, v ∉ kerLast (by omega : 1 ≤ 2) T →
      ∃ x₀ : X_ab,
        (∀ w : Fin m → V, w ⟨0, by omega⟩ = v →
          ZMod.castHom (by norm_num : 3 ∣ 9) (ZMod 3) (toAdd (eDt (linD x₀ w))) =
            (b0 : ZMod 3)) ∧
        (∀ w : Fin m → V, w ⟨0, by omega⟩ = v⁻¹ →
          ZMod.castHom (by norm_num : 3 ∣ 9) (ZMod 3) (toAdd (eDt (linD x₀ w))) =
            -(b0 : ZMod 3))) :
    Nat.card (X_ab × (Fin m → V)) ≤
      3 ^ 8 * D_t.index * Nat.card {s : X_ab × (Fin m → V) //
        s.2 ⟨0, by omega⟩ ∉ kerLast (by omega : 1 ≤ 2) T ∧
        slicePoly D_t pw (linDToE D_t linD) (pairPart hq cP f) cub s.1 s.2 = 1} := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have ht1 : 1 ≤ 2 := by omega
  let Y_tot := X_ab × (Fin q → V) × (Fin (m - 2 * q) → V)
  let cast3 : ZMod 9 →+* ZMod 3 := ZMod.castHom (by norm_num : 3 ∣ 9) (ZMod 3)
  let pairHom : (Fin q → V) → (Fin q → V) →* E ⧸ D_t := fun X =>
    MonoidHom.mk' (fun v => QuotientGroup.mk' D_t (∏ k : Fin q, cP (X k) (v k) ^ f k))
      fun v₁ v₂ => by
        rw [← map_mul, ← Finset.prod_mul_distrib]
        exact congrArg (QuotientGroup.mk' D_t) (Finset.prod_congr rfl fun k _ => by
          change cP (X k) (v₁ k * v₂ k) ^ f k = _; rw [map_mul, mul_zpow])
  let pairImg : (Fin q → V) → Subgroup (E ⧸ D_t) := fun X => (pairHom X).range
  let P_slice : X_ab → (Fin m → V) → Prop := fun x w =>
    slicePoly D_t pw (linDToE D_t linD) (pairPart hq cP f) cub x w = 1
  let N_sol : (Fin q → V) → ℕ := fun X =>
    Nat.card {Y : Y_tot // P_slice Y.1 (assembleVec hq X Y.2.1 Y.2.2)}
  have := Fintype.ofFinite (Fin q → V)
  let E₁ : Finset (Fin q → V) :=
    Finset.univ.filter fun X => X ⟨0, hq_pos⟩ ∉ kerLast ht1 T ∧ pairImg X = ⊤
  let E₂ : Finset (Fin q → V) :=
    Finset.univ.filter fun X => X ⟨0, hq_pos⟩ ∉ kerLast ht1 T ∧ pairImg X ≠ ⊤ ∧
      c0Eval T hq c₀ 1 (basePropVec hq X (fun _ => 1)) = 0
  have hdisj : Disjoint E₁ E₂ := Finset.disjoint_left.mpr fun X h1 h2 =>
    (Finset.mem_filter.mp h2).2.2.1 (Finset.mem_filter.mp h1).2.2
  -- Shared injection: zeros of the additive `ZMod 9` equation on `K_W(X')` inject into `N_sol X'`.
  have hvec_zero_eq : ∀ (X' : Fin q → V) (Y : Y_tot),
      assembleVec hq X' Y.2.1 Y.2.2 =
        fun r => basePropVec hq X' (fun _ => 1) r * vecOfY hq Y r := fun X' Y => by
    change assembleVec hq X' Y.2.1 Y.2.2 =
      basePropVec hq X' (fun _ => 1) * assembleVec hq (1 : Fin q → V) Y.2.1 Y.2.2
    rw [← assembleVec_one_eq_basePropVec, show (fun _ : Fin q => (1 : V)) = 1 from rfl,
      show (fun _ : Fin (m - 2 * q) => (1 : V)) = 1 from rfl, ← assembleVec_mul,
      mul_one, one_mul, one_mul]
  have hKW_to_sol : ∀ X' : Fin q → V,
      Nat.card {Y : (wKerHom (m := m) D_t pw cP f X').ker //
        toAdd (eDt ⟨pw Y.1.1 * ∏ k : Fin q, cP (X' k) (Y.1.2.1 k) ^ f k,
          mem_wKerHom_ker Y.2⟩) +
        toAdd (eDt (linD Y.1.1 (fun r => basePropVec hq X' (fun _ => 1) r * vecOfY hq Y.1 r))) +
        cubicEval T c₀ (fun r => basePropVec hq X' (fun _ => 1) r * vecOfY hq Y.1 r) = 0} ≤
      N_sol X' := fun X' => by
    refine Nat.card_le_card_of_injective (fun Y => ⟨Y.1.1, ?_⟩)
      (fun a b h => by cases a; cases b; simp only [Subtype.mk.injEq] at h ⊢; exact Subtype.ext h)
    let w := fun r => basePropVec hq X' (fun _ => 1) r * vecOfY hq Y.1.1 r
    have hw_eq : assembleVec hq X' Y.1.1.2.1 Y.1.1.2.2 = w := hvec_zero_eq X' Y.1.1
    have hpair_eq : pairPart hq cP f w w = ∏ k : Fin q, cP (X' k) (Y.1.1.2.1 k) ^ f k := by
      change (∏ k : Fin q,
        cP (w ⟨2 * k.val, by omega⟩) (w ⟨2 * k.val + 1, by omega⟩) ^ f k) = _
      refine Finset.prod_congr rfl fun k _ => ?_
      have hu : w ⟨2 * k.val, by omega⟩ = X' k := by
        rw [← hw_eq]; exact assembleVec_pairU hq _ _ _ k
      have hv : w ⟨2 * k.val + 1, by omega⟩ = Y.1.1.2.1 k := by
        rw [← hw_eq]; exact assembleVec_pairV hq _ _ _ k
      rw [hu, hv]
    have hD1 : (⟨pw Y.1.1.1 * ∏ k : Fin q, cP (X' k) (Y.1.1.2.1 k) ^ f k,
          mem_wKerHom_ker Y.1.2⟩ : D_t) * linD Y.1.1.1 w * cub w w w = 1 := by
      apply eDt.injective; apply toAdd.injective
      rw [map_mul eDt, map_mul eDt, toAdd_mul, toAdd_mul, map_one eDt, toAdd_one, hcub w]
      exact Y.2
    have hval := congrArg (Subtype.val : D_t → E) hD1
    simp only [Subgroup.coe_mul, Subgroup.coe_one] at hval
    unfold P_slice slicePoly
    rw [hw_eq, hpair_eq]
    have hle : linDToE D_t linD Y.1.1.1 w = (linD Y.1.1.1 w : E) := rfl
    rw [hle]
    calc pw Y.1.1.1 * (linD Y.1.1.1 w : E) * (cub w w w : E) *
          (∏ k : Fin q, cP (X' k) (Y.1.1.2.1 k) ^ f k)
        = pw Y.1.1.1 * (∏ k : Fin q, cP (X' k) (Y.1.1.2.1 k) ^ f k) *
          (linD Y.1.1.1 w : E) * (cub w w w : E) := by ac_rfl
      _ = 1 := hval
  -- Step 1: `|Fin q → V| ≤ 81 * (E₁.card + E₂.card)`.
  have hX_count : Nat.card (Fin q → V) ≤ 81 * (E₁.card + E₂.card) := by
    have ⟨a₀, b₀, vK, hvK⟩ := hnontriv
    have hvK_not : vK ∉ kerLast ht1 T := fun h => hvK (h a₀ b₀)
    have hgood := card_good_X_of_witness (p := 3) (t := 2) hV_P ht1 (hq_pos := hq_pos)
      (P₂ := fun _ => 1) (P₃ := fun X => c0Eval T hq c₀ 1 (basePropVec hq X (fun _ => 1)))
      (d₂ := 0) (d₃ := 3) (by omega) (IsPolyMap.const 1)
      (isPolyMap_c0Eval_basePropVec ht1 hself hjac hnontriv c₀ (by omega) hdiv) true
      (Pi.mulSingle (M := fun _ => V) ⟨0, hq_pos⟩ vK)
      (c0Eval_basePropVec_single_zero ht1 hself hjac hnontriv hq_pos c₀ (by omega) hdiv vK)
      one_ne_zero (fun _ => by simpa using hvK_not)
    simp only [↓reduceIte] at hgood
    have hcard_le : Nat.card {X : Fin q → V //
          c0Eval T hq c₀ 1 (basePropVec hq X (fun _ => 1)) = 0 ∧ (1 : ZMod 3) ≠ 0 ∧
            (True → X ⟨0, hq_pos⟩ ∉ kerLast ht1 T)} ≤ E₁.card + E₂.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.card_union_of_disjoint hdisj]
      refine Finset.card_le_card fun X hX => ?_
      have hX' := (Finset.mem_filter.mp hX).2
      by_cases hp : pairImg X = ⊤
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX'.2.2 trivial, hp⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX'.2.2 trivial, hp, hX'.1⟩)
    calc Nat.card (Fin q → V)
        ≤ 3 ^ (3 + 1) * Nat.card {X : Fin q → V // _} := hgood
      _ ≤ 81 * (E₁.card + E₂.card) := Nat.mul_le_mul_left 81 hcard_le
  -- Step 2: Bound on `E₂` (`81 * |Y_tot| ≤ 3 ^ 8 * D_t.index * N_sol X`).
  have hE₂_pt : ∀ X ∈ E₂, 81 * Nat.card Y_tot ≤ 3 ^ 8 * D_t.index * N_sol X := by
    intro X hX
    have hX' := (Finset.mem_filter.mp hX).2
    let ψ := wKerHom (m := m) D_t pw cP f X
    have hEDP : IsPGroup 3 (E ⧸ D_t) := hE_P.to_quotient D_t
    have hψ_ne : ψ.range ≠ ⊤ := fun htop => by
      apply hX'.2.1
      have hQ_P : IsPGroup 3 ((E ⧸ D_t) ⧸ pairImg X) := hEDP.to_quotient (pairImg X)
      have htriv : ∀ z : (E ⧸ D_t) ⧸ pairImg X, z = 1 :=
        eq_one_of_forall_exists_pow hQ_P fun z => by
          obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (pairImg X) z
          have hy : y ∈ ψ.range := htop ▸ Subgroup.mem_top y
          obtain ⟨Y, hY⟩ := hy
          obtain ⟨b, hb⟩ := hpw_cube Y.1
          refine ⟨QuotientGroup.mk' (pairImg X) (QuotientGroup.mk' D_t b), ?_⟩
          rw [← map_pow, ← map_pow, hb]
          have hpair_one : QuotientGroup.mk' (pairImg X)
              (QuotientGroup.mk' D_t (∏ k : Fin q, cP (X k) (Y.2.1 k) ^ f k)) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr ⟨Y.2.1, rfl⟩
          rw [← hY]
          change QuotientGroup.mk' (pairImg X)
              (QuotientGroup.mk' D_t (pw Y.1 * ∏ k : Fin q, cP (X k) (Y.2.1 k) ^ f k)) =
            QuotientGroup.mk' (pairImg X) (QuotientGroup.mk' D_t (pw Y.1))
          rw [map_mul (QuotientGroup.mk' D_t), map_mul (QuotientGroup.mk' (pairImg X)),
            hpair_one, mul_one]
      rw [eq_top_iff]
      intro y _
      exact (QuotientGroup.eq_one_iff y).mp (htriv (QuotientGroup.mk' (pairImg X) y))
    have h3_idx : 3 * ψ.ker.index ≤ D_t.index := by
      have hq_eq : ψ.ker.index = Nat.card ψ.range :=
        Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv
      rw [hq_eq]
      exact mul_card_le_of_ne_top hEDP hψ_ne
    have hKW := card_KW_zeros_of_propVal_eq_pred (p := 3) (t := 2)
      hX_P hV_P hq_pos D_t eDt pw linD cP hcP_self f ht1 T hself hjac hnontriv c₀ hdiv X hX'.2.2
    have hY_eq : Nat.card Y_tot = ψ.ker.index * Nat.card ψ.ker :=
      (Subgroup.index_mul_card ψ.ker).symm
    calc 81 * Nat.card Y_tot
        = 27 * (3 * ψ.ker.index * Nat.card ψ.ker) := by rw [hY_eq]; ring
      _ ≤ 27 * (D_t.index * (3 ^ (2 * 2 + 1) * N_sol X)) :=
          Nat.mul_le_mul_left 27
            (Nat.mul_le_mul h3_idx (hKW.trans (Nat.mul_le_mul_left _ (hKW_to_sol X))))
      _ = 3 ^ 8 * D_t.index * N_sol X := by ring
  -- Step 3: Involution `ι` on `E₁` and affine-linear `ZMod 9` shift.
  let ι : (Fin q → V) → (Fin q → V) :=
    fun X => Function.update X ⟨0, hq_pos⟩ (X ⟨0, hq_pos⟩)⁻¹
  have hι_inv : ∀ X, ι (ι X) = X := fun X => funext fun k => by
    dsimp only [ι]
    by_cases hk : k = ⟨0, hq_pos⟩
    · subst hk; simp
    · simp [hk]
  have hι_mem : ∀ X ∈ E₁, ι X ∈ E₁ := fun X hX => by
    have hX' := (Finset.mem_filter.mp hX).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · change Function.update X ⟨0, hq_pos⟩ (X ⟨0, hq_pos⟩)⁻¹ ⟨0, hq_pos⟩ ∉
        kerLast ht1 T
      rw [Function.update_self]
      exact fun h => hX'.1 ((Subgroup.inv_mem_iff (kerLast ht1 T)).mp h)
    · rw [eq_top_iff]
      intro y _
      have hy : y ∈ pairImg X := hX'.2 ▸ Subgroup.mem_top y
      obtain ⟨v, hv⟩ := hy
      let v' : Fin q → V := Function.update v ⟨0, hq_pos⟩ (v ⟨0, hq_pos⟩)⁻¹
      refine ⟨v', ?_⟩
      rw [← hv]
      refine congrArg (QuotientGroup.mk' D_t) (Finset.prod_congr rfl fun k _ => ?_)
      dsimp only [ι, v']
      by_cases hk : k = ⟨0, hq_pos⟩
      · subst hk
        rw [Function.update_self, Function.update_self, map_inv (cP _), map_inv cP,
          MonoidHom.inv_apply, inv_inv]
      · rw [Function.update_of_ne hk, Function.update_of_ne hk]
  have hshift_bound : ∀ (X' : Fin q → V) (x₀ : X_ab) (w₀ : Fin q → V) (lam3 : ZMod 3),
      let v₀ : Fin q → V := fun k => w₀ k ^ 3
      ∀ hs : (x₀, v₀, (1 : Fin (m - 2 * q) → V)) ∈ (wKerHom (m := m) D_t pw cP f X').ker,
      (∀ w : Fin m → V, w ⟨0, by omega⟩ = X' ⟨0, hq_pos⟩ →
        cast3 (toAdd (eDt (linD x₀ w))) = lam3) →
      cast3 (toAdd (eDt ⟨pw x₀ * ∏ k : Fin q, cP (X' k) (v₀ k) ^ f k,
        mem_wKerHom_ker hs⟩)) + lam3 ≠ 0 →
      Nat.card Y_tot ≤ 9 * D_t.index * N_sol X' := by
    intro X' x₀ w₀ lam3 v₀ hs hlin_lam hslope
    let ψ := wKerHom (m := m) D_t pw cP f X'
    let s : ψ.ker := ⟨(x₀, v₀, 1), hs⟩
    let Φ : ψ.ker → ZMod 9 := fun Y =>
      let w := fun r => basePropVec hq X' (fun _ => 1) r * vecOfY hq Y.1 r
      toAdd (eDt ⟨pw Y.1.1 * ∏ k : Fin q, cP (X' k) (Y.1.2.1 k) ^ f k,
        mem_wKerHom_ker Y.2⟩) +
      toAdd (eDt (linD Y.1.1 w)) + cubicEval T c₀ w
    let u_root : Fin m → V := assembleVec hq (1 : Fin q → V) w₀ 1
    let u_s : Fin m → V := assembleVec hq (1 : Fin q → V) v₀ 1
    have hu_eq : ∀ r : Fin m, vecOfY hq s.1 r = u_root r ^ 3 := fun r => by
      change assembleVec hq (1 : Fin q → V) v₀ 1 r =
        assembleVec hq (1 : Fin q → V) w₀ 1 r ^ 3
      by_cases hr : r.val < 2 * q
      · let k : Fin q := ⟨r.val / 2, by omega⟩
        by_cases hm : r.val % 2 = 0
        · have hru : r = pairU hq k := Fin.ext (by dsimp [pairU, k]; omega)
          rw [hru, assembleVec_pairU, assembleVec_pairU]; exact (one_pow 3).symm
        · have hrv : r = pairV hq k := Fin.ext (by dsimp [pairV, k]; omega)
          rw [hrv, assembleVec_pairV, assembleVec_pairV]
      · let sp : Fin (m - 2 * q) := ⟨r.val - 2 * q, by omega⟩
        have hrs : r = spareIdx hq sp := Fin.ext (by dsimp [spareIdx, sp]; omega)
        rw [hrs, assembleVec_spareIdx, assembleVec_spareIdx]; exact (one_pow 3).symm
    have haff : ∀ Y : ψ.ker, ∃ β_Y : ZMod 9, IsUnit β_Y ∧
        ∀ j : ℕ, Φ (Y * s ^ j) = Φ Y + β_Y * (j : ZMod 9) := fun Y => by
      let w_Y : Fin m → V := fun r => basePropVec hq X' (fun _ => 1) r * vecOfY hq Y.1 r
      let c_p : ZMod 9 :=
        toAdd (eDt ⟨pw x₀ * ∏ k : Fin q, cP (X' k) (v₀ k) ^ f k, mem_wKerHom_ker hs⟩)
      let c_l : ZMod 9 := toAdd (eDt (linD x₀ w_Y))
      let c_q : ZMod 9 := 3 * ∑ r : Fin m, ∑ l : Fin m, ∑ k : Fin m, (c₀ r l k : ZMod 9) *
        (tAdd T (u_root r) (w_Y l) (w_Y k) + tAdd T (w_Y r) (u_root l) (w_Y k) +
          tAdd T (w_Y r) (w_Y l) (u_root k))
      refine ⟨c_p + c_l + c_q, cast3_ne_zero_isUnit _ ?_, fun j => ?_⟩
      · have hcq3 : cast3 c_q = 0 := by
          dsimp only [c_q]
          rw [map_mul, map_ofNat, zmod3_three, zero_mul]
        have hw0 : w_Y ⟨0, by omega⟩ = X' ⟨0, hq_pos⟩ := by
          have hidx : (⟨0, by omega⟩ : Fin m) = pairU hq ⟨0, hq_pos⟩ := Fin.ext rfl
          dsimp only [w_Y]; rw [hidx]
          change propVec hq X' (fun _ => 1) (fun _ => 0) (fun _ => 1) (pairU hq ⟨0, hq_pos⟩) *
            assembleVec hq (1 : Fin q → V) Y.1.2.1 Y.1.2.2 (pairU hq ⟨0, hq_pos⟩) = _
          rw [propVec_pairU, zpow_one, assembleVec_pairU]; exact mul_one _
        rw [map_add, map_add, hcq3, add_zero, hlin_lam w_Y hw0]
        exact hslope
      · have hw_sh : (fun r => basePropVec hq X' (fun _ => 1) r * vecOfY hq (Y * s ^ j).1 r) =
            fun r => w_Y r * (u_root r ^ 3) ^ j := funext fun r => by
          have h1 : (Y * s ^ j).1 = Y.1 * s.1 ^ j := by
            rw [Subgroup.coe_mul, Subgroup.coe_pow]
          rw [h1, map_mul, Pi.mul_apply, map_pow, Pi.pow_apply, hu_eq r, ← mul_assoc]
        have hpair_sh : (⟨pw (Y * s ^ j).1.1 *
              ∏ k : Fin q, cP (X' k) ((Y * s ^ j).1.2.1 k) ^ f k,
              mem_wKerHom_ker (Y * s ^ j).2⟩ : D_t) =
            ⟨pw Y.1.1 * ∏ k : Fin q, cP (X' k) (Y.1.2.1 k) ^ f k, mem_wKerHom_ker Y.2⟩ *
            ⟨pw x₀ * ∏ k : Fin q, cP (X' k) (v₀ k) ^ f k, mem_wKerHom_ker hs⟩ ^ j := by
          apply Subtype.ext
          change pw (Y * s ^ j).1.1 * ∏ k : Fin q, cP (X' k) ((Y * s ^ j).1.2.1 k) ^ f k =
            (pw Y.1.1 * ∏ k : Fin q, cP (X' k) (Y.1.2.1 k) ^ f k) *
            (pw x₀ * ∏ k : Fin q, cP (X' k) (v₀ k) ^ f k) ^ j
          have h1 : (Y * s ^ j).1.1 = Y.1.1 * x₀ ^ j := rfl
          have h2 : ∀ k : Fin q, (Y * s ^ j).1.2.1 k = Y.1.2.1 k * v₀ k ^ j := fun _ => rfl
          rw [h1, map_mul pw, map_pow pw, mul_pow]
          have hp_eq : (∏ k : Fin q, cP (X' k) ((Y * s ^ j).1.2.1 k) ^ f k) =
              (∏ k : Fin q, cP (X' k) (Y.1.2.1 k) ^ f k) *
              (∏ k : Fin q, cP (X' k) (v₀ k) ^ f k) ^ j := by
            rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun k _ => ?_
            rw [h2 k, map_mul, map_pow, mul_zpow, ← zpow_natCast, ← zpow_mul,
              mul_comm (j : ℤ), zpow_mul, zpow_natCast]
          rw [hp_eq]; ac_rfl
        have hlin_sh : linD (Y * s ^ j).1.1 (fun r => w_Y r * (u_root r ^ 3) ^ j) =
            linD Y.1.1 w_Y * (linD x₀ w_Y) ^ j := by
          have hw_prod : (fun r => w_Y r * (u_root r ^ 3) ^ j) = w_Y * u_s ^ j := funext fun r => by
            change w_Y r * (u_root r ^ 3) ^ j = w_Y r * u_s r ^ j
            congr 2; exact (hu_eq r).symm
          have h1 : (Y * s ^ j).1.1 = Y.1.1 * x₀ ^ j := rfl
          rw [hw_prod, h1, map_mul linD, map_pow linD, MonoidHom.mul_apply, MonoidHom.pow_apply,
            map_mul (linD Y.1.1), map_pow (linD Y.1.1), hlin_pairV Y.1.1 v₀, one_pow, mul_one,
            map_mul (linD x₀), map_pow (linD x₀), hlin_pairV x₀ v₀, one_pow, mul_one]
        dsimp only [Φ]
        rw [hw_sh, hpair_sh, hlin_sh, map_mul eDt, map_pow eDt, map_mul eDt, map_pow eDt,
          toAdd_mul, toAdd_pow, toAdd_mul, toAdd_pow, nsmul_eq_mul, nsmul_eq_mul,
          cubicEval_mul_cube_pow_zmod9 T c₀ w_Y u_root j]
        dsimp only [c_p, c_l, c_q]
        ring
    have hcnt := card_KW_eq_nine_mul_of_affine_shift Φ s haff
    have hidx : ψ.ker.index ≤ D_t.index := by
      have hq_eq : ψ.ker.index = Nat.card ψ.range :=
        Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv
      rw [hq_eq]; exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    calc Nat.card Y_tot = ψ.ker.index * Nat.card ψ.ker := (Subgroup.index_mul_card ψ.ker).symm
      _ ≤ D_t.index * (9 * N_sol X') :=
          Nat.mul_le_mul hidx (hcnt.le.trans (Nat.mul_le_mul_left 9 (hKW_to_sol X')))
      _ = 9 * D_t.index * N_sol X' := by ring
  have hE₁_pt : ∀ X ∈ E₁, Nat.card Y_tot ≤ 9 * D_t.index * (N_sol X + N_sol (ι X)) := by
    intro X hX
    have hX' := (Finset.mem_filter.mp hX).2
    obtain ⟨x₀, hx₀_pos, hx₀_neg⟩ := hsurj_lin (X ⟨0, hq_pos⟩) hX'.1
    obtain ⟨b₀, hb₀⟩ := hpw_cube x₀
    have hb_mem : (QuotientGroup.mk' D_t b₀)⁻¹ ∈ pairImg X := hX'.2 ▸ Subgroup.mem_top _
    obtain ⟨w₀, hw₀⟩ := hb_mem
    let v₀ : Fin q → V := fun k => w₀ k ^ 3
    let w₀_neg : Fin q → V := Function.update w₀ ⟨0, hq_pos⟩ (w₀ ⟨0, hq_pos⟩)⁻¹
    let v₀_neg : Fin q → V := fun k => w₀_neg k ^ 3
    have hprod_eq : (∏ k : Fin q, cP (ι X k) (v₀_neg k) ^ f k) =
        ∏ k : Fin q, cP (X k) (v₀ k) ^ f k :=
      Finset.prod_congr rfl fun k _ => by
        dsimp only [ι, v₀_neg, w₀_neg, v₀]
        by_cases hk : k = ⟨0, hq_pos⟩
        · subst hk
          rw [Function.update_self, Function.update_self, inv_pow, map_inv (cP _), map_inv cP,
            MonoidHom.inv_apply, inv_inv]
        · rw [Function.update_of_ne hk, Function.update_of_ne hk]
    have hs_pos : (x₀, v₀, (1 : Fin (m - 2 * q) → V)) ∈
        (wKerHom (m := m) D_t pw cP f X).ker := by
      change QuotientGroup.mk' D_t (pw x₀ * ∏ k : Fin q, cP (X k) (v₀ k) ^ f k) = 1
      have hv_pow : (∏ k : Fin q, cP (X k) (v₀ k) ^ f k) =
          (∏ k : Fin q, cP (X k) (w₀ k) ^ f k) ^ 3 := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun k _ => ?_
        dsimp only [v₀]
        rw [map_pow, ← zpow_natCast, ← zpow_mul, mul_comm ((3 : ℕ) : ℤ),
          zpow_mul, zpow_natCast]
      rw [← hb₀, hv_pow, map_mul, map_pow, map_pow]
      change QuotientGroup.mk' D_t b₀ ^ 3 * (pairHom X w₀) ^ 3 = 1
      rw [hw₀, ← mul_pow, mul_inv_cancel, one_pow]
    have hs_neg : (x₀, v₀_neg, (1 : Fin (m - 2 * q) → V)) ∈
        (wKerHom (m := m) D_t pw cP f (ι X)).ker := by
      change QuotientGroup.mk' D_t (pw x₀ * ∏ k : Fin q, cP (ι X k) (v₀_neg k) ^ f k) = 1
      rw [hprod_eq]; exact hs_pos
    let c_p3 : ZMod 3 :=
      cast3 (toAdd (eDt ⟨pw x₀ * ∏ k : Fin q, cP (X k) (v₀ k) ^ f k,
        mem_wKerHom_ker hs_pos⟩))
    have hcp_neg :
        cast3 (toAdd (eDt ⟨pw x₀ * ∏ k : Fin q, cP (ι X k) (v₀_neg k) ^ f k,
          mem_wKerHom_ker hs_neg⟩)) = c_p3 := by
      dsimp only [c_p3]; congr 3
      exact Subtype.ext (show pw x₀ * ∏ k : Fin q, cP (ι X k) (v₀_neg k) ^ f k =
        pw x₀ * ∏ k : Fin q, cP (X k) (v₀ k) ^ f k by rw [hprod_eq])
    have hb0_ne : (b0 : ZMod 3) ≠ 0 := fun h => hb0 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h)
    have hor : c_p3 + (b0 : ZMod 3) ≠ 0 ∨ c_p3 + -(b0 : ZMod 3) ≠ 0 := by
      by_contra hboth
      push Not at hboth
      have hdiff : (2 : ZMod 3) * (b0 : ZMod 3) = 0 := by
        linear_combination hboth.1 - hboth.2
      exact hb0_ne ((mul_eq_zero.mp hdiff).resolve_left zmod3_two_ne)
    rcases hor with hpos | hneg
    · have h1 := hshift_bound X x₀ w₀ (b0 : ZMod 3) hs_pos hx₀_pos hpos
      exact h1.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
    · have hι0 : ι X ⟨0, hq_pos⟩ = (X ⟨0, hq_pos⟩)⁻¹ := Function.update_self _ _ _
      have h1 := hshift_bound (ι X) x₀ w₀_neg (-(b0 : ZMod 3)) hs_neg
        (fun w hw => hx₀_neg w (hw.trans hι0)) (by rw [hcp_neg]; exact hneg)
      exact h1.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  -- Step 4: Sum `E₁` and `E₂` bounds.
  have hE₁_sum :
      81 * E₁.card * Nat.card Y_tot ≤ 3 ^ 8 * D_t.index * ∑ X ∈ E₁, N_sol X := by
    have hsum := Finset.sum_le_sum fun X hX => hE₁_pt X hX
    simp only [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum
    have hι_sum : ∑ X ∈ E₁, N_sol (ι X) = ∑ X ∈ E₁, N_sol X :=
      Finset.sum_nbij ι (fun X hX => hι_mem X hX)
        (fun X₁ _ X₂ _ h => by rw [← hι_inv X₁, ← hι_inv X₂, h])
        (fun X hX => ⟨ι X, hι_mem X hX, hι_inv X⟩) (fun _ _ => rfl)
    rw [hι_sum] at hsum
    calc 81 * E₁.card * Nat.card Y_tot
        = 81 * (E₁.card * Nat.card Y_tot) := by ring
      _ ≤ 81 * (9 * D_t.index * (∑ X ∈ E₁, N_sol X + ∑ X ∈ E₁, N_sol X)) :=
          Nat.mul_le_mul_left 81 hsum
      _ = 1458 * (D_t.index * ∑ X ∈ E₁, N_sol X) := by ring
      _ ≤ 3 ^ 8 * (D_t.index * ∑ X ∈ E₁, N_sol X) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 3 ^ 8 * D_t.index * ∑ X ∈ E₁, N_sol X := by ring
  have hE₂_sum :
      81 * E₂.card * Nat.card Y_tot ≤ 3 ^ 8 * D_t.index * ∑ X ∈ E₂, N_sol X := by
    have hsum := Finset.sum_le_sum fun X hX => hE₂_pt X hX
    simp only [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hsum
    calc 81 * E₂.card * Nat.card Y_tot
        = E₂.card * (81 * Nat.card Y_tot) := by ring
      _ ≤ 3 ^ 8 * D_t.index * ∑ X ∈ E₂, N_sol X := hsum
  have htotal_sol : (∑ X ∈ E₁ ∪ E₂, N_sol X) ≤
      Nat.card {s : X_ab × (Fin m → V) //
        s.2 ⟨0, by omega⟩ ∉ kerLast ht1 T ∧ P_slice s.1 s.2} := by
    have hsig : (∑ X ∈ E₁ ∪ E₂, N_sol X) =
        Nat.card {z : {X : Fin q → V // X ∈ E₁ ∪ E₂} × Y_tot //
          P_slice z.2.1 (assembleVec hq z.1.1 z.2.2.1 z.2.2.2)} := by
      symm
      rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype
        fun (X : {X : Fin q → V // X ∈ E₁ ∪ E₂}) (Y : Y_tot) =>
          P_slice Y.1 (assembleVec hq X.1 Y.2.1 Y.2.2)),
        Nat.card_sigma, ← Finset.sum_attach (E₁ ∪ E₂) N_sol]
      exact Finset.sum_equiv (Equiv.refl _) (fun _ => by simp) (fun _ _ => rfl)
    rw [hsig]
    refine Nat.card_le_card_of_injective
      (fun z => ⟨splitSliceEquiv hq (z.1.1.1, z.1.2), ?_, z.2⟩) ?_
    · change assembleVec hq z.1.1.1 z.1.2.2.1 z.1.2.2.2 (pairU hq ⟨0, hq_pos⟩) ∉
        kerLast ht1 T
      rw [assembleVec_pairU]
      rcases Finset.mem_union.mp z.1.1.2 with h1 | h2
      · exact (Finset.mem_filter.mp h1).2.1
      · exact (Finset.mem_filter.mp h2).2.1
    · intro a b hab
      have h1 : (a.1.1.1, a.1.2) = (b.1.1.1, b.1.2) :=
        (splitSliceEquiv hq).injective (congrArg Subtype.val hab)
      have hfst := congrArg Prod.fst h1
      have hsnd := congrArg Prod.snd h1
      exact Subtype.ext (Prod.ext (Subtype.ext hfst) hsnd)
  calc Nat.card (X_ab × (Fin m → V))
      = Nat.card (Fin q → V) * Nat.card Y_tot := by
          rw [← Nat.card_prod]; exact (Nat.card_congr (splitSliceEquiv hq)).symm
    _ ≤ 81 * (E₁.card + E₂.card) * Nat.card Y_tot := Nat.mul_le_mul_right _ hX_count
    _ = 81 * E₁.card * Nat.card Y_tot + 81 * E₂.card * Nat.card Y_tot := by ring
    _ ≤ 3 ^ 8 * D_t.index * ∑ X ∈ E₁, N_sol X +
          3 ^ 8 * D_t.index * ∑ X ∈ E₂, N_sol X :=
        Nat.add_le_add hE₁_sum hE₂_sum
    _ = 3 ^ 8 * D_t.index * ∑ X ∈ E₁ ∪ E₂, N_sol X := by
        rw [← mul_add, ← Finset.sum_union hdisj]
    _ ≤ 3 ^ 8 * D_t.index * Nat.card {s : X_ab × (Fin m → V) //
          s.2 ⟨0, by omega⟩ ∉ kerLast ht1 T ∧ P_slice s.1 s.2} :=
        Nat.mul_le_mul_left _ htotal_sol

end Subcase13bEngine

section Subcase13bMain

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
  (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
include hP h3

/-- **Subcase 1.3b at `p = 3, t = 2, a = 1`:**
Handles the sole remaining cell (`p = 3, t = 2`, `PropDivisible T hq c₀ 1`) directly on the
unmoved word (`L = []`) with `H = commutator G` using the slice density lower bound
`1 / (3 ^ 8 * D_t.index)`. -/
theorem fibreBoundWF_of_subcase13b_t2_a1 (hp3 : p = 3)
    (hcyc : IsCyclic (thirdLayer (⊤ : Subgroup G)))
    {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {W : WordForm m}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    {e u_e : ℤ} {f : Fin q → ℤ} {r : ℕ}
    (he_eq : e = diag ⟨0, hq_pos⟩) (hf : ∀ k, diag k = e * f k)
    (he : e = ((p ^ r : ℕ) : ℤ) * u_e)
    (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (hr2 : 2 ≤ r)
    (ht_card : Nat.card (thirdLayerMod h3 e).range = p ^ 2)
    (hb0 : ¬ (p : ℤ) ∣ W.b ⟨0, by omega⟩)
    (hbi : ∀ i : Fin m, i.val ≠ 0 → (p : ℤ) ∣ W.b i)
    (hWker : letI := derivedThirdQuotCommGroup h3
      p ^ (3 * r) ≤ Nat.card (powMonoidHom (p ^ r) : (commutator G ⧸ derivedThirdLayer G) →*
        commutator G ⧸ derivedThirdLayer G).ker)
    (eDt : letI := endpointQuotCommGroup h3 e
      oneDigitThirdLayer h3 e (p ^ r) ≃* Multiplicative (ZMod (p ^ 2)))
    (hdiv : letI := commutatorQuotientCommGroup G
      letI := endpointQuotCommGroup h3 e
      letI := thirdLayerCommGroup h3
      let liftDt : thirdLayer (⊤ : Subgroup G) →* oneDigitThirdLayer h3 e (p ^ r) :=
        ((thirdLayerMod h3 e).codRestrict (oneDigitSubgroup h3 e (p ^ r))
          (fun d => Subgroup.mem_sup_right (show thirdLayerMod h3 e d ∈
            (thirdLayerMod h3 e).range from ⟨d, rfl⟩))).codRestrict
          (oneDigitThirdLayer h3 e (p ^ r))
          (fun d => (⟨d, rfl⟩ : thirdLayerMod h3 e d ∈ (thirdLayerMod h3 e).range))
      let T : (G ⧸ commutator G) →* (G ⧸ commutator G) →* (G ⧸ commutator G) →*
          Multiplicative (ZMod (p ^ 2)) :=
        (MonoidHom.compHom (MonoidHom.compHom (eDt.toMonoidHom.comp liftDt))).comp (tripleV h3)
      let c₀ : Fin m → Fin m → Fin m → ℤ := fun r l s => W.c (r.succ, l.succ, s.succ)
      PropDivisible T hq c₀ 1) :
    FibreBoundWF G h3 W := by
  classical
  subst hp3
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
  let : CommGroup (commutator G ⧸ derivedThirdLayer G) := derivedThirdQuotCommGroup h3
  let : CommGroup (commutator G ⧸ commutator (commutator G)) :=
    commutatorQuotientCommGroup (commutator G)
  let N : ℕ := 3 ^ r
  let V := G ⧸ commutator G
  let X_ab := commutator G ⧸ commutator (commutator G)
  let E := oneDigitSubgroup h3 e N
  let D_t := oneDigitThirdLayer h3 e N
  have hNe : ((3 ^ r : ℕ) : ℤ) ∣ e := ⟨u_e, he⟩
  have hpe : (3 : ℤ) ∣ e :=
    dvd_trans (Int.ofNat_dvd.mpr (dvd_pow_self 3 (by omega : r ≠ 0))) hNe
  have hpn : ((3 * N : ℕ) : ℤ) ∣ W.n := by
    rw [show 3 * N = 3 ^ (r + 1) by dsimp [N]; rw [pow_succ']]; exact hn
  have hHA : ∀ x ∈ commutator G, ∀ a ∈ commutator G,
      ⁅x, a⁆ ∈ endpointPowerAmbient h3 e :=
    fun x hx a ha => by
      have : ⁅x, a⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
        (congrArg Subtype.val (mul_comm (⟨x, hx⟩ : commutator G) ⟨a, ha⟩))
      rw [this]; exact one_mem _
  have htrip : ∀ x ∈ commutator G, ∀ g₁ g₂ : G,
      ⁅⁅x, g₁⁆, g₂⁆ ∈ endpointPowerAmbient h3 e :=
    fun x hx g₁ g₂ => by
      have hmem : ⁅x, g₁⁆ ∈ thirdLayer (⊤ : Subgroup G) :=
        Subgroup.commutator_mem_commutator hx (Subgroup.mem_top g₁)
      have : ⁅⁅x, g₁⁆, g₂⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
        ((Subgroup.mem_center_iff.mp (h3 hmem) g₂).symm)
      rw [this]; exact one_mem _
  have hHp : ∀ x ∈ commutator G, x ^ 3 ∈ commutator G := fun _ hx => pow_mem hx 3
  have hpow : ∀ x ∈ commutator G, x ^ W.n ∈ commutator G := fun _ hx => zpow_mem hx W.n
  have hcorr : ∀ x ∈ commutator G, ∀ y ∈ commutator G,
      ⁅y, x⁆ ^ choose2 W.n ∈ endpointPowerAmbient h3 e := fun x hx y hy => by
    have : ⁅y, x⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
      (congrArg Subtype.val (mul_comm (⟨y, hy⟩ : commutator G) ⟨x, hx⟩))
    rw [this, one_zpow]; exact one_mem _
  have hHN : ∀ x ∈ commutator G, QuotientGroup.mk' (commutator G) x ∈
      (powMonoidHom N : V →* V).range := fun x hx =>
    ⟨1, by rw [powMonoidHom_apply, one_pow]; exact ((QuotientGroup.eq_one_iff x).mpr hx).symm⟩
  let liftDt : thirdLayer (⊤ : Subgroup G) →* D_t :=
    ((thirdLayerMod h3 e).codRestrict (oneDigitSubgroup h3 e N)
      (fun d => Subgroup.mem_sup_right (show thirdLayerMod h3 e d ∈
        (thirdLayerMod h3 e).range from ⟨d, rfl⟩))).codRestrict D_t
      (fun d => (⟨d, rfl⟩ : thirdLayerMod h3 e d ∈ (thirdLayerMod h3 e).range))
  let T : V →* V →* V →* Multiplicative (ZMod (3 ^ 2)) :=
    (MonoidHom.compHom (MonoidHom.compHom (eDt.toMonoidHom.comp liftDt))).comp (tripleV h3)
  have ht1 : 1 ≤ 2 := by omega
  obtain ⟨hself, hjac, hnontriv, hsurj_ker⟩ :=
    tripleV_mod_dt_props hP h3 hcyc ht1 ht_card hpe eDt
  let pw : X_ab →* E := powSliceAb h3 e (commutator G) hHp hpn htrip hpow hcorr
  let β : X_ab →* V →* E := bracketAb h3 e (commutator G) hHA htrip hHN
  let cP : V →* V →* E := pairPowSub h3 e hNe
  let c₀ : Fin m → Fin m → Fin m → ℤ := fun r l s => W.c (r.succ, l.succ, s.succ)
  let L0 : List (SympStep hq diag (Nat.card (commutator G))) := []
  have hmoved_b : movedRow W.b L0 = W.b := funext fun j => by
    change (∑ i : Fin m, W.b i * (1 : Matrix (Fin m) (Fin m) ℤ) i j) = W.b j
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ j) h
  let cub : (Fin m → V) →* (Fin m → V) →* (Fin m → V) →* D_t :=
    cubicSubMove h3 e N c₀ L0
  let linD : X_ab →* (Fin m → V) →* D_t :=
    MonoidHom.mk' (fun x => (linPart β (movedRow W.b L0) x).codRestrict D_t fun w =>
      Subgroup.prod_mem D_t fun j _ =>
        Subgroup.zpow_mem D_t (bracketAb_commutator_mem_thirdLayer h3 hHA htrip hHN x (w j)) _)
      fun x₁ x₂ => MonoidHom.ext fun w => Subtype.ext (by
        change linPart β (movedRow W.b L0) (x₁ * x₂) w =
          linPart β (movedRow W.b L0) x₁ w * linPart β (movedRow W.b L0) x₂ w
        rw [map_mul, MonoidHom.mul_apply])
  have hcub : ∀ w : Fin m → V, toAdd (eDt (cub w w w)) = cubicEval T c₀ w := fun w => by
    have h1 := cubicSubMove_eq_cubicEval h3 c₀ L0 eDt w
    dsimp only at h1
    have hL : moveMat L0 = 1 := rfl
    have hact : matActV (1 : Matrix (Fin m) (Fin m) ℤ) w = w := funext fun r => by
      change (∏ j : Fin m, w j ^ (1 : Matrix (Fin m) (Fin m) ℤ) r j) = w r
      rw [Finset.prod_eq_single r]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ r) h
    rw [cubicEval_transCoeff, hL, hact] at h1
    exact h1
  have hpw_cube : ∀ x : X_ab, ∃ b : E, b ^ 3 = pw x := fun x => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (commutator (commutator G)) x
    obtain ⟨k, hk⟩ := hpn
    have hmem : QuotientGroup.mk' (endpointPower h3 e) (a ^ ((N : ℤ) * k)) ∈ E :=
      Subgroup.mem_sup_left ⟨QuotientGroup.mk' (endpointPower h3 e) (a ^ k), by
        rw [powMonoidHom_apply, ← map_pow, ← zpow_natCast, ← zpow_mul,
          mul_comm k (N : ℤ)]⟩
    refine ⟨⟨QuotientGroup.mk' (endpointPower h3 e) (a ^ ((N : ℤ) * k)), hmem⟩,
      Subtype.ext ?_⟩
    change QuotientGroup.mk' (endpointPower h3 e) (a ^ ((N : ℤ) * k)) ^ 3 =
      (pw (QuotientGroup.mk' (commutator (commutator G)) a) :
        commutator G ⧸ endpointPower h3 e)
    rw [coe_powSliceAb_mk, ← map_pow]
    refine congrArg (QuotientGroup.mk' (endpointPower h3 e)) (Subtype.ext ?_)
    change ((a ^ ((N : ℤ) * k)) ^ 3 : commutator G).1 = (a : G) ^ W.n
    rw [← zpow_natCast (a ^ ((N : ℤ) * k)), ← zpow_mul, Subgroup.coe_zpow]
    congr 1; rw [hk]; push_cast; ring
  have hlin_pairV : ∀ (x : X_ab) (v : Fin q → V),
      linD x (assembleVec hq (1 : Fin q → V) v 1) = 1 := fun x v => by
    apply Subtype.ext
    change (∏ i : Fin m, β x (assembleVec hq (1 : Fin q → V) v 1 i) ^ movedRow W.b L0 i) = 1
    rw [hmoved_b]
    refine Finset.prod_eq_one fun i _ => ?_
    by_cases hi : i.val < 2 * q
    · let k : Fin q := ⟨i.val / 2, by omega⟩
      by_cases hm : i.val % 2 = 0
      · have hiu : i = pairU hq k := Fin.ext (by dsimp [pairU, k]; omega)
        rw [hiu, assembleVec_pairU]; change β x (1 : V) ^ W.b _ = 1; rw [map_one, one_zpow]
      · have hiv : i = pairV hq k := Fin.ext (by dsimp [pairV, k]; omega)
        rw [hiv]; unfold pairV; rw [hsmith.2.2.2 k, zpow_zero]
    · let s : Fin (m - 2 * q) := ⟨i.val - 2 * q, by omega⟩
      have his : i = spareIdx hq s := Fin.ext (by dsimp [spareIdx, s]; omega)
      rw [his, assembleVec_spareIdx]; change β x (1 : V) ^ W.b _ = 1; rw [map_one, one_zpow]
  have hsurj_lin : ∀ v : V, v ∉ kerLast ht1 T →
      ∃ x₀ : X_ab,
        (∀ w : Fin m → V, w ⟨0, by omega⟩ = v →
          ZMod.castHom (by norm_num : 3 ∣ 9) (ZMod 3) (toAdd (eDt (linD x₀ w))) =
            (W.b ⟨0, by omega⟩ : ZMod 3)) ∧
        (∀ w : Fin m → V, w ⟨0, by omega⟩ = v⁻¹ →
          ZMod.castHom (by norm_num : 3 ∣ 9) (ZMod 3) (toAdd (eDt (linD x₀ w))) =
            -(W.b ⟨0, by omega⟩ : ZMod 3)) := fun v hv => by
    have hlift_surj : Function.Surjective liftDt := fun ⟨_, ⟨d, hd⟩⟩ =>
      ⟨d, Subtype.ext (Subtype.ext hd)⟩
    obtain ⟨d₁, hd₁⟩ := hlift_surj (eDt.symm (ofAdd (1 : ZMod 9)))
    obtain ⟨a₀, ha₀⟩ := hsurj_ker v hv d₁
    dsimp only at ha₀
    let x₀ : X_ab := QuotientGroup.mk' (commutator (commutator G)) a₀
    have hval3 : ∀ w : Fin m → V,
        ZMod.castHom (by norm_num : 3 ∣ 9) (ZMod 3) (toAdd (eDt (linD x₀ w))) =
          ZMod.castHom (by norm_num : 3 ∣ 9) (ZMod 3) ((W.b ⟨0, by omega⟩ : ZMod 9) *
            toAdd (eDt (liftDt (bracketAV h3 a₀ (w ⟨0, by omega⟩))))) := fun w => by
      have hprod : linD x₀ w = ∏ i : Fin m,
          (⟨β x₀ (w i),
            bracketAb_commutator_mem_thirdLayer h3 hHA htrip hHN x₀ (w i)⟩ : D_t) ^ W.b i := by
        apply Subtype.ext
        change (∏ i : Fin m, β x₀ (w i) ^ movedRow W.b L0 i) =
          D_t.subtype (∏ i : Fin m,
            (⟨β x₀ (w i),
              bracketAb_commutator_mem_thirdLayer h3 hHA htrip hHN x₀ (w i)⟩ : D_t) ^ W.b i)
        rw [hmoved_b, map_prod D_t.subtype]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [map_zpow D_t.subtype]; rfl
      have hsum : toAdd (eDt (linD x₀ w)) = ∑ i : Fin m, (W.b i : ZMod 9) *
          toAdd (eDt ⟨β x₀ (w i),
            bracketAb_commutator_mem_thirdLayer h3 hHA htrip hHN x₀ (w i)⟩) := by
        rw [hprod, map_prod eDt, toAdd_prod]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_zpow eDt, toAdd_zpow, zsmul_eq_mul]
      rw [hsum, map_sum, Finset.sum_eq_single (⟨0, by omega⟩ : Fin m)]
      · have hβ0 : (⟨β x₀ (w ⟨0, by omega⟩), bracketAb_commutator_mem_thirdLayer h3 hHA
            htrip hHN x₀ (w ⟨0, by omega⟩)⟩ : D_t) =
            liftDt (bracketAV h3 a₀ (w ⟨0, by omega⟩)) := by
          apply Subtype.ext; apply Subtype.ext
          obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (commutator G) (w ⟨0, by omega⟩)
          rw [← hg]
          change (β (QuotientGroup.mk' (commutator (commutator G)) a₀)
            (QuotientGroup.mk' (commutator G) g) : commutator G ⧸ endpointPower h3 e) = _
          rw [coe_bracketAb_mk, bracketHV_mk]
          exact congrArg (QuotientGroup.mk' (endpointPower h3 e)) (Subtype.ext rfl)
        rw [hβ0]
      · intro i _ hi
        obtain ⟨bi, hbi'⟩ := hbi i (fun h => hi (Fin.ext h))
        rw [hbi', Int.cast_mul, map_mul, map_mul, map_intCast, zmod3_nat_int_three,
          zero_mul, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hlam : toAdd (eDt (liftDt (bracketAV h3 a₀ v))) = 1 := by
      rw [ha₀, hd₁, MulEquiv.apply_symm_apply, toAdd_ofAdd]
    refine ⟨x₀, fun w hw => ?_, fun w hw => ?_⟩
    · rw [hval3 w, hw, hlam, mul_one, map_intCast]
    · rw [hval3 w, hw, map_inv, map_inv, map_inv, toAdd_inv, hlam, mul_neg, mul_one, map_neg,
        map_intCast]
  have hdens_raw := card_slicePoly_subcase13b_t2_a1
    ((hP.to_subgroup (commutator G)).to_quotient (commutator (commutator G)))
    (hP.to_quotient (commutator G))
    (((hP.to_subgroup (commutator G)).to_quotient (endpointPower h3 e)).to_subgroup _)
    hq_pos D_t eDt pw hpw_cube linD hlin_pairV cP (fun v => Subtype.ext (pairPow_self h3 e v))
    f T hself hjac hnontriv c₀ hdiv cub hcub (W.b ⟨0, by omega⟩) hb0 hsurj_lin
  have hlin_eq : linDToE D_t linD = linPart β (movedRow W.b L0) :=
    MonoidHom.ext fun _ => MonoidHom.ext fun _ => rfl
  rw [hlin_eq] at hdens_raw
  refine fibreBoundWF_of_move_commutator (p := 3) h3 hsmith hq_pos he_eq hf hNe hpn L0
    (fun v => v ∉ kerLast ht1 T) (Or.inr hsurj_ker) (3 ^ 8 * D_t.index)
    (Nat.mul_pos (by norm_num) (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)) ?_ hdens_raw
  rw [card_commutator_eq_oneDigit h3 e N, ht_card]
  have h36 : 3 ^ 6 ≤ Nat.card (powMonoidHom (3 ^ r) : (commutator G ⧸ derivedThirdLayer G) →*
      commutator G ⧸ derivedThirdLayer G).ker :=
    (Nat.pow_le_pow_right (by norm_num) (by omega : 6 ≤ 3 * r)).trans hWker
  calc 3 ^ 8 * D_t.index * Nat.card (endpointPower h3 e)
      = Nat.card (endpointPower h3 e) * 3 ^ 2 * D_t.index * 3 ^ 6 := by ring
    _ ≤ Nat.card (endpointPower h3 e) * 3 ^ 2 * D_t.index *
          Nat.card (powMonoidHom (3 ^ r) : (commutator G ⧸ derivedThirdLayer G) →*
            commutator G ⧸ derivedThirdLayer G).ker := Nat.mul_le_mul_left _ h36

/-- **Full Section 22.1, Subcase 1.3b:**
Combine the proportional counts on the commutator subgroup for the different orbit minima. -/
theorem cyclicUnitRow_subcase13b (hcyc : IsCyclic (thirdLayer (⊤ : Subgroup G)))
    {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {W : WordForm m}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    {e u_e : ℤ} {f : Fin q → ℤ} {r t : ℕ}
    (he_eq : e = diag ⟨0, hq_pos⟩) (hf : ∀ k, diag k = e * f k)
    (he : e = ((p ^ r : ℕ) : ℤ) * u_e)
    (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (ht2 : 2 ≤ t) (htr : t ≤ r)
    (ht_card : Nat.card (thirdLayerMod h3 e).range = p ^ t)
    (hb0 : ¬ (p : ℤ) ∣ W.b ⟨0, by omega⟩)
    (hbi : ∀ i : Fin m, i.val ≠ 0 → (p : ℤ) ∣ W.b i)
    (halt : letI := thirdLayerCommGroup h3
      ∀ y z : G ⧸ commutator G, ∃ d : thirdLayer (⊤ : Subgroup G), d ^ p = tripleV h3 y z y)
    (hker : letI := thirdLayerCommGroup h3
      ∀ a : commutator G, a ^ W.n ∈ derivedThirdLayer G → ∀ v : G ⧸ commutator G,
        ∃ d : thirdLayer (⊤ : Subgroup G), d ^ p = bracketAV h3 a v) :
    FibreBoundWF G h3 W := by
  have hp : p.Prime := Fact.out
  have ht1 : 1 ≤ t := by omega
  have hr1 : 1 ≤ r := by omega
  have hp3 : p = 3 := prime_eq_three_of_tripleV_alt hP h3 hcyc ht1 ht_card halt
  have hWker := card_torsion_ge_cube_of_alt_ker hP h3 hcyc hn ht1 ht_card halt hker
  by_cases ht3 : 3 ≤ t
  · refine fibreBoundWF_of_proportional_commutator hP h3 hcyc hsmith hq_pos he_eq hf he hn hr1
      ht2 ht_card ?_
    refine (Nat.pow_le_pow_right hp.pos ?_).trans hWker
    split_ifs <;> omega
  · have ht_eq : t = 2 := by omega
    subst ht_eq
    let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
    let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
    let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
    let D_t := oneDigitThirdLayer h3 e (p ^ r)
    have hDt_P : IsPGroup p D_t := (((hP.to_subgroup _).to_quotient _).to_subgroup _).to_subgroup _
    have hDt_cyc : IsCyclic D_t := by
      have h1 : IsCyclic (thirdLayerMod h3 e).range :=
        isCyclic_of_surjective (thirdLayerMod h3 e).rangeRestrict
          (thirdLayerMod h3 e).rangeRestrict_surjective
      exact isCyclic_of_injective
        ((Subgroup.subgroupOfEquivOfLe (le_sup_right : (thirdLayerMod h3 e).range ≤
          oneDigitSubgroup h3 e (p ^ r))).toMonoidHom)
        (Subgroup.subgroupOfEquivOfLe _).injective
    obtain ⟨t', ht'_card, ⟨eDt⟩⟩ := exists_mulEquiv_zmod_pow_of_isCyclic hDt_P hDt_cyc
    have ht'_eq : t' = 2 := Nat.pow_right_injective hp.two_le (show p ^ t' = p ^ 2 by
      rw [← ht'_card, card_oneDigitThirdLayer, ht_card])
    subst ht'_eq
    let liftDt : thirdLayer (⊤ : Subgroup G) →* D_t :=
      ((thirdLayerMod h3 e).codRestrict (oneDigitSubgroup h3 e (p ^ r))
        (fun d => Subgroup.mem_sup_right (show thirdLayerMod h3 e d ∈
          (thirdLayerMod h3 e).range from ⟨d, rfl⟩))).codRestrict D_t
        (fun d => (⟨d, rfl⟩ : thirdLayerMod h3 e d ∈ (thirdLayerMod h3 e).range))
    let T : (G ⧸ commutator G) →* (G ⧸ commutator G) →* (G ⧸ commutator G) →*
        Multiplicative (ZMod (p ^ 2)) :=
      (MonoidHom.compHom (MonoidHom.compHom (eDt.toMonoidHom.comp liftDt))).comp (tripleV h3)
    let c₀ : Fin m → Fin m → Fin m → ℤ := fun r l s => W.c (r.succ, l.succ, s.succ)
    set a := minOrbitPropVal T hq diag (Nat.card (commutator G)) c₀
    have ha_le : a ≤ 2 :=
      (minOrbitPropVal_le T hq diag (Nat.card (commutator G)) c₀ []).trans (propVal_le _ _ _)
    by_cases ha1 : a = 1
    · have hdiv1 : PropDivisible T hq c₀ 1 := by
        have hle : 1 ≤ propVal T hq c₀ := by
          have h0 := minOrbitPropVal_le T hq diag (Nat.card (commutator G)) c₀ []
          have hc0 : transCoeff (moveMat ([] : List (SympStep hq diag
              (Nat.card (commutator G))))) c₀ = c₀ := by
            funext x y z
            change ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m,
              c₀ i j l * (1 : Matrix (Fin m) (Fin m) ℤ) i x *
                (1 : Matrix (Fin m) (Fin m) ℤ) j y * (1 : Matrix (Fin m) (Fin m) ℤ) l z =
              c₀ x y z
            rw [Finset.sum_eq_single x]
            · rw [Finset.sum_eq_single y]
              · rw [Finset.sum_eq_single z]
                · simp
                · intro l _ hl; simp [hl]
                · intro h; exact absurd (Finset.mem_univ z) h
              · intro j _ hj; exact Finset.sum_eq_zero fun _ _ => by simp [hj]
              · intro h; exact absurd (Finset.mem_univ y) h
            · intro i _ hi
              exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
                simp [hi]
            · intro h; exact absurd (Finset.mem_univ x) h
          rw [hc0] at h0
          omega
        exact propDivisible_mono hle (propDivisible_propVal T hq c₀)
      exact fibreBoundWF_of_subcase13b_t2_a1 hP h3 hp3 hcyc hsmith hq_pos he_eq hf he hn htr
        ht_card hb0 hbi hWker eDt hdiv1
    · have ha02 : a = 0 ∨ a = 2 := by omega
      refine fibreBoundWF_of_commutator_t2_a0_or_a2 hP h3 hcyc hsmith hq_pos he_eq hf he hn hr1
        ht_card halt ?_ eDt ha02
      refine (Nat.pow_le_pow_right hp.pos ?_).trans hWker
      split_ifs <;> omega

end Subcase13bMain

end AmitClass3Rank2
