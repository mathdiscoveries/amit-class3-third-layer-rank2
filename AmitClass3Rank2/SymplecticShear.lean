/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.UnitRowShift

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symplectic shears, `SL₂` pair rotations, and Nakayama `A`-shift lifting

This module formalizes the Nielsen-move infrastructure of Section 22.2 (item 4) and Section 22.3:
1. `nakayama_cyclic_surj`: if `M` is a finite cyclic `p`-group, `φ₁ : A →* M` is surjective, and
   `φ₂ : A →* M` lands in `M ^ p`, then `φ₁ * φ₂` is surjective.
2. Lists of `SympStep` values combine pair transvections (`trPairL`, `trPairR`) and integral
   symplectic shears (`shear i j η` with `|A| ∣ diag i * η - diag j`), together with their
   bijective action `moveActG` on `Fin m → G`, integral matrix `moveMat`, induced abelian action
   `matActV`, exact `A`-shift formula `eval_moveActG_update_mul`, and exact `pairProd` invariance
   modulo `D ^ e`.
3. In a finite `p`-group of class at most three, `fibreBoundWF_of_move_oneDigitH` and
   `fibreBoundWF_of_move_commutator` lift moved slice counts under their respective shift,
   good-letter and density hypotheses. Both take a Smith word with first pair exponent `e`
   dividing all pair exponents, `p^r ∣ e` and `p^(r+1) ∣ W.n`. The first uses
   `oneDigitH G p (p ^ r)` with cyclic `D` and a divisible row. The second uses `commutator G`
   and allows arbitrary rows.
4. `exists_sl2Move_pair` and `exists_sl2Move_all_pairs` lift `SL₂(ZMod p)` orientations via lists
   of elementary transvections.
-/

public section

namespace AmitClass3Rank2

open scoped commutatorElement
open Multiplicative

/-! ### 1. Nakayama surjectivity on a finite cyclic `p`-group -/

/-- If `M` is a finite cyclic `p`-group, `φ₁ : A →* M` is surjective, and every value of
`φ₂ : A →* M` is a `p`-th power in `M`, then `φ₁ * φ₂ : A →* M` is surjective. -/
theorem nakayama_cyclic_surj {p : ℕ} [Fact p.Prime] {A M : Type*} [Group A] [CommGroup M]
    [Finite M] (hMP : IsPGroup p M) (hcyc : IsCyclic M) (φ₁ φ₂ : A →* M)
    (hsurj : Function.Surjective φ₁) (hpow : ∀ a : A, ∃ d : M, d ^ p = φ₂ a) :
    Function.Surjective (φ₁ * φ₂) := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, _, ⟨eM⟩⟩ := exists_mulEquiv_zmod_pow_of_isCyclic hMP hcyc
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  obtain ⟨a₀, ha₀⟩ := hsurj (eM.symm (ofAdd (1 : ZMod (p ^ k))))
  obtain ⟨d₀, hd₀⟩ := hpow a₀
  let r : ZMod (p ^ k) := toAdd (eM d₀)
  have hval : toAdd (eM ((φ₁ * φ₂) a₀)) = (1 : ZMod (p ^ k)) + (p : ZMod (p ^ k)) * r := by
    rw [MonoidHom.mul_apply, map_mul, toAdd_mul, ha₀, eM.apply_symm_apply, toAdd_ofAdd, ← hd₀,
      map_pow, toAdd_pow, nsmul_eq_mul]
  have hunit : IsUnit (toAdd (eM ((φ₁ * φ₂) a₀))) := by
    rw [hval]
    exact isUnit_add_p_mul_zmod_pow 1 r isUnit_one
  obtain ⟨u, hu⟩ := hunit.exists_left_inv
  intro m
  obtain ⟨c, hc⟩ := ZMod.intCast_surjective (toAdd (eM m) * u)
  refine ⟨a₀ ^ c, eM.injective (toAdd.injective ?_)⟩
  rw [map_zpow, map_zpow, toAdd_zpow, zsmul_eq_mul, hc, mul_assoc, hu, mul_one]

/-! ### 2. Elementary `SL₂` pair moves and symplectic shears -/

section SympMoves

/-- An elementary symplectic move on `m` letters with `q` diagonal pairs (`2 * q ≤ m`) and
exponent modulus `E_exp`. -/
inductive SympStep {m q : ℕ} (hq : 2 * q ≤ m) (diag : Fin q → ℤ) (E_exp : ℤ) where
  | trPairL (k : Fin q) (s : ℤ)
  | trPairR (k : Fin q) (s : ℤ)
  | shear (i j : Fin q) (hij : i ≠ j) (η : ℤ) (hη : E_exp ∣ diag i * η - diag j)

/-- Action of a single `SympStep` on `Fin m → G`, as a bijection. -/
@[expose] def SympStep.actG {G : Type*} [Group G] {m q : ℕ} {hq : 2 * q ≤ m}
    {diag : Fin q → ℤ} {E_exp : ℤ} (st : SympStep hq diag E_exp) :
    (Fin m → G) ≃ (Fin m → G) :=
  match st with
  | .trPairL k s =>
    let u : Fin m := ⟨2 * k.val, by omega⟩
    let v : Fin m := ⟨2 * k.val + 1, by omega⟩
    have huv : u ≠ v := fun h => by have := congrArg Fin.val h; dsimp only [u, v] at this; omega
    { toFun := fun y r => if r = u then y u * y v ^ s else y r
      invFun := fun y r => if r = u then y u * y v ^ (-s) else y r
      left_inv := fun y => funext fun r => by
        dsimp only
        by_cases hr : r = u
        · rw [ite_eq_left hr, ite_eq_left rfl, ite_eq_right huv.symm, mul_assoc, ← zpow_add,
            add_neg_cancel, zpow_zero, mul_one, hr]
        · rw [ite_eq_right hr, ite_eq_right hr]
      right_inv := fun y => funext fun r => by
        dsimp only
        by_cases hr : r = u
        · rw [ite_eq_left hr, ite_eq_left rfl, ite_eq_right huv.symm, mul_assoc, ← zpow_add,
            neg_add_cancel, zpow_zero, mul_one, hr]
        · rw [ite_eq_right hr, ite_eq_right hr] }
  | .trPairR k s =>
    let u : Fin m := ⟨2 * k.val, by omega⟩
    let v : Fin m := ⟨2 * k.val + 1, by omega⟩
    have hvu : v ≠ u := fun h => by have := congrArg Fin.val h; dsimp only [u, v] at this; omega
    { toFun := fun y r => if r = v then y v * y u ^ s else y r
      invFun := fun y r => if r = v then y v * y u ^ (-s) else y r
      left_inv := fun y => funext fun r => by
        dsimp only
        by_cases hr : r = v
        · rw [ite_eq_left hr, ite_eq_left rfl, ite_eq_right hvu.symm, mul_assoc, ← zpow_add,
            add_neg_cancel, zpow_zero, mul_one, hr]
        · rw [ite_eq_right hr, ite_eq_right hr]
      right_inv := fun y => funext fun r => by
        dsimp only
        by_cases hr : r = v
        · rw [ite_eq_left hr, ite_eq_left rfl, ite_eq_right hvu.symm, mul_assoc, ← zpow_add,
            neg_add_cancel, zpow_zero, mul_one, hr]
        · rw [ite_eq_right hr, ite_eq_right hr] }
  | .shear i j hij η _ =>
    let ui : Fin m := ⟨2 * i.val, by omega⟩
    let vi : Fin m := ⟨2 * i.val + 1, by omega⟩
    let uj : Fin m := ⟨2 * j.val, by omega⟩
    let vj : Fin m := ⟨2 * j.val + 1, by omega⟩
    have hne1 : vj ≠ vi := fun h => hij (Fin.ext (by
      have := congrArg Fin.val h; dsimp only [vi, vj] at this; omega))
    have hne2 : uj ≠ vi := fun h => by
      have := congrArg Fin.val h; dsimp only [uj, vi] at this; omega
    have hne3 : uj ≠ vj := fun h => by
      have := congrArg Fin.val h; dsimp only [uj, vj] at this; omega
    have hne4 : ui ≠ vi := fun h => by
      have := congrArg Fin.val h; dsimp only [ui, vi] at this; omega
    have hne5 : ui ≠ vj := fun h => by
      have := congrArg Fin.val h; dsimp only [ui, vj] at this; omega
    { toFun := fun y r =>
        if r = vi then y vi * y uj ^ η else if r = vj then y vj * y ui else y r
      invFun := fun y r =>
        if r = vi then y vi * y uj ^ (-η) else if r = vj then y vj * (y ui)⁻¹ else y r
      left_inv := fun y => funext fun r => by
        dsimp only
        by_cases h1 : r = vi
        · rw [ite_eq_left h1, ite_eq_left rfl, ite_eq_right hne2, ite_eq_right hne3, mul_assoc,
            ← zpow_add, add_neg_cancel, zpow_zero, mul_one, h1]
        · by_cases h2 : r = vj
          · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right hne1, ite_eq_left rfl,
              ite_eq_right hne4, ite_eq_right hne5, mul_inv_cancel_right, h2]
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]
      right_inv := fun y => funext fun r => by
        dsimp only
        by_cases h1 : r = vi
        · rw [ite_eq_left h1, ite_eq_left rfl, ite_eq_right hne2, ite_eq_right hne3, mul_assoc,
            ← zpow_add, neg_add_cancel, zpow_zero, mul_one, h1]
        · by_cases h2 : r = vj
          · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right hne1, ite_eq_left rfl,
              ite_eq_right hne4, ite_eq_right hne5, inv_mul_cancel_right, h2]
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2] }

/-- Integral matrix of a single `SympStep` on `Fin m`. -/
@[expose] def SympStep.mat {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {E_exp : ℤ}
    (st : SympStep hq diag E_exp) : Matrix (Fin m) (Fin m) ℤ :=
  match st with
  | .trPairL k s =>
    fun r l =>
      (if r = l then 1 else 0) +
        if r = ⟨2 * k.val, by omega⟩ ∧ l = ⟨2 * k.val + 1, by omega⟩ then s else 0
  | .trPairR k s =>
    fun r l =>
      (if r = l then 1 else 0) +
        if r = ⟨2 * k.val + 1, by omega⟩ ∧ l = ⟨2 * k.val, by omega⟩ then s else 0
  | .shear i j _ η _ =>
    fun r l =>
      (if r = l then 1 else 0) +
        (if r = ⟨2 * i.val + 1, by omega⟩ ∧ l = ⟨2 * j.val, by omega⟩ then η else 0) +
        (if r = ⟨2 * j.val + 1, by omega⟩ ∧ l = ⟨2 * i.val, by omega⟩ then 1 else 0)

/-- Composite bijection of a list of `SympStep`s on `Fin m → G`. -/
@[expose] def moveActG {G : Type*} [Group G] {m q : ℕ} {hq : 2 * q ≤ m}
    {diag : Fin q → ℤ} {E_exp : ℤ} :
    List (SympStep hq diag E_exp) → ((Fin m → G) ≃ (Fin m → G))
  | [] => Equiv.refl _
  | st :: rest => (moveActG rest).trans st.actG

/-- Composite integral matrix of a list of `SympStep`s on `Fin m`. -/
@[expose] def moveMat {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {E_exp : ℤ} :
    List (SympStep hq diag E_exp) → Matrix (Fin m) (Fin m) ℤ
  | [] => 1
  | st :: rest => st.mat * moveMat rest

theorem moveMat_append {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {E_exp : ℤ}
    (L₁ L₂ : List (SympStep hq diag E_exp)) :
    moveMat (L₁ ++ L₂) = moveMat L₁ * moveMat L₂ := by
  induction L₁ with
  | nil => simp [moveMat]
  | cons st rest ih => simp only [List.cons_append, moveMat, ih, Matrix.mul_assoc]

/-- Action of an integral matrix `M` on `Fin m → V` for a commutative group `V`. -/
@[expose] def matActV {V : Type*} [CommGroup V] {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) :
    (Fin m → V) →* (Fin m → V) where
  toFun v i := ∏ j : Fin m, v j ^ M i j
  map_one' := funext fun i => Finset.prod_eq_one fun j _ => one_zpow _
  map_mul' v₁ v₂ := funext fun i => by
    change (∏ j, (v₁ j * v₂ j) ^ M i j) = (∏ j, v₁ j ^ M i j) * ∏ j, v₂ j ^ M i j
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => mul_zpow _ _ _

theorem matActV_one {V : Type*} [CommGroup V] {m : ℕ} (v : Fin m → V) :
    matActV (1 : Matrix (Fin m) (Fin m) ℤ) v = v := by
  funext i
  change (∏ j : Fin m, v j ^ (1 : Matrix (Fin m) (Fin m) ℤ) i j) = v i
  rw [Finset.prod_eq_single i]
  · simp [Matrix.one_apply_eq]
  · intro j _ hji; simp [Matrix.one_apply_ne (Ne.symm hji)]
  · intro h; exact absurd (Finset.mem_univ i) h

private theorem zpow_sum_eq_prod {ι V : Type*} [CommGroup V] (s : Finset ι) (v : V) (g : ι → ℤ) :
    v ^ (∑ j ∈ s, g j) = ∏ j ∈ s, v ^ g j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add, ih]

theorem matActV_mul {V : Type*} [CommGroup V] {m : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin m) ℤ)
    (v : Fin m → V) : matActV (M₁ * M₂) v = matActV M₁ (matActV M₂ v) := by
  funext i
  change (∏ l : Fin m, v l ^ ∑ j : Fin m, M₁ i j * M₂ j l) =
    ∏ j : Fin m, (∏ l : Fin m, v l ^ M₂ j l) ^ M₁ i j
  have h1 : ∀ l : Fin m, v l ^ (∑ j : Fin m, M₁ i j * M₂ j l) =
      ∏ j : Fin m, v l ^ (M₁ i j * M₂ j l) := fun l => zpow_sum_eq_prod _ _ _
  simp_rw [h1]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [← zpow_mul, mul_comm]

/-- A single `SympStep` agrees with `matActV st.mat` after projecting to `V = G ⧸ [G, G]`. -/
theorem mk'_stepActG {G : Type*} [Group G] {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ}
    {E_exp : ℤ} (st : SympStep hq diag E_exp) (y : Fin m → G) (r : Fin m) :
    letI := commutatorQuotientCommGroup G
    QuotientGroup.mk' (commutator G) (st.actG y r) =
      matActV st.mat (fun i => QuotientGroup.mk' (commutator G) (y i)) r := by
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let π := QuotientGroup.mk' (commutator G)
  have hsum : ∀ (u w : Fin m) (s : ℤ),
      (∏ l : Fin m, π (y l) ^ ((if r = l then (1 : ℤ) else 0) +
        if r = u ∧ l = w then s else 0)) =
      if r = u then π (y u) * π (y w) ^ s else π (y r) := fun u w s => by
    have h1 : ∀ l : Fin m, π (y l) ^ ((if r = l then (1 : ℤ) else 0) +
          if r = u ∧ l = w then s else 0) =
        π (y l) ^ (if r = l then (1 : ℤ) else 0) *
          π (y l) ^ (if r = u ∧ l = w then s else 0) := fun l => zpow_add _ _ _
    simp_rw [h1, Finset.prod_mul_distrib]
    have hI : (∏ l : Fin m, π (y l) ^ (if r = l then (1 : ℤ) else 0)) = π (y r) := by
      rw [Finset.prod_eq_single r]
      · simp
      · intro l _ hlr; simp [Ne.symm hlr]
      · intro h; exact absurd (Finset.mem_univ r) h
    have hS : (∏ l : Fin m, π (y l) ^ (if r = u ∧ l = w then s else 0)) =
        if r = u then π (y w) ^ s else 1 := by
      by_cases hru : r = u
      · rw [ite_eq_left hru, Finset.prod_eq_single w]
        · simp [hru]
        · intro l _ hlw; simp [hlw]
        · intro h; exact absurd (Finset.mem_univ w) h
      · rw [ite_eq_right hru]
        exact Finset.prod_eq_one fun l _ => by simp [hru]
    rw [hI, hS]
    by_cases hru : r = u
    · rw [ite_eq_left hru, ite_eq_left hru, hru]
    · rw [ite_eq_right hru, ite_eq_right hru, mul_one]
  cases st with
  | trPairL k s =>
    let u : Fin m := ⟨2 * k.val, by omega⟩
    let v : Fin m := ⟨2 * k.val + 1, by omega⟩
    change π (if r = u then y u * y v ^ s else y r) =
      ∏ l : Fin m, π (y l) ^ ((if r = l then (1 : ℤ) else 0) + if r = u ∧ l = v then s else 0)
    rw [hsum u v s]
    by_cases hr : r = u
    · rw [ite_eq_left hr, ite_eq_left hr, map_mul, map_zpow]
    · rw [ite_eq_right hr, ite_eq_right hr]
  | trPairR k s =>
    let u : Fin m := ⟨2 * k.val, by omega⟩
    let v : Fin m := ⟨2 * k.val + 1, by omega⟩
    change π (if r = v then y v * y u ^ s else y r) =
      ∏ l : Fin m, π (y l) ^ ((if r = l then (1 : ℤ) else 0) + if r = v ∧ l = u then s else 0)
    rw [hsum v u s]
    by_cases hr : r = v
    · rw [ite_eq_left hr, ite_eq_left hr, map_mul, map_zpow]
    · rw [ite_eq_right hr, ite_eq_right hr]
  | shear i j hij η _ =>
    let ui : Fin m := ⟨2 * i.val, by omega⟩
    let vi : Fin m := ⟨2 * i.val + 1, by omega⟩
    let uj : Fin m := ⟨2 * j.val, by omega⟩
    let vj : Fin m := ⟨2 * j.val + 1, by omega⟩
    have hvij : vi ≠ vj := fun h => hij (Fin.ext (by
      have := congrArg Fin.val h; dsimp only [vi, vj] at this; omega))
    change π (if r = vi then y vi * y uj ^ η else if r = vj then y vj * y ui else y r) =
      ∏ l : Fin m, π (y l) ^ ((if r = l then (1 : ℤ) else 0) +
        (if r = vi ∧ l = uj then η else 0) + (if r = vj ∧ l = ui then (1 : ℤ) else 0))
    have hsplit : ∀ l : Fin m,
        π (y l) ^ ((if r = l then (1 : ℤ) else 0) +
          (if r = vi ∧ l = uj then η else 0) + (if r = vj ∧ l = ui then (1 : ℤ) else 0)) =
        π (y l) ^ (if r = l then (1 : ℤ) else 0) *
          π (y l) ^ (if r = vi ∧ l = uj then η else 0) *
          π (y l) ^ (if r = vj ∧ l = ui then (1 : ℤ) else 0) := fun l => by
      rw [zpow_add, zpow_add]
    simp_rw [hsplit, Finset.prod_mul_distrib]
    have hI : (∏ l : Fin m, π (y l) ^ (if r = l then (1 : ℤ) else 0)) = π (y r) := by
      rw [Finset.prod_eq_single r]
      · simp
      · intro l _ hlr; simp [Ne.symm hlr]
      · intro h; exact absurd (Finset.mem_univ r) h
    have hA : (∏ l : Fin m, π (y l) ^ (if r = vi ∧ l = uj then η else 0)) =
        if r = vi then π (y uj) ^ η else 1 := by
      by_cases h1 : r = vi
      · rw [ite_eq_left h1, Finset.prod_eq_single uj]
        · simp [h1]
        · intro l _ hl; simp [hl]
        · intro h; exact absurd (Finset.mem_univ uj) h
      · rw [ite_eq_right h1]; exact Finset.prod_eq_one fun l _ => by simp [h1]
    have hB : (∏ l : Fin m, π (y l) ^ (if r = vj ∧ l = ui then (1 : ℤ) else 0)) =
        if r = vj then π (y ui) else 1 := by
      by_cases h2 : r = vj
      · rw [ite_eq_left h2, Finset.prod_eq_single ui]
        · simp [h2]
        · intro l _ hl; simp [hl]
        · intro h; exact absurd (Finset.mem_univ ui) h
      · rw [ite_eq_right h2]; exact Finset.prod_eq_one fun l _ => by simp [h2]
    rw [hI, hA, hB]
    by_cases h1 : r = vi
    · have h2 : r ≠ vj := h1 ▸ hvij
      rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h2, mul_one, h1, map_mul, map_zpow]
    · by_cases h2 : r = vj
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, mul_one, ite_eq_left h2, h2, map_mul]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2, mul_one, mul_one]

/-- Composite `moveActG` agrees with `matActV (moveMat L)` on `V = G ⧸ [G, G]`. -/
theorem mk'_moveActG {G : Type*} [Group G] {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ}
    {E_exp : ℤ} (L : List (SympStep hq diag E_exp)) (y : Fin m → G) :
    letI := commutatorQuotientCommGroup G
    (fun r => QuotientGroup.mk' (commutator G) (moveActG L y r)) =
      matActV (moveMat L) (fun i => QuotientGroup.mk' (commutator G) (y i)) := by
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  induction L with
  | nil => exact (matActV_one _).symm
  | cons st rest ih =>
    funext r
    change QuotientGroup.mk' (commutator G) (st.actG (moveActG rest y) r) =
      matActV (st.mat * moveMat rest) (fun i => QuotientGroup.mk' (commutator G) (y i)) r
    rw [mk'_stepActG, ih, matActV_mul]

/-- In a class-at-most-three group, `(g * a) ^ s = g ^ s * a ^ s * d` for some `d ∈ D`
whenever `a ∈ [G, G]`. -/
private theorem mul_commutator_zpow {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (g : G) (a : commutator G) (s : ℤ) :
    ∃ d : thirdLayer (⊤ : Subgroup G), (g * (a : G)) ^ s = g ^ s * (a : G) ^ s * (d : G) := by
  let D := thirdLayer (⊤ : Subgroup G)
  have hD_le : D ≤ Subgroup.center G := h3
  have : D.Normal := Subgroup.normal_of_le_center hD_le
  let π := QuotientGroup.mk' D
  have hcomm : Commute (π g) (π (a : G)) := by
    refine commutatorElement_eq_one_iff_commute.mp ?_
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (bracket_commutator_mem_thirdLayer g a.2)
  have hq : π ((g * (a : G)) ^ s) = π (g ^ s * (a : G) ^ s) := by
    rw [map_zpow, map_mul, hcomm.mul_zpow, map_mul, map_zpow, map_zpow]
  have hmem : (g ^ s * (a : G) ^ s)⁻¹ * (g * (a : G)) ^ s ∈ D := by
    refine (QuotientGroup.eq_one_iff _).mp ?_
    change π ((g ^ s * (a : G) ^ s)⁻¹ * (g * (a : G)) ^ s) = 1
    rw [map_mul, map_inv, hq, inv_mul_cancel]
  refine ⟨⟨_, hmem⟩, ?_⟩
  change (g * (a : G)) ^ s = g ^ s * (a : G) ^ s * ((g ^ s * (a : G) ^ s)⁻¹ * (g * (a : G)) ^ s)
  rw [mul_inv_cancel_left]

/-- Multiplying every coordinate `y i` by `a i ∈ [G, G]` transforms under a single `SympStep`
by multiplying coordinate `r` by `∏ j, (a j) ^ (st.mat r j)` modulo `D`. -/
private theorem stepActG_mul_commutator {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) {m q : ℕ} {hq : 2 * q ≤ m}
    {diag : Fin q → ℤ} {E_exp : ℤ} (st : SympStep hq diag E_exp) (y : Fin m → G)
    (a : Fin m → commutator G) :
    letI := derivedCommGroup h3
    ∃ d : Fin m → thirdLayer (⊤ : Subgroup G),
      ∀ r : Fin m, st.actG (fun i => y i * (a i : G)) r =
        st.actG y r * ((∏ j : Fin m, (a j) ^ st.mat r j : commutator G) : G) * (d r : G) := by
  let : CommGroup (commutator G) := derivedCommGroup h3
  have hswap_ga : ∀ (g : G) (x : commutator G), ∃ c : thirdLayer (⊤ : Subgroup G),
      (x : G) * g = g * (x : G) * (c : G) := fun g x => by
    have hmem : ⁅(x : G), g⁆ ∈ thirdLayer (⊤ : Subgroup G) :=
      Subgroup.commutator_mem_commutator x.2 (Subgroup.mem_top g)
    refine ⟨⟨⁅(x : G), g⁆, hmem⟩, ?_⟩
    have hc : ⁅(x : G), g⁆ ∈ Subgroup.center G := h3 hmem
    have h1 : (x : G) * g = ⁅(x : G), g⁆ * (g * (x : G)) := by
      rw [commutatorElement_def]; group
    rw [h1, Subgroup.mem_center_iff.mp hc]
  have hpair_mul : ∀ (g₁ g₂ : G) (a₁ a₂ : commutator G) (s : ℤ),
      ∃ c : thirdLayer (⊤ : Subgroup G),
        (g₁ * (a₁ : G)) * (g₂ * (a₂ : G)) ^ s =
          (g₁ * g₂ ^ s) * (((a₁ * a₂ ^ s : commutator G) : G)) * (c : G) := fun g₁ g₂ a₁ a₂ s => by
    obtain ⟨d₁, hd₁⟩ := mul_commutator_zpow h3 g₂ a₂ s
    obtain ⟨d₂, hd₂⟩ := hswap_ga (g₂ ^ s) a₁
    refine ⟨d₂ * d₁, ?_⟩
    have hc2 := Subgroup.mem_center_iff.mp (h3 d₂.2)
    calc (g₁ * (a₁ : G)) * (g₂ * (a₂ : G)) ^ s
        = g₁ * ((a₁ : G) * g₂ ^ s) * (a₂ : G) ^ s * (d₁ : G) := by rw [hd₁]; group
      _ = g₁ * (g₂ ^ s * (a₁ : G) * (d₂ : G)) * (a₂ : G) ^ s * (d₁ : G) := by rw [hd₂]
      _ = g₁ * g₂ ^ s * ((a₁ : G) * ((d₂ : G) * (a₂ : G) ^ s)) * (d₁ : G) := by group
      _ = g₁ * g₂ ^ s * ((a₁ : G) * ((a₂ : G) ^ s * (d₂ : G))) * (d₁ : G) := by
          rw [hc2 ((a₂ : G) ^ s)]
      _ = (g₁ * g₂ ^ s) * (((a₁ * a₂ ^ s : commutator G) : G)) *
            ((d₂ * d₁ : thirdLayer ⊤) : G) := by
          rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_zpow]; group
  have hprod_single : ∀ (r u w : Fin m) (s : ℤ), u ≠ w →
      (∏ l : Fin m, (a l) ^ ((if r = l then (1 : ℤ) else 0) +
        if r = u ∧ l = w then s else 0)) =
      if r = u then a u * a w ^ s else a r := fun r u w s _ => by
    have h1 : ∀ l : Fin m, (a l) ^ ((if r = l then (1 : ℤ) else 0) +
          if r = u ∧ l = w then s else 0) =
        (a l) ^ (if r = l then (1 : ℤ) else 0) * (a l) ^ (if r = u ∧ l = w then s else 0) :=
      fun l => zpow_add _ _ _
    simp_rw [h1, Finset.prod_mul_distrib]
    have hI : (∏ l : Fin m, (a l) ^ (if r = l then (1 : ℤ) else 0)) = a r := by
      rw [Finset.prod_eq_single r]
      · simp
      · intro l _ hlr; simp [Ne.symm hlr]
      · intro h; exact absurd (Finset.mem_univ r) h
    have hS : (∏ l : Fin m, (a l) ^ (if r = u ∧ l = w then s else 0)) =
        if r = u then a w ^ s else 1 := by
      by_cases hru : r = u
      · rw [ite_eq_left hru, Finset.prod_eq_single w]
        · simp [hru]
        · intro l _ hlw; simp [hlw]
        · intro h; exact absurd (Finset.mem_univ w) h
      · rw [ite_eq_right hru]; exact Finset.prod_eq_one fun l _ => by simp [hru]
    rw [hI, hS]
    by_cases hru : r = u
    · rw [ite_eq_left hru, ite_eq_left hru, hru]
    · rw [ite_eq_right hru, ite_eq_right hru, mul_one]
  have hchoose : ∀ r : Fin m, ∃ c : thirdLayer (⊤ : Subgroup G),
      st.actG (fun i => y i * (a i : G)) r =
        st.actG y r * ((∏ l : Fin m, (a l) ^ st.mat r l : commutator G) : G) * (c : G) := by
    intro r
    cases st with
    | trPairL k s =>
      let u : Fin m := ⟨2 * k.val, by omega⟩
      let v : Fin m := ⟨2 * k.val + 1, by omega⟩
      have huv : u ≠ v := fun h => by have := congrArg Fin.val h; dsimp only [u, v] at this; omega
      have hmat : (∏ l : Fin m, a l ^ (SympStep.trPairL (hq := hq) (diag := diag)
          (E_exp := E_exp) k s).mat r l) = if r = u then a u * a v ^ s else a r :=
        hprod_single r u v s huv
      by_cases hr : r = u
      · obtain ⟨c, hc⟩ := hpair_mul (y u) (y v) (a u) (a v) s
        refine ⟨c, ?_⟩
        change (if r = u then (y u * a u) * (y v * a v) ^ s else y r * a r) =
          (if r = u then y u * y v ^ s else y r) * _ * c
        rw [ite_eq_left hr, ite_eq_left hr, hmat, ite_eq_left hr]
        exact hc
      · refine ⟨1, ?_⟩
        change (if r = u then (y u * a u) * (y v * a v) ^ s else y r * a r) =
          (if r = u then y u * y v ^ s else y r) * _ * 1
        rw [ite_eq_right hr, ite_eq_right hr, hmat, ite_eq_right hr, mul_one]
    | trPairR k s =>
      let u : Fin m := ⟨2 * k.val, by omega⟩
      let v : Fin m := ⟨2 * k.val + 1, by omega⟩
      have hvu : v ≠ u := fun h => by have := congrArg Fin.val h; dsimp only [u, v] at this; omega
      have hmat : (∏ l : Fin m, a l ^ (SympStep.trPairR (hq := hq) (diag := diag)
          (E_exp := E_exp) k s).mat r l) = if r = v then a v * a u ^ s else a r :=
        hprod_single r v u s hvu
      by_cases hr : r = v
      · obtain ⟨c, hc⟩ := hpair_mul (y v) (y u) (a v) (a u) s
        refine ⟨c, ?_⟩
        change (if r = v then (y v * a v) * (y u * a u) ^ s else y r * a r) =
          (if r = v then y v * y u ^ s else y r) * _ * c
        rw [ite_eq_left hr, ite_eq_left hr, hmat, ite_eq_left hr]
        exact hc
      · refine ⟨1, ?_⟩
        change (if r = v then (y v * a v) * (y u * a u) ^ s else y r * a r) =
          (if r = v then y v * y u ^ s else y r) * _ * 1
        rw [ite_eq_right hr, ite_eq_right hr, hmat, ite_eq_right hr, mul_one]
    | shear i j hij η hη =>
      let ui : Fin m := ⟨2 * i.val, by omega⟩
      let vi : Fin m := ⟨2 * i.val + 1, by omega⟩
      let uj : Fin m := ⟨2 * j.val, by omega⟩
      let vj : Fin m := ⟨2 * j.val + 1, by omega⟩
      have hvij : vi ≠ vj := fun h => hij (Fin.ext (by
        have := congrArg Fin.val h; dsimp only [vi, vj] at this; omega))
      have hprod_sh : (∏ l : Fin m, (a l) ^ ((if r = l then (1 : ℤ) else 0) +
            (if r = vi ∧ l = uj then η else 0) + (if r = vj ∧ l = ui then (1 : ℤ) else 0))) =
          if r = vi then a vi * a uj ^ η else if r = vj then a vj * a ui else a r := by
        have hsplit : ∀ l : Fin m, (a l) ^ ((if r = l then (1 : ℤ) else 0) +
              (if r = vi ∧ l = uj then η else 0) + (if r = vj ∧ l = ui then (1 : ℤ) else 0)) =
            (a l) ^ (if r = l then (1 : ℤ) else 0) *
              (a l) ^ (if r = vi ∧ l = uj then η else 0) *
              (a l) ^ (if r = vj ∧ l = ui then (1 : ℤ) else 0) :=
          fun l => by rw [zpow_add, zpow_add]
        simp_rw [hsplit, Finset.prod_mul_distrib]
        have hI : (∏ l : Fin m, (a l) ^ (if r = l then (1 : ℤ) else 0)) = a r := by
          rw [Finset.prod_eq_single r]
          · simp
          · intro l _ hlr; simp [Ne.symm hlr]
          · intro h; exact absurd (Finset.mem_univ r) h
        have hA : (∏ l : Fin m, (a l) ^ (if r = vi ∧ l = uj then η else 0)) =
            if r = vi then a uj ^ η else 1 := by
          by_cases h1 : r = vi
          · rw [ite_eq_left h1, Finset.prod_eq_single uj]
            · simp [h1]
            · intro l _ hl; simp [hl]
            · intro h; exact absurd (Finset.mem_univ uj) h
          · rw [ite_eq_right h1]; exact Finset.prod_eq_one fun l _ => by simp [h1]
        have hB : (∏ l : Fin m, (a l) ^ (if r = vj ∧ l = ui then (1 : ℤ) else 0)) =
            if r = vj then a ui else 1 := by
          by_cases h2 : r = vj
          · rw [ite_eq_left h2, Finset.prod_eq_single ui]
            · simp [h2]
            · intro l _ hl; simp [hl]
            · intro h; exact absurd (Finset.mem_univ ui) h
          · rw [ite_eq_right h2]; exact Finset.prod_eq_one fun l _ => by simp [h2]
        rw [hI, hA, hB]
        by_cases h1 : r = vi
        · have h2 : r ≠ vj := h1 ▸ hvij
          rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h2, mul_one, h1]
        · by_cases h2 : r = vj
          · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, mul_one, ite_eq_left h2, h2]
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2, mul_one,
              mul_one]
      have hmat : (∏ l : Fin m, a l ^ (SympStep.shear (hq := hq) (diag := diag)
          (E_exp := E_exp) i j hij η hη).mat r l) =
          if r = vi then a vi * a uj ^ η else if r = vj then a vj * a ui else a r := hprod_sh
      by_cases h1 : r = vi
      · obtain ⟨c, hc⟩ := hpair_mul (y vi) (y uj) (a vi) (a uj) η
        refine ⟨c, ?_⟩
        change (if r = vi then (y vi * a vi) * (y uj * a uj) ^ η
          else if r = vj then (y vj * a vj) * (y ui * a ui) else y r * a r) =
          (if r = vi then y vi * y uj ^ η else if r = vj then y vj * y ui else y r) * _ * c
        rw [ite_eq_left h1, ite_eq_left h1, hmat, ite_eq_left h1]
        exact hc
      · by_cases h2 : r = vj
        · obtain ⟨c, hc⟩ := hpair_mul (y vj) (y ui) (a vj) (a ui) 1
          simp only [zpow_one] at hc
          refine ⟨c, ?_⟩
          change (if r = vi then (y vi * a vi) * (y uj * a uj) ^ η
            else if r = vj then (y vj * a vj) * (y ui * a ui) else y r * a r) =
            (if r = vi then y vi * y uj ^ η else if r = vj then y vj * y ui else y r) * _ * c
          rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2, hmat,
            ite_eq_right h1, ite_eq_left h2]
          exact hc
        · refine ⟨1, ?_⟩
          change (if r = vi then (y vi * a vi) * (y uj * a uj) ^ η
            else if r = vj then (y vj * a vj) * (y ui * a ui) else y r * a r) =
            (if r = vi then y vi * y uj ^ η else if r = vj then y vj * y ui else y r) * _ * 1
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2, hmat,
            ite_eq_right h1, ite_eq_right h2, mul_one]
  exact Classical.axiomOfChoice hchoose

/-- Composite `moveActG` shifts commutator perturbations by `moveMat L` modulo `D`. -/
theorem moveActG_mul_commutator {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) {m q : ℕ} {hq : 2 * q ≤ m}
    {diag : Fin q → ℤ} {E_exp : ℤ} (L : List (SympStep hq diag E_exp)) (y : Fin m → G)
    (a : Fin m → commutator G) :
    letI := derivedCommGroup h3
    ∃ d : Fin m → thirdLayer (⊤ : Subgroup G),
      ∀ r : Fin m, moveActG L (fun i => y i * (a i : G)) r =
        moveActG L y r * ((∏ j : Fin m, (a j) ^ moveMat L r j : commutator G) : G) * (d r : G) := by
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  induction L with
  | nil =>
    refine ⟨fun _ => 1, fun r => ?_⟩
    change y r * (a r : G) = y r * ((∏ j : Fin m, a j ^ (1 : Matrix (Fin m) (Fin m) ℤ) r j :
      commutator G) : G) * 1
    rw [mul_one, Finset.prod_eq_single r]
    · simp [Matrix.one_apply_eq]
    · intro j _ hjr; simp [Matrix.one_apply_ne (Ne.symm hjr)]
    · intro h; exact absurd (Finset.mem_univ r) h
  | cons st rest ih =>
    obtain ⟨d₁, hd₁⟩ := ih
    let b : Fin m → commutator G := fun i =>
      (∏ j : Fin m, (a j) ^ moveMat rest i j) * Subgroup.inclusion thirdLayer_le_commutator (d₁ i)
    have hrest : moveActG rest (fun j => y j * (a j : G)) =
        fun i => moveActG rest y i * (b i : G) := by
      funext i; rw [hd₁ i, mul_assoc]; rfl
    obtain ⟨d₂, hd₂⟩ := stepActG_mul_commutator h3 st (moveActG rest y) b
    refine ⟨fun r => (∏ i : Fin m, (d₁ i) ^ st.mat r i) * d₂ r, fun r => ?_⟩
    have hact : moveActG (st :: rest) (fun i => y i * (a i : G)) r =
        st.actG (fun i => moveActG rest y i * (b i : G)) r := by
      change st.actG (moveActG rest (fun i => y i * (a i : G))) r = _
      rw [hrest]
    rw [hact, hd₂ r]
    have hprod_b : (∏ i : Fin m, (b i) ^ st.mat r i : commutator G) =
        (∏ j : Fin m, (a j) ^ (st.mat * moveMat rest) r j) *
          Subgroup.inclusion thirdLayer_le_commutator (∏ i : Fin m, (d₁ i) ^ st.mat r i) := by
      have h1 : ∀ i : Fin m, (b i) ^ st.mat r i =
          (∏ j : Fin m, (a j) ^ moveMat rest i j) ^ st.mat r i *
            (Subgroup.inclusion thirdLayer_le_commutator (d₁ i)) ^ st.mat r i :=
        fun i => mul_zpow _ _ _
      simp_rw [h1, Finset.prod_mul_distrib]
      congr 1
      · have h2 : (∏ i : Fin m, (∏ j : Fin m, (a j) ^ moveMat rest i j) ^ st.mat r i) =
            matActV st.mat (matActV (moveMat rest) a) r := rfl
        rw [h2, ← matActV_mul]
        rfl
      · rw [map_prod]
        exact Finset.prod_congr rfl fun i _ => (map_zpow _ _ _).symm
    change moveActG (st :: rest) y r * ((∏ i : Fin m, (b i) ^ st.mat r i : commutator G) : G) *
        (d₂ r : G) =
      moveActG (st :: rest) y r * ((∏ j : Fin m, (a j) ^ (st.mat * moveMat rest) r j :
        commutator G) : G) * (((∏ i : Fin m, (d₁ i) ^ st.mat r i) * d₂ r : thirdLayer ⊤) : G)
    rw [hprod_b, Subgroup.coe_mul, Subgroup.coe_mul]
    simp only [mul_assoc]
    rfl

/-! ### 3. Symplectic form invariance and `pairProd` invariance modulo `D ^ e` -/

/-- The alternating block-diagonal matrix `Ω` with `q` diagonal blocks `diag k`. -/
@[expose] def sympForm {m q : ℕ} (_hq : 2 * q ≤ m) (diag : Fin q → ℤ) :
    Matrix (Fin m) (Fin m) ℤ :=
  fun r l =>
    if h1 : r.val % 2 = 0 ∧ l.val = r.val + 1 ∧ r.val / 2 < q then diag ⟨r.val / 2, h1.2.2⟩
    else if h2 : l.val % 2 = 0 ∧ r.val = l.val + 1 ∧ l.val / 2 < q then -diag ⟨l.val / 2, h2.2.2⟩
    else 0

theorem sympForm_even_odd {m q : ℕ} (hq : 2 * q ≤ m) (diag : Fin q → ℤ) (k : Fin q) :
    sympForm hq diag ⟨2 * k.val, by omega⟩ ⟨2 * k.val + 1, by omega⟩ = diag k := by
  unfold sympForm
  have h1 : (2 * k.val) % 2 = 0 ∧ 2 * k.val + 1 = 2 * k.val + 1 ∧ (2 * k.val) / 2 < q := by omega
  rw [dite_eq_left h1]
  exact congrArg diag (Fin.ext (by dsimp only; omega))

theorem sympForm_odd_even {m q : ℕ} (hq : 2 * q ≤ m) (diag : Fin q → ℤ) (k : Fin q) :
    sympForm hq diag ⟨2 * k.val + 1, by omega⟩ ⟨2 * k.val, by omega⟩ = -diag k := by
  unfold sympForm
  have h1 : ¬ ((2 * k.val + 1) % 2 = 0 ∧ 2 * k.val = 2 * k.val + 1 + 1 ∧
      (2 * k.val + 1) / 2 < q) := by omega
  have h2 : (2 * k.val) % 2 = 0 ∧ 2 * k.val + 1 = 2 * k.val + 1 ∧ (2 * k.val) / 2 < q := by omega
  rw [dite_eq_right h1, dite_eq_left h2]
  exact congrArg (fun z => -diag z) (Fin.ext (by dsimp only; omega))

theorem sympForm_eq_zero_of_ne_partner {m q : ℕ} (hq : 2 * q ≤ m) (diag : Fin q → ℤ)
    (r l : Fin m) (h1 : ¬ (r.val % 2 = 0 ∧ l.val = r.val + 1 ∧ r.val / 2 < q))
    (h2 : ¬ (l.val % 2 = 0 ∧ r.val = l.val + 1 ∧ l.val / 2 < q)) :
    sympForm hq diag r l = 0 := by
  unfold sympForm
  rw [dite_eq_right h1, dite_eq_right h2]

/-- Every `SympStep` preserves `Ω` modulo `E_exp`. -/
theorem stepMat_symp {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {E_exp : ℤ}
    (st : SympStep hq diag E_exp) (r l : Fin m) :
    E_exp ∣ (st.mat.transpose * sympForm hq diag * st.mat) r l - sympForm hq diag r l := by
  have hexp : ∀ M : Matrix (Fin m) (Fin m) ℤ,
      (M.transpose * sympForm hq diag * M) r l =
        ∑ a : Fin m, ∑ b : Fin m, M a r * sympForm hq diag a b * M b l := fun M => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hexp]
  let Ω := sympForm hq diag
  have hterm_single : ∀ (u w : Fin m) (s : ℤ), u ≠ w → Ω u u = 0 →
      (∑ a : Fin m, ∑ b : Fin m,
        ((if a = r then (1 : ℤ) else 0) + if a = u ∧ r = w then s else 0) * Ω a b *
        ((if b = l then (1 : ℤ) else 0) + if b = u ∧ l = w then s else 0)) - Ω r l =
      (if r = w then s * Ω u l else 0) + (if l = w then s * Ω r u else 0) :=
    fun u w s _ huu => by
      have h1 : ∀ a b : Fin m,
          ((if a = r then (1 : ℤ) else 0) + if a = u ∧ r = w then s else 0) * Ω a b *
          ((if b = l then (1 : ℤ) else 0) + if b = u ∧ l = w then s else 0) =
          (if a = r then (1 : ℤ) else 0) * Ω a b * (if b = l then (1 : ℤ) else 0) +
          (if a = u ∧ r = w then s else 0) * Ω a b * (if b = l then (1 : ℤ) else 0) +
          (if a = r then (1 : ℤ) else 0) * Ω a b * (if b = u ∧ l = w then s else 0) +
          (if a = u ∧ r = w then s else 0) * Ω a b * (if b = u ∧ l = w then s else 0) :=
        fun _ _ => by ring
      simp_rw [h1, Finset.sum_add_distrib]
      have s1 : (∑ a : Fin m, ∑ b : Fin m,
          (if a = r then (1 : ℤ) else 0) * Ω a b * (if b = l then (1 : ℤ) else 0)) = Ω r l := by
        rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single l]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ l) h
        · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [ha]
        · intro h; exact absurd (Finset.mem_univ r) h
      have s2 : (∑ a : Fin m, ∑ b : Fin m,
          (if a = u ∧ r = w then s else 0) * Ω a b * (if b = l then (1 : ℤ) else 0)) =
          if r = w then s * Ω u l else 0 := by
        by_cases hrw : r = w
        · rw [ite_eq_left hrw, Finset.sum_eq_single u]
          · rw [Finset.sum_eq_single l]
            · simp [hrw]
            · intro b _ hb; simp [hb]
            · intro h; exact absurd (Finset.mem_univ l) h
          · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [ha]
          · intro h; exact absurd (Finset.mem_univ u) h
        · rw [ite_eq_right hrw]
          exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by simp [hrw]
      have s3 : (∑ a : Fin m, ∑ b : Fin m,
          (if a = r then (1 : ℤ) else 0) * Ω a b * (if b = u ∧ l = w then s else 0)) =
          if l = w then s * Ω r u else 0 := by
        by_cases hlw : l = w
        · rw [ite_eq_left hlw, Finset.sum_eq_single r]
          · rw [Finset.sum_eq_single u]
            · simp [hlw, mul_comm]
            · intro b _ hb; simp [hb]
            · intro h; exact absurd (Finset.mem_univ u) h
          · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [ha]
          · intro h; exact absurd (Finset.mem_univ r) h
        · rw [ite_eq_right hlw]
          exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by simp [hlw]
      have s4 : (∑ a : Fin m, ∑ b : Fin m,
          (if a = u ∧ r = w then s else 0) * Ω a b * (if b = u ∧ l = w then s else 0)) = 0 :=
        Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
          by_cases ha : a = u
          · by_cases hb : b = u
            · rw [ha, hb, huu, mul_zero, zero_mul]
            · simp [hb]
          · simp [ha]
      rw [s1, s2, s3, s4]; ring
  cases st with
  | trPairL k s =>
    let u : Fin m := ⟨2 * k.val, by omega⟩
    let v : Fin m := ⟨2 * k.val + 1, by omega⟩
    have huv : u ≠ v := fun h => by have := congrArg Fin.val h; dsimp only [u, v] at this; omega
    have huu : Ω u u = 0 := sympForm_eq_zero_of_ne_partner hq diag u u (by dsimp [u]; omega)
      (by dsimp [u]; omega)
    dsimp only [SympStep.mat]
    change E_exp ∣ (∑ a : Fin m, ∑ b : Fin m,
      ((if a = r then (1 : ℤ) else 0) + if a = u ∧ r = v then s else 0) * Ω a b *
      ((if b = l then (1 : ℤ) else 0) + if b = u ∧ l = v then s else 0)) - Ω r l
    rw [hterm_single u v s huv huu]
    have hzero : (if r = v then s * Ω u l else 0) + (if l = v then s * Ω r u else 0) = 0 := by
      by_cases hrv : r = v
      · by_cases hlv : l = v
        · have h1 : Ω u v = diag k := sympForm_even_odd hq diag k
          have h2 : Ω v u = -diag k := sympForm_odd_even hq diag k
          rw [ite_eq_left hrv, ite_eq_left hlv, hrv, hlv, h1, h2]
          ring
        · rw [ite_eq_left hrv, ite_eq_right hlv, add_zero]
          have hΩ : Ω u l = 0 := sympForm_eq_zero_of_ne_partner hq diag u l
            (fun h => hlv (Fin.ext (by dsimp only [u, v] at h ⊢; omega)))
            (by dsimp only [u]; omega)
          rw [hΩ, mul_zero]
      · by_cases hlv : l = v
        · rw [ite_eq_right hrv, ite_eq_left hlv, zero_add]
          have hΩ : Ω r u = 0 := sympForm_eq_zero_of_ne_partner hq diag r u
            (by dsimp only [u]; omega)
            (fun h => hrv (Fin.ext (by dsimp only [u, v] at h ⊢; omega)))
          rw [hΩ, mul_zero]
        · simp [hrv, hlv]
    rw [hzero]; exact dvd_zero _
  | trPairR k s =>
    let u : Fin m := ⟨2 * k.val, by omega⟩
    let v : Fin m := ⟨2 * k.val + 1, by omega⟩
    have hvu : v ≠ u := fun h => by have := congrArg Fin.val h; dsimp only [u, v] at this; omega
    have hvv : Ω v v = 0 := sympForm_eq_zero_of_ne_partner hq diag v v (by dsimp [v]; omega)
      (by dsimp [v]; omega)
    dsimp only [SympStep.mat]
    change E_exp ∣ (∑ a : Fin m, ∑ b : Fin m,
      ((if a = r then (1 : ℤ) else 0) + if a = v ∧ r = u then s else 0) * Ω a b *
      ((if b = l then (1 : ℤ) else 0) + if b = v ∧ l = u then s else 0)) - Ω r l
    rw [hterm_single v u s hvu hvv]
    have hzero : (if r = u then s * Ω v l else 0) + (if l = u then s * Ω r v else 0) = 0 := by
      by_cases hru : r = u
      · by_cases hlu : l = u
        · have h1 : Ω u v = diag k := sympForm_even_odd hq diag k
          have h2 : Ω v u = -diag k := sympForm_odd_even hq diag k
          rw [ite_eq_left hru, ite_eq_left hlu, hru, hlu, h1, h2]
          ring
        · rw [ite_eq_left hru, ite_eq_right hlu, add_zero]
          have hΩ : Ω v l = 0 := sympForm_eq_zero_of_ne_partner hq diag v l
            (by dsimp only [v]; omega)
            (fun h => hlu (Fin.ext (by dsimp only [u, v] at h ⊢; omega)))
          rw [hΩ, mul_zero]
      · by_cases hlu : l = u
        · rw [ite_eq_right hru, ite_eq_left hlu, zero_add]
          have hΩ : Ω r v = 0 := sympForm_eq_zero_of_ne_partner hq diag r v
            (fun h => hru (Fin.ext (by dsimp only [u, v] at h ⊢; omega)))
            (by dsimp only [v]; omega)
          rw [hΩ, mul_zero]
        · simp [hru, hlu]
    rw [hzero]; exact dvd_zero _
  | shear i j hij η hη =>
    let ui : Fin m := ⟨2 * i.val, by omega⟩
    let vi : Fin m := ⟨2 * i.val + 1, by omega⟩
    let uj : Fin m := ⟨2 * j.val, by omega⟩
    let vj : Fin m := ⟨2 * j.val + 1, by omega⟩
    have hui_ne_uj : ui ≠ uj := fun h => hij (Fin.ext (by
      have := congrArg Fin.val h; dsimp only [ui, uj] at this; omega))
    have hΩ_vi : ∀ b : Fin m, Ω vi b = if b = ui then -diag i else 0 := fun b => by
      by_cases hb : b = ui
      · rw [ite_eq_left hb, hb]; exact sympForm_odd_even hq diag i
      · rw [ite_eq_right hb]
        exact sympForm_eq_zero_of_ne_partner hq diag vi b (by dsimp only [vi]; omega)
          (fun h => hb (Fin.ext (by dsimp only [ui, vi] at h ⊢; omega)))
    have hΩ_vj : ∀ b : Fin m, Ω vj b = if b = uj then -diag j else 0 := fun b => by
      by_cases hb : b = uj
      · rw [ite_eq_left hb, hb]; exact sympForm_odd_even hq diag j
      · rw [ite_eq_right hb]
        exact sympForm_eq_zero_of_ne_partner hq diag vj b (by dsimp only [vj]; omega)
          (fun h => hb (Fin.ext (by dsimp only [uj, vj] at h ⊢; omega)))
    have hΩ_r_vi : ∀ a : Fin m, Ω a vi = if a = ui then diag i else 0 := fun a => by
      by_cases ha : a = ui
      · rw [ite_eq_left ha, ha]; exact sympForm_even_odd hq diag i
      · rw [ite_eq_right ha]
        exact sympForm_eq_zero_of_ne_partner hq diag a vi
          (fun h => ha (Fin.ext (by dsimp only [ui, vi] at h ⊢; omega)))
          (by dsimp only [vi]; omega)
    have hΩ_r_vj : ∀ a : Fin m, Ω a vj = if a = uj then diag j else 0 := fun a => by
      by_cases ha : a = uj
      · rw [ite_eq_left ha, ha]; exact sympForm_even_odd hq diag j
      · rw [ite_eq_right ha]
        exact sympForm_eq_zero_of_ne_partner hq diag a vj
          (fun h => ha (Fin.ext (by dsimp only [uj, vj] at h ⊢; omega)))
          (by dsimp only [vj]; omega)
    -- Compute the inner `b`-sum explicitly for each `a`.
    have hinner : ∀ a : Fin m, (∑ b : Fin m, Ω a b *
        ((if b = l then (1 : ℤ) else 0) + (if b = vi ∧ l = uj then η else 0) +
          (if b = vj ∧ l = ui then 1 else 0))) =
        Ω a l + (if l = uj then η * Ω a vi else 0) + (if l = ui then Ω a vj else 0) := fun a => by
      have h1 : ∀ b : Fin m, Ω a b * ((if b = l then (1 : ℤ) else 0) +
            (if b = vi ∧ l = uj then η else 0) + (if b = vj ∧ l = ui then 1 else 0)) =
          Ω a b * (if b = l then (1 : ℤ) else 0) +
          Ω a b * (if b = vi ∧ l = uj then η else 0) +
          Ω a b * (if b = vj ∧ l = ui then 1 else 0) := fun _ => by ring
      simp_rw [h1, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · rw [Finset.sum_eq_single l]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ l) h
        · by_cases hl : l = uj
          · rw [ite_eq_left hl, Finset.sum_eq_single vi]
            · simp [hl, mul_comm]
            · intro b _ hb; simp [hb]
            · intro h; exact absurd (Finset.mem_univ vi) h
          · rw [ite_eq_right hl]; exact Finset.sum_eq_zero fun b _ => by simp [hl]
      · by_cases hl : l = ui
        · rw [ite_eq_left hl, Finset.sum_eq_single vj]
          · simp [hl]
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ vj) h
        · rw [ite_eq_right hl]; exact Finset.sum_eq_zero fun b _ => by simp [hl]
    have hsum_eq : (∑ a : Fin m, ∑ b : Fin m,
        ((if a = r then (1 : ℤ) else 0) + (if a = vi ∧ r = uj then η else 0) +
          (if a = vj ∧ r = ui then 1 else 0)) * Ω a b *
        ((if b = l then (1 : ℤ) else 0) + (if b = vi ∧ l = uj then η else 0) +
          (if b = vj ∧ l = ui then 1 else 0))) =
        Ω r l + (if l = uj then η * Ω r vi else 0) + (if l = ui then Ω r vj else 0) +
        (if r = uj then η * (Ω vi l + (if l = uj then η * Ω vi vi else 0) +
          (if l = ui then Ω vi vj else 0)) else 0) +
        (if r = ui then Ω vj l + (if l = uj then η * Ω vj vi else 0) +
          (if l = ui then Ω vj vj else 0) else 0) := by
      have hfactor : ∀ a : Fin m, (∑ b : Fin m,
          ((if a = r then (1 : ℤ) else 0) + (if a = vi ∧ r = uj then η else 0) +
            (if a = vj ∧ r = ui then 1 else 0)) * Ω a b *
          ((if b = l then (1 : ℤ) else 0) + (if b = vi ∧ l = uj then η else 0) +
            (if b = vj ∧ l = ui then 1 else 0))) =
          ((if a = r then (1 : ℤ) else 0) + (if a = vi ∧ r = uj then η else 0) +
            (if a = vj ∧ r = ui then 1 else 0)) *
          (Ω a l + (if l = uj then η * Ω a vi else 0) + (if l = ui then Ω a vj else 0)) := by
        intro a
        rw [← hinner a, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      simp_rw [hfactor]
      set g : Fin m → ℤ := fun a =>
        Ω a l + (if l = uj then η * Ω a vi else 0) + (if l = ui then Ω a vj else 0)
      have h2 : ∀ a : Fin m, ((if a = r then (1 : ℤ) else 0) +
            (if a = vi ∧ r = uj then η else 0) + (if a = vj ∧ r = ui then 1 else 0)) * g a =
          (if a = r then (1 : ℤ) else 0) * g a +
          (if a = vi ∧ r = uj then η else 0) * g a +
          (if a = vj ∧ r = ui then 1 else 0) * g a := fun _ => by ring
      have hsum2 : (∑ a : Fin m, ((if a = r then (1 : ℤ) else 0) +
            (if a = vi ∧ r = uj then η else 0) + (if a = vj ∧ r = ui then 1 else 0)) * g a) =
          (∑ a : Fin m, (if a = r then (1 : ℤ) else 0) * g a) +
          (∑ a : Fin m, (if a = vi ∧ r = uj then η else 0) * g a) +
          (∑ a : Fin m, (if a = vj ∧ r = ui then 1 else 0) * g a) := by
        rw [Finset.sum_congr rfl fun a _ => h2 a, Finset.sum_add_distrib, Finset.sum_add_distrib]
      rw [hsum2]
      congr 1
      · congr 1
        · rw [Finset.sum_eq_single r]
          · rw [ite_eq_left rfl, one_mul]
          · intro a _ ha; rw [ite_eq_right ha, zero_mul]
          · intro h; exact absurd (Finset.mem_univ r) h
        · by_cases hr : r = uj
          · rw [ite_eq_left hr, Finset.sum_eq_single vi]
            · rw [ite_eq_left ⟨rfl, hr⟩]
            · intro a _ ha; rw [ite_eq_right (fun h => ha h.1), zero_mul]
            · intro h; exact absurd (Finset.mem_univ vi) h
          · rw [ite_eq_right hr]
            exact Finset.sum_eq_zero fun a _ => by rw [ite_eq_right (fun h => hr h.2), zero_mul]
      · by_cases hr : r = ui
        · rw [ite_eq_left hr, Finset.sum_eq_single vj]
          · rw [ite_eq_left ⟨rfl, hr⟩, one_mul]
          · intro a _ ha; rw [ite_eq_right (fun h => ha h.1), zero_mul]
          · intro h; exact absurd (Finset.mem_univ vj) h
        · rw [ite_eq_right hr]
          exact Finset.sum_eq_zero fun a _ => by rw [ite_eq_right (fun h => hr h.2), zero_mul]
    dsimp only [SympStep.mat]
    change E_exp ∣ (∑ a : Fin m, ∑ b : Fin m,
        ((if a = r then (1 : ℤ) else 0) + (if a = vi ∧ r = uj then η else 0) +
          (if a = vj ∧ r = ui then 1 else 0)) * Ω a b *
        ((if b = l then (1 : ℤ) else 0) + (if b = vi ∧ l = uj then η else 0) +
          (if b = vj ∧ l = ui then 1 else 0))) - Ω r l
    rw [hsum_eq]
    rw [hΩ_vi l, hΩ_vj l, hΩ_r_vi r, hΩ_r_vj r, hΩ_vi vi, hΩ_vi vj, hΩ_vj vi, hΩ_vj vj]
    have hvi_ne_ui : vi ≠ ui := fun h => by
      have := congrArg Fin.val h; dsimp only [ui, vi] at this; omega
    have hvj_ne_ui : vj ≠ ui := fun h => by
      have := congrArg Fin.val h; dsimp only [ui, vj] at this; omega
    have hvi_ne_uj : vi ≠ uj := fun h => by
      have := congrArg Fin.val h; dsimp only [uj, vi] at this; omega
    have hvj_ne_uj : vj ≠ uj := fun h => by
      have := congrArg Fin.val h; dsimp only [uj, vj] at this; omega
    simp only [hvi_ne_ui, hvj_ne_ui, hvi_ne_uj, hvj_ne_uj, ↓reduceIte, mul_zero]
    by_cases hru : r = ui
    · subst hru
      by_cases hlu : l = uj
      · subst hlu
        simp only [hui_ne_uj, hui_ne_uj.symm, ↓reduceIte, add_zero]
        have heq : Ω ui uj + η * diag i + -diag j - Ω ui uj = diag i * η - diag j := by ring
        rw [heq]; exact hη
      · simp only [hui_ne_uj, hlu, ↓reduceIte, ite_self, add_zero, sub_self]
        exact dvd_zero _
    · by_cases hrj : r = uj
      · subst hrj
        by_cases hli : l = ui
        · subst hli
          simp only [hui_ne_uj, hui_ne_uj.symm, ↓reduceIte, add_zero]
          have heq : Ω uj ui + diag j + η * -diag i - Ω uj ui = -(diag i * η - diag j) := by ring
          rw [heq]; exact dvd_neg.mpr hη
        · simp only [hui_ne_uj.symm, hli, ↓reduceIte, ite_self, mul_zero, add_zero, sub_self]
          exact dvd_zero _
      · simp only [hru, hrj, ↓reduceIte, ite_self, mul_zero, add_zero, sub_self]
        exact dvd_zero _

/-- Every list of `SympStep` values preserves `Ω` modulo `E_exp`. -/
theorem moveMat_symp {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {E_exp : ℤ}
    (L : List (SympStep hq diag E_exp)) (r l : Fin m) :
    E_exp ∣ ((moveMat L).transpose * sympForm hq diag * moveMat L) r l - sympForm hq diag r l := by
  induction L generalizing r l with
  | nil =>
    simp [moveMat]
  | cons st rest ih =>
    let Ω := sympForm hq diag
    let M₁ := st.mat
    let M₂ := moveMat rest
    have hsplit : ((M₁ * M₂).transpose * Ω * (M₁ * M₂)) r l - Ω r l =
        (∑ a : Fin m, ∑ b : Fin m, M₂ a r * ((M₁.transpose * Ω * M₁) a b - Ω a b) * M₂ b l) +
          ((M₂.transpose * Ω * M₂) r l - Ω r l) := by
      have h1 : ((M₁ * M₂).transpose * Ω * (M₁ * M₂)) r l =
          (M₂.transpose * (M₁.transpose * Ω * M₁) * M₂) r l := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [h1]
      have h2 : ∀ X : Matrix (Fin m) (Fin m) ℤ, (M₂.transpose * X * M₂) r l =
          ∑ a : Fin m, ∑ b : Fin m, M₂ a r * X a b * M₂ b l := fun X => by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [h2 (M₁.transpose * Ω * M₁), h2 Ω]
      have hsub : (∑ a : Fin m, ∑ b : Fin m,
            M₂ a r * ((M₁.transpose * Ω * M₁) a b - Ω a b) * M₂ b l) =
          (∑ a : Fin m, ∑ b : Fin m, M₂ a r * (M₁.transpose * Ω * M₁) a b * M₂ b l) -
          (∑ a : Fin m, ∑ b : Fin m, M₂ a r * Ω a b * M₂ b l) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hsub]; ring
    change E_exp ∣ ((M₁ * M₂).transpose * Ω * (M₁ * M₂)) r l - Ω r l
    rw [hsplit]
    refine dvd_add ?_ (ih r l)
    refine Finset.dvd_sum fun a _ => Finset.dvd_sum fun b _ => ?_
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (stepMat_symp st a b) _) _

private theorem tripleOf_mem_D {G : Type*} [Group G] (x y z : G) :
    (tripleOf x y z : G) ∈ thirdLayer (⊤ : Subgroup G) :=
  Subgroup.commutator_mem_commutator (bracket_mem x y) (Subgroup.mem_top z)

private theorem inv_tripleOf_mem_D {G : Type*} [Group G] (x y z : G) :
    (((tripleOf x y z)⁻¹ : commutator G) : G) ∈ thirdLayer (⊤ : Subgroup G) := by
  rw [Subgroup.coe_inv]
  exact inv_mem (tripleOf_mem_D x y z)

private theorem pairOf_one_right {G : Type*} [Group G] (x : G) : pairOf x 1 = 1 :=
  Subtype.ext (by rw [coe_pairOf, Subgroup.coe_one, commutatorElement_one_right])

/-- A single `SympStep` preserves `pairProd` modulo `D ^ e` when `e ∣ diag k` for all `k`
and `|A|` divides the shear modulus. -/
theorem mk'_pairProd_stepActG {G : Type*} [Group G] [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {W : WordForm m}
    (hsmith : IsSmithForm W q hq diag) {e : ℤ} {f : Fin q → ℤ} (hf : ∀ k, diag k = e * f k)
    (st : SympStep hq diag (Nat.card (commutator G))) (y : Fin m → G) :
    QuotientGroup.mk' (endpointPower h3 e) (pairProd h3 W.e (st.actG y)) =
      QuotientGroup.mk' (endpointPower h3 e) (pairProd h3 W.e y) := by
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
  let π := QuotientGroup.mk' (endpointPower h3 e)
  have htrip0 : ∀ (a : commutator G) (k : Fin q),
      (a : G) ∈ thirdLayer (⊤ : Subgroup G) → π (a ^ diag k) = 1 := fun a k ha => by
    rw [hf k, zpow_mul, map_zpow, mk_zpow_eq_one h3 ha, one_zpow]
  have htrip_z : ∀ (a : commutator G) (k : Fin q) (c : ℤ),
      (a : G) ∈ thirdLayer (⊤ : Subgroup G) → π ((a ^ c) ^ diag k) = 1 := fun a k c ha => by
    rw [zpow_comm, map_zpow, htrip0 a k ha, one_zpow]
  rw [pairProd_of_smith h3 hsmith, pairProd_of_smith h3 hsmith, map_prod, map_prod]
  cases st with
  | trPairL k₀ s =>
    refine Finset.prod_congr rfl fun k _ => ?_
    let u₀ : Fin m := ⟨2 * k₀.val, by omega⟩
    let v₀ : Fin m := ⟨2 * k₀.val + 1, by omega⟩
    have hv_ne : (⟨2 * k.val + 1, by omega⟩ : Fin m) ≠ u₀ := fun h => by
      have := congrArg Fin.val h; dsimp only [u₀] at this; omega
    by_cases hk : k = k₀
    · subst hk
      change π (pairOf (if u₀ = u₀ then y u₀ * y v₀ ^ s else y u₀)
        (if v₀ = u₀ then y u₀ * y v₀ ^ s else y v₀) ^ diag k) = _
      rw [ite_eq_left rfl, ite_eq_right hv_ne, pairOf_mul_zpow_left h3, pairOf_self, one_zpow,
        mul_one, mul_zpow, mul_zpow, map_mul, map_mul,
        htrip_z (tripleOf (y v₀) (y v₀) (y u₀))⁻¹ k s (inv_tripleOf_mem_D (y v₀) (y v₀) (y u₀)),
        htrip_z (tripleOf (y v₀) (y v₀) (y v₀))⁻¹ k (choose2 s)
          (inv_tripleOf_mem_D (y v₀) (y v₀) (y v₀)),
        mul_one, mul_one]
    · have hu_ne : (⟨2 * k.val, by omega⟩ : Fin m) ≠ u₀ := fun h => hk (Fin.ext (by
        have := congrArg Fin.val h; dsimp only [u₀] at this; omega))
      change π (pairOf (if _ then _ else _) (if _ then _ else _) ^ diag k) = _
      rw [ite_eq_right hu_ne, ite_eq_right hv_ne]
  | trPairR k₀ s =>
    refine Finset.prod_congr rfl fun k _ => ?_
    let u₀ : Fin m := ⟨2 * k₀.val, by omega⟩
    let v₀ : Fin m := ⟨2 * k₀.val + 1, by omega⟩
    have hu_ne : (⟨2 * k.val, by omega⟩ : Fin m) ≠ v₀ := fun h => by
      have := congrArg Fin.val h; dsimp only [v₀] at this; omega
    by_cases hk : k = k₀
    · subst hk
      change π (pairOf (if u₀ = v₀ then y v₀ * y u₀ ^ s else y u₀)
        (if v₀ = v₀ then y v₀ * y u₀ ^ s else y v₀) ^ diag k) = _
      rw [ite_eq_right hu_ne, ite_eq_left rfl, pairOf_mul_zpow_right h3, pairOf_self, one_zpow,
        mul_one, mul_zpow, mul_zpow, map_mul, map_mul,
        htrip_z (tripleOf (y u₀) (y u₀) (y v₀))⁻¹ k s (inv_tripleOf_mem_D (y u₀) (y u₀) (y v₀)),
        htrip_z (tripleOf (y u₀) (y u₀) (y u₀))⁻¹ k (choose2 s)
          (inv_tripleOf_mem_D (y u₀) (y u₀) (y u₀)),
        mul_one, mul_one]
    · have hv_ne : (⟨2 * k.val + 1, by omega⟩ : Fin m) ≠ v₀ := fun h => hk (Fin.ext (by
        have := congrArg Fin.val h; dsimp only [v₀] at this; omega))
      change π (pairOf (if _ then _ else _) (if _ then _ else _) ^ diag k) = _
      rw [ite_eq_right hu_ne, ite_eq_right hv_ne]
  | shear i j hij η hη =>
    let ui : Fin m := ⟨2 * i.val, by omega⟩
    let vi : Fin m := ⟨2 * i.val + 1, by omega⟩
    let uj : Fin m := ⟨2 * j.val, by omega⟩
    let vj : Fin m := ⟨2 * j.val + 1, by omega⟩
    have hkill : pairOf (y ui) (y uj) ^ (diag i * η - diag j) = 1 := by
      obtain ⟨c, hc⟩ := hη
      rw [hc, zpow_mul, zpow_natCast, pow_card_eq_one', one_zpow]
    have hsi : π (pairOf (y ui) (y vi * y uj ^ η) ^ diag i) =
        π (pairOf (y ui) (y vi) ^ diag i) * π (pairOf (y ui) (y uj) ^ (diag i * η)) := by
      rw [pairOf_mul_zpow_right h3, mul_zpow, mul_zpow, mul_zpow, map_mul, map_mul, map_mul,
        htrip_z (tripleOf (y ui) (y uj) (y vi))⁻¹ i η (inv_tripleOf_mem_D (y ui) (y uj) (y vi)),
        htrip_z (tripleOf (y ui) (y uj) (y uj))⁻¹ i (choose2 η)
          (inv_tripleOf_mem_D (y ui) (y uj) (y uj)),
        mul_one, mul_one, ← zpow_mul, mul_comm η (diag i)]
    have hsj : π (pairOf (y uj) (y vj * y ui) ^ diag j) =
        π (pairOf (y uj) (y vj) ^ diag j) * π (pairOf (y ui) (y uj) ^ (-diag j)) := by
      have h1 : y vj * y ui = y vj * y ui ^ (1 : ℤ) := by rw [zpow_one]
      have hsw : pairOf (y uj) (y ui) = (pairOf (y ui) (y uj))⁻¹ := pairOf_swap (y ui) (y uj)
      rw [h1, pairOf_mul_zpow_right h3, zpow_one, zpow_one, choose2, show (1 : ℤ) * (1 - 1) / 2 = 0
        from rfl, zpow_zero, mul_one, mul_zpow, mul_zpow, map_mul, map_mul,
        htrip0 (tripleOf (y uj) (y ui) (y vj))⁻¹ j (inv_tripleOf_mem_D (y uj) (y ui) (y vj)),
        mul_one, hsw, inv_zpow, ← zpow_neg]
    have hother : ∀ k : Fin q, k ≠ i → k ≠ j →
        π (pairOf ((SympStep.shear (hq := hq) i j hij η hη).actG y ⟨2 * k.val, by omega⟩)
          ((SympStep.shear (hq := hq) i j hij η hη).actG y ⟨2 * k.val + 1, by omega⟩) ^ diag k) =
        π (pairOf (y ⟨2 * k.val, by omega⟩) (y ⟨2 * k.val + 1, by omega⟩) ^ diag k) := by
      intro k hki hkj
      have hu1 : (⟨2 * k.val, by omega⟩ : Fin m) ≠ vi := fun h => by
        have := congrArg Fin.val h; dsimp only [vi] at this; omega
      have hu2 : (⟨2 * k.val, by omega⟩ : Fin m) ≠ vj := fun h => by
        have := congrArg Fin.val h; dsimp only [vj] at this; omega
      have hv1 : (⟨2 * k.val + 1, by omega⟩ : Fin m) ≠ vi := fun h => hki (Fin.ext (by
        have := congrArg Fin.val h; dsimp only [vi] at this; omega))
      have hv2 : (⟨2 * k.val + 1, by omega⟩ : Fin m) ≠ vj := fun h => hkj (Fin.ext (by
        have := congrArg Fin.val h; dsimp only [vj] at this; omega))
      change π (pairOf (if _ then _ else if _ then _ else _)
        (if _ then _ else if _ then _ else _) ^ diag k) = _
      rw [ite_eq_right hu1, ite_eq_right hu2, ite_eq_right hv1, ite_eq_right hv2]
    have hj_mem : j ∈ (Finset.univ : Finset (Fin q)).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase ((Finset.univ : Finset (Fin q)).erase i) _ hj_mem,
      ← Finset.mul_prod_erase Finset.univ
        (fun k : Fin q => π (pairOf (y ⟨2 * k.val, by omega⟩)
          (y ⟨2 * k.val + 1, by omega⟩) ^ diag k)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase ((Finset.univ : Finset (Fin q)).erase i)
        (fun k : Fin q => π (pairOf (y ⟨2 * k.val, by omega⟩)
          (y ⟨2 * k.val + 1, by omega⟩) ^ diag k)) hj_mem]
    have hrest : (∏ k ∈ ((Finset.univ : Finset (Fin q)).erase i).erase j,
          π (pairOf ((SympStep.shear i j hij η hη).actG y ⟨2 * k.val, by omega⟩)
            ((SympStep.shear i j hij η hη).actG y ⟨2 * k.val + 1, by omega⟩) ^ diag k)) =
        ∏ k ∈ ((Finset.univ : Finset (Fin q)).erase i).erase j,
          π (pairOf (y ⟨2 * k.val, by omega⟩) (y ⟨2 * k.val + 1, by omega⟩) ^ diag k) :=
      Finset.prod_congr rfl fun k hk =>
        hother k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk)
    rw [hrest]
    have hui1 : ui ≠ vi := fun h => by
      have := congrArg Fin.val h; dsimp only [ui, vi] at this; omega
    have hui2 : ui ≠ vj := fun h => by
      have := congrArg Fin.val h; dsimp only [ui, vj] at this; omega
    have huj1 : uj ≠ vi := fun h => by
      have := congrArg Fin.val h; dsimp only [uj, vi] at this; omega
    have huj2 : uj ≠ vj := fun h => by
      have := congrArg Fin.val h; dsimp only [uj, vj] at this; omega
    have hvj1 : vj ≠ vi := fun h => hij (Fin.ext (by
      have := congrArg Fin.val h; dsimp only [vi, vj] at this; omega))
    have hti : π (pairOf ((SympStep.shear (hq := hq) i j hij η hη).actG y ui)
        ((SympStep.shear (hq := hq) i j hij η hη).actG y vi) ^ diag i) =
        π (pairOf (y ui) (y vi) ^ diag i) * π (pairOf (y ui) (y uj) ^ (diag i * η)) := by
      change π (pairOf (if ui = vi then _ else if ui = vj then _ else y ui)
        (if vi = vi then y vi * y uj ^ η else _) ^ diag i) = _
      rw [ite_eq_right hui1, ite_eq_right hui2, ite_eq_left rfl]; exact hsi
    have htj : π (pairOf ((SympStep.shear (hq := hq) i j hij η hη).actG y uj)
        ((SympStep.shear (hq := hq) i j hij η hη).actG y vj) ^ diag j) =
        π (pairOf (y uj) (y vj) ^ diag j) * π (pairOf (y ui) (y uj) ^ (-diag j)) := by
      change π (pairOf (if uj = vi then _ else if uj = vj then _ else y uj)
        (if vj = vi then _ else if vj = vj then y vj * y ui else _) ^ diag j) = _
      rw [ite_eq_right huj1, ite_eq_right huj2, ite_eq_right hvj1, ite_eq_left rfl]; exact hsj
    set R := ∏ x ∈ ((Finset.univ : Finset (Fin q)).erase i).erase j,
      π (pairOf (y ⟨2 * x.val, by omega⟩) (y ⟨2 * x.val + 1, by omega⟩) ^ diag x)
    change π (pairOf ((SympStep.shear (hq := hq) i j hij η hη).actG y ui)
        ((SympStep.shear (hq := hq) i j hij η hη).actG y vi) ^ diag i) *
      (π (pairOf ((SympStep.shear (hq := hq) i j hij η hη).actG y uj)
        ((SympStep.shear (hq := hq) i j hij η hη).actG y vj) ^ diag j) * R) =
      π (pairOf (y ui) (y vi) ^ diag i) * (π (pairOf (y uj) (y vj) ^ diag j) * R)
    rw [hti, htj]
    have hcancel : π (pairOf (y ui) (y uj) ^ (diag i * η)) *
        π (pairOf (y ui) (y uj) ^ (-diag j)) = 1 := by
      rw [← map_mul, ← zpow_add, ← sub_eq_add_neg, hkill, map_one]
    calc π (pairOf (y ui) (y vi) ^ diag i) * π (pairOf (y ui) (y uj) ^ (diag i * η)) *
          (π (pairOf (y uj) (y vj) ^ diag j) * π (pairOf (y ui) (y uj) ^ (-diag j)) * R)
        = (π (pairOf (y ui) (y uj) ^ (diag i * η)) * π (pairOf (y ui) (y uj) ^ (-diag j))) *
            (π (pairOf (y ui) (y vi) ^ diag i) * (π (pairOf (y uj) (y vj) ^ diag j) * R)) := by
          ac_rfl
      _ = π (pairOf (y ui) (y vi) ^ diag i) * (π (pairOf (y uj) (y vj) ^ diag j) * R) := by
          rw [hcancel, one_mul]

/-- Composite `moveActG` preserves `pairProd` modulo `D ^ e`. -/
theorem mk'_pairProd_moveActG {G : Type*} [Group G] [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {W : WordForm m}
    (hsmith : IsSmithForm W q hq diag) {e : ℤ} {f : Fin q → ℤ} (hf : ∀ k, diag k = e * f k)
    (L : List (SympStep hq diag (Nat.card (commutator G)))) (y : Fin m → G) :
    QuotientGroup.mk' (endpointPower h3 e) (pairProd h3 W.e (moveActG L y)) =
      QuotientGroup.mk' (endpointPower h3 e) (pairProd h3 W.e y) := by
  induction L with
  | nil => rfl
  | cons st rest ih =>
    change QuotientGroup.mk' (endpointPower h3 e)
      (pairProd h3 W.e (st.actG (moveActG rest y))) = _
    rw [mk'_pairProd_stepActG h3 hsmith hf st (moveActG rest y), ih]

/-! ### 4. Exact `A`-shift formula on a moved Smith-form word -/

private theorem pairOf_mul_commutator_both {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (g₁ g₂ : G) (a₁ a₂ : commutator G) (d₁ d₂ : thirdLayer (⊤ : Subgroup G)) :
    letI := derivedCommGroup h3
    pairOf (g₁ * (a₁ : G) * (d₁ : G)) (g₂ * (a₂ : G) * (d₂ : G)) =
      pairOf g₁ g₂ * pairOf g₁ (a₂ : G) * (pairOf g₂ (a₁ : G))⁻¹ := by
  let : CommGroup (commutator G) := derivedCommGroup h3
  have hd1 : (d₁ : G) ∈ Subgroup.center G := h3 d₁.2
  have hd2 : (d₂ : G) ∈ Subgroup.center G := h3 d₂.2
  have hdrop : pairOf (g₁ * (a₁ : G) * (d₁ : G)) (g₂ * (a₂ : G) * (d₂ : G)) =
      pairOf (g₁ * (a₁ : G)) (g₂ * (a₂ : G)) := by
    have hdropL : ∀ (x y c : G), c ∈ Subgroup.center G → ⁅x * c, y⁆ = ⁅x, y⁆ := by
      intro x y c hc
      simp only [commutatorElement_def, mul_inv_rev]
      have hcy := Subgroup.mem_center_iff.mp hc y
      calc x * c * y * (c⁻¹ * x⁻¹) * y⁻¹
          = x * (c * y) * c⁻¹ * x⁻¹ * y⁻¹ := by group
        _ = x * (y * c) * c⁻¹ * x⁻¹ * y⁻¹ := by rw [← hcy]
        _ = x * y * x⁻¹ * y⁻¹ := by group
    have hdropR : ∀ (x y c : G), c ∈ Subgroup.center G → ⁅x, y * c⁆ = ⁅x, y⁆ := by
      intro x y c hc
      rw [← commutatorElement_inv, hdropL y x c hc, commutatorElement_inv]
    refine Subtype.ext ?_
    change ⁅g₁ * (a₁ : G) * (d₁ : G), g₂ * (a₂ : G) * (d₂ : G)⁆ = ⁅g₁ * (a₁ : G), g₂ * (a₂ : G)⁆
    rw [hdropL _ _ _ hd1, hdropR _ _ _ hd2]
  rw [hdrop, pairOf_mul_commutator_right h3 _ _ a₂.2, pairOf_mul_commutator_left h3 g₁ a₁.2 g₂]
  have ha12 : pairOf (g₁ * (a₁ : G)) (a₂ : G) = pairOf g₁ (a₂ : G) := by
    rw [pairOf_mul_commutator_left h3 g₁ a₁.2 (a₂ : G)]
    have hcomm : pairOf (a₁ : G) (a₂ : G) = 1 := Subtype.ext (by
      rw [coe_pairOf, Subgroup.coe_one, commutatorElement_eq_one_iff_mul_comm]
      have := mul_comm a₁ a₂
      exact congrArg Subtype.val this)
    rw [hcomm, mul_one]
  have hsw : pairOf (a₁ : G) g₂ = (pairOf g₂ (a₁ : G))⁻¹ := pairOf_swap g₂ (a₁ : G)
  rw [ha12, hsw]
  ac_rfl

/-- Shifting the second endpoint `y ⟨1, _⟩` by `a ∈ [G, G]` inside `W.eval h3 x (moveActG L y)`
multiplies the word value by `⁅y 0, a⁆ ^ diag 0 * ⁅x, a⁆ ^ (∑ i, W.b i * moveMat L i 1)`. -/
theorem eval_moveActG_update_mul {G : Type*} [Group G] [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) {m q : ℕ} {hq : 2 * q ≤ m}
    {diag : Fin q → ℤ} {W : WordForm m} (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    (L : List (SympStep hq diag (Nat.card (commutator G))))
    (x : G) (y : Fin m → G) (a : commutator G) :
    letI := derivedCommGroup h3
    W.eval h3 x (moveActG L (Function.update y ⟨1, by omega⟩ (y ⟨1, by omega⟩ * (a : G)))) =
      W.eval h3 x (moveActG L y) *
        ((rightBracketHom h3 (y ⟨0, by omega⟩) (a ^ diag ⟨0, hq_pos⟩) : G) *
          ((pairOf x (a : G) ^ (∑ i : Fin m, W.b i * moveMat L i ⟨1, by omega⟩) :
            commutator G) : G)) := by
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  let v₀ : Fin m := ⟨1, by omega⟩
  let u₀ : Fin m := ⟨0, by omega⟩
  let M := moveMat L
  let aVec : Fin m → commutator G := fun i => if i = v₀ then a else 1
  have hupd : Function.update y v₀ (y v₀ * (a : G)) = fun i => y i * (aVec i : G) := by
    funext i
    by_cases hi : i = v₀
    · subst hi; simp [aVec]
    · simp [aVec, hi]
  obtain ⟨d, hd⟩ := moveActG_mul_commutator h3 L y aVec
  let z := moveActG L y
  let z' := moveActG L (Function.update y v₀ (y v₀ * (a : G)))
  have hz' : ∀ r : Fin m, z' r = z r * ((a ^ M r v₀ : commutator G) : G) * (d r : G) := fun r => by
    change moveActG L (Function.update y v₀ (y v₀ * (a : G))) r = _
    rw [hupd, hd r]
    congr 2
    refine congrArg Subtype.val ?_
    rw [Finset.prod_eq_single v₀]
    · simp only [aVec, ↓reduceIte]; rfl
    · intro j _ hj; simp [aVec, hj]
    · intro h; exact absurd (Finset.mem_univ v₀) h
  let B : (Fin m → G) → commutator G := fun w => ∏ i : Fin m, pairOf x (w i) ^ W.b i
  let T : (Fin m → G) → commutator G := fun w =>
    let tup : Fin (m + 1) → G := Fin.cons x w
    ∏ r : Fin (m + 1) × Fin (m + 1) × Fin (m + 1),
      tripleOf (tup r.1) (tup r.2.1) (tup r.2.2) ^ W.c r
  have hB : B z' = B z * pairOf x (a : G) ^ (∑ i : Fin m, W.b i * M i v₀) := by
    have hterm : ∀ i : Fin m, pairOf x (z' i) ^ W.b i =
        pairOf x (z i) ^ W.b i * pairOf x (a : G) ^ (W.b i * M i v₀) := fun i => by
      have h1 : pairOf x (z' i) = pairOf x (z i) * pairOf x (a : G) ^ M i v₀ := by
        rw [hz' i]
        have h2 := pairOf_mul_commutator_both h3 x (z i) 1 (a ^ M i v₀) 1 (d i)
        simp only [Subgroup.coe_one, mul_one, pairOf_one_right, inv_one] at h2
        rw [h2]
        congr 1
        refine Subtype.ext ?_
        change ⁅x, ((a ^ M i v₀ : commutator G) : G)⁆ =
          ((pairOf x (a : G) ^ M i v₀ : commutator G) : G)
        have h := congrArg Subtype.val (map_zpow (rightBracketHom h3 x) a (M i v₀))
        rw [coe_rightBracketHom, Subgroup.coe_zpow, Subgroup.coe_zpow, coe_rightBracketHom] at h
        rw [Subgroup.coe_zpow, Subgroup.coe_zpow, coe_pairOf]
        exact h
      rw [h1, mul_zpow, ← zpow_mul, mul_comm (M i v₀) (W.b i)]
    change (∏ i : Fin m, pairOf x (z' i) ^ W.b i) = _
    simp_rw [hterm, Finset.prod_mul_distrib]
    congr 1
    exact (zpow_sum_eq_prod _ _ _).symm
  have hT : T z' = T z := by
    have hslot : ∀ r : Fin (m + 1), ∃ c : G, c ∈ commutator G ∧
        (Fin.cons x z' : Fin (m + 1) → G) r = (Fin.cons x z : Fin (m + 1) → G) r * c := by
      intro r
      cases r using Fin.cases with
      | zero => exact ⟨1, one_mem _, by simp⟩
      | succ i =>
        refine ⟨((a ^ M i v₀ : commutator G) : G) * (d i : G),
          mul_mem (a ^ M i v₀).2 (thirdLayer_le_commutator (d i).2), ?_⟩
        simp only [Fin.cons_succ, hz' i, mul_assoc]
    refine Finset.prod_congr rfl fun r _ => ?_
    obtain ⟨c₁, hc₁, h1⟩ := hslot r.1
    obtain ⟨c₂, hc₂, h2⟩ := hslot r.2.1
    obtain ⟨c₃, hc₃, h3'⟩ := hslot r.2.2
    have h : tripleOf ((Fin.cons x z' : Fin (m + 1) → G) r.1)
        ((Fin.cons x z' : Fin (m + 1) → G) r.2.1) ((Fin.cons x z' : Fin (m + 1) → G) r.2.2) =
        tripleOf ((Fin.cons x z : Fin (m + 1) → G) r.1)
          ((Fin.cons x z : Fin (m + 1) → G) r.2.1) ((Fin.cons x z : Fin (m + 1) → G) r.2.2) := by
      rw [h1, h2, h3', tripleOf_mul_commutator_left h3 _ hc₁,
        tripleOf_mul_commutator_mid h3 _ _ hc₂, tripleOf_mul_commutator_right h3 _ _ _ hc₃]
    exact congrArg (fun t : commutator G => t ^ W.c r) h
  have hE : pairProd h3 W.e z' = pairProd h3 W.e z * pairOf (y u₀) (a : G) ^ diag ⟨0, hq_pos⟩ := by
    rw [pairProd_of_smith h3 hsmith, pairProd_of_smith h3 hsmith]
    let πV := QuotientGroup.mk' (commutator G)
    let φ : (G ⧸ commutator G) →* commutator G :=
      (Subgroup.inclusion thirdLayer_le_commutator).comp
        { toFun := fun v => (bracketAV h3 a v)⁻¹
          map_one' := by rw [map_one, inv_one]
          map_mul' := fun v₁ v₂ => by rw [map_mul, mul_inv] }
    have hφ_mk : ∀ g : G, φ (πV g) = pairOf g (a : G) := fun g => Subtype.ext (by
      change ((bracketAV h3 a (πV g))⁻¹ : G) = ⁅g, (a : G)⁆
      rw [coe_bracketAV, commutatorElement_inv])
    have hterm : ∀ k : Fin q,
        pairOf (z' ⟨2 * k.val, by omega⟩) (z' ⟨2 * k.val + 1, by omega⟩) ^ diag k =
        pairOf (z ⟨2 * k.val, by omega⟩) (z ⟨2 * k.val + 1, by omega⟩) ^ diag k *
          (φ (πV (z ⟨2 * k.val, by omega⟩)) ^ (diag k * M ⟨2 * k.val + 1, by omega⟩ v₀) *
           φ (πV (z ⟨2 * k.val + 1, by omega⟩)) ^ (-diag k * M ⟨2 * k.val, by omega⟩ v₀)) := by
      intro k
      let uk : Fin m := ⟨2 * k.val, by omega⟩
      let vk : Fin m := ⟨2 * k.val + 1, by omega⟩
      rw [hz' uk, hz' vk, pairOf_mul_commutator_both h3]
      have h1 : pairOf (z uk) ((a ^ M vk v₀ : commutator G) : G) =
          φ (πV (z uk)) ^ M vk v₀ := by
        rw [hφ_mk]; refine Subtype.ext ?_
        rw [coe_pairOf, Subgroup.coe_zpow, Subgroup.coe_zpow, coe_pairOf]
        exact congrArg Subtype.val (map_zpow (rightBracketHom h3 (z uk)) a (M vk v₀))
      have h2 : (pairOf (z vk) ((a ^ M uk v₀ : commutator G) : G))⁻¹ =
          φ (πV (z vk)) ^ (-M uk v₀) := by
        rw [hφ_mk, zpow_neg]; refine congrArg (·⁻¹) (Subtype.ext ?_)
        rw [coe_pairOf, Subgroup.coe_zpow, Subgroup.coe_zpow, coe_pairOf]
        exact congrArg Subtype.val (map_zpow (rightBracketHom h3 (z vk)) a (M uk v₀))
      rw [h1, h2, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, mul_assoc]
      congr 1; congr 1
      · congr 1; ring
      · congr 1; ring
    simp_rw [hterm, Finset.prod_mul_distrib]
    congr 1
    -- Rewrite the product using `Mᵀ * Ω * M ≡ Ω (mod |A|)`.
    have hzk : ∀ i : Fin m, πV (z i) = ∏ r : Fin m, πV (y r) ^ M i r := fun i =>
      congrFun (mk'_moveActG L y) i
    have hprod_Ω : (∏ k : Fin q,
          φ (πV (z ⟨2 * k.val, by omega⟩)) ^ (diag k * M ⟨2 * k.val + 1, by omega⟩ v₀) *
          φ (πV (z ⟨2 * k.val + 1, by omega⟩)) ^ (-diag k * M ⟨2 * k.val, by omega⟩ v₀)) =
        ∏ i : Fin m, ∏ j : Fin m, φ (πV (z i)) ^ (sympForm hq diag i j * M j v₀) := by
      have hrow : ∀ i : Fin m, (∏ j : Fin m, φ (πV (z i)) ^ (sympForm hq diag i j * M j v₀)) =
          if hi : i.val % 2 = 0 ∧ i.val / 2 < q then
            φ (πV (z i)) ^ (diag ⟨i.val / 2, hi.2⟩ * M ⟨i.val + 1, by omega⟩ v₀)
          else if hi' : i.val % 2 = 1 ∧ i.val / 2 < q then
            φ (πV (z i)) ^ (-diag ⟨i.val / 2, hi'.2⟩ * M ⟨i.val - 1, by omega⟩ v₀)
          else 1 := fun i => by
        by_cases h1 : i.val % 2 = 0 ∧ i.val / 2 < q
        · rw [dite_eq_left h1, Finset.prod_eq_single ⟨i.val + 1, by omega⟩]
          · have hΩ := sympForm_even_odd hq diag ⟨i.val / 2, h1.2⟩
            have hi1 : (⟨2 * (i.val / 2), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
            have hi2 : (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin m) = ⟨i.val + 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hi1, hi2] at hΩ; rw [hΩ]
          · intro j _ hj
            have hΩ0 : sympForm hq diag i j = 0 := sympForm_eq_zero_of_ne_partner hq diag i j
              (fun h => hj (Fin.ext h.2.1)) (by omega)
            rw [hΩ0, zero_mul, zpow_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [dite_eq_right h1]
          by_cases h2 : i.val % 2 = 1 ∧ i.val / 2 < q
          · rw [dite_eq_left h2, Finset.prod_eq_single ⟨i.val - 1, by omega⟩]
            · have hΩ := sympForm_odd_even hq diag ⟨i.val / 2, h2.2⟩
              have hi1 : (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
              have hi2 : (⟨2 * (i.val / 2), by omega⟩ : Fin m) = ⟨i.val - 1, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hi1, hi2] at hΩ; rw [hΩ]
            · intro j _ hj
              have hΩ0 : sympForm hq diag i j = 0 := sympForm_eq_zero_of_ne_partner hq diag i j
                (by omega) (fun h => hj (Fin.ext (by dsimp; omega)))
              rw [hΩ0, zero_mul, zpow_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [dite_eq_right h2]
            refine Finset.prod_eq_one fun j _ => ?_
            have hΩ0 : sympForm hq diag i j = 0 := sympForm_eq_zero_of_ne_partner hq diag i j
              (by omega) (by omega)
            rw [hΩ0, zero_mul, zpow_zero]
      simp_rw [hrow]
      let ev : Fin q → Fin m := fun k => ⟨2 * k.val, by omega⟩
      let od : Fin q → Fin m := fun k => ⟨2 * k.val + 1, by omega⟩
      let S_ev : Finset (Fin m) := Finset.univ.image ev
      let S_od : Finset (Fin m) := Finset.univ.image od
      have hdisj : Disjoint S_ev S_od := Finset.disjoint_left.mpr fun i h1 h2 => by
        obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨k₂, _, h⟩ := Finset.mem_image.mp h2
        have := congrArg Fin.val h; dsimp only [ev, od] at this; omega
      rw [← Finset.prod_subset (Finset.subset_univ (S_ev ∪ S_od))]
      · rw [Finset.prod_union hdisj,
          Finset.prod_image (fun k₁ _ k₂ _ h => Fin.ext (by
            have := congrArg Fin.val h; dsimp only [ev] at this; omega)),
          Finset.prod_image (fun k₁ _ k₂ _ h => Fin.ext (by
            have := congrArg Fin.val h; dsimp only [od] at this; omega)),
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        have h1 : (ev k).val % 2 = 0 ∧ (ev k).val / 2 < q := by dsimp [ev]; omega
        have h2a : ¬ ((od k).val % 2 = 0 ∧ (od k).val / 2 < q) := by dsimp [od]; omega
        have h2b : (od k).val % 2 = 1 ∧ (od k).val / 2 < q := by dsimp [od]; omega
        rw [dite_eq_left h1, dite_eq_right h2a, dite_eq_left h2b]
        refine congrArg₂ (· * ·) ?_ ?_
        · exact congrArg (φ (πV (z (ev k))) ^ ·) (congrArg₂ (· * ·)
            (congrArg diag (Fin.ext (by dsimp [ev]; omega))) rfl)
        · exact congrArg (φ (πV (z (od k))) ^ ·) (congrArg₂ (· * ·)
            (congrArg (fun t => -diag t) (Fin.ext (by dsimp [od]; omega))) rfl)
      · intro i _ hnot
        have h1 : ¬ (i.val % 2 = 0 ∧ i.val / 2 < q) := fun h => hnot (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨⟨i.val / 2, h.2⟩, Finset.mem_univ _,
            Fin.ext (by dsimp [ev]; omega)⟩))
        have h2 : ¬ (i.val % 2 = 1 ∧ i.val / 2 < q) := fun h => hnot (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨⟨i.val / 2, h.2⟩, Finset.mem_univ _,
            Fin.ext (by dsimp [od]; omega)⟩))
        rw [dite_eq_right h1, dite_eq_right h2]
    rw [← Finset.prod_mul_distrib, hprod_Ω]
    have hexpand : (∏ i : Fin m, ∏ j : Fin m, φ (πV (z i)) ^ (sympForm hq diag i j * M j v₀)) =
        ∏ r : Fin m, φ (πV (y r)) ^ ((M.transpose * sympForm hq diag * M) r v₀) := by
      have h1 : ∀ i j : Fin m, φ (πV (z i)) ^ (sympForm hq diag i j * M j v₀) =
          ∏ r : Fin m, φ (πV (y r)) ^ (M i r * sympForm hq diag i j * M j v₀) := fun i j => by
        rw [hzk i, map_prod, ← Finset.prod_zpow]
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [map_zpow, ← zpow_mul, mul_assoc]
      simp_rw [h1]
      trans ∏ i : Fin m, ∏ r : Fin m, ∏ j : Fin m,
          φ (πV (y r)) ^ (M i r * sympForm hq diag i j * M j v₀)
      · exact Finset.prod_congr rfl fun i _ => Finset.prod_comm
      · rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun r _ => ?_
        have hmat : (M.transpose * sympForm hq diag * M) r v₀ =
            ∑ i : Fin m, ∑ j : Fin m, M i r * sympForm hq diag i j * M j v₀ := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
        rw [hmat, zpow_sum_eq_prod]
        refine Finset.prod_congr rfl fun i _ => (zpow_sum_eq_prod _ _ _).symm
    rw [hexpand]
    have hmod : ∀ r : Fin m, φ (πV (y r)) ^ ((M.transpose * sympForm hq diag * M) r v₀) =
        φ (πV (y r)) ^ sympForm hq diag r v₀ := fun r => by
      obtain ⟨c, hc⟩ := moveMat_symp L r v₀
      have heq : (M.transpose * sympForm hq diag * M) r v₀ =
          sympForm hq diag r v₀ + (Nat.card (commutator G) : ℤ) * c := by linarith
      rw [heq, zpow_add, zpow_mul, zpow_natCast, pow_card_eq_one', one_zpow, mul_one]
    simp_rw [hmod]
    rw [Finset.prod_eq_single u₀]
    · have h0 : sympForm hq diag u₀ v₀ = diag ⟨0, hq_pos⟩ := sympForm_even_odd hq diag ⟨0, hq_pos⟩
      rw [hφ_mk, h0]
    · intro r _ hr
      have hΩ0 : sympForm hq diag r v₀ = 0 := sympForm_eq_zero_of_ne_partner hq diag r v₀
        (fun h => hr (Fin.ext (by dsimp only [u₀, v₀] at h ⊢; omega)))
        (by dsimp only [v₀]; omega)
      rw [hΩ0, zpow_zero]
    · intro h; exact absurd (Finset.mem_univ u₀) h
  have hL : (rightBracketHom h3 (y u₀) (a ^ diag ⟨0, hq_pos⟩) : G) =
      ((pairOf (y u₀) (a : G) ^ diag ⟨0, hq_pos⟩ : commutator G) : G) := by
    rw [map_zpow, Subgroup.coe_zpow, Subgroup.coe_zpow, coe_rightBracketHom, coe_pairOf]
  have hev : ∀ w, W.eval h3 x w =
      x ^ W.n * ((B w * pairProd h3 W.e w * T w : commutator G) : G) := fun _ => rfl
  change W.eval h3 x z' = W.eval h3 x z *
    ((rightBracketHom h3 (y u₀) (a ^ diag ⟨0, hq_pos⟩) : G) *
      ((pairOf x (a : G) ^ (∑ i : Fin m, W.b i * M i v₀) : commutator G) : G))
  rw [hev z', hev z, hB, hT, hE, hL]
  have hcomm_re : (B z * pairOf x (a : G) ^ (∑ i : Fin m, W.b i * M i v₀)) *
      (pairProd h3 W.e z * pairOf (y u₀) (a : G) ^ diag ⟨0, hq_pos⟩) * T z =
      (B z * pairProd h3 W.e z * T z) *
        (pairOf (y u₀) (a : G) ^ diag ⟨0, hq_pos⟩ *
          pairOf x (a : G) ^ (∑ i : Fin m, W.b i * M i v₀)) := by ac_rfl
  rw [hcomm_re, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul]
  simp only [mul_assoc]

/-! ### 5. Nakayama `A`-shift slice lifting for moved Smith-form words -/

/-- Opaque precomposition of a trilinear homomorphism by a group homomorphism. -/
@[expose] def compTrilin {V W A : Type*} [CommGroup V] [CommGroup W] [CommGroup A]
    (T : W →* W →* W →* A) (φ : V →* W) : V →* V →* V →* A where
  toFun v₁ :=
    { toFun := fun v₂ => (T (φ v₁) (φ v₂)).comp φ
      map_one' := MonoidHom.ext fun v₃ => by simp [map_one]
      map_mul' := fun v₂ v₂' => MonoidHom.ext fun v₃ => by
        change T (φ v₁) (φ (v₂ * v₂')) (φ v₃) = _
        rw [map_mul φ, map_mul, MonoidHom.mul_apply]; rfl }
  map_one' := MonoidHom.ext fun v₂ => MonoidHom.ext fun v₃ => by simp [map_one]
  map_mul' := fun v₁ v₁' => MonoidHom.ext fun v₂ => MonoidHom.ext fun v₃ => by
    change T (φ (v₁ * v₁')) (φ v₂) (φ v₃) = _
    rw [map_mul φ, map_mul, MonoidHom.mul_apply, MonoidHom.mul_apply]; rfl

/-- The cubic tail of `W` precomposed with `matActV (moveMat L)` on `Fin m → V`. -/
@[expose] def cubicSubMove {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (e : ℤ) (N : ℕ)
    {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {E_exp : ℤ}
    (c : Fin m → Fin m → Fin m → ℤ) (L : List (SympStep hq diag E_exp)) :
    letI := commutatorQuotientCommGroup G
    letI := endpointQuotCommGroup h3 e
    (Fin m → G ⧸ commutator G) →* (Fin m → G ⧸ commutator G) →*
      (Fin m → G ⧸ commutator G) →* oneDigitThirdLayer h3 e N :=
  letI := commutatorQuotientCommGroup G
  letI := endpointQuotCommGroup h3 e
  compTrilin (cubicSub h3 e N c) (matActV (V := G ⧸ commutator G) (moveMat L))

/-- Transformed `x`-row vector `b' j = ∑ i, W.b i * moveMat L i j`. -/
@[expose] def movedRow {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {E_exp : ℤ}
    (b : Fin m → ℤ) (L : List (SympStep hq diag E_exp)) : Fin m → ℤ :=
  fun j => ∑ i : Fin m, b i * moveMat L i j

theorem movedRow_dvd {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {E_exp : ℤ}
    {p : ℤ} {b : Fin m → ℤ} (hb : ∀ i, p ∣ b i) (L : List (SympStep hq diag E_exp)) (j : Fin m) :
    p ∣ movedRow b L j :=
  Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (hb i) _

/-- **Moved slice lifting with Nakayama `A`-shift.**
Use the list `L` of symplectic steps to transfer the count on the intermediate subgroup `H`
back to the original Smith word. -/
theorem fibreBoundWF_of_move_slice_poly {G : Type*} [Group G] [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (e : ℤ) (H : Subgroup G)
    {p N m q : ℕ} {hq : 2 * q ≤ m} {W : WordForm m} {diag : Fin q → ℤ}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    (he : e = diag ⟨0, hq_pos⟩) {f : Fin q → ℤ} (hf : ∀ k, diag k = e * f k)
    (L : List (SympStep hq diag (Nat.card (commutator G))))
    (hHA : ∀ x ∈ H, ∀ a ∈ commutator G, ⁅x, a⁆ ∈ endpointPowerAmbient h3 e)
    (htrip : ∀ x ∈ H, ∀ g₁ g₂ : G, ⁅⁅x, g₁⁆, g₂⁆ ∈ endpointPowerAmbient h3 e)
    (hHp : ∀ x ∈ H, x ^ p ∈ commutator G) (hpn : ((p * N : ℕ) : ℤ) ∣ W.n)
    (hpow : ∀ x ∈ H, x ^ W.n ∈ commutator G)
    (hcorr : ∀ x ∈ H, ∀ y ∈ H, ⁅y, x⁆ ^ choose2 W.n ∈ endpointPowerAmbient h3 e)
    (hHN : letI := commutatorQuotientCommGroup G
      ∀ x ∈ H, QuotientGroup.mk' (commutator G) x ∈
        (powMonoidHom N : G ⧸ commutator G →* G ⧸ commutator G).range)
    (hNe : (N : ℤ) ∣ e) (good : G ⧸ commutator G → Prop)
    (hsurj_shift : ∀ (x : H) (y0 : G), good (QuotientGroup.mk' (commutator G) y0) →
      letI := derivedCommGroup h3
      ∀ d : endpointPower h3 e, ∃ a : commutator G,
        ((rightBracketHom h3 y0 (a ^ e) : G) *
          ((pairOf (x : G) (a : G) ^ movedRow W.b L ⟨1, by omega⟩ : commutator G) : G)) = d.1.1)
    (hshift_mem : ∀ (x : H) (y0 : G) (a : commutator G),
      letI := derivedCommGroup h3
      ((rightBracketHom h3 y0 (a ^ e) : G) *
        ((pairOf (x : G) (a : G) ^ movedRow W.b L ⟨1, by omega⟩ : commutator G) : G)) ∈
        endpointPowerAmbient h3 e)
    (C : ℕ) (hC : 0 < C) (hCH : C * Nat.card (endpointPower h3 e) ≤ Nat.card H)
    (hdens : letI := commutatorQuotientCommGroup G
      letI := commutatorQuotientCommGroup H
      letI := endpointQuotCommGroup h3 e
      Nat.card ((H ⧸ commutator H) × (Fin m → G ⧸ commutator G)) ≤
        C * Nat.card {t : (H ⧸ commutator H) × (Fin m → G ⧸ commutator G) //
          good (t.2 ⟨0, by omega⟩) ∧
            slicePoly (oneDigitThirdLayer h3 e N)
              (powSliceAb h3 e H hHp hpn htrip hpow hcorr)
              (linPart (bracketAb h3 e H hHA htrip hHN) (movedRow W.b L))
              (pairPart hq (pairPowSub h3 e hNe) f)
              (cubicSubMove h3 e N (fun r l s => W.c (r.succ, l.succ, s.succ)) L) t.1 t.2 = 1}) :
    FibreBoundWF G h3 W := by
  classical
  have := Fintype.ofFinite G
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (H ⧸ commutator H) := commutatorQuotientCommGroup H
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
  let : CommGroup (oneDigitSubgroup h3 e N) := inferInstance
  let P_ab : (H ⧸ commutator H) × (Fin m → G ⧸ commutator G) → Prop := fun t =>
    good (t.2 ⟨0, by omega⟩) ∧
      slicePoly (oneDigitThirdLayer h3 e N)
        (powSliceAb h3 e H hHp hpn htrip hpow hcorr)
        (linPart (bracketAb h3 e H hHA htrip hHN) (movedRow W.b L))
        (pairPart hq (pairPowSub h3 e hNe) f)
        (cubicSubMove h3 e N (fun r l s => W.c (r.succ, l.succ, s.succ)) L) t.1 t.2 = 1
  -- Pull back density from `(H ⧸ [H, H]) × V ^ m` to `H × G ^ m`.
  let φ : H × (Fin m → G) →* (H ⧸ commutator H) × (Fin m → G ⧸ commutator G) :=
    MonoidHom.prodMap (QuotientGroup.mk' (commutator H))
      ((QuotientGroup.mk' (commutator G)).compLeft (Fin m))
  have hφ : Function.Surjective φ := by
    rintro ⟨xh, v⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (commutator H) xh
    choose y hy using fun i => QuotientGroup.mk'_surjective (commutator G) (v i)
    exact ⟨(x, y), Prod.ext rfl (funext hy)⟩
  have hpull := (density_of_pullback φ hφ P_ab C).mpr hdens
  rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin] at hpull
  -- Show `P_ab (φ (x, y))` implies `W.eval h3 x (moveActG L y) ∈ D ^ e`.
  have heval_mem : ∀ (x : H) (y : Fin m → G), P_ab (φ (x, y)) →
      ∃ a ∈ endpointPower h3 e, W.eval h3 (x : G) (moveActG L y) = (a : G) := by
    intro x y hP
    let v : Fin m → G ⧸ commutator G := fun i => QuotientGroup.mk' (commutator G) (y i)
    have hval1 : ((slicePoly (oneDigitThirdLayer h3 e N)
        (powSliceAb h3 e H hHp hpn htrip hpow hcorr)
        (linPart (bracketAb h3 e H hHA htrip hHN) (movedRow W.b L))
        (pairPart hq (pairPowSub h3 e hNe) f)
        (cubicSubMove h3 e N (fun r l s => W.c (r.succ, l.succ, s.succ)) L)
        (QuotientGroup.mk' (commutator H) x) v : oneDigitSubgroup h3 e N) :
        commutator G ⧸ endpointPower h3 e) = 1 := by
      exact congrArg Subtype.val hP.2
    -- Show `sliceValueH` at `(x, moveActG L y)` equals the coercion of the moved `slicePoly`.
    let z := moveActG L y
    let vz : Fin m → G ⧸ commutator G := fun i => QuotientGroup.mk' (commutator G) (z i)
    have hvz : vz = matActV (moveMat L) v := mk'_moveActG L y
    have hlin_eq : (∏ i : Fin m, bracketHV h3 e H hHA htrip x (vz i) ^ W.b i) =
        ((linPart (bracketAb h3 e H hHA htrip hHN) (movedRow W.b L)
          (QuotientGroup.mk' (commutator H) x) v : oneDigitSubgroup h3 e N) :
          commutator G ⧸ endpointPower h3 e) := by
      have h1 : ((linPart (bracketAb h3 e H hHA htrip hHN) (movedRow W.b L)
          (QuotientGroup.mk' (commutator H) x) v : oneDigitSubgroup h3 e N) :
          commutator G ⧸ endpointPower h3 e) =
          ∏ j : Fin m, bracketHV h3 e H hHA htrip x (v j) ^ movedRow W.b L j := by
        change (oneDigitSubgroup h3 e N).subtype (∏ j : Fin m, bracketAb h3 e H hHA htrip hHN
          (QuotientGroup.mk' (commutator H) x) (v j) ^ movedRow W.b L j) = _
        rw [map_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_zpow]
        exact congrArg (· ^ movedRow W.b L j) (coe_bracketAb_mk h3 e H hHA htrip hHN x (v j))
      rw [h1]
      have h2 : ∀ i : Fin m, bracketHV h3 e H hHA htrip x (vz i) ^ W.b i =
          ∏ j : Fin m, bracketHV h3 e H hHA htrip x (v j) ^ (W.b i * moveMat L i j) := fun i => by
        rw [hvz]
        change bracketHV h3 e H hHA htrip x (∏ j : Fin m, v j ^ moveMat L i j) ^ W.b i = _
        rw [map_prod, ← Finset.prod_zpow]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_zpow, ← zpow_mul, mul_comm]
      simp_rw [h2]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun j _ => (zpow_sum_eq_prod _ _ _).symm
    have hpair_eq : QuotientGroup.mk' (endpointPower h3 e) (pairProd h3 W.e z) =
        ((pairPart hq (pairPowSub h3 e hNe) f v v : oneDigitSubgroup h3 e N) :
          commutator G ⧸ endpointPower h3 e) := by
      rw [mk'_pairProd_moveActG h3 hsmith hf L y, pairProd_of_smith h3 hsmith, map_prod]
      change _ = (oneDigitSubgroup h3 e N).subtype (∏ k : Fin q,
        pairPowSub h3 e hNe (v ⟨2 * k.val, by omega⟩) (v ⟨2 * k.val + 1, by omega⟩) ^ f k)
      rw [map_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [map_zpow]
      change QuotientGroup.mk' (endpointPower h3 e)
          (pairOf (y ⟨2 * k.val, by omega⟩) (y ⟨2 * k.val + 1, by omega⟩) ^ diag k) =
        ((pairPowSub h3 e hNe (v ⟨2 * k.val, by omega⟩) (v ⟨2 * k.val + 1, by omega⟩) :
          oneDigitSubgroup h3 e N) : commutator G ⧸ endpointPower h3 e) ^ f k
      rw [coe_pairPowSub h3 e hNe, pairPow_mk, hf k, zpow_mul, map_zpow]
    have hslice_z : sliceValueH h3 e H hHA htrip W hpow hq f x vz = 1 := by
      have hsp_eq : sliceValueH h3 e H hHA htrip W hpow hq f x vz =
          ((slicePoly (oneDigitThirdLayer h3 e N)
            (powSliceAb h3 e H hHp hpn htrip hpow hcorr)
            (linPart (bracketAb h3 e H hHA htrip hHN) (movedRow W.b L))
            (pairPart hq (pairPowSub h3 e hNe) f)
            (cubicSubMove h3 e N (fun r l s => W.c (r.succ, l.succ, s.succ)) L)
            (QuotientGroup.mk' (commutator H) x) v : oneDigitSubgroup h3 e N) :
            commutator G ⧸ endpointPower h3 e) := by
        unfold sliceValueH slicePoly
        rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, coe_powSliceAb_mk, ← hlin_eq]
        have hP_z : (∏ k : Fin q, pairPow h3 e (vz ⟨2 * k.val, by omega⟩)
            (vz ⟨2 * k.val + 1, by omega⟩) ^ f k) =
            ((pairPart hq (pairPowSub h3 e hNe) f v v : oneDigitSubgroup h3 e N) :
              commutator G ⧸ endpointPower h3 e) := by
          rw [← hpair_eq, pairProd_of_smith h3 hsmith, map_prod]
          refine Finset.prod_congr rfl fun k _ => ?_
          rw [pairPow_mk, hf k, zpow_mul, ← map_zpow]
        have hC_z : QuotientGroup.mk' (endpointPower h3 e)
            (Subgroup.inclusion thirdLayer_le_commutator
              (cubicTail h3 (fun r l s => W.c (r.succ, l.succ, s.succ)) vz vz vz)) =
            (((cubicSubMove h3 e N (fun r l s => W.c (r.succ, l.succ, s.succ)) L v v v :
              oneDigitThirdLayer h3 e N) : oneDigitSubgroup h3 e N) :
              commutator G ⧸ endpointPower h3 e) := by
          rw [hvz]; unfold cubicSubMove compTrilin; rfl
        rw [hP_z, hC_z]
      rw [hsp_eq, hval1]
    exact eval_mem_endpointPower_of_sliceValueH h3 e H hHA htrip W hpow hsmith hf x z hslice_z
  -- Apply `card_filter_le_mul_card_zeros_of_shift` on `G × (Fin m → G)` with moved eval `F`.
  let v₀ : Fin m := ⟨1, by omega⟩
  let u₀ : Fin m := ⟨0, by omega⟩
  let F : G × (Fin m → G) → G := fun p => W.eval h3 p.1 (moveActG L p.2)
  let shift : G × (Fin m → G) → commutator G → G × (Fin m → G) := fun p a =>
    (p.1, Function.update p.2 v₀ (p.2 v₀ * (a : G)))
  let L_hom : G × (Fin m → G) → (commutator G →* G) := fun p =>
    { toFun := fun a => (rightBracketHom h3 (p.2 u₀) (a ^ e) : G) *
        ((pairOf p.1 (a : G) ^ movedRow W.b L v₀ : commutator G) : G)
      map_one' := by simp [one_zpow, pairOf_one_right]
      map_mul' := fun a₁ a₂ => by
        have h1 : (rightBracketHom h3 (p.2 u₀) ((a₁ * a₂) ^ e) : G) =
            (rightBracketHom h3 (p.2 u₀) (a₁ ^ e) : G) *
              (rightBracketHom h3 (p.2 u₀) (a₂ ^ e) : G) := by
          rw [mul_zpow, map_mul, Subgroup.coe_mul]
        have h2 : ((pairOf p.1 ((a₁ * a₂ : commutator G) : G) ^ movedRow W.b L v₀ :
            commutator G) : G) =
            ((pairOf p.1 (a₁ : G) ^ movedRow W.b L v₀ : commutator G) : G) *
              ((pairOf p.1 (a₂ : G) ^ movedRow W.b L v₀ : commutator G) : G) := by
          rw [Subgroup.coe_mul, pairOf_mul_commutator_right h3 _ _ a₂.2, mul_zpow, Subgroup.coe_mul]
        have hc : (rightBracketHom h3 (p.2 u₀) (a₂ ^ e) : G) ∈ Subgroup.center G :=
          h3 (SetLike.coe_mem _)
        rw [h1, h2]
        calc _ * _ * (_ * _)
            = (rightBracketHom h3 (p.2 u₀) (a₁ ^ e) : G) *
                ((rightBracketHom h3 (p.2 u₀) (a₂ ^ e) : G) *
                  ((pairOf p.1 (a₁ : G) ^ movedRow W.b L v₀ : commutator G) : G)) *
                ((pairOf p.1 (a₂ : G) ^ movedRow W.b L v₀ : commutator G) : G) := by group
          _ = (rightBracketHom h3 (p.2 u₀) (a₁ ^ e) : G) *
                (((pairOf p.1 (a₁ : G) ^ movedRow W.b L v₀ : commutator G) : G) *
                  (rightBracketHom h3 (p.2 u₀) (a₂ ^ e) : G)) *
                ((pairOf p.1 (a₂ : G) ^ movedRow W.b L v₀ : commutator G) : G) := by
              rw [Subgroup.mem_center_iff.mp hc]
          _ = _ := by group }
  let M : Subgroup G := endpointPowerAmbient h3 e
  let S : Finset (G × (Fin m → G)) := Finset.univ.filter fun p =>
    ∃ hx : p.1 ∈ H, P_ab (φ (⟨p.1, hx⟩, p.2))
  have hM : Nat.card M = Nat.card (endpointPower h3 e) :=
    (Nat.card_congr ((endpointPower h3 e).equivMapOfInjective (commutator G).subtype
      (Subgroup.subtype_injective _)).toEquiv).symm
  have hbij : ∀ a : commutator G, Function.Bijective fun p => shift p a := fun a =>
    Function.bijective_iff_has_inverse.mpr ⟨fun p => shift p a⁻¹,
      fun p => Prod.ext rfl (funext fun i => by
        by_cases hi : i = v₀
        · subst hi; simp [shift, mul_assoc]
        · simp [shift, hi]),
      fun p => Prod.ext rfl (funext fun i => by
        by_cases hi : i = v₀
        · subst hi; simp [shift, mul_assoc]
        · simp [shift, hi])⟩
  have hshift : ∀ p a, F (shift p a) = F p * L_hom p a := fun p a => by
    have h1 := eval_moveActG_update_mul h3 hsmith hq_pos L p.1 p.2 a
    rw [← he] at h1
    exact h1
  have hS : ∀ p ∈ S, F p ∈ (L_hom p).range ∧ (L_hom p).range ≤ M := by
    intro p hp
    obtain ⟨hx, hP⟩ := (Finset.mem_filter.mp hp).2
    constructor
    · obtain ⟨a, ha, hFa⟩ := heval_mem ⟨p.1, hx⟩ p.2 hP
      obtain ⟨b, hb⟩ := hsurj_shift ⟨p.1, hx⟩ (p.2 u₀) hP.1 ⟨a, ha⟩
      exact ⟨b, hb.trans hFa.symm⟩
    · rintro _ ⟨b, rfl⟩
      exact hshift_mem ⟨p.1, hx⟩ (p.2 u₀) b
  have hmain := card_filter_le_mul_card_zeros_of_shift F shift L_hom S M hbij hshift hS
  have hS_eq : S.card = Nat.card {p : H × (Fin m → G) // P_ab (φ p)} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_bij (fun p hp => (⟨p.1, (Finset.mem_filter.mp hp).2.choose⟩, p.2))
      (fun p hp => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.choose_spec⟩)
      (fun p₁ hp₁ p₂ hp₂ h => Prod.ext (congrArg (fun q : H × (Fin m → G) => (q.1 : G)) h)
        (congrArg (fun q : H × (Fin m → G) => q.2) h))
      (fun q hq => ⟨(q.1.1, q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.1.2,
        (Finset.mem_filter.mp hq).2⟩, Prod.ext (Subtype.ext rfl) rfl⟩)
  have hZ_eq : (Finset.univ.filter fun p : G × (Fin m → G) => F p = 1).card =
      Nat.card {p : G × (Fin m → G) // W.eval h3 p.1 p.2 = 1} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    let eG : (G × (Fin m → G)) ≃ (G × (Fin m → G)) := (Equiv.refl G).prodCongr (moveActG L)
    refine Finset.card_bij (fun p _ => eG p)
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ _ _ h => eG.injective h)
      (fun q hq => ⟨eG.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change W.eval h3 q.1 (moveActG L ((moveActG L).symm q.2)) = 1
        rw [(moveActG L).apply_symm_apply]
        exact (Finset.mem_filter.mp hq).2⟩, eG.apply_symm_apply q⟩)
  rw [hM, hS_eq, hZ_eq] at hmain
  have hstep : C * (Nat.card (endpointPower h3 e) * Nat.card G ^ m) ≤
      C * (Nat.card (endpointPower h3 e) *
        Nat.card {p : G × (Fin m → G) // W.eval h3 p.1 p.2 = 1}) := by
    calc C * (Nat.card (endpointPower h3 e) * Nat.card G ^ m)
        = (C * Nat.card (endpointPower h3 e)) * Nat.card G ^ m := (mul_assoc _ _ _).symm
      _ ≤ Nat.card H * Nat.card G ^ m := Nat.mul_le_mul_right _ hCH
      _ ≤ C * Nat.card {p : H × (Fin m → G) // P_ab (φ p)} := hpull
      _ ≤ C * (Nat.card (endpointPower h3 e) *
            Nat.card {p : G × (Fin m → G) // W.eval h3 p.1 p.2 = 1}) :=
          Nat.mul_le_mul_left _ hmain
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left hstep hC) Nat.card_pos

/-- **Moved slice lifting on `H = oneDigitH G p (p ^ r)` (divisible `x`-row, §22.2 item 4).**
Uses `nakayama_cyclic_surj` to absorb `⁅x, a⁆ ^ b_*` into `(D ^ e) ^ p`. -/
theorem fibreBoundWF_of_move_oneDigitH {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (hcyc : IsCyclic (thirdLayer (⊤ : Subgroup G)))
    {m q : ℕ} {hq : 2 * q ≤ m} {W : WordForm m} {diag : Fin q → ℤ}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    {e : ℤ} {f : Fin q → ℤ} {r : ℕ} (he_eq : e = diag ⟨0, hq_pos⟩)
    (hf : ∀ k, diag k = e * f k) (hb : ∀ i : Fin m, (p : ℤ) ∣ W.b i)
    (L : List (SympStep hq diag (Nat.card (commutator G))))
    (hHA : ∀ x ∈ oneDigitH G p (p ^ r), ∀ a ∈ commutator G, ⁅x, a⁆ ∈ endpointPowerAmbient h3 e)
    (htrip : ∀ x ∈ oneDigitH G p (p ^ r), ∀ g₁ g₂ : G, ⁅⁅x, g₁⁆, g₂⁆ ∈ endpointPowerAmbient h3 e)
    (hHp : ∀ x ∈ oneDigitH G p (p ^ r), x ^ p ∈ commutator G)
    (hpn : ((p * p ^ r : ℕ) : ℤ) ∣ W.n)
    (hpow : ∀ x ∈ oneDigitH G p (p ^ r), x ^ W.n ∈ commutator G)
    (hcorr : ∀ x ∈ oneDigitH G p (p ^ r), ∀ y ∈ oneDigitH G p (p ^ r),
      ⁅y, x⁆ ^ choose2 W.n ∈ endpointPowerAmbient h3 e)
    (hHN : letI := commutatorQuotientCommGroup G
      ∀ x ∈ oneDigitH G p (p ^ r), QuotientGroup.mk' (commutator G) x ∈
        (powMonoidHom (p ^ r) : G ⧸ commutator G →* G ⧸ commutator G).range)
    (hNe : ((p ^ r : ℕ) : ℤ) ∣ e)
    (good : G ⧸ commutator G → Prop)
    (hgood : Nat.card (endpointPower h3 e) = 1 ∨
      ∀ v, good v → Function.Surjective (fun a => bracketAV h3 a v))
    (C : ℕ) (hC : 0 < C)
    (hCH : C * Nat.card (endpointPower h3 e) ≤ Nat.card (oneDigitH G p (p ^ r)))
    (hdens : letI := commutatorQuotientCommGroup G
      letI := commutatorQuotientCommGroup (oneDigitH G p (p ^ r))
      letI := endpointQuotCommGroup h3 e
      Nat.card ((oneDigitH G p (p ^ r) ⧸ commutator (oneDigitH G p (p ^ r))) ×
        (Fin m → G ⧸ commutator G)) ≤
        C * Nat.card {t : (oneDigitH G p (p ^ r) ⧸ commutator (oneDigitH G p (p ^ r))) ×
          (Fin m → G ⧸ commutator G) //
          good (t.2 ⟨0, by omega⟩) ∧
            slicePoly (oneDigitThirdLayer h3 e (p ^ r))
              (powSliceAb h3 e (oneDigitH G p (p ^ r)) hHp hpn htrip hpow hcorr)
              (linPart (bracketAb h3 e (oneDigitH G p (p ^ r)) hHA htrip hHN) (movedRow W.b L))
              (pairPart hq (pairPowSub h3 e hNe) f)
              (cubicSubMove h3 e (p ^ r) (fun r l s => W.c (r.succ, l.succ, s.succ)) L)
              t.1 t.2 = 1}) :
    FibreBoundWF G h3 W := by
  let H := oneDigitH G p (p ^ r)
  let : CommGroup (commutator G) := derivedCommGroup h3
  have hshift_mem_sub : ∀ (x : H) (y0 : G) (a : commutator G),
      (⟨((rightBracketHom h3 y0 (a ^ e) : G) *
        ((pairOf (x : G) (a : G) ^ movedRow W.b L ⟨1, by omega⟩ : commutator G) : G)),
        mul_mem (thirdLayer_le_commutator (SetLike.coe_mem _))
          (SetLike.coe_mem _)⟩ : commutator G) ∈ endpointPower h3 e := by
    intro x y0 a
    have h1 : (⟨(rightBracketHom h3 y0 (a ^ e) : G),
        thirdLayer_le_commutator (SetLike.coe_mem _)⟩ : commutator G) ∈ endpointPower h3 e :=
      (mem_endpointPower h3).mpr ⟨rightBracketHom h3 y0 a, by
        rw [map_zpow, Subgroup.coe_zpow]⟩
    have h2 : pairOf (x : G) (a : G) ^ movedRow W.b L ⟨1, by omega⟩ ∈ endpointPower h3 e :=
      zpow_mem (mem_endpointPower_of_coe h3 e (hHA x x.2 a a.2)) _
    exact mul_mem h1 h2
  refine fibreBoundWF_of_move_slice_poly h3 e H hsmith hq_pos he_eq hf L hHA htrip hHp hpn
    hpow hcorr hHN hNe good ?_ ?_ C hC hCH hdens
  · intro x y0 hy0 d
    rcases hgood with h1 | hsurj
    · have : Subsingleton (endpointPower h3 e) :=
        Finite.card_le_one_iff_subsingleton.mp (le_of_eq h1)
      refine ⟨1, ?_⟩
      have hd1 : d = 1 := Subsingleton.elim d 1
      rw [hd1]; simp [one_zpow, pairOf_one_right]
    · let M := endpointPower h3 e
      have hMP : IsPGroup p M := (hP.to_subgroup (commutator G)).to_subgroup M
      have hM_le : M ≤ derivedThirdLayer G := endpointPower_le_derivedThirdLayer h3 e
      have hM_cyc : IsCyclic M := by
        have hinj : Function.Injective (fun z : M =>
            (⟨(z.1 : G), hM_le z.2⟩ : thirdLayer (⊤ : Subgroup G))) :=
          fun z₁ z₂ h => Subtype.ext (Subtype.ext
            (congrArg (fun t : thirdLayer (⊤ : Subgroup G) => (t : G)) h))
        let emb : M →* thirdLayer (⊤ : Subgroup G) :=
          { toFun := fun z => ⟨(z.1 : G), hM_le z.2⟩
            map_one' := Subtype.ext rfl
            map_mul' := fun _ _ => Subtype.ext rfl }
        exact isCyclic_of_injective emb hinj
      let φ₁ : commutator G →* M :=
        { toFun := fun a => ⟨⟨(rightBracketHom h3 y0 (a ^ e) : G),
            thirdLayer_le_commutator (SetLike.coe_mem _)⟩,
            (mem_endpointPower h3).mpr ⟨rightBracketHom h3 y0 a, by
              rw [map_zpow, Subgroup.coe_zpow]⟩⟩
          map_one' := Subtype.ext (Subtype.ext (by simp [one_zpow]))
          map_mul' := fun a₁ a₂ => Subtype.ext (Subtype.ext (by
            change (rightBracketHom h3 y0 ((a₁ * a₂) ^ e) : G) =
              (rightBracketHom h3 y0 (a₁ ^ e) : G) * (rightBracketHom h3 y0 (a₂ ^ e) : G)
            rw [mul_zpow, map_mul, Subgroup.coe_mul])) }
      let φ₂ : commutator G →* M :=
        { toFun := fun a => ⟨pairOf (x : G) (a : G) ^ movedRow W.b L ⟨1, by omega⟩,
            zpow_mem (mem_endpointPower_of_coe h3 e (hHA x x.2 a a.2)) _⟩
          map_one' := Subtype.ext (Subtype.ext (by simp [pairOf_one_right]))
          map_mul' := fun a₁ a₂ => Subtype.ext (Subtype.ext (by
            change ((pairOf (x : G) ((a₁ * a₂ : commutator G) : G) ^ _ : commutator G) : G) = _
            rw [Subgroup.coe_mul, pairOf_mul_commutator_right h3 _ _ a₂.2, mul_zpow]
            rfl)) }
      have hφ₁_surj : Function.Surjective φ₁ := fun z => by
        obtain ⟨t, ht⟩ := (mem_endpointPower h3).mp z.2
        obtain ⟨a, ha⟩ := hsurj (QuotientGroup.mk' (commutator G) y0) hy0 t⁻¹
        refine ⟨a, Subtype.ext (Subtype.ext ?_)⟩
        change (rightBracketHom h3 y0 (a ^ e) : G) = (z.1 : G)
        have hbr : rightBracketHom h3 y0 a = t := Subtype.ext (by
          change ⁅y0, (a : G)⁆ = (t : G)
          have ha' : ⁅(a : G), y0⁆ = (t : G)⁻¹ := congrArg Subtype.val ha
          rw [← commutatorElement_inv, ha', inv_inv])
        rw [map_zpow, hbr, Subgroup.coe_zpow, ht]
      have hφ₂_pow : ∀ a : commutator G, ∃ z : M, z ^ p = φ₂ a := fun a => by
        obtain ⟨b', hb'⟩ := movedRow_dvd hb L ⟨1, by omega⟩
        refine ⟨⟨pairOf (x : G) (a : G) ^ b',
          zpow_mem (mem_endpointPower_of_coe h3 e (hHA x x.2 a a.2)) _⟩, ?_⟩
        refine Subtype.ext (Subtype.ext ?_)
        change (((pairOf (x : G) (a : G) ^ b') ^ p : commutator G) : G) =
          ((pairOf (x : G) (a : G) ^ movedRow W.b L ⟨1, by omega⟩ : commutator G) : G)
        exact congrArg (Subtype.val : commutator G → G)
          (show (pairOf (x : G) (a : G) ^ b') ^ p =
              pairOf (x : G) (a : G) ^ movedRow W.b L ⟨1, by omega⟩ by
            rw [← zpow_natCast, ← zpow_mul, mul_comm b' (p : ℤ), ← hb'])
      obtain ⟨a, ha⟩ := nakayama_cyclic_surj hMP hM_cyc φ₁ φ₂ hφ₁_surj hφ₂_pow d
      exact ⟨a, congrArg (fun z : M => (z.1 : G)) ha⟩
  · intro x y0 a
    exact ⟨_, hshift_mem_sub x y0 a, rfl⟩

/-- **Moved slice lifting on `H = commutator G` (arbitrary `x`-row, for Subcase 1.3b).**
Since `x ∈ [G, G]` commutes with every `a ∈ [G, G]`, `⁅x, a⁆ = 1` regardless of `W.b`. -/
theorem fibreBoundWF_of_move_commutator {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    {m q : ℕ} {hq : 2 * q ≤ m} {W : WordForm m} {diag : Fin q → ℤ}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    {e : ℤ} {f : Fin q → ℤ} {r : ℕ} (he_eq : e = diag ⟨0, hq_pos⟩)
    (hf : ∀ k, diag k = e * f k) (hNe : ((p ^ r : ℕ) : ℤ) ∣ e)
    (hpn : ((p * p ^ r : ℕ) : ℤ) ∣ W.n)
    (L : List (SympStep hq diag (Nat.card (commutator G))))
    (good : G ⧸ commutator G → Prop)
    (hgood : Nat.card (endpointPower h3 e) = 1 ∨
      ∀ v, good v → Function.Surjective (fun a => bracketAV h3 a v))
    (C : ℕ) (hC : 0 < C)
    (hCH : C * Nat.card (endpointPower h3 e) ≤ Nat.card (commutator G))
    (hdens : letI := commutatorQuotientCommGroup G
      letI := commutatorQuotientCommGroup (commutator G)
      letI := endpointQuotCommGroup h3 e
      have hHA : ∀ x ∈ commutator G, ∀ a ∈ commutator G, ⁅x, a⁆ ∈ endpointPowerAmbient h3 e :=
        fun x hx a ha => by
          have : ⁅x, a⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
            (letI := derivedCommGroup h3
             congrArg Subtype.val (mul_comm (⟨x, hx⟩ : commutator G) ⟨a, ha⟩))
          rw [this]; exact one_mem _
      have htrip : ∀ x ∈ commutator G, ∀ g₁ g₂ : G, ⁅⁅x, g₁⁆, g₂⁆ ∈ endpointPowerAmbient h3 e :=
        fun x hx g₁ g₂ => by
          have hmem : ⁅x, g₁⁆ ∈ thirdLayer (⊤ : Subgroup G) :=
            Subgroup.commutator_mem_commutator hx (Subgroup.mem_top g₁)
          have : ⁅⁅x, g₁⁆, g₂⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
            ((Subgroup.mem_center_iff.mp (h3 hmem) g₂).symm)
          rw [this]; exact one_mem _
      have hHp : ∀ x ∈ commutator G, x ^ p ∈ commutator G := fun _ hx => pow_mem hx p
      have hpow : ∀ x ∈ commutator G, x ^ W.n ∈ commutator G := fun _ hx => zpow_mem hx W.n
      have hcorr : ∀ x ∈ commutator G, ∀ y ∈ commutator G,
          ⁅y, x⁆ ^ choose2 W.n ∈ endpointPowerAmbient h3 e := fun x hx y hy => by
        have : ⁅y, x⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
          (letI := derivedCommGroup h3
           congrArg Subtype.val (mul_comm (⟨y, hy⟩ : commutator G) ⟨x, hx⟩))
        rw [this, one_zpow]; exact one_mem _
      have hHN : ∀ x ∈ commutator G, QuotientGroup.mk' (commutator G) x ∈
          (powMonoidHom (p ^ r) : G ⧸ commutator G →* G ⧸ commutator G).range := fun x hx =>
        ⟨1, by rw [powMonoidHom_apply, one_pow]; exact ((QuotientGroup.eq_one_iff x).mpr hx).symm⟩
      Nat.card ((commutator G ⧸ commutator (commutator G)) × (Fin m → G ⧸ commutator G)) ≤
        C * Nat.card {t : (commutator G ⧸ commutator (commutator G)) ×
          (Fin m → G ⧸ commutator G) //
          good (t.2 ⟨0, by omega⟩) ∧
            slicePoly (oneDigitThirdLayer h3 e (p ^ r))
              (powSliceAb h3 e (commutator G) hHp hpn htrip hpow hcorr)
              (linPart (bracketAb h3 e (commutator G) hHA htrip hHN) (movedRow W.b L))
              (pairPart hq (pairPowSub h3 e hNe) f)
              (cubicSubMove h3 e (p ^ r) (fun r l s => W.c (r.succ, l.succ, s.succ)) L)
              t.1 t.2 = 1}) :
    FibreBoundWF G h3 W := by
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (commutator G) := derivedCommGroup h3
  have hHA : ∀ x ∈ commutator G, ∀ a ∈ commutator G, ⁅x, a⁆ ∈ endpointPowerAmbient h3 e :=
    fun x hx a ha => by
      have : ⁅x, a⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
        (congrArg Subtype.val (mul_comm (⟨x, hx⟩ : commutator G) ⟨a, ha⟩))
      rw [this]; exact one_mem _
  have htrip : ∀ x ∈ commutator G, ∀ g₁ g₂ : G, ⁅⁅x, g₁⁆, g₂⁆ ∈ endpointPowerAmbient h3 e :=
    fun x hx g₁ g₂ => by
      have hmem : ⁅x, g₁⁆ ∈ thirdLayer (⊤ : Subgroup G) :=
        Subgroup.commutator_mem_commutator hx (Subgroup.mem_top g₁)
      have : ⁅⁅x, g₁⁆, g₂⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
        ((Subgroup.mem_center_iff.mp (h3 hmem) g₂).symm)
      rw [this]; exact one_mem _
  have hHp : ∀ x ∈ commutator G, x ^ p ∈ commutator G := fun _ hx => pow_mem hx p
  have hpow : ∀ x ∈ commutator G, x ^ W.n ∈ commutator G := fun _ hx => zpow_mem hx W.n
  have hcorr : ∀ x ∈ commutator G, ∀ y ∈ commutator G,
      ⁅y, x⁆ ^ choose2 W.n ∈ endpointPowerAmbient h3 e := fun x hx y hy => by
    have : ⁅y, x⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
      (congrArg Subtype.val (mul_comm (⟨y, hy⟩ : commutator G) ⟨x, hx⟩))
    rw [this, one_zpow]; exact one_mem _
  have hHN : ∀ x ∈ commutator G, QuotientGroup.mk' (commutator G) x ∈
      (powMonoidHom (p ^ r) : G ⧸ commutator G →* G ⧸ commutator G).range := fun x hx =>
    ⟨1, by rw [powMonoidHom_apply, one_pow]; exact ((QuotientGroup.eq_one_iff x).mpr hx).symm⟩
  have hpair_one : ∀ (x a : commutator G), pairOf (x : G) (a : G) = 1 := fun x a =>
    Subtype.ext (by
      rw [coe_pairOf, Subgroup.coe_one, commutatorElement_eq_one_iff_mul_comm]
      exact congrArg Subtype.val (mul_comm x a))
  refine fibreBoundWF_of_move_slice_poly h3 e (commutator G) hsmith hq_pos he_eq hf L hHA htrip
    hHp hpn hpow hcorr hHN hNe good ?_ ?_ C hC hCH hdens
  · intro x y0 hy0 d
    rcases hgood with h1 | hsurj
    · have : Subsingleton (endpointPower h3 e) :=
        Finite.card_le_one_iff_subsingleton.mp (le_of_eq h1)
      refine ⟨1, ?_⟩
      have hd1 : d = 1 := Subsingleton.elim d 1
      rw [hd1]; simp [one_zpow, pairOf_one_right]
    · obtain ⟨t, ht⟩ := (mem_endpointPower h3).mp d.2
      obtain ⟨a, ha⟩ := hsurj (QuotientGroup.mk' (commutator G) y0) hy0 t⁻¹
      refine ⟨a, ?_⟩
      rw [hpair_one x a, one_zpow, Subgroup.coe_one, mul_one]
      have hbr : rightBracketHom h3 y0 a = t := Subtype.ext (by
        change ⁅y0, (a : G)⁆ = (t : G)
        have ha' : ⁅(a : G), y0⁆ = (t : G)⁻¹ := congrArg Subtype.val ha
        rw [← commutatorElement_inv, ha', inv_inv])
      rw [map_zpow, hbr, Subgroup.coe_zpow, ht]
  · intro x y0 a
    rw [hpair_one x a, one_zpow, Subgroup.coe_one, mul_one]
    exact ⟨⟨(rightBracketHom h3 y0 (a ^ e) : G), thirdLayer_le_commutator (SetLike.coe_mem _)⟩,
      (mem_endpointPower h3).mpr ⟨rightBracketHom h3 y0 a, by
        rw [map_zpow, Subgroup.coe_zpow]⟩, rfl⟩

/-! ### 6. Lifting `SL₂(ZMod p)` pair orientations to lists of `SympStep` values -/

/-- Lift a single `SL₂(ZMod p)` matrix `[[a, b], [c, d]]` (`a * d - b * c = 1`) on pair block `k`
to a list of `SympStep` values whose matrix mod `p` agrees with `[[a, b], [c, d]]` on `(2k, 2k+1)`
and is the identity on all other coordinates. -/
theorem exists_sl2Move_pair {p : ℕ} [Fact p.Prime] {m q : ℕ} {hq : 2 * q ≤ m}
    {diag : Fin q → ℤ} {E_exp : ℤ} (k : Fin q) (a b c d : ZMod p) (hdet : a * d - b * c = 1) :
    ∃ L : List (SympStep hq diag E_exp),
      let u : Fin m := ⟨2 * k.val, by omega⟩
      let v : Fin m := ⟨2 * k.val + 1, by omega⟩
      ((moveMat L u u : ZMod p) = a ∧ (moveMat L u v : ZMod p) = b ∧
       (moveMat L v u : ZMod p) = c ∧ (moveMat L v v : ZMod p) = d) ∧
      (∀ r l : Fin m, r ≠ u → r ≠ v → (moveMat L r l : ZMod p) = if r = l then 1 else 0) ∧
      (∀ r l : Fin m, l ≠ u → l ≠ v → (moveMat L r l : ZMod p) = if r = l then 1 else 0) := by
  let u : Fin m := ⟨2 * k.val, by omega⟩
  let v : Fin m := ⟨2 * k.val + 1, by omega⟩
  have huv : u ≠ v := fun h => by have := congrArg Fin.val h; dsimp only [u, v] at this; omega
  let IsBlock (L : List (SympStep hq diag E_exp)) (A B C D : ZMod p) : Prop :=
    ((moveMat L u u : ZMod p) = A ∧ (moveMat L u v : ZMod p) = B ∧
     (moveMat L v u : ZMod p) = C ∧ (moveMat L v v : ZMod p) = D) ∧
    (∀ r l : Fin m, r ≠ u → r ≠ v → (moveMat L r l : ZMod p) = if r = l then 1 else 0) ∧
    (∀ r l : Fin m, l ≠ u → l ≠ v → (moveMat L r l : ZMod p) = if r = l then 1 else 0)
  have hmul : ∀ {L₁ L₂ A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂},
      IsBlock L₁ A₁ B₁ C₁ D₁ → IsBlock L₂ A₂ B₂ C₂ D₂ →
      IsBlock (L₁ ++ L₂) (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
        (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
    intro L₁ L₂ A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ h1 h2
    have hEntry : ∀ r l : Fin m, (moveMat (L₁ ++ L₂) r l : ZMod p) =
        ∑ t : Fin m, (moveMat L₁ r t : ZMod p) * (moveMat L₂ t l : ZMod p) := fun r l => by
      rw [moveMat_append, Matrix.mul_apply, Int.cast_sum]
      exact Finset.sum_congr rfl fun t _ => Int.cast_mul _ _
    have h2x2 : ∀ (r l : Fin m), (r = u ∨ r = v) → (l = u ∨ l = v) →
        (moveMat (L₁ ++ L₂) r l : ZMod p) =
        (moveMat L₁ r u : ZMod p) * (moveMat L₂ u l : ZMod p) +
        (moveMat L₁ r v : ZMod p) * (moveMat L₂ v l : ZMod p) := fun r l _ _ => by
      rw [hEntry, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
      have hrest : (∑ t ∈ (Finset.univ.erase u).erase v,
          (moveMat L₁ r t : ZMod p) * (moveMat L₂ t l : ZMod p)) = 0 :=
        Finset.sum_eq_zero fun t ht => by
          have htu : t ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)
          have htv : t ≠ v := Finset.ne_of_mem_erase ht
          have htr : r ≠ t := by rcases ‹r = u ∨ r = v› with rfl | rfl <;> exact Ne.symm ‹_›
          rw [h1.2.2 r t htu htv, ite_eq_right htr, zero_mul]
      rw [hrest, add_zero]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [h2x2 u u (Or.inl rfl) (Or.inl rfl), h1.1.1, h1.1.2.1, h2.1.1, h2.1.2.2.1]
    · rw [h2x2 u v (Or.inl rfl) (Or.inr rfl), h1.1.1, h1.1.2.1, h2.1.2.1, h2.1.2.2.2]
    · rw [h2x2 v u (Or.inr rfl) (Or.inl rfl), h1.1.2.2.1, h1.1.2.2.2, h2.1.1, h2.1.2.2.1]
    · rw [h2x2 v v (Or.inr rfl) (Or.inr rfl), h1.1.2.2.1, h1.1.2.2.2, h2.1.2.1, h2.1.2.2.2]
    · intro r l hru hrv
      rw [hEntry, Finset.sum_eq_single r]
      · rw [h1.2.1 r r hru hrv, ite_eq_left rfl, one_mul, h2.2.1 r l hru hrv]
      · intro t _ htr; rw [h1.2.1 r t hru hrv, ite_eq_right (Ne.symm htr), zero_mul]
      · intro h; exact absurd (Finset.mem_univ r) h
    · intro r l hlu hlv
      rw [hEntry, Finset.sum_eq_single l]
      · rw [h2.2.2 l l hlu hlv, ite_eq_left rfl, mul_one, h1.2.2 r l hlu hlv]
      · intro t _ htl; rw [h2.2.2 t l hlu hlv, ite_eq_right htl, mul_zero]
      · intro h; exact absurd (Finset.mem_univ l) h
  have hE12 : ∀ s : ZMod p, IsBlock [SympStep.trPairL k (s.val : ℤ)] 1 s 0 1 := fun s => by
    have hmat : ∀ r l : Fin m, (moveMat [SympStep.trPairL (hq := hq) (diag := diag)
        (E_exp := E_exp) k (s.val : ℤ)] r l : ZMod p) =
        (if r = l then 1 else 0) + if r = u ∧ l = v then s else 0 := fun r l => by
      change ((((SympStep.trPairL (hq := hq) (diag := diag) (E_exp := E_exp) k (s.val : ℤ)).mat *
        (1 : Matrix (Fin m) (Fin m) ℤ)) r l : ℤ) : ZMod p) = _
      rw [Matrix.mul_one]
      change (((if r = l then (1 : ℤ) else 0) +
        if r = u ∧ l = v then (s.val : ℤ) else 0 : ℤ) : ZMod p) = _
      push_cast; rw [ZMod.natCast_zmod_val]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [hmat]; simp [huv]
    · rw [hmat]; simp [huv]
    · rw [hmat]; simp [huv.symm]
    · rw [hmat]; simp [huv.symm]
    · intro r l hru _; rw [hmat]; simp [hru]
    · intro r l _ hlv; rw [hmat]; simp [hlv]
  have hE21 : ∀ s : ZMod p, IsBlock [SympStep.trPairR k (s.val : ℤ)] 1 0 s 1 := fun s => by
    have hmat : ∀ r l : Fin m, (moveMat [SympStep.trPairR (hq := hq) (diag := diag)
        (E_exp := E_exp) k (s.val : ℤ)] r l : ZMod p) =
        (if r = l then 1 else 0) + if r = v ∧ l = u then s else 0 := fun r l => by
      change ((((SympStep.trPairR (hq := hq) (diag := diag) (E_exp := E_exp) k (s.val : ℤ)).mat *
        (1 : Matrix (Fin m) (Fin m) ℤ)) r l : ℤ) : ZMod p) = _
      rw [Matrix.mul_one]
      change (((if r = l then (1 : ℤ) else 0) +
        if r = v ∧ l = u then (s.val : ℤ) else 0 : ℤ) : ZMod p) = _
      push_cast; rw [ZMod.natCast_zmod_val]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [hmat]; simp [huv]
    · rw [hmat]; simp [huv]
    · rw [hmat]; simp [huv.symm]
    · rw [hmat]; simp [huv.symm]
    · intro r l _ hrv; rw [hmat]; simp [hrv]
    · intro r l hlu _; rw [hmat]; simp [hlu]
  -- `J = E12(-1) * E21(1) * E12(-1) = [[0, -1], [1, 0]]`.
  have hJ' := hmul (hmul (hE12 (-1)) (hE21 1)) (hE12 (-1))
  have hJ : ∃ L, IsBlock L 0 (-1) 1 0 := ⟨_, by simpa [sub_eq_add_neg] using hJ'⟩
  obtain ⟨LJ, hLJ⟩ := hJ
  -- `D(t) = E12(t) * E21(-t⁻¹) * E12(t) * J = [[t, 0], [0, t⁻¹]]` for `t ≠ 0`.
  have hD : ∀ t : ZMod p, t ≠ 0 → ∃ L, IsBlock L t 0 0 t⁻¹ := fun t ht => by
    have h1 := hmul (hmul (hE12 t) (hE21 (-t⁻¹))) (hE12 t)
    have ha1 : (1 * 1 + t * -t⁻¹) * 1 + (1 * 0 + t * 1) * 0 = 0 := by
      rw [mul_one, mul_neg, mul_inv_cancel₀ ht]; ring
    have hb1 : (1 * 1 + t * -t⁻¹) * t + (1 * 0 + t * 1) * 1 = t := by
      rw [mul_one, mul_neg, mul_inv_cancel₀ ht]; ring
    have hc1 : (0 * 1 + 1 * -t⁻¹) * 1 + (0 * 0 + 1 * 1) * 0 = -t⁻¹ := by ring
    have hd1 : (0 * 1 + 1 * -t⁻¹) * t + (0 * 0 + 1 * 1) * 1 = 0 := by
      rw [zero_mul, zero_add, one_mul, neg_mul, inv_mul_cancel₀ ht]; ring
    rw [ha1, hb1, hc1, hd1] at h1
    have h2 := hmul h1 hLJ
    have h2a : 0 * 0 + t * 1 = t := by ring
    have h2b : 0 * -1 + t * 0 = 0 := by ring
    have h2c : -t⁻¹ * 0 + 0 * 1 = 0 := by ring
    have h2d : -t⁻¹ * -1 + 0 * 0 = t⁻¹ := by ring
    rw [h2a, h2b, h2c, h2d] at h2
    exact ⟨_, h2⟩
  by_cases ha : a = 0
  · have hc : c ≠ 0 := fun h => by rw [ha, h] at hdet; simp at hdet
    have hb : b = -c⁻¹ := by
      rw [ha, zero_mul, zero_sub] at hdet
      have h1 : b * c = -1 := by linear_combination -hdet
      exact mul_right_cancel₀ hc (by rw [h1, neg_mul, inv_mul_cancel₀ hc])
    obtain ⟨LD, hLD⟩ := hD c⁻¹ (inv_ne_zero hc)
    have h1 := hmul (hmul hLD hLJ) (hE12 (c⁻¹ * d))
    have hc1 : (c⁻¹)⁻¹ = c := inv_inv c
    have hcc : c * (c⁻¹ * d) = d := by rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    exact ⟨_, by simpa [ha, hb, hc1, hcc] using h1⟩
  · obtain ⟨LD, hLD⟩ := hD a ha
    have h1 := hmul (hmul (hE21 (c * a⁻¹)) hLD) (hE12 (a⁻¹ * b))
    have h21 : c * a⁻¹ * a = c := by rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
    have h12 : a * (a⁻¹ * b) = b := by rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    have h22 : c * (a⁻¹ * b) + a⁻¹ = d := by
      have hbc : b * c + 1 = a * d := by linear_combination -hdet
      calc c * (a⁻¹ * b) + a⁻¹ = a⁻¹ * (b * c + 1) := by ring
        _ = a⁻¹ * (a * d) := by rw [hbc]
        _ = d := by rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
    exact ⟨_, by simpa [h21, h12, h22] using h1⟩

/-- Lift simultaneous `SL₂(ZMod p)` orientations on all `q` pairs to a single list of `SympStep` values. -/
theorem exists_sl2Move_all_pairs {p : ℕ} [Fact p.Prime] {m q : ℕ} {hq : 2 * q ≤ m}
    {diag : Fin q → ℤ} {E_exp : ℤ}
    (a b c d : Fin q → ZMod p) (hdet : ∀ k : Fin q, a k * d k - b k * c k = 1) :
    ∃ L : List (SympStep hq diag E_exp),
      (∀ k : Fin q,
        (moveMat L ⟨2 * k.val, by omega⟩ ⟨2 * k.val, by omega⟩ : ZMod p) = a k ∧
        (moveMat L ⟨2 * k.val, by omega⟩ ⟨2 * k.val + 1, by omega⟩ : ZMod p) = b k ∧
        (moveMat L ⟨2 * k.val + 1, by omega⟩ ⟨2 * k.val, by omega⟩ : ZMod p) = c k ∧
        (moveMat L ⟨2 * k.val + 1, by omega⟩ ⟨2 * k.val + 1, by omega⟩ : ZMod p) = d k) ∧
      (∀ r l : Fin m, r.val / 2 ≠ l.val / 2 ∨ 2 * q ≤ r.val →
        (moveMat L r l : ZMod p) = if r = l then 1 else 0) := by
  have hstep : ∀ n : ℕ, n ≤ q →
      ∃ L : List (SympStep hq diag E_exp),
        (∀ k : Fin q, k.val < n →
          (moveMat L ⟨2 * k.val, by omega⟩ ⟨2 * k.val, by omega⟩ : ZMod p) = a k ∧
          (moveMat L ⟨2 * k.val, by omega⟩ ⟨2 * k.val + 1, by omega⟩ : ZMod p) = b k ∧
          (moveMat L ⟨2 * k.val + 1, by omega⟩ ⟨2 * k.val, by omega⟩ : ZMod p) = c k ∧
          (moveMat L ⟨2 * k.val + 1, by omega⟩ ⟨2 * k.val + 1, by omega⟩ : ZMod p) = d k) ∧
        (∀ r l : Fin m, r.val / 2 ≠ l.val / 2 ∨ 2 * n ≤ r.val →
          (moveMat L r l : ZMod p) = if r = l then 1 else 0) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨[], fun k hk => absurd hk (Nat.not_lt_zero _), fun r l _ => ?_⟩
      change (((1 : Matrix (Fin m) (Fin m) ℤ) r l : ℤ) : ZMod p) = _
      by_cases h : r = l <;> simp [h, Matrix.one_apply]
    | succ n ih =>
      intro hnq
      obtain ⟨L₁, hL₁_blk, hL₁_out⟩ := ih (by omega)
      let kn : Fin q := ⟨n, by omega⟩
      obtain ⟨L₂, hL₂_blk, hL₂_row, hL₂_col⟩ :=
        exists_sl2Move_pair (hq := hq) (diag := diag) (E_exp := E_exp) kn
          (a kn) (b kn) (c kn) (d kn) (hdet kn)
      refine ⟨L₁ ++ L₂, ?_, ?_⟩
      · have hEntry : ∀ r l : Fin m, (moveMat (L₁ ++ L₂) r l : ZMod p) =
            ∑ t : Fin m, (moveMat L₁ r t : ZMod p) * (moveMat L₂ t l : ZMod p) := fun r l => by
          rw [moveMat_append, Matrix.mul_apply, Int.cast_sum]
          exact Finset.sum_congr rfl fun t _ => Int.cast_mul _ _
        intro k hk
        by_cases hkn : k.val < n
        · have hblk_eq : ∀ r l : Fin m, r.val / 2 = k.val → l.val / 2 = k.val →
              (moveMat (L₁ ++ L₂) r l : ZMod p) = (moveMat L₁ r l : ZMod p) := fun r l hr hl => by
            have hlu : l ≠ ⟨2 * kn.val, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp [kn] at this; omega
            have hlv : l ≠ ⟨2 * kn.val + 1, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp [kn] at this; omega
            rw [hEntry, Finset.sum_eq_single l]
            · rw [hL₂_col l l hlu hlv, ite_eq_left rfl, mul_one]
            · intro t _ htl; rw [hL₂_col t l hlu hlv, ite_eq_right htl, mul_zero]
            · intro h; exact absurd (Finset.mem_univ l) h
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hblk_eq _ _ (by dsimp; omega) (by dsimp; omega)]; exact (hL₁_blk k hkn).1
          · rw [hblk_eq _ _ (by dsimp; omega) (by dsimp; omega)]; exact (hL₁_blk k hkn).2.1
          · rw [hblk_eq _ _ (by dsimp; omega) (by dsimp; omega)]; exact (hL₁_blk k hkn).2.2.1
          · rw [hblk_eq _ _ (by dsimp; omega) (by dsimp; omega)]; exact (hL₁_blk k hkn).2.2.2
        · have hkeq : k = kn := Fin.ext (by dsimp [kn]; omega)
          subst hkeq
          have hblk_eq : ∀ r l : Fin m, 2 * n ≤ r.val →
              (moveMat (L₁ ++ L₂) r l : ZMod p) = (moveMat L₂ r l : ZMod p) := fun r l hr => by
            rw [hEntry, Finset.sum_eq_single r]
            · rw [hL₁_out r r (Or.inr hr), ite_eq_left rfl, one_mul]
            · intro t _ htr; rw [hL₁_out r t (Or.inr hr), ite_eq_right (Ne.symm htr), zero_mul]
            · intro h; exact absurd (Finset.mem_univ r) h
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hblk_eq _ _ (by dsimp [kn]; omega)]; exact hL₂_blk.1
          · rw [hblk_eq _ _ (by dsimp [kn]; omega)]; exact hL₂_blk.2.1
          · rw [hblk_eq _ _ (by dsimp [kn]; omega)]; exact hL₂_blk.2.2.1
          · rw [hblk_eq _ _ (by dsimp [kn]; omega)]; exact hL₂_blk.2.2.2
      · intro r l hcond
        have hEntry : (moveMat (L₁ ++ L₂) r l : ZMod p) =
            ∑ t : Fin m, (moveMat L₁ r t : ZMod p) * (moveMat L₂ t l : ZMod p) := by
          rw [moveMat_append, Matrix.mul_apply, Int.cast_sum]
          exact Finset.sum_congr rfl fun t _ => Int.cast_mul _ _
        rcases hcond with hdiv | hrge
        · by_cases hr2 : 2 * n ≤ r.val
          · rw [hEntry, Finset.sum_eq_single r]
            · rw [hL₁_out r r (Or.inr hr2), ite_eq_left rfl, one_mul]
              by_cases hru : r = ⟨2 * kn.val, by omega⟩ ∨ r = ⟨2 * kn.val + 1, by omega⟩
              · have hlu : l ≠ ⟨2 * kn.val, by omega⟩ := fun h => hdiv (by
                  rcases hru with hr' | hr' <;>
                    have := congrArg Fin.val hr' <;> have := congrArg Fin.val h <;>
                    dsimp [kn] at * <;> omega)
                have hlv : l ≠ ⟨2 * kn.val + 1, by omega⟩ := fun h => hdiv (by
                  rcases hru with hr' | hr' <;>
                    have := congrArg Fin.val hr' <;> have := congrArg Fin.val h <;>
                    dsimp [kn] at * <;> omega)
                exact hL₂_col r l hlu hlv
              · push Not at hru
                exact hL₂_row r l hru.1 hru.2
            · intro t _ htr; rw [hL₁_out r t (Or.inr hr2), ite_eq_right (Ne.symm htr), zero_mul]
            · intro h; exact absurd (Finset.mem_univ r) h
          · rw [hEntry]
            have hsum0 : (∑ t : Fin m, (moveMat L₁ r t : ZMod p) * (moveMat L₂ t l : ZMod p)) = 0 :=
              Finset.sum_eq_zero fun t _ => by
                by_cases hrt : r.val / 2 = t.val / 2
                · have htu : t ≠ ⟨2 * kn.val, by omega⟩ := fun h => by
                    have := congrArg Fin.val h; dsimp [kn] at this; omega
                  have htv : t ≠ ⟨2 * kn.val + 1, by omega⟩ := fun h => by
                    have := congrArg Fin.val h; dsimp [kn] at this; omega
                  have htl : t ≠ l := fun h => hdiv (by rw [hrt, h])
                  rw [hL₂_row t l htu htv, ite_eq_right htl, mul_zero]
                · have hrt' : r ≠ t := fun h => hrt (by rw [h])
                  rw [hL₁_out r t (Or.inl hrt), ite_eq_right hrt', zero_mul]
            have hrl : r ≠ l := fun h => hdiv (by rw [h])
            rw [hsum0, ite_eq_right hrl]
        · have hr1 : 2 * n ≤ r.val := by omega
          have hru : r ≠ ⟨2 * kn.val, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp [kn] at this; omega
          have hrv : r ≠ ⟨2 * kn.val + 1, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp [kn] at this; omega
          rw [hEntry, Finset.sum_eq_single r]
          · rw [hL₁_out r r (Or.inr hr1), ite_eq_left rfl, one_mul, hL₂_row r l hru hrv]
          · intro t _ htr; rw [hL₁_out r t (Or.inr hr1), ite_eq_right (Ne.symm htr), zero_mul]
          · intro h; exact absurd (Finset.mem_univ r) h
  obtain ⟨L, hblk, hout⟩ := hstep q le_rfl
  exact ⟨L, fun k => hblk k k.isLt, hout⟩

end SympMoves

end AmitClass3Rank2
