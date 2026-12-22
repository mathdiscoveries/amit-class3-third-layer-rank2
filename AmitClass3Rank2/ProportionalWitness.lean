/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.ProportionalDecomp
public import AmitClass3Rank2.SymplecticShear

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary pencil classification, symplectic shear escape, and linear-in-`τ` witnesses

This module formalizes Section 22.3:
1. Block-diagonal `SL₂(ZMod p)` moves (`IsBlockDiag`), exact action on `propVec`, orbit-minimal
   proportional valuation `minOrbitPropVal`, and `c0Eval` invariance across moves.
2. Complete algebraic classification of nonzero binary `(1, 2) / (2, 1)` pencils over `ZMod p`
   (`pencil_classify_zmod`): direct witness on side 1 or 2, Exceptional Form 1, or (at `p = 2`)
   Exceptional Form 2 — with zero division by `2`.
3. Symplectic shear escape (`shear_escape_exceptional`): one shear breaks Exceptional Form 1 or 2
   on an orbit-minimal word while preserving `propVal = a_min`.
4. Explicit `partnerP1`/`partnerP2`/`partnerP3` and `spareP1`/`spareP2`/`spareP3` expansions of
   `c0Eval` along partner shifts and spare shifts, together with their `IsPolyMap` degree bounds.
5. `exists_linear_tau_witness`: Cases 1–4 producing a moved word with `propVal = a_min` and either
   a partner shift (`P₃ ≡ 0`, `deg P₂ ≤ 3`) or a spare shift (`deg P₃ ≤ 1`, `deg P₂ ≤ 2`) and a
   witness `X*` with `P₃(X*) = 0`, `P₂(X*) ≠ 0`, and (when `needK = true`) `X* 0 ∉ kerLast ht T`.
-/

public section

namespace AmitClass3Rank2

open Multiplicative

/-! ### 1. Exact block-diagonal `SL₂(ZMod p)` moves and `minOrbitPropVal` -/

section OrbitAndRot

variable {p t m q : ℕ} {V : Type*} [CommGroup V]

/-- An integral matrix on `Fin m` that preserves each paired block `(2k, 2k+1)` and fixes every
spare coordinate `r ≥ 2q` identically over `ℤ`. -/
@[expose] def IsBlockDiag (hq : 2 * q ≤ m) (M : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  (∀ r l : Fin m, blockOf hq r ≠ blockOf hq l → M r l = 0) ∧
  (∀ s : Fin (m - 2 * q), M (spareIdx hq s) (spareIdx hq s) = 1)

theorem isBlockDiag_one (hq : 2 * q ≤ m) :
    IsBlockDiag hq (1 : Matrix (Fin m) (Fin m) ℤ) := by
  refine ⟨fun r l h => ?_, fun s => by simp⟩
  have hne : r ≠ l := fun heq => h (by rw [heq])
  simp [hne]

theorem isBlockDiag_mul {hq : 2 * q ≤ m} {M₁ M₂ : Matrix (Fin m) (Fin m) ℤ}
    (h₁ : IsBlockDiag hq M₁) (h₂ : IsBlockDiag hq M₂) : IsBlockDiag hq (M₁ * M₂) := by
  refine ⟨fun r l hne => ?_, fun s => ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hrx : blockOf hq r = blockOf hq x
    · rw [h₂.1 x l (fun h => hne (hrx.trans h)), mul_zero]
    · rw [h₁.1 r x hrx, zero_mul]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (spareIdx hq s)]
    · rw [h₁.2 s, h₂.2 s, mul_one]
    · intro x _ hxs
      have hblk : blockOf hq (spareIdx hq s) ≠ blockOf hq x := fun h => hxs (by
        have h1 : blockOf hq x = spareBlk hq s := h.symm.trans (blockOf_spareIdx hq s)
        exact eq_spareIdx_of_blockOf_eq hq h1)
      rw [h₁.1 _ _ hblk, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- A `SympStep` list containing no shears has a block-diagonal integer matrix. -/
private theorem isBlockDiag_trPairL {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {E_exp : ℤ}
    (k : Fin q) (s : ℤ) :
    IsBlockDiag hq (SympStep.trPairL (hq := hq) (diag := diag) (E_exp := E_exp) k s).mat := by
  refine ⟨fun r l hne => ?_, fun sp => ?_⟩
  · have hrl : r ≠ l := fun h => hne (by rw [h])
    have hnot : ¬ (r = ⟨2 * k.val, by omega⟩ ∧ l = ⟨2 * k.val + 1, by omega⟩) := by
      rintro ⟨rfl, rfl⟩
      exact hne ((blockOf_pairU hq k).trans (blockOf_pairV hq k).symm)
    change (if r = l then (1 : ℤ) else 0) +
      (if r = ⟨2 * k.val, by omega⟩ ∧ l = ⟨2 * k.val + 1, by omega⟩ then s else 0) = 0
    rw [ite_eq_right hrl, ite_eq_right hnot, add_zero]
  · have hnot : ¬ (spareIdx hq sp = ⟨2 * k.val, by omega⟩ ∧
        spareIdx hq sp = ⟨2 * k.val + 1, by omega⟩) := fun h => by
      have := congrArg Fin.val h.1; dsimp [spareIdx] at this; omega
    change (if spareIdx hq sp = spareIdx hq sp then (1 : ℤ) else 0) +
      (if spareIdx hq sp = ⟨2 * k.val, by omega⟩ ∧
          spareIdx hq sp = ⟨2 * k.val + 1, by omega⟩ then s else 0) = 1
    rw [ite_eq_left rfl, ite_eq_right hnot, add_zero]

private theorem isBlockDiag_trPairR {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {E_exp : ℤ}
    (k : Fin q) (s : ℤ) :
    IsBlockDiag hq (SympStep.trPairR (hq := hq) (diag := diag) (E_exp := E_exp) k s).mat := by
  refine ⟨fun r l hne => ?_, fun sp => ?_⟩
  · have hrl : r ≠ l := fun h => hne (by rw [h])
    have hnot : ¬ (r = ⟨2 * k.val + 1, by omega⟩ ∧ l = ⟨2 * k.val, by omega⟩) := by
      rintro ⟨rfl, rfl⟩
      exact hne ((blockOf_pairV hq k).trans (blockOf_pairU hq k).symm)
    change (if r = l then (1 : ℤ) else 0) +
      (if r = ⟨2 * k.val + 1, by omega⟩ ∧ l = ⟨2 * k.val, by omega⟩ then s else 0) = 0
    rw [ite_eq_right hrl, ite_eq_right hnot, add_zero]
  · have hnot : ¬ (spareIdx hq sp = ⟨2 * k.val + 1, by omega⟩ ∧
        spareIdx hq sp = ⟨2 * k.val, by omega⟩) := fun h => by
      have := congrArg Fin.val h.1; dsimp [spareIdx] at this; omega
    change (if spareIdx hq sp = spareIdx hq sp then (1 : ℤ) else 0) +
      (if spareIdx hq sp = ⟨2 * k.val + 1, by omega⟩ ∧
          spareIdx hq sp = ⟨2 * k.val, by omega⟩ then s else 0) = 1
    rw [ite_eq_left rfl, ite_eq_right hnot, add_zero]

/-- Lift a single `SL₂(ZMod p)` matrix on pair block `k` into a block-diagonal `SympMove`. -/
theorem exists_sl2Move_pair_blockDiag [Fact p.Prime] {hq : 2 * q ≤ m}
    {diag : Fin q → ℤ} {E_exp : ℤ} (k : Fin q) (a b c d : ZMod p) (hdet : a * d - b * c = 1) :
    ∃ L : List (SympStep hq diag E_exp),
      IsBlockDiag hq (moveMat L) ∧
      ((moveMat L (pairU hq k) (pairU hq k) : ZMod p) = a ∧
       (moveMat L (pairU hq k) (pairV hq k) : ZMod p) = b ∧
       (moveMat L (pairV hq k) (pairU hq k) : ZMod p) = c ∧
       (moveMat L (pairV hq k) (pairV hq k) : ZMod p) = d) ∧
      (∀ k' : Fin q, k' ≠ k →
        (moveMat L (pairU hq k') (pairU hq k') : ZMod p) = 1 ∧
        (moveMat L (pairU hq k') (pairV hq k') : ZMod p) = 0 ∧
        (moveMat L (pairV hq k') (pairU hq k') : ZMod p) = 0 ∧
        (moveMat L (pairV hq k') (pairV hq k') : ZMod p) = 1) := by
  let u := pairU hq k
  let v := pairV hq k
  have huv : u ≠ v := pairU_ne_pairV hq k
  let Good (L : List (SympStep hq diag E_exp)) (A B C D : ZMod p) : Prop :=
    IsBlockDiag hq (moveMat L) ∧
    ((moveMat L u u : ZMod p) = A ∧ (moveMat L u v : ZMod p) = B ∧
     (moveMat L v u : ZMod p) = C ∧ (moveMat L v v : ZMod p) = D) ∧
    (∀ k' : Fin q, k' ≠ k →
      (moveMat L (pairU hq k') (pairU hq k') : ZMod p) = 1 ∧
      (moveMat L (pairU hq k') (pairV hq k') : ZMod p) = 0 ∧
      (moveMat L (pairV hq k') (pairU hq k') : ZMod p) = 0 ∧
      (moveMat L (pairV hq k') (pairV hq k') : ZMod p) = 1)
  have hmul : ∀ {L₁ L₂ A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂},
      Good L₁ A₁ B₁ C₁ D₁ → Good L₂ A₂ B₂ C₂ D₂ →
      Good (L₁ ++ L₂) (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
        (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
    intro L₁ L₂ A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ h1 h2
    have hblk2 : ∀ (j : Fin q) (r l : Fin m),
        blockOf hq r = pairBlk hq j → blockOf hq l = pairBlk hq j →
        (moveMat (L₁ ++ L₂) r l : ZMod p) =
          (moveMat L₁ r (pairU hq j) : ZMod p) * (moveMat L₂ (pairU hq j) l : ZMod p) +
          (moveMat L₁ r (pairV hq j) : ZMod p) * (moveMat L₂ (pairV hq j) l : ZMod p) := by
      intro j r l hr hl
      rw [moveMat_append, Matrix.mul_apply, Int.cast_sum,
        Finset.sum_eq_add (pairU hq j) (pairV hq j) (pairU_ne_pairV hq j)]
      · rw [Int.cast_mul, Int.cast_mul]
      · intro x _ hx
        have hne : blockOf hq r ≠ blockOf hq x := fun h => by
          rcases eq_pairU_or_pairV_of_blockOf_eq hq (h.symm.trans hr) with rfl | rfl
          · exact hx.1 rfl
          · exact hx.2 rfl
        rw [h1.1.1 r x hne, zero_mul, Int.cast_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    refine ⟨by rw [moveMat_append]; exact isBlockDiag_mul h1.1 h2.1,
      ⟨?_, ?_, ?_, ?_⟩, fun k' hk' => ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [hblk2 k u u (blockOf_pairU hq k) (blockOf_pairU hq k),
        h1.2.1.1, h1.2.1.2.1, h2.2.1.1, h2.2.1.2.2.1]
    · rw [hblk2 k u v (blockOf_pairU hq k) (blockOf_pairV hq k),
        h1.2.1.1, h1.2.1.2.1, h2.2.1.2.1, h2.2.1.2.2.2]
    · rw [hblk2 k v u (blockOf_pairV hq k) (blockOf_pairU hq k),
        h1.2.1.2.2.1, h1.2.1.2.2.2, h2.2.1.1, h2.2.1.2.2.1]
    · rw [hblk2 k v v (blockOf_pairV hq k) (blockOf_pairV hq k),
        h1.2.1.2.2.1, h1.2.1.2.2.2, h2.2.1.2.1, h2.2.1.2.2.2]
    · rw [hblk2 k' _ _ (blockOf_pairU hq k') (blockOf_pairU hq k'),
        (h1.2.2 k' hk').1, (h1.2.2 k' hk').2.1, (h2.2.2 k' hk').1, (h2.2.2 k' hk').2.2.1]
      ring
    · rw [hblk2 k' _ _ (blockOf_pairU hq k') (blockOf_pairV hq k'),
        (h1.2.2 k' hk').1, (h1.2.2 k' hk').2.1, (h2.2.2 k' hk').2.1, (h2.2.2 k' hk').2.2.2]
      ring
    · rw [hblk2 k' _ _ (blockOf_pairV hq k') (blockOf_pairU hq k'),
        (h1.2.2 k' hk').2.2.1, (h1.2.2 k' hk').2.2.2, (h2.2.2 k' hk').1, (h2.2.2 k' hk').2.2.1]
      ring
    · rw [hblk2 k' _ _ (blockOf_pairV hq k') (blockOf_pairV hq k'),
        (h1.2.2 k' hk').2.2.1, (h1.2.2 k' hk').2.2.2, (h2.2.2 k' hk').2.1, (h2.2.2 k' hk').2.2.2]
      ring
  have hE12 : ∀ s : ZMod p, Good [SympStep.trPairL k (s.val : ℤ)] 1 s 0 1 := fun s => by
    have hbd : IsBlockDiag hq (moveMat [SympStep.trPairL (hq := hq) (diag := diag)
        (E_exp := E_exp) k (s.val : ℤ)]) := by
      change IsBlockDiag hq (_ * 1); rw [Matrix.mul_one]; exact isBlockDiag_trPairL k _
    have hmat : ∀ r l : Fin m, (moveMat [SympStep.trPairL (hq := hq) (diag := diag)
        (E_exp := E_exp) k (s.val : ℤ)] r l : ZMod p) =
        (if r = l then 1 else 0) + if r = u ∧ l = v then s else 0 := fun r l => by
      change ((((SympStep.trPairL (hq := hq) (diag := diag) (E_exp := E_exp) k (s.val : ℤ)).mat *
        (1 : Matrix (Fin m) (Fin m) ℤ)) r l : ℤ) : ZMod p) = _
      rw [Matrix.mul_one]
      change (((if r = l then (1 : ℤ) else 0) +
        if r = u ∧ l = v then (s.val : ℤ) else 0 : ℤ) : ZMod p) = _
      push_cast; rw [ZMod.natCast_zmod_val]
    refine ⟨hbd, ⟨?_, ?_, ?_, ?_⟩, fun k' hk' => ?_⟩
    · rw [hmat]; simp [huv]
    · rw [hmat]; simp [huv]
    · rw [hmat]; simp [huv.symm]
    · rw [hmat]; simp [huv.symm]
    · have hne1 : pairU hq k' ≠ u := fun h => hk' (Fin.ext (by
        have := congrArg Fin.val h; dsimp [pairU, u] at this; omega))
      have hne2 : pairV hq k' ≠ u := fun h => by
        have := congrArg Fin.val h; dsimp [pairV, pairU, u] at this; omega
      have huv' := pairU_ne_pairV hq k'
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hmat] <;> simp [hne1, hne2, huv', huv'.symm]
  have hE21 : ∀ s : ZMod p, Good [SympStep.trPairR k (s.val : ℤ)] 1 0 s 1 := fun s => by
    have hbd : IsBlockDiag hq (moveMat [SympStep.trPairR (hq := hq) (diag := diag)
        (E_exp := E_exp) k (s.val : ℤ)]) := by
      change IsBlockDiag hq (_ * 1); rw [Matrix.mul_one]; exact isBlockDiag_trPairR k _
    have hmat : ∀ r l : Fin m, (moveMat [SympStep.trPairR (hq := hq) (diag := diag)
        (E_exp := E_exp) k (s.val : ℤ)] r l : ZMod p) =
        (if r = l then 1 else 0) + if r = v ∧ l = u then s else 0 := fun r l => by
      change ((((SympStep.trPairR (hq := hq) (diag := diag) (E_exp := E_exp) k (s.val : ℤ)).mat *
        (1 : Matrix (Fin m) (Fin m) ℤ)) r l : ℤ) : ZMod p) = _
      rw [Matrix.mul_one]
      change (((if r = l then (1 : ℤ) else 0) +
        if r = v ∧ l = u then (s.val : ℤ) else 0 : ℤ) : ZMod p) = _
      push_cast; rw [ZMod.natCast_zmod_val]
    refine ⟨hbd, ⟨?_, ?_, ?_, ?_⟩, fun k' hk' => ?_⟩
    · rw [hmat]; simp [huv]
    · rw [hmat]; simp [huv]
    · rw [hmat]; simp [huv.symm]
    · rw [hmat]; simp [huv.symm]
    · have hne1 : pairU hq k' ≠ v := fun h => by
        have := congrArg Fin.val h; dsimp [pairU, pairV, v] at this; omega
      have hne2 : pairV hq k' ≠ v := fun h => hk' (Fin.ext (by
        have := congrArg Fin.val h; dsimp [pairV, v] at this; omega))
      have huv' := pairU_ne_pairV hq k'
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hmat] <;> simp [hne1, hne2, huv', huv'.symm]
  have hJ' := hmul (hmul (hE12 (-1)) (hE21 1)) (hE12 (-1))
  have hJ : ∃ L, Good L 0 (-1) 1 0 := ⟨_, by simpa [sub_eq_add_neg] using hJ'⟩
  obtain ⟨LJ, hLJ⟩ := hJ
  have hD : ∀ t : ZMod p, t ≠ 0 → ∃ L, Good L t 0 0 t⁻¹ := fun t ht => by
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

/-- Lift simultaneous `SL₂(ZMod p)` orientations on all `q` pairs into a single block-diagonal
`SympMove`. -/
theorem exists_sl2Move_all_pairs_blockDiag [Fact p.Prime] {hq : 2 * q ≤ m}
    {diag : Fin q → ℤ} {E_exp : ℤ}
    (a b c d : Fin q → ZMod p) (hdet : ∀ k : Fin q, a k * d k - b k * c k = 1) :
    ∃ L : List (SympStep hq diag E_exp),
      IsBlockDiag hq (moveMat L) ∧
      ∀ k : Fin q,
        (moveMat L (pairU hq k) (pairU hq k) : ZMod p) = a k ∧
        (moveMat L (pairU hq k) (pairV hq k) : ZMod p) = b k ∧
        (moveMat L (pairV hq k) (pairU hq k) : ZMod p) = c k ∧
        (moveMat L (pairV hq k) (pairV hq k) : ZMod p) = d k := by
  have hstep : ∀ n : ℕ, n ≤ q →
      ∃ L : List (SympStep hq diag E_exp),
        IsBlockDiag hq (moveMat L) ∧
        (∀ k : Fin q, k.val < n →
          (moveMat L (pairU hq k) (pairU hq k) : ZMod p) = a k ∧
          (moveMat L (pairU hq k) (pairV hq k) : ZMod p) = b k ∧
          (moveMat L (pairV hq k) (pairU hq k) : ZMod p) = c k ∧
          (moveMat L (pairV hq k) (pairV hq k) : ZMod p) = d k) ∧
        (∀ k : Fin q, n ≤ k.val →
          (moveMat L (pairU hq k) (pairU hq k) : ZMod p) = 1 ∧
          (moveMat L (pairU hq k) (pairV hq k) : ZMod p) = 0 ∧
          (moveMat L (pairV hq k) (pairU hq k) : ZMod p) = 0 ∧
          (moveMat L (pairV hq k) (pairV hq k) : ZMod p) = 1) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨[], isBlockDiag_one hq, fun k hk => absurd hk (Nat.not_lt_zero _), fun k _ => ?_⟩
      have huv := pairU_ne_pairV hq k
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        change (((1 : Matrix (Fin m) (Fin m) ℤ) _ _ : ℤ) : ZMod p) = _ <;>
        simp [huv, huv.symm]
    | succ n ih =>
      intro hnq
      obtain ⟨L₁, hbd₁, hlt₁, hge₁⟩ := ih (by omega)
      let kn : Fin q := ⟨n, by omega⟩
      obtain ⟨L₂, hbd₂, hkn₂, hne₂⟩ :=
        exists_sl2Move_pair_blockDiag (hq := hq) (diag := diag) (E_exp := E_exp) kn
          (a kn) (b kn) (c kn) (d kn) (hdet kn)
      have hblk2 : ∀ (j : Fin q) (r l : Fin m),
          blockOf hq r = pairBlk hq j → blockOf hq l = pairBlk hq j →
          (moveMat (L₁ ++ L₂) r l : ZMod p) =
            (moveMat L₁ r (pairU hq j) : ZMod p) * (moveMat L₂ (pairU hq j) l : ZMod p) +
            (moveMat L₁ r (pairV hq j) : ZMod p) * (moveMat L₂ (pairV hq j) l : ZMod p) := by
        intro j r l hr hl
        rw [moveMat_append, Matrix.mul_apply, Int.cast_sum,
          Finset.sum_eq_add (pairU hq j) (pairV hq j) (pairU_ne_pairV hq j)]
        · rw [Int.cast_mul, Int.cast_mul]
        · intro x _ hx
          have hne : blockOf hq r ≠ blockOf hq x := fun h => by
            rcases eq_pairU_or_pairV_of_blockOf_eq hq (h.symm.trans hr) with rfl | rfl
            · exact hx.1 rfl
            · exact hx.2 rfl
          rw [hbd₁.1 r x hne, zero_mul, Int.cast_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro h; exact absurd (Finset.mem_univ _) h
      refine ⟨L₁ ++ L₂, by rw [moveMat_append]; exact isBlockDiag_mul hbd₁ hbd₂,
        fun k hk => ?_, fun k hk => ?_⟩
      · by_cases hkn : k.val < n
        · have hkne : k ≠ kn := fun h => by have := congrArg Fin.val h; dsimp [kn] at this; omega
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hblk2 k _ _ (blockOf_pairU hq k) (blockOf_pairU hq k),
              (hlt₁ k hkn).1, (hlt₁ k hkn).2.1, (hne₂ k hkne).1, (hne₂ k hkne).2.2.1]; ring
          · rw [hblk2 k _ _ (blockOf_pairU hq k) (blockOf_pairV hq k),
              (hlt₁ k hkn).1, (hlt₁ k hkn).2.1, (hne₂ k hkne).2.1, (hne₂ k hkne).2.2.2]; ring
          · rw [hblk2 k _ _ (blockOf_pairV hq k) (blockOf_pairU hq k),
              (hlt₁ k hkn).2.2.1, (hlt₁ k hkn).2.2.2, (hne₂ k hkne).1, (hne₂ k hkne).2.2.1]; ring
          · rw [hblk2 k _ _ (blockOf_pairV hq k) (blockOf_pairV hq k),
              (hlt₁ k hkn).2.2.1, (hlt₁ k hkn).2.2.2, (hne₂ k hkne).2.1, (hne₂ k hkne).2.2.2]; ring
        · have hkeq : k = kn := Fin.ext (by dsimp [kn]; omega)
          subst hkeq
          have hge : n ≤ kn.val := by dsimp [kn]; omega
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hblk2 kn _ _ (blockOf_pairU hq kn) (blockOf_pairU hq kn),
              (hge₁ kn hge).1, (hge₁ kn hge).2.1, hkn₂.1, hkn₂.2.2.1]; ring
          · rw [hblk2 kn _ _ (blockOf_pairU hq kn) (blockOf_pairV hq kn),
              (hge₁ kn hge).1, (hge₁ kn hge).2.1, hkn₂.2.1, hkn₂.2.2.2]; ring
          · rw [hblk2 kn _ _ (blockOf_pairV hq kn) (blockOf_pairU hq kn),
              (hge₁ kn hge).2.2.1, (hge₁ kn hge).2.2.2, hkn₂.1, hkn₂.2.2.1]; ring
          · rw [hblk2 kn _ _ (blockOf_pairV hq kn) (blockOf_pairV hq kn),
              (hge₁ kn hge).2.2.1, (hge₁ kn hge).2.2.2, hkn₂.2.1, hkn₂.2.2.2]; ring
      · have hkne : k ≠ kn := fun h => by have := congrArg Fin.val h; dsimp [kn] at this; omega
        have hge : n ≤ k.val := by omega
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hblk2 k _ _ (blockOf_pairU hq k) (blockOf_pairU hq k),
            (hge₁ k hge).1, (hge₁ k hge).2.1, (hne₂ k hkne).1, (hne₂ k hkne).2.2.1]; ring
        · rw [hblk2 k _ _ (blockOf_pairU hq k) (blockOf_pairV hq k),
            (hge₁ k hge).1, (hge₁ k hge).2.1, (hne₂ k hkne).2.1, (hne₂ k hkne).2.2.2]; ring
        · rw [hblk2 k _ _ (blockOf_pairV hq k) (blockOf_pairU hq k),
            (hge₁ k hge).2.2.1, (hge₁ k hge).2.2.2, (hne₂ k hkne).1, (hne₂ k hkne).2.2.1]; ring
        · rw [hblk2 k _ _ (blockOf_pairV hq k) (blockOf_pairV hq k),
            (hge₁ k hge).2.2.1, (hge₁ k hge).2.2.2, (hne₂ k hkne).2.1, (hne₂ k hkne).2.2.2]; ring
  obtain ⟨L, hbd, hlt, _⟩ := hstep q le_rfl
  exact ⟨L, hbd, fun k => hlt k k.isLt⟩

/-- Action of a block-diagonal integer matrix `M` on a proportional vector `propVec` produces
another exact proportional vector with the transformed pair exponents and identical spares. -/
theorem matActV_blockDiag_propVec {hq : 2 * q ≤ m} {M : Matrix (Fin m) (Fin m) ℤ}
    (hbd : IsBlockDiag hq M) (X : Fin q → V) (l₁ l₂ : Fin q → ℤ) (z : Fin (m - 2 * q) → V) :
    matActV M (propVec hq X l₁ l₂ z) =
      propVec hq X
        (fun k => M (pairU hq k) (pairU hq k) * l₁ k + M (pairU hq k) (pairV hq k) * l₂ k)
        (fun k => M (pairV hq k) (pairU hq k) * l₁ k + M (pairV hq k) (pairV hq k) * l₂ k)
        z := by
  funext r
  by_cases hr : r.val < 2 * q
  · let k : Fin q := ⟨r.val / 2, by omega⟩
    have hblk : blockOf hq r = pairBlk hq k := by unfold blockOf pairBlk; rw [dite_eq_left hr]
    have hprod : matActV M (propVec hq X l₁ l₂ z) r =
        X k ^ (M r (pairU hq k) * l₁ k + M r (pairV hq k) * l₂ k) := by
      change (∏ j : Fin m, propVec hq X l₁ l₂ z j ^ M r j) = _
      rw [Finset.prod_eq_mul (pairU hq k) (pairV hq k) (pairU_ne_pairV hq k)]
      · rw [propVec_pairU, propVec_pairV, ← zpow_mul, ← zpow_mul, ← zpow_add,
          mul_comm (l₁ k), mul_comm (l₂ k)]
      · intro j _ hj
        have hne : blockOf hq r ≠ blockOf hq j := fun h => by
          rcases eq_pairU_or_pairV_of_blockOf_eq hq (h.symm.trans hblk) with rfl | rfl
          · exact hj.1 rfl
          · exact hj.2 rfl
        rw [hbd.1 r j hne, zpow_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hprod]
    by_cases hmod : r.val % 2 = 0
    · have hru : r = pairU hq k := Fin.ext (by dsimp [pairU, k]; omega)
      rw [hru, propVec_pairU]
    · have hrv : r = pairV hq k := Fin.ext (by dsimp [pairV, k]; omega)
      rw [hrv, propVec_pairV]
  · let sp : Fin (m - 2 * q) := ⟨r.val - 2 * q, by omega⟩
    have hrs : r = spareIdx hq sp := Fin.ext (by dsimp [spareIdx, sp]; omega)
    rw [hrs, propVec_spareIdx]
    change (∏ j : Fin m, propVec hq X l₁ l₂ z j ^ M (spareIdx hq sp) j) = z sp
    rw [Finset.prod_eq_single (spareIdx hq sp)]
    · rw [hbd.2 sp, zpow_one, propVec_spareIdx]
    · intro j _ hj
      have hne : blockOf hq (spareIdx hq sp) ≠ blockOf hq j := fun h => hj (by
        exact eq_spareIdx_of_blockOf_eq hq (h.symm.trans (blockOf_spareIdx hq sp)))
      rw [hbd.1 _ _ hne, zpow_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- `c0Eval` invariance when `b0Eval` vanishes on both `w` and `matActV M w`. -/
theorem c0Eval_transCoeff_eq [Fact p.Prime]
    (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    {hq : 2 * q ≤ m} (M : Matrix (Fin m) (Fin m) ℤ) (c : Fin m → Fin m → Fin m → ℤ)
    (a : ℕ) (w : Fin m → V)
    (hb1 : b0Eval T hq (transCoeff M c) w = 0)
    (hb2 : b0Eval T hq c (matActV M w) = 0) :
    c0Eval T hq (transCoeff M c) a w = c0Eval T hq c a (matActV M w) := by
  unfold c0Eval
  congr 1
  have h1 := cubicEval_eq_b0Eval_add_cremEval T hself hjac hq (transCoeff M c) w
  have h2 := cubicEval_eq_b0Eval_add_cremEval T hself hjac hq c (matActV M w)
  have h3 := cubicEval_transCoeff T M c w
  rw [hb1, zero_add] at h1
  rw [hb2, zero_add] at h2
  rw [← h1, h3, h2]

theorem transCoeff_one (c : Fin m → Fin m → Fin m → ℤ) :
    transCoeff (1 : Matrix (Fin m) (Fin m) ℤ) c = c := by
  funext i j k
  unfold transCoeff
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro s _ hs; simp [hs]
      · intro h; exact absurd (Finset.mem_univ k) h
    · intro l _ hl
      exact Finset.sum_eq_zero fun s _ => by simp [Matrix.one_apply, hl]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro r _ hr
    exact Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun s _ => by
      simp [Matrix.one_apply, hr]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Minimum proportional valuation achievable over the entire `SympStep` orbit of `c`. -/
noncomputable def minOrbitPropVal (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hq : 2 * q ≤ m) (diag : Fin q → ℤ) (E_exp : ℤ)
    (c : Fin m → Fin m → Fin m → ℤ) : ℕ := by
  classical
  exact ((Finset.range (t + 1)).filter fun a =>
    ∃ L : List (SympStep hq diag E_exp), propVal T hq (transCoeff (moveMat L) c) = a).min'
    ⟨propVal T hq c, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (propVal_le T hq c)),
       ⟨[], by change propVal T hq (transCoeff (1 : Matrix (Fin m) (Fin m) ℤ) c) = _
               rw [transCoeff_one]⟩⟩⟩

theorem minOrbitPropVal_le (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hq : 2 * q ≤ m) (diag : Fin q → ℤ) (E_exp : ℤ) (c : Fin m → Fin m → Fin m → ℤ)
    (L : List (SympStep hq diag E_exp)) :
    minOrbitPropVal T hq diag E_exp c ≤ propVal T hq (transCoeff (moveMat L) c) := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (propVal_le T hq _)), ⟨L, rfl⟩⟩)

theorem exists_minOrbitPropVal (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hq : 2 * q ≤ m) (diag : Fin q → ℤ) (E_exp : ℤ) (c : Fin m → Fin m → Fin m → ℤ) :
    ∃ L : List (SympStep hq diag E_exp),
      propVal T hq (transCoeff (moveMat L) c) = minOrbitPropVal T hq diag E_exp c := by
  classical
  have hm := Finset.min'_mem ((Finset.range (t + 1)).filter fun a =>
    ∃ L : List (SympStep hq diag E_exp), propVal T hq (transCoeff (moveMat L) c) = a)
    ⟨propVal T hq c, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (propVal_le T hq c)),
       ⟨[], by rw [moveMat, transCoeff_one]⟩⟩⟩
  exact (Finset.mem_filter.mp hm).2

/-- If `c' = transCoeff (moveMat L) c` lies in the orbit of `c` and `c0Eval` at `a_min` is nonzero
at some vector `w`, then `propVal T hq c' = a_min`. -/
theorem propVal_eq_min_of_c0Eval_ne [Fact p.Prime] (ht : 1 ≤ t)
    {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0) {hq : 2 * q ≤ m} {diag : Fin q → ℤ}
    {E_exp : ℤ} {c : Fin m → Fin m → Fin m → ℤ}
    (hlt : minOrbitPropVal T hq diag E_exp c < t)
    (L : List (SympStep hq diag E_exp)) (w : Fin m → V)
    (hne : c0Eval T hq (transCoeff (moveMat L) c) (minOrbitPropVal T hq diag E_exp c) w ≠ 0) :
    propVal T hq (transCoeff (moveMat L) c) = minOrbitPropVal T hq diag E_exp c := by
  set a := minOrbitPropVal T hq diag E_exp c
  set c' := transCoeff (moveMat L) c
  have hge : a ≤ propVal T hq c' := minOrbitPropVal_le T hq diag E_exp c L
  by_contra hne_val
  have hgt : a + 1 ≤ propVal T hq c' := by omega
  have hdiv1 : PropDivisible T hq c' (a + 1) :=
    propDivisible_mono hgt (propDivisible_propVal T hq c')
  have hdiv0 : PropDivisible T hq c' a := propDivisible_mono (by omega) hdiv1
  have hdvd1 := pow_dvd_cremEval ht hself hjac hnontriv (by omega : a + 1 ≤ t) hdiv1 w
  have hdvd0 := pow_dvd_cremEval ht hself hjac hnontriv (by omega : a ≤ t) hdiv0 w
  exact hne ((divP_eq_zero_iff hdvd0).mpr hdvd1)

/-- `IsBlockDiag` `SL₂` rotation preserves `propVal` when it stays at `a_min`, and `c0Eval` at
`propVec` is unchanged under the rotated exponents. -/
theorem c0Eval_blockDiag_propVec [Fact p.Prime]
    (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    {hq : 2 * q ≤ m} {M : Matrix (Fin m) (Fin m) ℤ} (hbd : IsBlockDiag hq M)
    (c : Fin m → Fin m → Fin m → ℤ) (a : ℕ)
    (X : Fin q → V) (l₁ l₂ : Fin q → ℤ) (z : Fin (m - 2 * q) → V) :
    c0Eval T hq (transCoeff M c) a (propVec hq X l₁ l₂ z) =
      c0Eval T hq c a (propVec hq X
        (fun k => M (pairU hq k) (pairU hq k) * l₁ k + M (pairU hq k) (pairV hq k) * l₂ k)
        (fun k => M (pairV hq k) (pairU hq k) * l₁ k + M (pairV hq k) (pairV hq k) * l₂ k)
        z) := by
  rw [← matActV_blockDiag_propVec hbd]
  exact c0Eval_transCoeff_eq T hself hjac M c a _ (b0Eval_propVec T hself _ _ _ _ _ _)
    (by rw [matActV_blockDiag_propVec hbd]; exact b0Eval_propVec T hself _ _ _ _ _ _)

end OrbitAndRot

/-! ### 2. Binary `(1, 2) / (2, 1)` pencil classification over `ZMod p` -/

section PencilClass

variable {p : ℕ}

/-- Complete a nonzero vector `(u₁, u₂) ∈ (ZMod p)²` to an `SL₂(ZMod p)` basis. -/
theorem exists_complete_sl2 [Fact p.Prime] (u₁ u₂ : ZMod p) (hne : u₁ ≠ 0 ∨ u₂ ≠ 0) :
    ∃ v₁ v₂ : ZMod p, u₁ * v₂ - v₁ * u₂ = 1 := by
  by_cases h1 : u₁ ≠ 0
  · exact ⟨0, u₁⁻¹, by rw [mul_inv_cancel₀ h1, zero_mul, sub_zero]⟩
  · push Not at h1
    have h2 : u₂ ≠ 0 := hne.resolve_left (by simp [h1])
    exact ⟨-u₂⁻¹, 0, by rw [mul_zero, zero_sub, neg_mul, neg_neg, inv_mul_cancel₀ h2]⟩

/-- Every homogeneous linear form `a x + b y` over `ZMod p` has a nonzero root. -/
theorem exists_nonzero_root_lin [Fact p.Prime] (a b : ZMod p) :
    ∃ x y : ZMod p, (x ≠ 0 ∨ y ≠ 0) ∧ a * x + b * y = 0 := by
  by_cases hb : b ≠ 0
  · exact ⟨b, -a, Or.inl hb, by ring⟩
  · push Not at hb
    exact ⟨0, 1, Or.inr one_ne_zero, by simp [hb]⟩

/-- A binary quadratic vanishing at a nonzero point `w` either has `w` as a simple root (nonzero
polarization with its `SL₂` complement `l`) or is a scalar multiple of `(w₂ x - w₁ y)²`. -/
theorem binary_quad_root_or_square (q₀ q₁ q₂ l₁ l₂ w₁ w₂ : ZMod p)
    (hdet : l₁ * w₂ - w₁ * l₂ = 1)
    (hroot : q₀ * w₁ ^ 2 + q₁ * (w₁ * w₂) + q₂ * w₂ ^ 2 = 0)
    (hpol : 2 * q₀ * (l₁ * w₁) + q₁ * (l₁ * w₂ + l₂ * w₁) + 2 * q₂ * (l₂ * w₂) = 0) :
    let c := q₀ * l₁ ^ 2 + q₁ * (l₁ * l₂) + q₂ * l₂ ^ 2
    ∀ u₁ u₂ : ZMod p, q₀ * u₁ ^ 2 + q₁ * (u₁ * u₂) + q₂ * u₂ ^ 2 =
      c * (w₂ * u₁ - w₁ * u₂) ^ 2 := by
  intro c u₁ u₂
  let s : ZMod p := w₂ * u₁ - w₁ * u₂
  let r : ZMod p := -l₂ * u₁ + l₁ * u₂
  have hu1 : u₁ = s * l₁ + r * w₁ := by
    have : s * l₁ + r * w₁ = (l₁ * w₂ - w₁ * l₂) * u₁ := by dsimp only [s, r]; ring
    rw [this, hdet, one_mul]
  have hu2 : u₂ = s * l₂ + r * w₂ := by
    have : s * l₂ + r * w₂ = (l₁ * w₂ - w₁ * l₂) * u₂ := by dsimp only [s, r]; ring
    rw [this, hdet, one_mul]
  conv_lhs => rw [hu1, hu2]
  have hid : q₀ * (s * l₁ + r * w₁) ^ 2 + q₁ * ((s * l₁ + r * w₁) * (s * l₂ + r * w₂)) +
        q₂ * (s * l₂ + r * w₂) ^ 2 =
      s ^ 2 * c + s * r * (2 * q₀ * (l₁ * w₁) + q₁ * (l₁ * w₂ + l₂ * w₁) + 2 * q₂ * (l₂ * w₂)) +
        r ^ 2 * (q₀ * w₁ ^ 2 + q₁ * (w₁ * w₂) + q₂ * w₂ ^ 2) := by
    dsimp only [c]; ring
  rw [hid, hpol, hroot]; dsimp only [s]; ring

private theorem zmod2_col_eq (x0 x1 y0 y1 : ZMod 2)
    (hy : y1 ≠ 0 ∨ y0 ≠ 0) (hx : x0 ≠ 0 ∨ x1 ≠ 0) (h : y1 * x0 + y0 * x1 = 0) :
    x0 = y0 ∧ x1 = y1 := by
  revert x0 x1 y0 y1; decide

private theorem zmod2_eq_one_of_ne_zero (z : ZMod 2) (h : z ≠ 0) : z = 1 := by
  fin_cases z <;> first | rfl | exact absurd rfl h

private theorem zmod2_eq_zero_of_ne_one (z : ZMod 2) (h : z ≠ 1) : z = 0 := by
  fin_cases z <;> first | rfl | exact absurd rfl h

/-- A binary `(1, 2) / (2, 1)` pencil `(A, B)` over `ZMod p`. -/
structure Pencil (p : ℕ) where
  a00 : ZMod p
  a01 : ZMod p
  a02 : ZMod p
  a10 : ZMod p
  a11 : ZMod p
  a12 : ZMod p
  b00 : ZMod p
  b01 : ZMod p
  b02 : ZMod p
  b10 : ZMod p
  b11 : ZMod p
  b12 : ZMod p

namespace Pencil

@[expose] def evalA (P : Pencil p) (u₁ u₂ v₁ v₂ : ZMod p) : ZMod p :=
  u₁ * (P.a00 * v₁ ^ 2 + P.a01 * (v₁ * v₂) + P.a02 * v₂ ^ 2) +
  u₂ * (P.a10 * v₁ ^ 2 + P.a11 * (v₁ * v₂) + P.a12 * v₂ ^ 2)

@[expose] def evalB (P : Pencil p) (u₁ u₂ v₁ v₂ : ZMod p) : ZMod p :=
  v₁ * (P.b00 * u₁ ^ 2 + P.b01 * (u₁ * u₂) + P.b02 * u₂ ^ 2) +
  v₂ * (P.b10 * u₁ ^ 2 + P.b11 * (u₁ * u₂) + P.b12 * u₂ ^ 2)

@[expose] def polarB (P : Pencil p) (l₁ l₂ w₁ w₂ v₁ v₂ : ZMod p) : ZMod p :=
  P.evalB (l₁ + w₁) (l₂ + w₂) v₁ v₂ - P.evalB l₁ l₂ v₁ v₂ - P.evalB w₁ w₂ v₁ v₂

@[expose] def swap (P : Pencil p) : Pencil p where
  a00 := P.b00; a01 := P.b01; a02 := P.b02
  a10 := P.b10; a11 := P.b11; a12 := P.b12
  b00 := P.a00; b01 := P.a01; b02 := P.a02
  b10 := P.a10; b11 := P.a11; b12 := P.a12

@[expose] def Nonzero (P : Pencil p) : Prop :=
  P.a00 ≠ 0 ∨ P.a01 ≠ 0 ∨ P.a02 ≠ 0 ∨ P.a10 ≠ 0 ∨ P.a11 ≠ 0 ∨ P.a12 ≠ 0 ∨
  P.b00 ≠ 0 ∨ P.b01 ≠ 0 ∨ P.b02 ≠ 0 ∨ P.b10 ≠ 0 ∨ P.b11 ≠ 0 ∨ P.b12 ≠ 0

@[expose] def HasDirect1 (P : Pencil p) : Prop :=
  ∃ l₁ l₂ w₁ w₂ v₁ v₂ : ZMod p,
    l₁ * w₂ - w₁ * l₂ = 1 ∧ (v₁ ≠ 0 ∨ v₂ ≠ 0) ∧
    P.evalB w₁ w₂ v₁ v₂ = 0 ∧ (P.evalA w₁ w₂ v₁ v₂ ≠ 0 ∨ P.polarB l₁ l₂ w₁ w₂ v₁ v₂ ≠ 0)

@[expose] def HasDirect2 (P : Pencil p) : Prop := P.swap.HasDirect1

@[expose] def IsExc1 (P : Pencil p) : Prop :=
  ∃ c₁ c₂ ν₁ ν₂ μ₁ μ₂ : ZMod p,
    c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ (ν₁ ≠ 0 ∨ ν₂ ≠ 0) ∧ (μ₁ ≠ 0 ∨ μ₂ ≠ 0) ∧
    ∀ u₁ u₂ v₁ v₂ : ZMod p,
      P.evalA u₁ u₂ v₁ v₂ = c₁ * (ν₁ * u₁ + ν₂ * u₂) * (μ₁ * v₁ + μ₂ * v₂) ^ 2 ∧
      P.evalB u₁ u₂ v₁ v₂ = c₂ * (ν₁ * u₁ + ν₂ * u₂) ^ 2 * (μ₁ * v₁ + μ₂ * v₂)

@[expose] def IsExc2 (P : Pencil p) : Prop :=
  p = 2 ∧ ∃ m00 m01 m10 m11 : ZMod p, m00 * m11 - m01 * m10 ≠ 0 ∧
    ∀ u₁ u₂ v₁ v₂ : ZMod p,
      P.evalA u₁ u₂ v₁ v₂ =
        u₁ * (m00 * v₁ ^ 2 + m01 * v₂ ^ 2) + u₂ * (m10 * v₁ ^ 2 + m11 * v₂ ^ 2) ∧
      P.evalB u₁ u₂ v₁ v₂ =
        v₁ * (m00 * u₁ ^ 2 + m10 * u₂ ^ 2) + v₂ * (m01 * u₁ ^ 2 + m11 * u₂ ^ 2)

theorem evalA_swap (P : Pencil p) (u₁ u₂ v₁ v₂ : ZMod p) :
    P.swap.evalA u₁ u₂ v₁ v₂ = P.evalB v₁ v₂ u₁ u₂ := rfl

theorem evalB_swap (P : Pencil p) (u₁ u₂ v₁ v₂ : ZMod p) :
    P.swap.evalB u₁ u₂ v₁ v₂ = P.evalA v₁ v₂ u₁ u₂ := rfl

theorem isExc1_swap {P : Pencil p} (h : P.IsExc1) : P.swap.IsExc1 := by
  obtain ⟨c₁, c₂, ν₁, ν₂, μ₁, μ₂, hc1, hc2, hν, hμ, hev⟩ := h
  exact ⟨c₂, c₁, μ₁, μ₂, ν₁, ν₂, hc2, hc1, hμ, hν, fun u₁ u₂ v₁ v₂ =>
    ⟨(hev v₁ v₂ u₁ u₂).2.trans (by ring), (hev v₁ v₂ u₁ u₂).1.trans (by ring)⟩⟩

theorem isExc2_swap {P : Pencil p} (h : P.IsExc2) : P.swap.IsExc2 := by
  obtain ⟨hp2, m00, m01, m10, m11, hdet, hev⟩ := h
  exact ⟨hp2, m00, m10, m01, m11, fun h => hdet (by linear_combination h), fun u₁ u₂ v₁ v₂ =>
    ⟨(hev v₁ v₂ u₁ u₂).2, (hev v₁ v₂ u₁ u₂).1⟩⟩

private theorem eval_quad_eq_zero_iff (q₀ q₁ q₂ : ZMod p) :
    (∀ x y : ZMod p, q₀ * x ^ 2 + q₁ * (x * y) + q₂ * y ^ 2 = 0) ↔
      q₀ = 0 ∧ q₁ = 0 ∧ q₂ = 0 := by
  constructor
  · intro h
    have h0 := h 1 0; simp at h0
    have h2 := h 0 1; simp at h2
    have h1 := h 1 1; simp [h0, h2] at h1
    exact ⟨h0, h1, h2⟩
  · rintro ⟨rfl, rfl, rfl⟩ x y; ring

private theorem exists_evalA_ne_zero [Fact p.Prime] {P : Pencil p}
    (hA : P.a00 ≠ 0 ∨ P.a01 ≠ 0 ∨ P.a02 ≠ 0 ∨ P.a10 ≠ 0 ∨ P.a11 ≠ 0 ∨ P.a12 ≠ 0) :
    ∃ u₁ u₂ v₁ v₂ : ZMod p, (u₁ ≠ 0 ∨ u₂ ≠ 0) ∧ (v₁ ≠ 0 ∨ v₂ ≠ 0) ∧ P.evalA u₁ u₂ v₁ v₂ ≠ 0 := by
  by_contra h
  push Not at h
  have hrow0 : ∀ v₁ v₂ : ZMod p, P.a00 * v₁ ^ 2 + P.a01 * (v₁ * v₂) + P.a02 * v₂ ^ 2 = 0 := by
    intro v₁ v₂
    by_cases hv : v₁ ≠ 0 ∨ v₂ ≠ 0
    · simpa [evalA] using h 1 0 v₁ v₂ (Or.inl one_ne_zero) hv
    · push Not at hv; simp [hv.1, hv.2]
  have hrow1 : ∀ v₁ v₂ : ZMod p, P.a10 * v₁ ^ 2 + P.a11 * (v₁ * v₂) + P.a12 * v₂ ^ 2 = 0 := by
    intro v₁ v₂
    by_cases hv : v₁ ≠ 0 ∨ v₂ ≠ 0
    · simpa [evalA] using h 0 1 v₁ v₂ (Or.inr one_ne_zero) hv
    · push Not at hv; simp [hv.1, hv.2]
  obtain ⟨h1, h2, h3⟩ := (eval_quad_eq_zero_iff P.a00 P.a01 P.a02).mp hrow0
  obtain ⟨h4, h5, h6⟩ := (eval_quad_eq_zero_iff P.a10 P.a11 P.a12).mp hrow1
  rcases hA with ha | ha | ha | ha | ha | ha <;> exact ha ‹_›

private theorem root_implies_square_and_killA [Fact p.Prime] {P : Pencil p} (hnd : ¬ P.HasDirect1)
    {w₁ w₂ v₁ v₂ : ZMod p} (hw : w₁ ≠ 0 ∨ w₂ ≠ 0) (hv : v₁ ≠ 0 ∨ v₂ ≠ 0)
    (hB0 : P.evalB w₁ w₂ v₁ v₂ = 0) :
    P.evalA w₁ w₂ v₁ v₂ = 0 ∧
      ∃ c : ZMod p, ∀ u₁ u₂ : ZMod p, P.evalB u₁ u₂ v₁ v₂ = c * (w₂ * u₁ - w₁ * u₂) ^ 2 := by
  obtain ⟨l₂, l₁, hdet⟩ := exists_complete_sl2 w₂ w₁ (hw.symm)
  have hdet' : l₁ * w₂ - w₁ * l₂ = 1 := by linear_combination hdet
  have hnot : ¬ (P.evalA w₁ w₂ v₁ v₂ ≠ 0 ∨ P.polarB l₁ l₂ w₁ w₂ v₁ v₂ ≠ 0) := fun hor =>
    hnd ⟨l₁, l₂, w₁, w₂, v₁, v₂, hdet', hv, hB0, hor⟩
  push Not at hnot
  refine ⟨hnot.1, P.evalB l₁ l₂ v₁ v₂, fun u₁ u₂ => ?_⟩
  have hq := binary_quad_root_or_square
    (v₁ * P.b00 + v₂ * P.b10) (v₁ * P.b01 + v₂ * P.b11) (v₁ * P.b02 + v₂ * P.b12)
    l₁ l₂ w₁ w₂ hdet'
    (by unfold evalB at hB0; linear_combination hB0)
    (by
      have hp : P.polarB l₁ l₂ w₁ w₂ v₁ v₂ =
          2 * (v₁ * P.b00 + v₂ * P.b10) * (l₁ * w₁) +
          (v₁ * P.b01 + v₂ * P.b11) * (l₁ * w₂ + l₂ * w₁) +
          2 * (v₁ * P.b02 + v₂ * P.b12) * (l₂ * w₂) := by unfold polarB evalB; ring
      linear_combination -hp + hnot.2)
    u₁ u₂
  have hl : (v₁ * P.b00 + v₂ * P.b10) * l₁ ^ 2 + (v₁ * P.b01 + v₂ * P.b11) * (l₁ * l₂) +
      (v₁ * P.b02 + v₂ * P.b12) * l₂ ^ 2 = P.evalB l₁ l₂ v₁ v₂ := by unfold evalB; ring
  have hu : (v₁ * P.b00 + v₂ * P.b10) * u₁ ^ 2 + (v₁ * P.b01 + v₂ * P.b11) * (u₁ * u₂) +
      (v₁ * P.b02 + v₂ * P.b12) * u₂ ^ 2 = P.evalB u₁ u₂ v₁ v₂ := by unfold evalB; ring
  rw [← hu, ← hl]; exact hq

/-- **Complete classification of nonzero binary `(1, 2) / (2, 1)` pencils over `ZMod p` (all
primes, including `p = 2`).** -/
theorem classify [Fact p.Prime] (P : Pencil p) (hnz : P.Nonzero) :
    P.HasDirect1 ∨ P.HasDirect2 ∨ P.IsExc1 ∨ P.IsExc2 := by
  by_cases hd1 : P.HasDirect1
  · exact Or.inl hd1
  by_cases hd2 : P.HasDirect2
  · exact Or.inr (Or.inl hd2)
  right; right
  have hp : p.Prime := Fact.out
  -- Both `A` and `B` must be nonzero; otherwise the other side gives a direct witness.
  have hBnz : P.b00 ≠ 0 ∨ P.b01 ≠ 0 ∨ P.b02 ≠ 0 ∨ P.b10 ≠ 0 ∨ P.b11 ≠ 0 ∨ P.b12 ≠ 0 := by
    by_contra hB0
    push Not at hB0
    have hAnz : P.a00 ≠ 0 ∨ P.a01 ≠ 0 ∨ P.a02 ≠ 0 ∨ P.a10 ≠ 0 ∨ P.a11 ≠ 0 ∨ P.a12 ≠ 0 := by
      rcases hnz with h | h | h | h | h | h | h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      all_goals simp_all
    obtain ⟨w₁, w₂, v₁, v₂, hw, hv, hA⟩ := exists_evalA_ne_zero hAnz
    obtain ⟨l₂, l₁, hdet⟩ := exists_complete_sl2 w₂ w₁ hw.symm
    exact hd1 ⟨l₁, l₂, w₁, w₂, v₁, v₂, by linear_combination hdet, hv,
      by simp [evalB, hB0], Or.inl hA⟩
  have hAnz : P.a00 ≠ 0 ∨ P.a01 ≠ 0 ∨ P.a02 ≠ 0 ∨ P.a10 ≠ 0 ∨ P.a11 ≠ 0 ∨ P.a12 ≠ 0 := by
    by_contra hA0
    push Not at hA0
    obtain ⟨v₁, v₂, u₁, u₂, hv, hu, hB⟩ := exists_evalA_ne_zero (P := P.swap) (by
      simpa [swap] using hBnz)
    obtain ⟨l₂, l₁, hdet⟩ := exists_complete_sl2 v₂ v₁ hv.symm
    exact hd2 ⟨l₁, l₂, v₁, v₂, u₁, u₂, by linear_combination hdet, hu,
      by simp [evalB, swap, hA0], Or.inl hB⟩
  -- Helper: if `B` has rank 1 (`∃ v₀ ≠ 0, ∀ u, evalB u v₀ = 0`), then `P.IsExc1`.
  have hrank1 : ∀ (R : Pencil p), ¬ R.HasDirect1 → ¬ R.HasDirect2 →
      (R.a00 ≠ 0 ∨ R.a01 ≠ 0 ∨ R.a02 ≠ 0 ∨ R.a10 ≠ 0 ∨ R.a11 ≠ 0 ∨ R.a12 ≠ 0) →
      (R.b00 ≠ 0 ∨ R.b01 ≠ 0 ∨ R.b02 ≠ 0 ∨ R.b10 ≠ 0 ∨ R.b11 ≠ 0 ∨ R.b12 ≠ 0) →
      (∃ v₀₁ v₀₂ : ZMod p, (v₀₁ ≠ 0 ∨ v₀₂ ≠ 0) ∧ ∀ u₁ u₂, R.evalB u₁ u₂ v₀₁ v₀₂ = 0) →
      R.IsExc1 := by
    intro R hR1 hR2 hRA hRB ⟨v₀₁, v₀₂, hv₀, hBv₀⟩
    -- Every `u ≠ 0` has `R.evalA u v₀ = 0`, so `R.swap.evalB v₀ u = 0`.
    have hAv₀ : ∀ u₁ u₂ : ZMod p, R.evalA u₁ u₂ v₀₁ v₀₂ = 0 := fun u₁ u₂ => by
      by_cases hu : u₁ ≠ 0 ∨ u₂ ≠ 0
      · exact (root_implies_square_and_killA hR1 hu hv₀ (hBv₀ u₁ u₂)).1
      · push Not at hu; simp [evalA, hu.1, hu.2]
    -- Hence `R.evalA (1, 0) v = d₁ * μ(v)²` and `R.evalA (0, 1) v = d₂ * μ(v)²`
    -- where `μ(v) = v₀₂ v₁ - v₀₁ v₂`.
    have hA10 := (root_implies_square_and_killA (P := R.swap) hR2 hv₀ (Or.inl one_ne_zero)
      (hAv₀ 1 0)).2
    have hA01 := (root_implies_square_and_killA (P := R.swap) hR2 hv₀ (Or.inr one_ne_zero)
      (hAv₀ 0 1)).2
    obtain ⟨d₁, hd₁⟩ := hA10
    obtain ⟨d₂, hd₂⟩ := hA01
    have hAform : ∀ u₁ u₂ v₁ v₂ : ZMod p,
        R.evalA u₁ u₂ v₁ v₂ = (d₁ * u₁ + d₂ * u₂) * (v₀₂ * v₁ - v₀₁ * v₂) ^ 2 :=
      fun u₁ u₂ v₁ v₂ => by
      have hlin : R.evalA u₁ u₂ v₁ v₂ = u₁ * R.evalA 1 0 v₁ v₂ + u₂ * R.evalA 0 1 v₁ v₂ := by
        unfold evalA; ring
      rw [hlin]
      have h1 : R.evalA 1 0 v₁ v₂ = R.swap.evalB v₁ v₂ 1 0 := rfl
      have h2 : R.evalA 0 1 v₁ v₂ = R.swap.evalB v₁ v₂ 0 1 := rfl
      rw [h1, h2, hd₁ v₁ v₂, hd₂ v₁ v₂]; ring
    have hd_nz : d₁ ≠ 0 ∨ d₂ ≠ 0 := by
      by_contra h0; push Not at h0
      obtain ⟨u₁, u₂, v₁, v₂, _, _, hne⟩ := exists_evalA_ne_zero hRA
      exact hne (by rw [hAform, h0.1, h0.2]; ring)
    -- `u₀ := (d₂, -d₁) ≠ 0` kills `R.evalA u₀ v` for all `v`, so `R.evalB u₀ v = 0` for all `v`.
    have hu₀ : d₂ ≠ 0 ∨ -d₁ ≠ 0 := by
      rcases hd_nz with h | h
      · exact Or.inr (neg_ne_zero.mpr h)
      · exact Or.inl h
    have hBu₀ : ∀ v₁ v₂ : ZMod p, R.evalB d₂ (-d₁) v₁ v₂ = 0 := fun v₁ v₂ => by
      by_cases hv : v₁ ≠ 0 ∨ v₂ ≠ 0
      · exact (root_implies_square_and_killA (P := R.swap) hR2 hv hu₀
          (by change R.evalA d₂ (-d₁) v₁ v₂ = 0; rw [hAform]; ring)).1
      · push Not at hv; simp [evalB, hv.1, hv.2]
    obtain ⟨e₁, he₁⟩ := (root_implies_square_and_killA hR1 hu₀ (Or.inl one_ne_zero) (hBu₀ 1 0)).2
    obtain ⟨e₂, he₂⟩ := (root_implies_square_and_killA hR1 hu₀ (Or.inr one_ne_zero) (hBu₀ 0 1)).2
    have hBform : ∀ u₁ u₂ v₁ v₂ : ZMod p,
        R.evalB u₁ u₂ v₁ v₂ = (e₁ * v₁ + e₂ * v₂) * ((-d₁) * u₁ - d₂ * u₂) ^ 2 :=
      fun u₁ u₂ v₁ v₂ => by
      have hlin : R.evalB u₁ u₂ v₁ v₂ = v₁ * R.evalB u₁ u₂ 1 0 + v₂ * R.evalB u₁ u₂ 0 1 := by
        unfold evalB; ring
      rw [hlin, he₁ u₁ u₂, he₂ u₁ u₂]; ring
    have he_nz : e₁ ≠ 0 ∨ e₂ ≠ 0 := by
      by_contra h0; push Not at h0
      obtain ⟨v₁, v₂, u₁, u₂, _, _, hne⟩ := exists_evalA_ne_zero (P := R.swap) (by
        simpa [swap] using hRB)
      exact hne (by change R.evalB u₁ u₂ v₁ v₂ = 0; rw [hBform, h0.1, h0.2]; ring)
    -- `R.evalB u v₀ = 0` for all `u` forces `e₁ v₀₁ + e₂ v₀₂ = 0`, so `(e₁, e₂) = c₂ (v₀₂, -v₀₁)`.
    have hcol : e₁ * v₀₁ + e₂ * v₀₂ = 0 := by
      -- Pick `u` with `(-d₁) u₁ - d₂ u₂ ≠ 0`.
      obtain ⟨u₁, u₂, hdu⟩ : ∃ u₁ u₂ : ZMod p, (-d₁) * u₁ - d₂ * u₂ ≠ 0 := by
        rcases hd_nz with h | h
        · exact ⟨1, 0, by simp [h]⟩
        · exact ⟨0, 1, by simp [h]⟩
      have h3 := hBv₀ u₁ u₂
      rw [hBform] at h3
      exact (mul_eq_zero.mp h3).resolve_right (pow_ne_zero 2 hdu)
    have hprop : ∃ c₂ : ZMod p, c₂ ≠ 0 ∧ e₁ = c₂ * v₀₂ ∧ e₂ = c₂ * (-v₀₁) := by
      by_cases hv1 : v₀₁ ≠ 0
      · refine ⟨-e₂ * v₀₁⁻¹, ?_, ?_, ?_⟩
        · intro h0
          have he2 : e₂ = 0 := by
            have := congrArg (· * v₀₁) h0
            rw [zero_mul, mul_assoc, inv_mul_cancel₀ hv1, mul_one, neg_eq_zero] at this
            exact this
          rw [he2, zero_mul, add_zero] at hcol
          have he1 : e₁ = 0 := (mul_eq_zero.mp hcol).resolve_right hv1
          rcases he_nz with h | h <;> exact h ‹_›
        · apply mul_right_cancel₀ hv1
          calc e₁ * v₀₁ = -e₂ * v₀₂ := by linear_combination hcol
            _ = -e₂ * v₀₁⁻¹ * v₀₂ * v₀₁ := by
                rw [mul_right_comm (-e₂ * v₀₁⁻¹), mul_assoc (-e₂), inv_mul_cancel₀ hv1, mul_one]
        · calc e₂ = e₂ * v₀₁⁻¹ * v₀₁ := by rw [mul_assoc, inv_mul_cancel₀ hv1, mul_one]
            _ = -e₂ * v₀₁⁻¹ * -v₀₁ := by ring
      · push Not at hv1
        have hv2 : v₀₂ ≠ 0 := hv₀.resolve_left (by simp [hv1])
        rw [hv1, mul_zero, zero_add] at hcol
        have he2 : e₂ = 0 := (mul_eq_zero.mp hcol).resolve_right hv2
        have he1 : e₁ ≠ 0 := he_nz.resolve_right (by simp [he2])
        refine ⟨e₁ * v₀₂⁻¹, mul_ne_zero he1 (inv_ne_zero hv2), ?_, by simp [hv1, he2]⟩
        rw [mul_assoc, inv_mul_cancel₀ hv2, mul_one]
    obtain ⟨c₂, hc₂, rfl, rfl⟩ := hprop
    refine ⟨1, c₂, d₁, d₂, v₀₂, -v₀₁, one_ne_zero, hc₂, hd_nz, ?_, fun u₁ u₂ v₁ v₂ => ⟨?_, ?_⟩⟩
    · rcases hv₀ with h | h
      · exact Or.inr (neg_ne_zero.mpr h)
      · exact Or.inl h
    · rw [hAform]; ring
    · rw [hBform]; ring
  -- Helper: if `B` has rank 2 (no `v₀ ≠ 0` kills `evalB · v₀`), then `p = 2` and `B` is
  -- pure-square.
  have hrank2 : ∀ (R : Pencil p), ¬ R.HasDirect1 →
      (∀ v₀₁ v₀₂ : ZMod p, (v₀₁ ≠ 0 ∨ v₀₂ ≠ 0) → ∃ u₁ u₂, R.evalB u₁ u₂ v₀₁ v₀₂ ≠ 0) →
      p = 2 ∧ R.b01 = 0 ∧ R.b11 = 0 ∧ R.b00 * R.b12 - R.b02 * R.b10 ≠ 0 := by
    intro R hR1 hfull
    -- For each `w ≠ 0`, `v_w := (-Q₂(w), Q₁(w))` is nonzero and satisfies `evalB w v_w = 0`,
    -- hence `evalB u v_w = c_w * (w₂ u₁ - w₁ u₂)²` with `c_w ≠ 0`.
    have hpt : ∀ w₁ w₂ : ZMod p, (w₁ ≠ 0 ∨ w₂ ≠ 0) →
        ∃ v₁ v₂ c : ZMod p, c ≠ 0 ∧
          ∀ u₁ u₂ : ZMod p, R.evalB u₁ u₂ v₁ v₂ = c * (w₂ * u₁ - w₁ * u₂) ^ 2 := by
      intro w₁ w₂ hw
      let v₁ : ZMod p := -R.evalB w₁ w₂ 0 1
      let v₂ : ZMod p := R.evalB w₁ w₂ 1 0
      have hv_nz : v₁ ≠ 0 ∨ v₂ ≠ 0 := by
        by_contra h0; push Not at h0
        have hq2 : R.evalB w₁ w₂ 0 1 = 0 := by simpa [v₁] using h0.1
        have hq1 : R.evalB w₁ w₂ 1 0 = 0 := h0.2
        obtain ⟨c₁, hc₁⟩ := (root_implies_square_and_killA hR1 hw (Or.inl one_ne_zero) hq1).2
        obtain ⟨c₂, hc₂⟩ := (root_implies_square_and_killA hR1 hw (Or.inr one_ne_zero) hq2).2
        obtain ⟨t₁, t₂, ht, hlin⟩ := exists_nonzero_root_lin c₁ c₂
        obtain ⟨u₁, u₂, hne⟩ := hfull t₁ t₂ ht
        apply hne
        have hev : R.evalB u₁ u₂ t₁ t₂ = t₁ * R.evalB u₁ u₂ 1 0 + t₂ * R.evalB u₁ u₂ 0 1 := by
          unfold evalB; ring
        rw [hev, hc₁ u₁ u₂, hc₂ u₁ u₂]
        linear_combination (w₂ * u₁ - w₁ * u₂) ^ 2 * hlin
      have hroot : R.evalB w₁ w₂ v₁ v₂ = 0 := by
        have hev : R.evalB w₁ w₂ v₁ v₂ = v₁ * R.evalB w₁ w₂ 1 0 + v₂ * R.evalB w₁ w₂ 0 1 := by
          unfold evalB; ring
        rw [hev]; dsimp only [v₁, v₂]; ring
      obtain ⟨c, hc⟩ := (root_implies_square_and_killA hR1 hw hv_nz hroot).2
      have hcnz : c ≠ 0 := by
        intro hc0
        obtain ⟨u₁, u₂, hne⟩ := hfull v₁ v₂ hv_nz
        exact hne (by rw [hc u₁ u₂, hc0, zero_mul])
      exact ⟨v₁, v₂, c, hcnz, hc⟩
    obtain ⟨va1, va2, ca, hca, hQa⟩ := hpt 1 0 (Or.inl one_ne_zero)
    obtain ⟨vb1, vb2, cb, hcb, hQb⟩ := hpt 0 1 (Or.inr one_ne_zero)
    obtain ⟨vc1, vc2, cc, hcc, hQc⟩ := hpt 1 1 (Or.inl one_ne_zero)
    have hcoeff : ∀ (v₁ v₂ q₀ q₁ q₂ : ZMod p),
        (∀ u₁ u₂ : ZMod p, R.evalB u₁ u₂ v₁ v₂ = q₀ * u₁ ^ 2 + q₁ * (u₁ * u₂) + q₂ * u₂ ^ 2) →
        v₁ * R.b00 + v₂ * R.b10 = q₀ ∧ v₁ * R.b01 + v₂ * R.b11 = q₁ ∧
        v₁ * R.b02 + v₂ * R.b12 = q₂ := by
      intro v₁ v₂ q₀ q₁ q₂ h
      have h0 := (eval_quad_eq_zero_iff (v₁ * R.b00 + v₂ * R.b10 - q₀)
        (v₁ * R.b01 + v₂ * R.b11 - q₁) (v₁ * R.b02 + v₂ * R.b12 - q₂)).mp fun u₁ u₂ => by
          have hu := h u₁ u₂; unfold evalB at hu; linear_combination hu
      exact ⟨sub_eq_zero.mp h0.1, sub_eq_zero.mp h0.2.1, sub_eq_zero.mp h0.2.2⟩
    have ha := hcoeff va1 va2 0 0 ca (fun u₁ u₂ => by rw [hQa]; ring)
    have hb := hcoeff vb1 vb2 cb 0 0 (fun u₁ u₂ => by rw [hQb]; ring)
    have hc := hcoeff vc1 vc2 cc (-2 * cc) cc (fun u₁ u₂ => by rw [hQc]; ring)
    have hdet_ab : va1 * vb2 - va2 * vb1 ≠ 0 := by
      intro h0
      have hprod : (va1 * vb2 - va2 * vb1) * (R.b00 * R.b12 - R.b02 * R.b10) =
          (va1 * R.b00 + va2 * R.b10) * (vb1 * R.b02 + vb2 * R.b12) -
          (va1 * R.b02 + va2 * R.b12) * (vb1 * R.b00 + vb2 * R.b10) := by ring
      rw [h0, zero_mul, ha.1, ha.2.2, hb.1, hb.2.2] at hprod
      have : ca * cb = 0 := by linear_combination hprod
      exact mul_ne_zero hca hcb this
    have hb01 : R.b01 = 0 := by
      have h1 : (va1 * vb2 - va2 * vb1) * R.b01 =
          vb2 * (va1 * R.b01 + va2 * R.b11) - va2 * (vb1 * R.b01 + vb2 * R.b11) := by ring
      rw [ha.2.1, hb.2.1] at h1
      exact (mul_eq_zero.mp (by linear_combination h1)).resolve_left hdet_ab
    have hb11 : R.b11 = 0 := by
      have h1 : (va1 * vb2 - va2 * vb1) * R.b11 =
          va1 * (vb1 * R.b01 + vb2 * R.b11) - vb1 * (va1 * R.b01 + va2 * R.b11) := by ring
      rw [ha.2.1, hb.2.1] at h1
      exact (mul_eq_zero.mp (by linear_combination h1)).resolve_left hdet_ab
    have h2cc : (2 : ZMod p) * cc = 0 := by
      have h := hc.2.1; rw [hb01, hb11] at h; linear_combination h
    have h2zero : (2 : ZMod p) = 0 := (mul_eq_zero.mp h2cc).resolve_right hcc
    have hp2 : p = 2 := by
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2zero)
      have hle := Nat.le_of_dvd (by norm_num) hd
      have hge := hp.two_le
      omega
    have hdetB : R.b00 * R.b12 - R.b02 * R.b10 ≠ 0 := by
      intro h0
      have hprod : (va1 * vb2 - va2 * vb1) * (R.b00 * R.b12 - R.b02 * R.b10) =
          (va1 * R.b00 + va2 * R.b10) * (vb1 * R.b02 + vb2 * R.b12) -
          (va1 * R.b02 + va2 * R.b12) * (vb1 * R.b00 + vb2 * R.b10) := by ring
      rw [h0, mul_zero, ha.1, ha.2.2, hb.1, hb.2.2] at hprod
      exact mul_ne_zero hca hcb (by linear_combination hprod)
    exact ⟨hp2, hb01, hb11, hdetB⟩
  by_cases hB1 : ∃ v₀₁ v₀₂ : ZMod p, (v₀₁ ≠ 0 ∨ v₀₂ ≠ 0) ∧ ∀ u₁ u₂, P.evalB u₁ u₂ v₀₁ v₀₂ = 0
  · exact Or.inl (hrank1 P hd1 hd2 hAnz hBnz hB1)
  by_cases hA1 : ∃ u₀₁ u₀₂ : ZMod p, (u₀₁ ≠ 0 ∨ u₀₂ ≠ 0) ∧
      ∀ v₁ v₂, P.swap.evalB v₁ v₂ u₀₁ u₀₂ = 0
  · have hswap_exc : P.swap.IsExc1 :=
      hrank1 P.swap hd2 hd1 (by simpa [swap] using hBnz) (by simpa [swap] using hAnz) hA1
    exact Or.inl (isExc1_swap hswap_exc)
  push Not at hB1 hA1
  obtain ⟨hp2, hb01, hb11, hdetB⟩ := hrank2 P hd1 hB1
  obtain ⟨_, ha01, ha11, hdetA⟩ := hrank2 P.swap hd2 hA1
  right
  -- Over `ZMod 2`, both `A` and `B` are invertible pure-square forms; check `M = N`.
  have ha01' : P.a01 = 0 := ha01
  have ha11' : P.a11 = 0 := ha11
  have hdetA' : P.a00 * P.a12 - P.a02 * P.a10 ≠ 0 := hdetA
  have hkill : ∀ w₁ w₂ v₁ v₂ : ZMod p, (w₁ ≠ 0 ∨ w₂ ≠ 0) → (v₁ ≠ 0 ∨ v₂ ≠ 0) →
      P.evalB w₁ w₂ v₁ v₂ = 0 → P.evalA w₁ w₂ v₁ v₂ = 0 := fun w₁ w₂ v₁ v₂ hw hv h0 =>
    (root_implies_square_and_killA hd1 hw hv h0).1
  have hsq : ∀ x : ZMod p, x ^ 2 = x := by
    subst hp2; intro x; fin_cases x <;> rfl
  have hcol0 : P.a00 = P.b00 ∧ P.a10 = P.b02 := by
    have hbnz0 : P.b02 ≠ 0 ∨ P.b00 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hdetB (by simp [h0.1, h0.2])
    have hanz0 : P.a00 ≠ 0 ∨ P.a10 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hdetA' (by simp [h0.1, h0.2])
    have hB0 : P.evalB P.b02 P.b00 1 0 = 0 := by
      have h2 : ∀ x : ZMod p, x + x = 0 := by subst hp2; intro x; fin_cases x <;> rfl
      have : P.evalB P.b02 P.b00 1 0 = P.b00 * P.b02 + P.b00 * P.b02 := by
        unfold evalB; rw [hb01, hsq, hsq]; ring
      rw [this, h2]
    have hA0 := hkill P.b02 P.b00 1 0 hbnz0 (Or.inl one_ne_zero) hB0
    unfold evalA at hA0
    have hlin : P.b02 * P.a00 + P.b00 * P.a10 = 0 := by linear_combination hA0
    subst hp2; exact zmod2_col_eq P.a00 P.a10 P.b00 P.b02 hbnz0 hanz0 hlin
  have hcol1 : P.a02 = P.b10 ∧ P.a12 = P.b12 := by
    have hbnz1 : P.b12 ≠ 0 ∨ P.b10 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hdetB (by simp [h0.1, h0.2])
    have hanz1 : P.a02 ≠ 0 ∨ P.a12 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hdetA' (by simp [h0.1, h0.2])
    have hB0 : P.evalB P.b12 P.b10 0 1 = 0 := by
      have h2 : ∀ x : ZMod p, x + x = 0 := by subst hp2; intro x; fin_cases x <;> rfl
      have : P.evalB P.b12 P.b10 0 1 = P.b10 * P.b12 + P.b10 * P.b12 := by
        unfold evalB; rw [hb11, hsq, hsq]; ring
      rw [this, h2]
    have hA0 := hkill P.b12 P.b10 0 1 hbnz1 (Or.inr one_ne_zero) hB0
    unfold evalA at hA0
    have hlin : P.b12 * P.a02 + P.b10 * P.a12 = 0 := by linear_combination hA0
    subst hp2; exact zmod2_col_eq P.a02 P.a12 P.b10 P.b12 hbnz1 hanz1 hlin
  refine ⟨hp2, P.a00, P.a02, P.a10, P.a12, hdetA', fun u₁ u₂ v₁ v₂ => ⟨?_, ?_⟩⟩
  · unfold evalA; rw [ha01', ha11']; ring
  · unfold evalB; rw [hb01, hb11, hcol0.1, hcol0.2, hcol1.1, hcol1.2]; ring

theorem evalA_eq_zero_of_not_nonzero {P : Pencil p} (h : ¬ P.Nonzero)
    (u₁ u₂ v₁ v₂ : ZMod p) : P.evalA u₁ u₂ v₁ v₂ = 0 := by
  unfold Nonzero at h; push Not at h; unfold evalA
  rcases h with ⟨h1, h2, h3, h4, h5, h6, _⟩; simp [h1, h2, h3, h4, h5, h6]

theorem evalB_eq_zero_of_not_nonzero {P : Pencil p} (h : ¬ P.Nonzero)
    (u₁ u₂ v₁ v₂ : ZMod p) : P.evalB u₁ u₂ v₁ v₂ = 0 := by
  unfold Nonzero at h; push Not at h; unfold evalB
  rcases h with ⟨_, _, _, _, _, _, h1, h2, h3, h4, h5, h6⟩; simp [h1, h2, h3, h4, h5, h6]

theorem not_nonzero_swap {P : Pencil p} (h : ¬ P.Nonzero) : ¬ P.swap.Nonzero := by
  unfold Nonzero at h ⊢; push Not at h ⊢
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  exact ⟨h7, h8, h9, h10, h11, h12, h1, h2, h3, h4, h5, h6⟩

end Pencil

end PencilClass

/-! ### 3. Symplectic shear escape on an orbit-minimal word -/

section ShearEscape

variable {p t m q : ℕ} {V : Type*} [CommGroup V]

/-- Extract the binary `(1, 2) / (2, 1)` pencil on two distinct paired blocks `(i, j)`. -/
noncomputable def pencilOf (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (hq : 2 * q ≤ m)
    (c : Fin m → Fin m → Fin m → ℤ) (a : ℕ) (i j : Fin q) : Pencil p where
  a00 := norm2Coeff T a (d2Coeff c (pairU hq i) (pairU hq j) (pairU hq j))
  a01 := norm2Coeff T a (d2Mix hq c (pairU hq i) j)
  a02 := norm2Coeff T a (d2Coeff c (pairU hq i) (pairV hq j) (pairV hq j))
  a10 := norm2Coeff T a (d2Coeff c (pairV hq i) (pairU hq j) (pairU hq j))
  a11 := norm2Coeff T a (d2Mix hq c (pairV hq i) j)
  a12 := norm2Coeff T a (d2Coeff c (pairV hq i) (pairV hq j) (pairV hq j))
  b00 := norm2Coeff T a (d2Coeff c (pairU hq j) (pairU hq i) (pairU hq i))
  b01 := norm2Coeff T a (d2Mix hq c (pairU hq j) i)
  b02 := norm2Coeff T a (d2Coeff c (pairU hq j) (pairV hq i) (pairV hq i))
  b10 := norm2Coeff T a (d2Coeff c (pairV hq j) (pairU hq i) (pairU hq i))
  b11 := norm2Coeff T a (d2Mix hq c (pairV hq j) i)
  b12 := norm2Coeff T a (d2Coeff c (pairV hq j) (pairV hq i) (pairV hq i))

theorem pencilOf_evalA (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (hq : 2 * q ≤ m)
    (c : Fin m → Fin m → Fin m → ℤ) (a : ℕ) (i j : Fin q) (u₁ u₂ v₁ v₂ : ZMod p) :
    (pencilOf T hq c a i j).evalA u₁ u₂ v₁ v₂ = pairFormA T hq c a i j u₁ u₂ v₁ v₂ := by
  unfold Pencil.evalA pencilOf pairFormA quadBlk; ring

theorem pencilOf_evalB (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (hq : 2 * q ≤ m)
    (c : Fin m → Fin m → Fin m → ℤ) (a : ℕ) (i j : Fin q) (u₁ u₂ v₁ v₂ : ZMod p) :
    (pencilOf T hq c a i j).evalB u₁ u₂ v₁ v₂ = pairFormA T hq c a j i v₁ v₂ u₁ u₂ := by
  unfold Pencil.evalB pencilOf pairFormA quadBlk; ring

theorem pencilOf_swap (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (hq : 2 * q ≤ m)
    (c : Fin m → Fin m → Fin m → ℤ) (a : ℕ) (i j : Fin q) :
    (pencilOf T hq c a i j).swap = pencilOf T hq c a j i := by
  unfold Pencil.swap pencilOf; rfl

/-- Evaluating `c0Eval` on a proportional vector supported only on two paired blocks `(i, j)`. -/
theorem c0Eval_propVec_two_pairs [Fact p.Prime] (ht : 1 ≤ t)
    {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0) {hq : 2 * q ≤ m}
    {c : Fin m → Fin m → Fin m → ℤ} {a : ℕ} (ha : a < t) (hdiv : PropDivisible T hq c a)
    {i j : Fin q} (hij : i ≠ j) (Xi Xj : V) (l₁ l₂ : Fin q → ℤ) :
    let X : Fin q → V := fun k => if k = i then Xi else if k = j then Xj else 1
    c0Eval T hq c a (propVec hq X l₁ l₂ (fun _ => 1)) =
      (pencilOf T hq c a i j).evalA (l₁ i : ZMod p) (l₂ i : ZMod p)
          (l₁ j : ZMod p) (l₂ j : ZMod p) * r0Map T Xi Xj +
      (pencilOf T hq c a i j).evalB (l₁ i : ZMod p) (l₂ i : ZMod p)
          (l₁ j : ZMod p) (l₂ j : ZMod p) * r0Map T Xj Xi := by
  intro X
  rw [c0Eval_propVec ht hself hjac hnontriv ha hdiv]
  have h1 : (∑ k₁ : Fin q, ∑ k₂ : Fin q, if k₁ ≠ k₂ then
      pairFormA T hq c a k₁ k₂ (l₁ k₁ : ZMod p) (l₂ k₁ : ZMod p)
        (l₁ k₂ : ZMod p) (l₂ k₂ : ZMod p) * r0Map T (X k₁) (X k₂) else 0) =
      pairFormA T hq c a i j (l₁ i : ZMod p) (l₂ i : ZMod p) (l₁ j : ZMod p) (l₂ j : ZMod p) *
        r0Map T Xi Xj +
      pairFormA T hq c a j i (l₁ j : ZMod p) (l₂ j : ZMod p) (l₁ i : ZMod p) (l₂ i : ZMod p) *
        r0Map T Xj Xi := by
    rw [Finset.sum_eq_add i j hij]
    · congr 1
      · rw [Finset.sum_eq_single j]
        · rw [ite_eq_left hij]; simp [X, hij.symm]
        · intro k₂ _ hk2
          by_cases hne : i ≠ k₂
          · rw [ite_eq_left hne]
            have hk1 : k₂ ≠ i := hne.symm
            simp [X, hk1, hk2, r0Map_one_right]
          · rw [ite_eq_right hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_single i]
        · rw [ite_eq_left hij.symm]; simp [X, hij.symm]
        · intro k₂ _ hk2
          by_cases hne : j ≠ k₂
          · rw [ite_eq_left hne]
            have hk1 : k₂ ≠ j := hne.symm
            simp [X, hk1, hk2, r0Map_one_right]
          · rw [ite_eq_right hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    · intro k₁ _ hk1
      exact Finset.sum_eq_zero fun k₂ _ => by
        by_cases hne : k₁ ≠ k₂
        · rw [ite_eq_left hne]; simp [X, hk1.1, hk1.2, r0Map_one_left]
        · rw [ite_eq_right hne]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (∑ k : Fin q, ∑ s : Fin (m - 2 * q),
      ((l₁ k : ZMod p) * norm2Coeff T a (d2Coeff c (pairU hq k) (spareIdx hq s) (spareIdx hq s)) +
       (l₂ k : ZMod p) * norm2Coeff T a (d2Coeff c (pairV hq k) (spareIdx hq s) (spareIdx hq s))) *
        r0Map T (X k) 1) = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by rw [r0Map_one_right, mul_zero]
  have h3 : (∑ s : Fin (m - 2 * q), ∑ k : Fin q,
      quadBlk T hq c a (spareIdx hq s) k (l₁ k : ZMod p) (l₂ k : ZMod p) *
        r0Map T 1 (X k)) = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by rw [r0Map_one_left, mul_zero]
  have h4 : (∑ r : Fin (m - 2 * q), ∑ s : Fin (m - 2 * q), if r ≠ s then
      norm2Coeff T a (d2Coeff c (spareIdx hq r) (spareIdx hq s) (spareIdx hq s)) *
        r0Map T 1 1 else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      split_ifs <;> simp [r0Map_one_left]
  have h5 : (∑ x : Fin m, ∑ y : Fin m, ∑ z' : Fin m,
      if blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z' then
        norm3Map T c a x y z' (propVec hq X l₁ l₂ (fun _ => 1) x)
          (propVec hq X l₁ l₂ (fun _ => 1) y) (propVec hq X l₁ l₂ (fun _ => 1) z') else 0) = 0 := by
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
      Finset.sum_eq_zero fun z' _ => ?_
    by_cases hord : blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z'
    · rw [ite_eq_left hord]
      -- At least one of the 3 distinct blocks is not `pairBlk i` or `pairBlk j`, so `propVec = 1`.
      have hw1 : ∀ r : Fin m, blockOf hq r ≠ pairBlk hq i → blockOf hq r ≠ pairBlk hq j →
          propVec hq X l₁ l₂ (fun _ => 1) r = 1 := fun r hri hrj => by
        unfold propVec
        by_cases hr : r.val < 2 * q
        · rw [dite_eq_left hr]
          let k : Fin q := ⟨r.val / 2, by omega⟩
          have hblk : blockOf hq r = pairBlk hq k := by
            unfold blockOf pairBlk; rw [dite_eq_left hr]
          have hki : k ≠ i := fun h => hri (hblk.trans (congrArg _ h))
          have hkj : k ≠ j := fun h => hrj (hblk.trans (congrArg _ h))
          have hXk : X k = 1 := by simp [X, hki, hkj]
          dsimp only [k] at hXk
          split_ifs <;> simp [hXk]
        · rw [dite_eq_right hr]
      have hne1 : blockOf hq x ≠ blockOf hq y := ne_of_lt hord.1
      have hne2 : blockOf hq x ≠ blockOf hq z' := ne_of_lt (lt_trans hord.1 hord.2)
      have hne3 : blockOf hq y ≠ blockOf hq z' := ne_of_lt hord.2
      have h3ne : (blockOf hq x ≠ pairBlk hq i ∧ blockOf hq x ≠ pairBlk hq j) ∨
          (blockOf hq y ≠ pairBlk hq i ∧ blockOf hq y ≠ pairBlk hq j) ∨
          (blockOf hq z' ≠ pairBlk hq i ∧ blockOf hq z' ≠ pairBlk hq j) := by
        by_contra h; push Not at h
        have hx := h.1; have hy := h.2.1; have hz := h.2.2
        by_cases hxi : blockOf hq x = pairBlk hq i
        · have hyj : blockOf hq y = pairBlk hq j := hy (fun h => hne1 (hxi.trans h.symm))
          have hzj : blockOf hq z' = pairBlk hq j := hz (fun h => hne2 (hxi.trans h.symm))
          exact hne3 (hyj.trans hzj.symm)
        · have hxj : blockOf hq x = pairBlk hq j := hx hxi
          have hyi : blockOf hq y = pairBlk hq i := by
            by_contra hyi'; exact hne1 (hxj.trans (hy hyi').symm)
          have hzi : blockOf hq z' = pairBlk hq i := by
            by_contra hzi'; exact hne2 (hxj.trans (hz hzi').symm)
          exact hne3 (hyi.trans hzi.symm)
      rcases h3ne with ⟨hx1, hx2⟩ | ⟨hy1, hy2⟩ | ⟨hz1, hz2⟩
      · rw [hw1 x hx1 hx2]; unfold norm3Map
        rw [tAdd_one_left, tAdd_one_right, mul_zero, mul_zero, add_zero, divP_zero]
      · rw [hw1 y hy1 hy2]; unfold norm3Map
        rw [tAdd_one_mid, tAdd_one_left, mul_zero, mul_zero, add_zero, divP_zero]
      · rw [hw1 z' hz1 hz2]; unfold norm3Map
        rw [tAdd_one_right, tAdd_one_mid, mul_zero, mul_zero, add_zero, divP_zero]
    · rw [ite_eq_right hord]
  rw [h1, h2, h3, h4, h5, pencilOf_evalA, pencilOf_evalB]
  ring

/-- **Symplectic shear escape:** on an orbit-minimal word `c` (`a = minOrbitPropVal < t`), if
two distinct paired blocks `(i, j)` have `pencilOf c a i j` in Exceptional Form 1 or 2, then
one `SL₂` rotation followed by one `SympStep.shear` produces a moved word `c_sh` still at
`propVal = a` whose pencil on `(i', j')` (`i' = min(i, j), j' = max(i, j)`) satisfies `HasDirect1`!
-/
theorem shear_escape_exceptional [Fact p.Prime] (ht : 1 ≤ t)
    {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0) {hq : 2 * q ≤ m} {diag : Fin q → ℤ}
    {E_exp : ℤ} (hdiag_div : ∀ i j : Fin q, i < j → ∃ η : ℤ, E_exp ∣ diag i * η - diag j)
    {c_init : Fin m → Fin m → Fin m → ℤ}
    (hlt : minOrbitPropVal T hq diag E_exp c_init < t)
    (L_cur : List (SympStep hq diag E_exp))
    (hcur : propVal T hq (transCoeff (moveMat L_cur) c_init) =
      minOrbitPropVal T hq diag E_exp c_init)
    {i j : Fin q} (hij : i ≠ j)
    (hexc : (pencilOf T hq (transCoeff (moveMat L_cur) c_init)
        (minOrbitPropVal T hq diag E_exp c_init) i j).IsExc1 ∨
      (pencilOf T hq (transCoeff (moveMat L_cur) c_init)
        (minOrbitPropVal T hq diag E_exp c_init) i j).IsExc2) :
    ∃ (L_next : List (SympStep hq diag E_exp)) (i' j' : Fin q),
      (i' = i ∧ j' = j ∨ i' = j ∧ j' = i) ∧
      propVal T hq (transCoeff (moveMat L_next) c_init) =
        minOrbitPropVal T hq diag E_exp c_init ∧
      (pencilOf T hq (transCoeff (moveMat L_next) c_init)
        (minOrbitPropVal T hq diag E_exp c_init) i' j').HasDirect1 := by
  set a := minOrbitPropVal T hq diag E_exp c_init
  set c := transCoeff (moveMat L_cur) c_init
  have hdiv_c : PropDivisible T hq c a := hcur ▸ propDivisible_propVal T hq c
  -- Step 1: order `(i', j')` with `i' < j'`, preserving `IsExc1 ∨ IsExc2`.
  have hord : ∃ i' j' : Fin q, i' < j' ∧ (i' = i ∧ j' = j ∨ i' = j ∧ j' = i) ∧
      ((pencilOf T hq c a i' j').IsExc1 ∨ (pencilOf T hq c a i' j').IsExc2) := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, h, Or.inl ⟨rfl, rfl⟩, hexc⟩
    · refine ⟨j, i, h, Or.inr ⟨rfl, rfl⟩, ?_⟩
      rcases hexc with h1 | h2
      · exact Or.inl (Pencil.isExc1_swap h1)
      · exact Or.inr (Pencil.isExc2_swap h2)
  obtain ⟨i', j', hij'_lt, hpair_eq, hexc'⟩ := hord
  have hij' : i' ≠ j' := ne_of_lt hij'_lt
  -- Note `contentR T ≤ a < t` (else every `norm2Coeff = 0`, contradicting `c₁ ≠ 0` or `det ≠ 0`).
  have hca : contentR T ≤ a := by
    by_contra hlt_c
    have hA0 : ∀ u₁ u₂ v₁ v₂, (pencilOf T hq c a i' j').evalA u₁ u₂ v₁ v₂ = 0 :=
      fun u₁ u₂ v₁ v₂ => by
      unfold Pencil.evalA pencilOf norm2Coeff; simp [hlt_c]
    rcases hexc' with ⟨c₁, _, ν₁, ν₂, μ₁, μ₂, hc1, _, hν, hμ, hev⟩ |
        ⟨_, m00, m01, m10, m11, hdet, hev⟩
    · obtain ⟨u₁, u₂, hu⟩ : ∃ u₁ u₂ : ZMod p, ν₁ * u₁ + ν₂ * u₂ ≠ 0 := by
        rcases hν with h | h
        · exact ⟨1, 0, by simp [h]⟩
        · exact ⟨0, 1, by simp [h]⟩
      obtain ⟨v₁, v₂, hv⟩ : ∃ v₁ v₂ : ZMod p, μ₁ * v₁ + μ₂ * v₂ ≠ 0 := by
        rcases hμ with h | h
        · exact ⟨1, 0, by simp [h]⟩
        · exact ⟨0, 1, by simp [h]⟩
      have h0 := (hev u₁ u₂ v₁ v₂).1.symm.trans (hA0 u₁ u₂ v₁ v₂)
      exact mul_ne_zero (mul_ne_zero hc1 hu) (pow_ne_zero 2 hv) h0
    · have h00 : m00 = 0 := by simpa using (hev 1 0 1 0).1.symm.trans (hA0 1 0 1 0)
      have h01 : m01 = 0 := by simpa using (hev 1 0 0 1).1.symm.trans (hA0 1 0 0 1)
      exact hdet (by simp [h00, h01])
  have hc_lt : contentR T < t := by omega
  -- Step 2: construct `L_rot` (`IsBlockDiag`) putting `(i', j')` into canonical `c₁ x₂, c₂ x₂²`
  -- form at `v = (0, 1)`.
  have hrot_ex : ∃ (L_rot : List (SympStep hq diag E_exp)) (c₁ c₂ : ZMod p),
      IsBlockDiag hq (moveMat L_rot) ∧ c₁ ≠ 0 ∧ c₂ ≠ 0 ∧
      let c_rot := transCoeff (moveMat L_rot) c
      propVal T hq c_rot = a ∧
      (∀ x₁ x₂ : ZMod p,
        (pencilOf T hq c_rot a i' j').evalA x₁ x₂ 0 1 = c₁ * x₂ ∧
        (pencilOf T hq c_rot a i' j').evalB x₁ x₂ 0 1 = c₂ * x₂ ^ 2) := by
    -- Choose `SL₂` matrices `(ai, bi, ci, di)` on `i'` and `(aj, bj, cj, dj)` on `j'`.
    have hmat_choice : ∃ (ai bi ci di aj bj cj dj c₁ c₂ : ZMod p),
        ai * di - bi * ci = 1 ∧ aj * dj - bj * cj = 1 ∧ c₁ ≠ 0 ∧ c₂ ≠ 0 ∧
        ∀ x₁ x₂ : ZMod p,
          (pencilOf T hq c a i' j').evalA (ai * x₁ + bi * x₂) (ci * x₁ + di * x₂) bj dj =
            c₁ * x₂ ∧
          (pencilOf T hq c a i' j').evalB (ai * x₁ + bi * x₂) (ci * x₁ + di * x₂) bj dj =
            c₂ * x₂ ^ 2 := by
      rcases hexc' with ⟨c₁, c₂, ν₁, ν₂, μ₁, μ₂, hc1, hc2, hν, hμ, hev⟩ |
          ⟨hp2, m00, m01, m10, m11, hdet, hev⟩
      · obtain ⟨bi, di, hdet_i⟩ := exists_complete_sl2 ν₂ (-ν₁) (by
          rcases hν with h | h
          · exact Or.inr (neg_ne_zero.mpr h)
          · exact Or.inl h)
        obtain ⟨bj, dj, hdet_j⟩ := exists_complete_sl2 μ₂ (-μ₁) (by
          rcases hμ with h | h
          · exact Or.inr (neg_ne_zero.mpr h)
          · exact Or.inl h)
        refine ⟨ν₂, bi, -ν₁, di, μ₂, bj, -μ₁, dj, c₁, c₂, hdet_i, hdet_j, hc1, hc2, fun x₁ x₂ => ?_⟩
        have hνx : ν₁ * (ν₂ * x₁ + bi * x₂) + ν₂ * (-ν₁ * x₁ + di * x₂) = x₂ := by
          linear_combination x₂ * hdet_i
        have hμy : μ₁ * bj + μ₂ * dj = 1 := by linear_combination hdet_j
        rw [(hev _ _ _ _).1, (hev _ _ _ _).2, hνx, hμy]
        exact ⟨by ring, by ring⟩
      · have hdet1 : m00 * m11 - m01 * m10 = 1 := by
          subst hp2; exact zmod2_eq_one_of_ne_zero _ hdet
        have hsq : ∀ x : ZMod p, x ^ 2 = x := by subst hp2; intro x; fin_cases x <;> rfl
        have h2 : ∀ x : ZMod p, x + x = 0 := by subst hp2; intro x; fin_cases x <;> rfl
        have hneg : ∀ x : ZMod p, -x = x := by subst hp2; intro x; fin_cases x <;> rfl
        refine ⟨m11, -m10, -m01, m00, 1, 0, 0, 1, 1, 1, by linear_combination hdet1,
          by ring, one_ne_zero, one_ne_zero, fun x₁ x₂ => ?_⟩
        rw [(hev _ _ _ _).1, (hev _ _ _ _).2]
        refine ⟨?_, ?_⟩
        · have : (m11 * x₁ + -m10 * x₂) * (m00 * 0 ^ 2 + m01 * 1 ^ 2) +
              (-m01 * x₁ + m00 * x₂) * (m10 * 0 ^ 2 + m11 * 1 ^ 2) =
              (m00 * m11 - m01 * m10) * x₂ := by ring
          rw [this, hdet1]
        · rw [hsq, hsq, hsq]
          have : 0 * (m00 * (m11 * x₁ + -m10 * x₂) + m10 * (-m01 * x₁ + m00 * x₂)) +
              1 * (m01 * (m11 * x₁ + -m10 * x₂) + m11 * (-m01 * x₁ + m00 * x₂)) =
              (m00 * m11 - m01 * m10) * x₂ := by ring
          rw [this, hdet1]
    obtain ⟨ai, bi, ci, di, aj, bj, cj, dj, c₁, c₂, hdet_i, hdet_j, hc1, hc2, hform⟩ := hmat_choice
    let aF : Fin q → ZMod p := fun k => if k = i' then ai else if k = j' then aj else 1
    let bF : Fin q → ZMod p := fun k => if k = i' then bi else if k = j' then bj else 0
    let cF : Fin q → ZMod p := fun k => if k = i' then ci else if k = j' then cj else 0
    let dF : Fin q → ZMod p := fun k => if k = i' then di else if k = j' then dj else 1
    have hdetF : ∀ k : Fin q, aF k * dF k - bF k * cF k = 1 := fun k => by
      dsimp only [aF, bF, cF, dF]
      by_cases h1 : k = i'
      · simp [h1, hdet_i]
      · by_cases h2 : k = j'
        · simp [h2, hij'.symm, hdet_j]
        · simp [h1, h2]
    obtain ⟨L_rot, hbd_rot, hblk_rot⟩ :=
      exists_sl2Move_all_pairs_blockDiag (hq := hq) (diag := diag) (E_exp := E_exp)
        aF bF cF dF hdetF
    let c_rot := transCoeff (moveMat L_rot) c
    have hc_rot_orb : c_rot = transCoeff (moveMat (L_cur ++ L_rot)) c_init := by
      dsimp only [c_rot, c]; rw [moveMat_append, transCoeff_mul]
    have hge_rot : a ≤ propVal T hq c_rot := by
      rw [hc_rot_orb]; exact minOrbitPropVal_le T hq diag E_exp c_init _
    have hdiv_rot : PropDivisible T hq c_rot a :=
      propDivisible_mono hge_rot (propDivisible_propVal T hq c_rot)
    -- Compute `c0Eval` of `c_rot` on two-pair vectors `(X_i, X_j)` with `l_i = (x₁, x₂)`,
    -- `l_j = (0, 1)`.
    have hev_rot : ∀ (Xi Xj : V) (x₁ x₂ : ZMod p),
        (pencilOf T hq c_rot a i' j').evalA x₁ x₂ 0 1 * r0Map T Xi Xj +
        (pencilOf T hq c_rot a i' j').evalB x₁ x₂ 0 1 * r0Map T Xj Xi =
        c₁ * x₂ * r0Map T Xi Xj + c₂ * x₂ ^ 2 * r0Map T Xj Xi := fun Xi Xj x₁ x₂ => by
      let l₁ : Fin q → ℤ := fun k => if k = i' then (x₁.val : ℤ) else 0
      let l₂ : Fin q → ℤ := fun k => if k = i' then (x₂.val : ℤ) else if k = j' then 1 else 0
      let X : Fin q → V := fun k => if k = i' then Xi else if k = j' then Xj else 1
      have hL := c0Eval_propVec_two_pairs ht hself hjac hnontriv hlt hdiv_rot hij' Xi Xj l₁ l₂
      have hR := c0Eval_blockDiag_propVec T hself hjac hbd_rot c a X l₁ l₂ (fun _ => 1)
      rw [c0Eval_propVec_two_pairs ht hself hjac hnontriv hlt hdiv_c hij' Xi Xj] at hR
      have hl1i : (l₁ i' : ZMod p) = x₁ := by simp [l₁]
      have hl2i : (l₂ i' : ZMod p) = x₂ := by simp [l₂]
      have hl1j : (l₁ j' : ZMod p) = 0 := by simp [l₁, hij'.symm]
      have hl2j : (l₂ j' : ZMod p) = 1 := by simp [l₂, hij'.symm]
      change c0Eval T hq c_rot a (propVec hq X l₁ l₂ (fun _ => 1)) = _ at hL
      rw [hl1i, hl2i, hl1j, hl2j] at hL
      have hbi := hblk_rot i'
      have hbj := hblk_rot j'
      simp only [aF, bF, cF, dF, ↓reduceIte, hij'.symm] at hbi hbj
      have h1i : ((moveMat L_rot (pairU hq i') (pairU hq i') * l₁ i' +
          moveMat L_rot (pairU hq i') (pairV hq i') * l₂ i' : ℤ) : ZMod p) = ai * x₁ + bi * x₂ := by
        push_cast; rw [hbi.1, hbi.2.1, hl1i, hl2i]
      have h2i : ((moveMat L_rot (pairV hq i') (pairU hq i') * l₁ i' +
          moveMat L_rot (pairV hq i') (pairV hq i') * l₂ i' : ℤ) : ZMod p) = ci * x₁ + di * x₂ := by
        push_cast; rw [hbi.2.2.1, hbi.2.2.2, hl1i, hl2i]
      have h1j : ((moveMat L_rot (pairU hq j') (pairU hq j') * l₁ j' +
          moveMat L_rot (pairU hq j') (pairV hq j') * l₂ j' : ℤ) : ZMod p) = bj := by
        push_cast; rw [hbj.1, hbj.2.1, hl1j, hl2j]; ring
      have h2j : ((moveMat L_rot (pairV hq j') (pairU hq j') * l₁ j' +
          moveMat L_rot (pairV hq j') (pairV hq j') * l₂ j' : ℤ) : ZMod p) = dj := by
        push_cast; rw [hbj.2.2.1, hbj.2.2.2, hl1j, hl2j]; ring
      rw [h1i, h2i, h1j, h2j, (hform x₁ x₂).1, (hform x₁ x₂).2] at hR
      exact hL.symm.trans hR
    -- Extract `(evalA, evalB)` by testing `(Xi, Xj)` with `R₀(Xi, Xj) ≠ 0, R₀(Xj, Xi) = 0`
    -- and swapped.
    obtain ⟨x₀, y₀, hxy₀⟩ := exists_r0Map_ne_zero T hc_lt
    obtain ⟨u₀, hu_ne, hu_kill⟩ := exists_r0Map_kill_rev T hself hc_lt ⟨x₀, hxy₀⟩
    have hval_rot : propVal T hq c_rot = a := by
      let l₁ : Fin q → ℤ := fun _ => 0
      let l₂ : Fin q → ℤ := fun k => if k = i' then 1 else if k = j' then 1 else 0
      let X : Fin q → V := fun k => if k = i' then u₀ else if k = j' then y₀ else 1
      have h1 := c0Eval_propVec_two_pairs ht hself hjac hnontriv hlt hdiv_rot hij' u₀ y₀ l₁ l₂
      change c0Eval T hq c_rot a (propVec hq X l₁ l₂ (fun _ => 1)) = _ at h1
      have hl1i : (l₁ i' : ZMod p) = 0 := by simp [l₁]
      have hl2i : (l₂ i' : ZMod p) = 1 := by simp [l₂]
      have hl2j : (l₂ j' : ZMod p) = 1 := by simp [l₂, hij'.symm]
      rw [hl1i, hl2i, hl2j, hev_rot u₀ y₀ 0 1, hu_kill, mul_zero, add_zero, mul_one] at h1
      rw [hc_rot_orb]
      exact propVal_eq_min_of_c0Eval_ne ht hself hjac hnontriv hlt (L_cur ++ L_rot)
        (propVec hq X l₁ l₂ (fun _ => 1)) (by rw [← hc_rot_orb, h1]; exact mul_ne_zero hc1 hu_ne)
    refine ⟨L_rot, c₁, c₂, hbd_rot, hc1, hc2, hval_rot, fun x₁ x₂ => ⟨?_, ?_⟩⟩
    · have h1 := hev_rot u₀ y₀ x₁ x₂
      rw [hu_kill, mul_zero, mul_zero, add_zero, add_zero] at h1
      exact mul_right_cancel₀ hu_ne h1
    · have h1 := hev_rot y₀ u₀ x₁ x₂
      rw [hu_kill, mul_zero, mul_zero, zero_add, zero_add] at h1
      exact mul_right_cancel₀ hu_ne h1
  obtain ⟨L_rot, c₁, c₂, _, hc1, hc2, hval_rot, hrot_form⟩ := hrot_ex
  set c_rot := transCoeff (moveMat L_rot) c
  have hdiv_rot : PropDivisible T hq c_rot a := hval_rot ▸ propDivisible_propVal T hq c_rot
  -- Step 3: apply `SympStep.shear i' j' hij' η hη`.
  obtain ⟨η, hη⟩ := hdiag_div i' j' hij'_lt
  let st : SympStep hq diag E_exp := SympStep.shear i' j' hij' η hη
  let L_next : List (SympStep hq diag E_exp) := L_cur ++ L_rot ++ [st]
  let c_sh := transCoeff st.mat c_rot
  have hc_sh_orb : c_sh = transCoeff (moveMat L_next) c_init := by
    dsimp only [c_sh, c_rot, c, L_next]
    rw [moveMat_append, moveMat_append, transCoeff_mul, transCoeff_mul]
    congr 1; simp [moveMat]
  have hge_sh : a ≤ propVal T hq c_sh := by
    rw [hc_sh_orb]; exact minOrbitPropVal_le T hq diag E_exp c_init _
  have hdiv_sh : PropDivisible T hq c_sh a :=
    propDivisible_mono hge_sh (propDivisible_propVal T hq c_sh)
  -- Compute `c0Eval` of `c_sh` at `w(Xi, Xj, l₁, l₂)`: `u_{i'} = Xi^l₁`, `v_{i'} = Xi^l₂`,
  -- `u_{j'} = 1`, `v_{j'} = Xj`, all other coords `= 1`.
  have hev_sh : ∀ (Xi Xj : V) (x₁ x₂ : ZMod p),
      (pencilOf T hq c_sh a i' j').evalA x₁ x₂ 0 1 * r0Map T Xi Xj +
      (pencilOf T hq c_sh a i' j').evalB x₁ x₂ 0 1 * r0Map T Xj Xi =
      c₁ * x₂ * r0Map T Xi Xj + (c₂ * x₂ ^ 2 - c₁ * x₁ * x₂) * r0Map T Xj Xi := by
    intro Xi Xj x₁ x₂
    let l1 : ℤ := (x₁.val : ℤ)
    let l2 : ℤ := (x₂.val : ℤ)
    let l₁ : Fin q → ℤ := fun k => if k = i' then l1 else 0
    let l₂ : Fin q → ℤ := fun k => if k = i' then l2 else if k = j' then 1 else 0
    let X : Fin q → V := fun k => if k = i' then Xi else if k = j' then Xj else 1
    let w := propVec hq X l₁ l₂ (fun _ => 1)
    let w' := matActV st.mat w
    -- Explicit values of `w'` on every coordinate `r : Fin m`.
    have hw_val : ∀ r : Fin m,
        w r = if r = pairU hq i' then Xi ^ l1
              else if r = pairV hq i' then Xi ^ l2
              else if r = pairV hq j' then Xj else 1 := fun r => by
      dsimp only [w]
      by_cases h1 : r = pairU hq i'
      · subst h1; rw [propVec_pairU, ite_eq_left rfl]; simp [X, l₁]
      · by_cases h2 : r = pairV hq i'
        · subst h2; rw [propVec_pairV, ite_eq_right h1, ite_eq_left rfl]; simp [X, l₂]
        · by_cases h3 : r = pairV hq j'
          · subst h3; rw [propVec_pairV, ite_eq_right h1, ite_eq_right h2, ite_eq_left rfl]
            simp [X, l₂, hij'.symm]
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
            unfold propVec
            by_cases hr : r.val < 2 * q
            · rw [dite_eq_left hr]
              let k : Fin q := ⟨r.val / 2, by omega⟩
              by_cases hmod : r.val % 2 = 0
              · rw [ite_eq_left hmod]
                have hru : r = pairU hq k := Fin.ext (by dsimp [pairU, k]; omega)
                have hki : k ≠ i' := fun h => h1 (hru.trans (congrArg _ h))
                by_cases hkj : k = j'
                · dsimp only [k] at hkj ⊢; rw [hkj]; simp [l₁, hij'.symm]
                · dsimp only [k] at hki hkj ⊢; simp [X, hki, hkj]
              · rw [ite_eq_right hmod]
                have hrv : r = pairV hq k := Fin.ext (by dsimp [pairV, k]; omega)
                have hki : k ≠ i' := fun h => h2 (hrv.trans (congrArg _ h))
                have hkj : k ≠ j' := fun h => h3 (hrv.trans (congrArg _ h))
                dsimp only [k] at hki hkj ⊢; simp [X, hki, hkj]
            · rw [dite_eq_right hr]
    have hw'_val : ∀ r : Fin m,
        w' r = if r = pairU hq i' then Xi ^ l1
               else if r = pairV hq i' then Xi ^ l2
               else if r = pairV hq j' then Xj * Xi ^ l1 else 1 := fun r => by
      dsimp only [w', matActV, st, SympStep.mat]
      change (∏ l : Fin m, w l ^ ((if r = l then (1 : ℤ) else 0) +
        (if r = pairV hq i' ∧ l = pairU hq j' then η else 0) +
        (if r = pairV hq j' ∧ l = pairU hq i' then (1 : ℤ) else 0))) = _
      have hsp : ∀ l : Fin m, w l ^ ((if r = l then (1 : ℤ) else 0) +
            (if r = pairV hq i' ∧ l = pairU hq j' then η else 0) +
            (if r = pairV hq j' ∧ l = pairU hq i' then (1 : ℤ) else 0)) =
          w l ^ (if r = l then (1 : ℤ) else 0) *
          w l ^ (if r = pairV hq i' ∧ l = pairU hq j' then η else 0) *
          w l ^ (if r = pairV hq j' ∧ l = pairU hq i' then (1 : ℤ) else 0) :=
        fun l => by rw [zpow_add, zpow_add]
      simp_rw [hsp, Finset.prod_mul_distrib]
      have hI : (∏ l : Fin m, w l ^ (if r = l then (1 : ℤ) else 0)) = w r := by
        rw [Finset.prod_eq_single r]
        · simp
        · intro l _ hl; simp [Ne.symm hl]
        · intro h; exact absurd (Finset.mem_univ r) h
      have hA : (∏ l : Fin m, w l ^ (if r = pairV hq i' ∧ l = pairU hq j' then η else 0)) = 1 :=
        Finset.prod_eq_one fun l _ => by
          by_cases hl : l = pairU hq j'
          · subst hl
            have h1 : pairU hq j' ≠ pairU hq i' := fun h => hij' (Fin.ext (by
              have := congrArg Fin.val h; dsimp [pairU] at this; omega)).symm
            have h2 : pairU hq j' ≠ pairV hq i' := fun h => by
              have := congrArg Fin.val h; dsimp [pairU, pairV] at this; omega
            have h3 : pairU hq j' ≠ pairV hq j' := pairU_ne_pairV hq j'
            rw [hw_val, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, one_zpow]
          · simp [hl]
      have hB : (∏ l : Fin m, w l ^ (if r = pairV hq j' ∧ l = pairU hq i' then (1 : ℤ) else 0)) =
          if r = pairV hq j' then Xi ^ l1 else 1 := by
        by_cases h1 : r = pairV hq j'
        · rw [ite_eq_left h1, Finset.prod_eq_single (pairU hq i')]
          · rw [ite_eq_left ⟨h1, rfl⟩, zpow_one, hw_val, ite_eq_left rfl]
          · intro l _ hl; simp [hl]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_right h1]; exact Finset.prod_eq_one fun l _ => by simp [h1]
      rw [hI, hA, mul_one, hB, hw_val]
      have hne1 : pairU hq i' ≠ pairV hq j' := fun h => by
        have := congrArg Fin.val h; dsimp [pairU, pairV] at this; omega
      have hne2 : pairV hq i' ≠ pairV hq j' := fun h => hij' (Fin.ext (by
        have := congrArg Fin.val h; dsimp [pairV] at this; omega))
      by_cases h1 : r = pairU hq i'
      · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right (h1 ▸ hne1), mul_one]
      · by_cases h2 : r = pairV hq i'
        · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2,
            ite_eq_right (h2 ▸ hne2), mul_one]
        · by_cases h3 : r = pairV hq j'
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, ite_eq_right h1,
              ite_eq_right h2, ite_eq_left h3, ite_eq_left h3]
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h1,
              ite_eq_right h2, ite_eq_right h3, ite_eq_right h3, mul_one]
    -- `w'` is ALSO a proportional vector (`X_j' = Xj * Xi ^ l1`, `l_j' = (0, 1)`)!
    let X' : Fin q → V := fun k => if k = i' then Xi else if k = j' then Xj * Xi ^ l1 else 1
    have hw'_prop : w' = propVec hq X' l₁ l₂ (fun _ => 1) := by
      funext r
      rw [hw'_val r]
      by_cases h1 : r = pairU hq i'
      · subst h1; rw [ite_eq_left rfl, propVec_pairU]; simp [X', l₁]
      · by_cases h2 : r = pairV hq i'
        · subst h2; rw [ite_eq_right h1, ite_eq_left rfl, propVec_pairV]; simp [X', l₂]
        · by_cases h3 : r = pairV hq j'
          · subst h3; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left rfl, propVec_pairV]
            simp [X', l₂, hij'.symm]
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
            unfold propVec
            by_cases hr : r.val < 2 * q
            · rw [dite_eq_left hr]
              let k : Fin q := ⟨r.val / 2, by omega⟩
              by_cases hmod : r.val % 2 = 0
              · rw [ite_eq_left hmod]
                have hru : r = pairU hq k := Fin.ext (by dsimp [pairU, k]; omega)
                have hki : k ≠ i' := fun h => h1 (hru.trans (congrArg _ h))
                by_cases hkj : k = j'
                · dsimp only [k] at hkj ⊢; rw [hkj]; simp [l₁, hij'.symm]
                · dsimp only [k] at hki hkj ⊢; simp [X', hki, hkj]
              · rw [ite_eq_right hmod]
                have hrv : r = pairV hq k := Fin.ext (by dsimp [pairV, k]; omega)
                have hki : k ≠ i' := fun h => h2 (hrv.trans (congrArg _ h))
                have hkj : k ≠ j' := fun h => h3 (hrv.trans (congrArg _ h))
                dsimp only [k] at hki hkj ⊢; simp [X', hki, hkj]
            · rw [dite_eq_right hr]
    have hL := c0Eval_propVec_two_pairs ht hself hjac hnontriv hlt hdiv_sh hij' Xi Xj l₁ l₂
    have hR := c0Eval_transCoeff_eq T hself hjac st.mat c_rot a w
      (b0Eval_propVec T hself _ _ _ _ _ _)
      (by change b0Eval T hq c_rot w' = 0; rw [hw'_prop]; exact b0Eval_propVec T hself _ _ _ _ _ _)
    change c0Eval T hq c_sh a w = c0Eval T hq c_rot a w' at hR
    rw [hw'_prop, c0Eval_propVec_two_pairs ht hself hjac hnontriv hlt hdiv_rot hij'
      Xi (Xj * Xi ^ l1) l₁ l₂] at hR
    change c0Eval T hq c_sh a (propVec hq X l₁ l₂ (fun _ => 1)) = _ at hL
    have hl1i : (l₁ i' : ZMod p) = x₁ := by simp [l₁, l1]
    have hl2i : (l₂ i' : ZMod p) = x₂ := by simp [l₂, l2]
    have hl1j : (l₁ j' : ZMod p) = 0 := by simp [l₁, hij'.symm]
    have hl2j : (l₂ j' : ZMod p) = 1 := by simp [l₂, hij'.symm]
    rw [hl1i, hl2i, hl1j, hl2j] at hL hR
    rw [(hrot_form x₁ x₂).1, (hrot_form x₁ x₂).2, r0Map_shift T hself hc_lt,
      r0Map_shift_left T hself] at hR
    have hl1c : (l1 : ZMod p) = x₁ := by simp [l1]
    rw [hl1c] at hR
    exact hL.symm.trans (hR.trans (by ring))
  -- Extract `evalB c_sh x₁ x₂ 0 1 = c₂ x₂² - c₁ x₁ x₂` and `propVal c_sh = a`.
  obtain ⟨x₀, y₀, hxy₀⟩ := exists_r0Map_ne_zero T hc_lt
  obtain ⟨u₀, hu_ne, hu_kill⟩ := exists_r0Map_kill_rev T hself hc_lt ⟨x₀, hxy₀⟩
  have hB_sh : ∀ x₁ x₂ : ZMod p,
      (pencilOf T hq c_sh a i' j').evalB x₁ x₂ 0 1 = c₂ * x₂ ^ 2 - c₁ * x₁ * x₂ := fun x₁ x₂ => by
    have h1 := hev_sh y₀ u₀ x₁ x₂
    rw [hu_kill, mul_zero, mul_zero, zero_add, zero_add] at h1
    exact mul_right_cancel₀ hu_ne h1
  have hval_sh : propVal T hq c_sh = a := by
    let l₁ : Fin q → ℤ := fun _ => 0
    let l₂ : Fin q → ℤ := fun k => if k = i' then 1 else if k = j' then 1 else 0
    let X : Fin q → V := fun k => if k = i' then y₀ else if k = j' then u₀ else 1
    have h1 := c0Eval_propVec_two_pairs ht hself hjac hnontriv hlt hdiv_sh hij' y₀ u₀ l₁ l₂
    change c0Eval T hq c_sh a (propVec hq X l₁ l₂ (fun _ => 1)) = _ at h1
    have hl1i : (l₁ i' : ZMod p) = 0 := by simp [l₁]
    have hl2i : (l₂ i' : ZMod p) = 1 := by simp [l₂]
    have hl2j : (l₂ j' : ZMod p) = 1 := by simp [l₂, hij'.symm]
    rw [hl1i, hl2i, hl2j, hev_sh y₀ u₀ 0 1, hu_kill, mul_zero, zero_add] at h1
    have hnz : (c₂ * 1 ^ 2 - c₁ * 0 * 1) * r0Map T u₀ y₀ ≠ 0 := by
      have : (c₂ * 1 ^ 2 - c₁ * 0 * 1) * r0Map T u₀ y₀ = c₂ * r0Map T u₀ y₀ := by ring
      rw [this]; exact mul_ne_zero hc2 hu_ne
    rw [hc_sh_orb]
    exact propVal_eq_min_of_c0Eval_ne ht hself hjac hnontriv hlt L_next
      (propVec hq X l₁ l₂ (fun _ => 1)) (by rw [← hc_sh_orb, h1]; exact hnz)
  refine ⟨L_next, i', j', hpair_eq, ?_, ?_⟩
  · rw [← hc_sh_orb]; exact hval_sh
  · rw [← hc_sh_orb]
    refine ⟨0, 1, -1, 0, 0, 1, by ring, Or.inr one_ne_zero, ?_, Or.inr ?_⟩
    · rw [hB_sh]; ring
    · unfold Pencil.polarB
      rw [show (0 : ZMod p) + -1 = -1 by ring, show (1 : ZMod p) + 0 = 1 by ring,
        hB_sh, hB_sh, hB_sh]
      have : c₂ * 1 ^ 2 - c₁ * -1 * 1 - (c₂ * 1 ^ 2 - c₁ * 0 * 1) -
          (c₂ * 0 ^ 2 - c₁ * -1 * 0) = c₁ := by ring
      rw [this]; exact hc1

end ShearEscape

/-! ### 4. Partner-shift and spare-shift expansions of `c0Eval` with `IsPolyMap` bounds -/

section ShiftExpansions

variable {p t m q : ℕ} {V : Type*} [CommGroup V]

/-- Base proportional vector `(u_k = X k, v_k = 1, z_s = z₀ s)`. -/
@[expose] def basePropVec (hq : 2 * q ≤ m) (X : Fin q → V) (z₀ : Fin (m - 2 * q) → V) :
    Fin m → V :=
  propVec hq X (fun _ => 1) (fun _ => 0) z₀

/-- Partner-shift step vector supported only on `pairV hq i₀` with value `X i₀`. -/
@[expose] def partnerStepVec (hq : 2 * q ≤ m) (i₀ : Fin q) (X : Fin q → V) : Fin m → V :=
  fun r => if r = pairV hq i₀ then X i₀ else 1

/-- Spare-shift step vector supported only on `spareIdx hq s₀` with value `w₀`. -/
@[expose] def spareStepVec (hq : 2 * q ≤ m) (s₀ : Fin (m - 2 * q)) (w₀ : V) : Fin m → V :=
  fun r => if r = spareIdx hq s₀ then w₀ else 1

theorem basePropVec_mul_partnerStep (hq : 2 * q ≤ m) (i₀ : Fin q) (X : Fin q → V)
    (z₀ : Fin (m - 2 * q) → V) (τ : ℤ) :
    (fun r => basePropVec hq X z₀ r * partnerStepVec hq i₀ X r ^ τ) =
      propVec hq X (fun _ => 1) (fun k => if k = i₀ then τ else 0) z₀ := by
  funext r
  dsimp only [basePropVec, partnerStepVec]
  by_cases hr : r = pairV hq i₀
  · subst hr
    rw [propVec_pairV, propVec_pairV, ite_eq_left rfl, ite_eq_left rfl, zpow_zero, one_mul]
  · rw [ite_eq_right hr, one_zpow, mul_one]
    unfold propVec
    by_cases hlt : r.val < 2 * q
    · rw [dite_eq_left hlt, dite_eq_left hlt]
      by_cases hmod : r.val % 2 = 0
      · rw [ite_eq_left hmod, ite_eq_left hmod]
      · rw [ite_eq_right hmod, ite_eq_right hmod]
        have hne : (⟨r.val / 2, by omega⟩ : Fin q) ≠ i₀ := fun h => hr (Fin.ext (by
          have := congrArg Fin.val h; dsimp [pairV] at this ⊢; omega))
        dsimp only; rw [ite_eq_right hne]
    · rw [dite_eq_right hlt, dite_eq_right hlt]

theorem basePropVec_mul_spareStep (hq : 2 * q ≤ m) (s₀ : Fin (m - 2 * q)) (w₀ : V)
    (X : Fin q → V) (z₀ : Fin (m - 2 * q) → V) (hz₀ : z₀ s₀ = 1) (τ : ℤ) :
    (fun r => basePropVec hq X z₀ r * spareStepVec hq s₀ w₀ r ^ τ) =
      propVec hq X (fun _ => 1) (fun _ => 0) (fun s => if s = s₀ then w₀ ^ τ else z₀ s) := by
  funext r
  dsimp only [basePropVec, spareStepVec]
  by_cases hr : r = spareIdx hq s₀
  · subst hr
    rw [propVec_spareIdx, propVec_spareIdx, ite_eq_left rfl, ite_eq_left rfl, hz₀, one_mul]
  · rw [ite_eq_right hr, one_zpow, mul_one]
    unfold propVec
    by_cases hlt : r.val < 2 * q
    · rw [dite_eq_left hlt, dite_eq_left hlt]
    · rw [dite_eq_right hlt, dite_eq_right hlt]
      have hne : (⟨r.val - 2 * q, by omega⟩ : Fin (m - 2 * q)) ≠ s₀ := fun h => hr (Fin.ext (by
        have := congrArg Fin.val h; dsimp [spareIdx] at this ⊢; omega))
      dsimp only; rw [ite_eq_right hne]

/-- Helper: a trilinear map `G` with each argument either a coordinate projection `X k` or a
constant `c : V` is an `IsPolyMap` of degree equal to the number of non-constant arguments. -/
theorem isPolyMap_trilin_sum [Fact p.Prime] (G : V →* V →* V →* Multiplicative (ZMod p))
    (a₁ a₂ a₃ : Fin q ⊕ V) :
    let ev : Fin q ⊕ V → (Fin q → V) → V := fun a X => Sum.elim X (fun v => v) a
    let dg : Fin q ⊕ V → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)
    IsPolyMap p (dg a₁ + dg a₂ + dg a₃)
      (fun X : Fin q → V => toAdd (G (ev a₁ X) (ev a₂ X) (ev a₃ X))) := by
  cases a₁ with
  | inl k₁ =>
    cases a₂ with
    | inl k₂ =>
      cases a₃ with
      | inl k₃ =>
        exact IsPolyMap.trilin G (Pi.evalMonoidHom (fun _ => V) k₁)
          (Pi.evalMonoidHom (fun _ => V) k₂) (Pi.evalMonoidHom (fun _ => V) k₃)
      | inr c₃ =>
        let B : V →* V →* Multiplicative (ZMod p) :=
          { toFun := fun x =>
              { toFun := fun y => G x y c₃
                map_one' := by simp
                map_mul' := fun y₁ y₂ => by simp }
            map_one' := MonoidHom.ext fun y => by simp
            map_mul' := fun x₁ x₂ => MonoidHom.ext fun y => by simp }
        exact IsPolyMap.bilin B (Pi.evalMonoidHom (fun _ => V) k₁)
          (Pi.evalMonoidHom (fun _ => V) k₂)
    | inr c₂ =>
      cases a₃ with
      | inl k₃ =>
        let B : V →* V →* Multiplicative (ZMod p) :=
          { toFun := fun x => G x c₂
            map_one' := MonoidHom.ext fun z => by simp
            map_mul' := fun x₁ x₂ => MonoidHom.ext fun z => by simp }
        exact IsPolyMap.bilin B (Pi.evalMonoidHom (fun _ => V) k₁)
          (Pi.evalMonoidHom (fun _ => V) k₃)
      | inr c₃ =>
        let φ : V →* Multiplicative (ZMod p) :=
          { toFun := fun x => G x c₂ c₃
            map_one' := by simp
            map_mul' := fun x₁ x₂ => by simp }
        exact (IsPolyMap.hom φ).comp (Pi.evalMonoidHom (fun _ => V) k₁)
  | inr c₁ =>
    cases a₂ with
    | inl k₂ =>
      cases a₃ with
      | inl k₃ =>
        exact IsPolyMap.bilin (G c₁) (Pi.evalMonoidHom (fun _ => V) k₂)
          (Pi.evalMonoidHom (fun _ => V) k₃)
      | inr c₃ =>
        let φ : V →* Multiplicative (ZMod p) :=
          { toFun := fun y => G c₁ y c₃
            map_one' := by simp
            map_mul' := fun y₁ y₂ => by simp }
        exact (IsPolyMap.hom φ).comp (Pi.evalMonoidHom (fun _ => V) k₂)
    | inr c₂ =>
      cases a₃ with
      | inl k₃ =>
        exact (IsPolyMap.hom (G c₁ c₂)).comp (Pi.evalMonoidHom (fun _ => V) k₃)
      | inr c₃ =>
        exact IsPolyMap.const (toAdd (G c₁ c₂ c₃))

/-- Tag a base coordinate `basePropVec hq X z₀ r` as a coordinate projection (`pairU k`) or a
constant (`1` for `pairV k`, `z₀ s` for `spareIdx s`). -/
private def baseArg (hq : 2 * q ≤ m) (z₀ : Fin (m - 2 * q) → V) (r : Fin m) : Fin q ⊕ V :=
  if hr : r.val < 2 * q then
    if r.val % 2 = 0 then Sum.inl ⟨r.val / 2, by omega⟩ else Sum.inr 1
  else Sum.inr (z₀ ⟨r.val - 2 * q, by omega⟩)

private theorem baseArg_eval (hq : 2 * q ≤ m) (z₀ : Fin (m - 2 * q) → V)
    (r : Fin m) (X : Fin q → V) :
    Sum.elim X (fun v => v) (baseArg hq z₀ r) = basePropVec hq X z₀ r := by
  unfold baseArg basePropVec propVec
  by_cases hr : r.val < 2 * q
  · rw [dite_eq_left hr, dite_eq_left hr]
    by_cases hmod : r.val % 2 = 0
    · rw [ite_eq_left hmod, ite_eq_left hmod]; simp
    · rw [ite_eq_right hmod, ite_eq_right hmod]; simp
  · rw [dite_eq_right hr, dite_eq_right hr]; rfl

/-- Constant, linear, and quadratic `τ`-coefficients of `c0Eval` along a partner shift on `i₀`. -/
noncomputable def partnerP1 (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (hq : 2 * q ≤ m)
    (c : Fin m → Fin m → Fin m → ℤ) (a : ℕ) (z₀ : Fin (m - 2 * q) → V) (X : Fin q → V) : ZMod p :=
  c0Eval T hq c a (basePropVec hq X z₀)

noncomputable def partnerP2 (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (hq : 2 * q ≤ m)
    (c : Fin m → Fin m → Fin m → ℤ) (a : ℕ) (i₀ : Fin q) (z₀ : Fin (m - 2 * q) → V)
    (X : Fin q → V) : ZMod p :=
  (∑ j : Fin q, if i₀ ≠ j then
    norm2Coeff T a (d2Coeff c (pairV hq i₀) (pairU hq j) (pairU hq j)) *
      r0Map T (X i₀) (X j) else 0) +
  (∑ i : Fin q, if i ≠ i₀ then
    norm2Coeff T a (d2Mix hq c (pairU hq i) i₀) * r0Map T (X i) (X i₀) else 0) +
  (∑ s : Fin (m - 2 * q),
    norm2Coeff T a (d2Coeff c (pairV hq i₀) (spareIdx hq s) (spareIdx hq s)) *
      r0Map T (X i₀) (z₀ s)) +
  (∑ s : Fin (m - 2 * q),
    norm2Coeff T a (d2Mix hq c (spareIdx hq s) i₀) * r0Map T (z₀ s) (X i₀)) +
  (∑ x : Fin m, ∑ y : Fin m, ∑ z' : Fin m,
    if blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z' then
      if x = pairV hq i₀ then
        norm3Map T c a x y z' (X i₀) (basePropVec hq X z₀ y) (basePropVec hq X z₀ z')
      else if y = pairV hq i₀ then
        norm3Map T c a x y z' (basePropVec hq X z₀ x) (X i₀) (basePropVec hq X z₀ z')
      else if z' = pairV hq i₀ then
        norm3Map T c a x y z' (basePropVec hq X z₀ x) (basePropVec hq X z₀ y) (X i₀)
      else 0
    else 0)

noncomputable def partnerP3 (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (hq : 2 * q ≤ m)
    (c : Fin m → Fin m → Fin m → ℤ) (a : ℕ) (i₀ : Fin q) (z₀ : Fin (m - 2 * q) → V)
    (X : Fin q → V) : ZMod p :=
  (∑ i : Fin q, if i ≠ i₀ then
    norm2Coeff T a (d2Coeff c (pairU hq i) (pairV hq i₀) (pairV hq i₀)) *
      r0Map T (X i) (X i₀) else 0) +
  (∑ s : Fin (m - 2 * q),
    norm2Coeff T a (d2Coeff c (spareIdx hq s) (pairV hq i₀) (pairV hq i₀)) *
      r0Map T (z₀ s) (X i₀))

theorem partnerP3_eq_sum [Fact p.Prime] {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    {hq : 2 * q ≤ m} {c : Fin m → Fin m → Fin m → ℤ} {a : ℕ} (ha : a < t)
    (hdiv : PropDivisible T hq c a) (i₀ : Fin q) (z₀ : Fin (m - 2 * q) → V) (X : Fin q → V) :
    partnerP3 T hq c a i₀ z₀ X =
      ∑ r : Fin m, if blockOf hq r ≠ blockOf hq (pairV hq i₀) then
        divP p a ((d2Coeff c r (pairV hq i₀) (pairV hq i₀) : ZMod (p ^ t)) *
          rMap T (basePropVec hq X z₀ r) (X i₀)) else 0 := by
  let S_u : Finset (Fin m) := Finset.univ.image (pairU hq)
  let S_v : Finset (Fin m) := Finset.univ.image (pairV hq)
  let S_s : Finset (Fin m) := Finset.univ.image (spareIdx hq)
  have hd1 : Disjoint S_u S_v := Finset.disjoint_left.mpr fun r h1 h2 => by
    obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨k₂, _, h⟩ := Finset.mem_image.mp h2
    have := congrArg Fin.val h; dsimp [pairU, pairV] at this; omega
  have hd2 : Disjoint (S_u ∪ S_v) S_s := Finset.disjoint_left.mpr fun r h1 h2 => by
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp h2
    rcases Finset.mem_union.mp h1 with h1 | h1 <;>
      (obtain ⟨k, _, h⟩ := Finset.mem_image.mp h1; have := congrArg Fin.val h;
        dsimp [pairU, pairV, spareIdx] at this; omega)
  have huniv : S_u ∪ S_v ∪ S_s = Finset.univ := by
    ext r; simp only [Finset.mem_univ, iff_true, Finset.mem_union]
    by_cases hr : r.val < 2 * q
    · left
      let k : Fin q := ⟨r.val / 2, by omega⟩
      by_cases hmod : r.val % 2 = 0
      · left
        exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, Fin.ext (by dsimp [pairU, k]; omega)⟩
      · right
        exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, Fin.ext (by dsimp [pairV, k]; omega)⟩
    · right
      exact Finset.mem_image.mpr ⟨⟨r.val - 2 * q, by omega⟩, Finset.mem_univ _,
        Fin.ext (by dsimp [spareIdx]; omega)⟩
  rw [← huniv, Finset.sum_union hd2, Finset.sum_union hd1,
    Finset.sum_image (fun k₁ _ k₂ _ h => Fin.ext (by
      have := congrArg Fin.val h; dsimp [pairU] at this; omega)),
    Finset.sum_image (fun k₁ _ k₂ _ h => Fin.ext (by
      have := congrArg Fin.val h; dsimp [pairV] at this; omega)),
    Finset.sum_image (fun s₁ _ s₂ _ h => Fin.ext (by
      have := congrArg Fin.val h; dsimp [spareIdx] at this; omega))]
  have hv0 : (∑ k : Fin q, if blockOf hq (pairV hq k) ≠ blockOf hq (pairV hq i₀) then
      divP p a ((d2Coeff c (pairV hq k) (pairV hq i₀) (pairV hq i₀) : ZMod (p ^ t)) *
        rMap T (basePropVec hq X z₀ (pairV hq k)) (X i₀)) else 0) = 0 :=
    Finset.sum_eq_zero fun k _ => by
      dsimp only [basePropVec, rMap]; rw [propVec_pairV, zpow_zero, tAdd_one_left, mul_zero,
        divP_zero]
      split_ifs <;> rfl
  rw [hv0, add_zero]
  unfold partnerP3
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hne_iff : blockOf hq (pairU hq i) ≠ blockOf hq (pairV hq i₀) ↔ i ≠ i₀ := by
      rw [blockOf_pairU, blockOf_pairV]
      exact ⟨fun h heq => h (congrArg _ heq), fun h hblk => h (Fin.ext (by
        have := congrArg Fin.val hblk; dsimp [pairBlk] at this; exact this))⟩
    by_cases hi : i ≠ i₀
    · have hblk := hne_iff.mpr hi
      rw [ite_eq_left hi, ite_eq_left hblk, divP_mul_rMap_eq_norm2Coeff ha (hdiv.1 _ _ hblk)]
      dsimp only [basePropVec]; rw [propVec_pairU, zpow_one]
    · rw [ite_eq_right hi, ite_eq_right (mt hne_iff.mp hi)]
  · refine Finset.sum_congr rfl fun s _ => ?_
    have hblk : blockOf hq (spareIdx hq s) ≠ blockOf hq (pairV hq i₀) := by
      rw [blockOf_spareIdx, blockOf_pairV]
      intro h; have := congrArg Fin.val h; dsimp [spareBlk, pairBlk] at this; omega
    rw [ite_eq_left hblk, divP_mul_rMap_eq_norm2Coeff ha (hdiv.1 _ _ hblk)]
    dsimp only [basePropVec]; rw [propVec_spareIdx]

theorem c0Eval_partner_shift_decomp [Fact p.Prime] (ht : 1 ≤ t)
    {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0) {hq : 2 * q ≤ m}
    {c : Fin m → Fin m → Fin m → ℤ} {a : ℕ} (ha : a < t) (hdiv : PropDivisible T hq c a)
    (i₀ : Fin q) (z₀ : Fin (m - 2 * q) → V) (X : Fin q → V) (τ : ℤ) :
    c0Eval T hq c a (fun r => basePropVec hq X z₀ r * partnerStepVec hq i₀ X r ^ τ) =
      partnerP1 T hq c a z₀ X + partnerP2 T hq c a i₀ z₀ X * (τ : ZMod p) +
        partnerP3 T hq c a i₀ z₀ X * (τ : ZMod p) ^ 2 := by
  rw [basePropVec_mul_partnerStep, c0Eval_propVec ht hself hjac hnontriv ha hdiv]
  unfold partnerP1 partnerP2 partnerP3 basePropVec
  rw [c0Eval_propVec ht hself hjac hnontriv ha hdiv]
  set τp : ZMod p := (τ : ZMod p)
  -- Compare each of the 5 blocks term-by-term.
  have h1 : (∑ i : Fin q, ∑ j : Fin q, if i ≠ j then
        pairFormA T hq c a i j (1 : ZMod p) ((if i = i₀ then τ else 0 : ℤ) : ZMod p)
          (1 : ZMod p) ((if j = i₀ then τ else 0 : ℤ) : ZMod p) * r0Map T (X i) (X j) else 0) =
      (∑ i : Fin q, ∑ j : Fin q, if i ≠ j then
        pairFormA T hq c a i j 1 0 1 0 * r0Map T (X i) (X j) else 0) +
      ((∑ j : Fin q, if i₀ ≠ j then
        norm2Coeff T a (d2Coeff c (pairV hq i₀) (pairU hq j) (pairU hq j)) *
          r0Map T (X i₀) (X j) else 0) +
       (∑ i : Fin q, if i ≠ i₀ then
        norm2Coeff T a (d2Mix hq c (pairU hq i) i₀) * r0Map T (X i) (X i₀) else 0)) * τp +
      (∑ i : Fin q, if i ≠ i₀ then
        norm2Coeff T a (d2Coeff c (pairU hq i) (pairV hq i₀) (pairV hq i₀)) *
          r0Map T (X i) (X i₀) else 0) * τp ^ 2 := by
    have hsplit : ∀ i j : Fin q,
        (if i ≠ j then
          pairFormA T hq c a i j 1 ((if i = i₀ then τ else 0 : ℤ) : ZMod p)
            1 ((if j = i₀ then τ else 0 : ℤ) : ZMod p) * r0Map T (X i) (X j) else 0) =
        (if i ≠ j then pairFormA T hq c a i j 1 0 1 0 * r0Map T (X i) (X j) else 0) +
        (if i = i₀ ∧ i ≠ j then
          norm2Coeff T a (d2Coeff c (pairV hq i₀) (pairU hq j) (pairU hq j)) *
            r0Map T (X i₀) (X j) * τp else 0) +
        (if j = i₀ ∧ i ≠ j then
          norm2Coeff T a (d2Mix hq c (pairU hq i) i₀) * r0Map T (X i) (X i₀) * τp else 0) +
        (if j = i₀ ∧ i ≠ j then
          norm2Coeff T a (d2Coeff c (pairU hq i) (pairV hq i₀) (pairV hq i₀)) *
            r0Map T (X i) (X i₀) * τp ^ 2 else 0) := fun i j => by
      by_cases hij : i ≠ j
      · by_cases hi : i = i₀
        · subst hi
          have hj : j ≠ i := hij.symm
          simp [hij, hj, pairFormA, quadBlk, τp]; ring
        · by_cases hj : j = i₀
          · subst hj; simp [hij, pairFormA, quadBlk, τp]; ring
          · simp [hij, hi, hj, pairFormA, quadBlk]
      · simp [hij]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hA : (∑ i : Fin q, ∑ j : Fin q, if i = i₀ ∧ i ≠ j then
        norm2Coeff T a (d2Coeff c (pairV hq i₀) (pairU hq j) (pairU hq j)) *
          r0Map T (X i₀) (X j) * τp else 0) =
        (∑ j : Fin q, if i₀ ≠ j then
          norm2Coeff T a (d2Coeff c (pairV hq i₀) (pairU hq j) (pairU hq j)) *
            r0Map T (X i₀) (X j) else 0) * τp := by
      rw [Finset.sum_eq_single i₀, Finset.sum_mul]
      · refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i₀ ≠ j <;> simp [h]
      · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hB : (∑ i : Fin q, ∑ j : Fin q, if j = i₀ ∧ i ≠ j then
        norm2Coeff T a (d2Mix hq c (pairU hq i) i₀) * r0Map T (X i) (X i₀) * τp else 0) =
        (∑ i : Fin q, if i ≠ i₀ then
          norm2Coeff T a (d2Mix hq c (pairU hq i) i₀) * r0Map T (X i) (X i₀) else 0) * τp := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i₀]
      · by_cases h : i ≠ i₀ <;> simp [h]
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hC : (∑ i : Fin q, ∑ j : Fin q, if j = i₀ ∧ i ≠ j then
        norm2Coeff T a (d2Coeff c (pairU hq i) (pairV hq i₀) (pairV hq i₀)) *
          r0Map T (X i) (X i₀) * τp ^ 2 else 0) =
        (∑ i : Fin q, if i ≠ i₀ then
          norm2Coeff T a (d2Coeff c (pairU hq i) (pairV hq i₀) (pairV hq i₀)) *
            r0Map T (X i) (X i₀) else 0) * τp ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i₀]
      · by_cases h : i ≠ i₀ <;> simp [h]
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hA, hB, hC]; ring
  have h2 : (∑ i : Fin q, ∑ s : Fin (m - 2 * q),
        ((1 : ZMod p) * norm2Coeff T a (d2Coeff c (pairU hq i) (spareIdx hq s) (spareIdx hq s)) +
         ((if i = i₀ then τ else 0 : ℤ) : ZMod p) *
           norm2Coeff T a (d2Coeff c (pairV hq i) (spareIdx hq s) (spareIdx hq s))) *
          r0Map T (X i) (z₀ s)) =
      (∑ i : Fin q, ∑ s : Fin (m - 2 * q),
        ((1 : ZMod p) * norm2Coeff T a (d2Coeff c (pairU hq i) (spareIdx hq s) (spareIdx hq s)) +
         (0 : ZMod p) * norm2Coeff T a (d2Coeff c (pairV hq i) (spareIdx hq s) (spareIdx hq s))) *
          r0Map T (X i) (z₀ s)) +
      (∑ s : Fin (m - 2 * q),
        norm2Coeff T a (d2Coeff c (pairV hq i₀) (spareIdx hq s) (spareIdx hq s)) *
          r0Map T (X i₀) (z₀ s)) * τp := by
    have hsp : ∀ i s,
        ((1 : ZMod p) * norm2Coeff T a (d2Coeff c (pairU hq i) (spareIdx hq s) (spareIdx hq s)) +
         ((if i = i₀ then τ else 0 : ℤ) : ZMod p) *
           norm2Coeff T a (d2Coeff c (pairV hq i) (spareIdx hq s) (spareIdx hq s))) *
          r0Map T (X i) (z₀ s) =
        ((1 : ZMod p) * norm2Coeff T a (d2Coeff c (pairU hq i) (spareIdx hq s) (spareIdx hq s)) +
         (0 : ZMod p) * norm2Coeff T a (d2Coeff c (pairV hq i) (spareIdx hq s) (spareIdx hq s))) *
          r0Map T (X i) (z₀ s) +
        (if i = i₀ then norm2Coeff T a (d2Coeff c (pairV hq i₀) (spareIdx hq s) (spareIdx hq s)) *
          r0Map T (X i₀) (z₀ s) * τp else 0) := fun i s => by
      by_cases hi : i = i₀
      · subst hi; simp [τp]; ring
      · simp [hi]
    simp_rw [hsp, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i₀, Finset.sum_mul]
    · simp
    · intro i _ hi; exact Finset.sum_eq_zero fun s _ => by simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h3 : (∑ s : Fin (m - 2 * q), ∑ j : Fin q,
        quadBlk T hq c a (spareIdx hq s) j 1 ((if j = i₀ then τ else 0 : ℤ) : ZMod p) *
          r0Map T (z₀ s) (X j)) =
      (∑ s : Fin (m - 2 * q), ∑ j : Fin q,
        quadBlk T hq c a (spareIdx hq s) j 1 0 * r0Map T (z₀ s) (X j)) +
      (∑ s : Fin (m - 2 * q),
        norm2Coeff T a (d2Mix hq c (spareIdx hq s) i₀) * r0Map T (z₀ s) (X i₀)) * τp +
      (∑ s : Fin (m - 2 * q),
        norm2Coeff T a (d2Coeff c (spareIdx hq s) (pairV hq i₀) (pairV hq i₀)) *
          r0Map T (z₀ s) (X i₀)) * τp ^ 2 := by
    have hsp : ∀ s j,
        quadBlk T hq c a (spareIdx hq s) j 1 ((if j = i₀ then τ else 0 : ℤ) : ZMod p) *
          r0Map T (z₀ s) (X j) =
        quadBlk T hq c a (spareIdx hq s) j 1 0 * r0Map T (z₀ s) (X j) +
        (if j = i₀ then
          norm2Coeff T a (d2Mix hq c (spareIdx hq s) i₀) * r0Map T (z₀ s) (X i₀) * τp else 0) +
        (if j = i₀ then
          norm2Coeff T a (d2Coeff c (spareIdx hq s) (pairV hq i₀) (pairV hq i₀)) *
            r0Map T (z₀ s) (X i₀) * τp ^ 2 else 0) := fun s j => by
      by_cases hj : j = i₀
      · subst hj; simp [quadBlk, τp]; ring
      · simp [hj]
    simp_rw [hsp, Finset.sum_add_distrib]
    have hA : (∑ s : Fin (m - 2 * q), ∑ j : Fin q, if j = i₀ then
        norm2Coeff T a (d2Mix hq c (spareIdx hq s) i₀) * r0Map T (z₀ s) (X i₀) * τp else 0) =
        (∑ s : Fin (m - 2 * q),
          norm2Coeff T a (d2Mix hq c (spareIdx hq s) i₀) * r0Map T (z₀ s) (X i₀)) * τp := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hB : (∑ s : Fin (m - 2 * q), ∑ j : Fin q, if j = i₀ then
        norm2Coeff T a (d2Coeff c (spareIdx hq s) (pairV hq i₀) (pairV hq i₀)) *
          r0Map T (z₀ s) (X i₀) * τp ^ 2 else 0) =
        (∑ s : Fin (m - 2 * q),
          norm2Coeff T a (d2Coeff c (spareIdx hq s) (pairV hq i₀) (pairV hq i₀)) *
            r0Map T (z₀ s) (X i₀)) * τp ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hA, hB]
  have h5 : (∑ x : Fin m, ∑ y : Fin m, ∑ z' : Fin m,
        if blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z' then
          norm3Map T c a x y z'
            (propVec hq X (fun _ => 1) (fun k => if k = i₀ then τ else 0) z₀ x)
            (propVec hq X (fun _ => 1) (fun k => if k = i₀ then τ else 0) z₀ y)
            (propVec hq X (fun _ => 1) (fun k => if k = i₀ then τ else 0) z₀ z') else 0) =
      (∑ x : Fin m, ∑ y : Fin m, ∑ z' : Fin m,
        if blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z' then
          norm3Map T c a x y z'
            (propVec hq X (fun _ => 1) (fun _ => 0) z₀ x)
            (propVec hq X (fun _ => 1) (fun _ => 0) z₀ y)
            (propVec hq X (fun _ => 1) (fun _ => 0) z₀ z') else 0) +
      (∑ x : Fin m, ∑ y : Fin m, ∑ z' : Fin m,
        if blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z' then
          if x = pairV hq i₀ then
            norm3Map T c a x y z' (X i₀)
              (propVec hq X (fun _ => 1) (fun _ => 0) z₀ y)
              (propVec hq X (fun _ => 1) (fun _ => 0) z₀ z')
          else if y = pairV hq i₀ then
            norm3Map T c a x y z'
              (propVec hq X (fun _ => 1) (fun _ => 0) z₀ x) (X i₀)
              (propVec hq X (fun _ => 1) (fun _ => 0) z₀ z')
          else if z' = pairV hq i₀ then
            norm3Map T c a x y z'
              (propVec hq X (fun _ => 1) (fun _ => 0) z₀ x)
              (propVec hq X (fun _ => 1) (fun _ => 0) z₀ y) (X i₀)
          else 0
        else 0) * τp := by
    rw [Finset.sum_mul]
    simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun z' _ => ?_
    by_cases hord : blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z'
    · rw [ite_eq_left hord, ite_eq_left hord, ite_eq_left hord]
      obtain ⟨G, hG⟩ := norm3Map_trilin ha hdiv hord.1 hord.2
      have hne1 : x ≠ y := fun h => ne_of_lt hord.1 (congrArg _ h)
      have hne2 : x ≠ z' := fun h => ne_of_lt (lt_trans hord.1 hord.2) (congrArg _ h)
      have hne3 : y ≠ z' := fun h => ne_of_lt hord.2 (congrArg _ h)
      have hne_val : ∀ r : Fin m, r ≠ pairV hq i₀ →
          propVec hq X (fun _ => 1) (fun k => if k = i₀ then τ else 0) z₀ r =
          propVec hq X (fun _ => 1) (fun _ => 0) z₀ r := fun r hr => by
        have := congrFun (basePropVec_mul_partnerStep hq i₀ X z₀ τ) r
        dsimp only [basePropVec, partnerStepVec] at this
        rw [ite_eq_right hr, one_zpow, mul_one] at this
        exact this.symm
      by_cases hx : x = pairV hq i₀
      · have hy : y ≠ pairV hq i₀ := hx ▸ hne1.symm
        have hz : z' ≠ pairV hq i₀ := hx ▸ hne2.symm
        rw [ite_eq_left hx, hne_val y hy, hne_val z' hz, ← hG, ← hG, ← hG, hx, propVec_pairV,
          propVec_pairV, ite_eq_left rfl, zpow_zero, map_one, MonoidHom.one_apply,
          MonoidHom.one_apply, toAdd_one, zero_add, map_zpow, MonoidHom.zpow_apply,
          MonoidHom.zpow_apply, toAdd_zpow, zsmul_eq_mul, mul_comm]
      · by_cases hy : y = pairV hq i₀
        · have hz : z' ≠ pairV hq i₀ := hy ▸ hne3.symm
          rw [ite_eq_right hx, ite_eq_left hy, hne_val x hx, hne_val z' hz, ← hG, ← hG, ← hG, hy,
            propVec_pairV, propVec_pairV, ite_eq_left rfl, zpow_zero, map_one,
            MonoidHom.one_apply, toAdd_one, zero_add, map_zpow, MonoidHom.zpow_apply, toAdd_zpow,
            zsmul_eq_mul, mul_comm]
        · by_cases hz : z' = pairV hq i₀
          · rw [ite_eq_right hx, ite_eq_right hy, ite_eq_left hz, hne_val x hx, hne_val y hy,
              ← hG, ← hG, ← hG, hz, propVec_pairV, propVec_pairV, ite_eq_left rfl, zpow_zero,
              map_one, toAdd_one, zero_add, map_zpow, toAdd_zpow, zsmul_eq_mul, mul_comm]
          · rw [ite_eq_right hx, ite_eq_right hy, ite_eq_right hz, hne_val x hx, hne_val y hy,
              hne_val z' hz, zero_mul, add_zero]
    · rw [ite_eq_right hord, ite_eq_right hord, ite_eq_right hord, zero_mul, add_zero]
  simp only [Int.cast_one, Int.cast_zero] at h1 h2 ⊢
  rw [h1, h2, h3, h5]
  ring

theorem isPolyMap_partnerP2 [Fact p.Prime] {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    {hq : 2 * q ≤ m} {c : Fin m → Fin m → Fin m → ℤ} {a : ℕ} (ha : a < t)
    (hdiv : PropDivisible T hq c a) (i₀ : Fin q) (z₀ : Fin (m - 2 * q) → V) :
    IsPolyMap p 3 (partnerP2 T hq c a i₀ z₀) := by
  unfold partnerP2
  have hr0_prod_c : ∀ (d : ℤ) (i j : Fin q),
      IsPolyMap p 3 (fun X : Fin q → V => norm2Coeff T a d * r0Map T (X i) (X j)) := fun d i j => by
    by_cases hca : contentR T ≤ a
    · have hc : contentR T < t := by omega
      have h1 := (isPolyMap_r0Map_prod T hc).comp
        (MonoidHom.prod (Pi.evalMonoidHom (fun _ => V) i) (Pi.evalMonoidHom (fun _ => V) j))
      simpa using (IsPolyMap.const (norm2Coeff T a d)).mul h1
    · have h0 : norm2Coeff T a d = 0 := by unfold norm2Coeff; rw [ite_eq_right hca]
      simp only [h0, zero_mul]; exact (IsPolyMap.const 0).mono (by omega)
  have hr0_left_c : ∀ (d : ℤ) (i : Fin q) (v : V),
      IsPolyMap p 3 (fun X : Fin q → V => norm2Coeff T a d * r0Map T (X i) v) := fun d i v => by
    by_cases hca : contentR T ≤ a
    · have hc : contentR T < t := by omega
      have h1 := (isPolyMap_r0Map_left T hc v).comp (Pi.evalMonoidHom (fun _ => V) i)
      exact ((IsPolyMap.const (norm2Coeff T a d)).mul h1).mono (by omega)
    · have h0 : norm2Coeff T a d = 0 := by unfold norm2Coeff; rw [ite_eq_right hca]
      simp only [h0, zero_mul]; exact (IsPolyMap.const 0).mono (by omega)
  have hr0_right_c : ∀ (d : ℤ) (v : V) (j : Fin q),
      IsPolyMap p 3 (fun X : Fin q → V => norm2Coeff T a d * r0Map T v (X j)) := fun d v j => by
    by_cases hca : contentR T ≤ a
    · have hc : contentR T < t := by omega
      have h1 := (isPolyMap_r0Map_right T hc v).comp (Pi.evalMonoidHom (fun _ => V) j)
      exact ((IsPolyMap.const (norm2Coeff T a d)).mul h1).mono (by omega)
    · have h0 : norm2Coeff T a d = 0 := by unfold norm2Coeff; rw [ite_eq_right hca]
      simp only [h0, zero_mul]; exact (IsPolyMap.const 0).mono (by omega)
  refine IsPolyMap.add (IsPolyMap.add (IsPolyMap.add (IsPolyMap.add ?_ ?_) ?_) ?_) ?_
  · refine IsPolyMap.sum Finset.univ fun j _ => ?_
    by_cases h : i₀ ≠ j
    · simp only [ite_eq_left h]; exact hr0_prod_c _ i₀ j
    · simp only [ite_eq_right h]; exact (IsPolyMap.const 0).mono (by omega)
  · refine IsPolyMap.sum Finset.univ fun i _ => ?_
    by_cases h : i ≠ i₀
    · simp only [ite_eq_left h]; exact hr0_prod_c _ i i₀
    · simp only [ite_eq_right h]; exact (IsPolyMap.const 0).mono (by omega)
  · exact IsPolyMap.sum Finset.univ fun s _ => hr0_left_c _ i₀ (z₀ s)
  · exact IsPolyMap.sum Finset.univ fun s _ => hr0_right_c _ (z₀ s) i₀
  · refine IsPolyMap.sum Finset.univ fun x _ => IsPolyMap.sum Finset.univ fun y _ =>
      IsPolyMap.sum Finset.univ fun z' _ => ?_
    by_cases hord : blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z'
    · simp only [ite_eq_left hord]
      obtain ⟨G, hG⟩ := norm3Map_trilin ha hdiv hord.1 hord.2
      have hdeg_le : ∀ a : Fin q ⊕ V, Sum.elim (fun _ => (1 : ℕ)) (fun _ => 0) a ≤ 1 := fun a => by
        cases a <;> simp
      by_cases hx : x = pairV hq i₀
      · simp only [ite_eq_left hx]
        have h1 := isPolyMap_trilin_sum G (Sum.inl i₀) (baseArg hq z₀ y) (baseArg hq z₀ z')
        have heq : (fun X : Fin q → V => norm3Map T c a x y z' (X i₀)
              (basePropVec hq X z₀ y) (basePropVec hq X z₀ z')) =
            fun X => toAdd (G (Sum.elim X (fun v => v) (Sum.inl i₀))
              (Sum.elim X (fun v => v) (baseArg hq z₀ y))
              (Sum.elim X (fun v => v) (baseArg hq z₀ z'))) :=
          funext fun X => by rw [baseArg_eval, baseArg_eval, ← hG]; rfl
        rw [heq]
        exact h1.mono (by
          have := hdeg_le (baseArg hq z₀ y); have := hdeg_le (baseArg hq z₀ z'); dsimp; omega)
      · by_cases hy : y = pairV hq i₀
        · simp only [ite_eq_right hx, ite_eq_left hy]
          have h1 := isPolyMap_trilin_sum G (baseArg hq z₀ x) (Sum.inl i₀) (baseArg hq z₀ z')
          have heq : (fun X : Fin q → V => norm3Map T c a x y z'
                (basePropVec hq X z₀ x) (X i₀) (basePropVec hq X z₀ z')) =
              fun X => toAdd (G (Sum.elim X (fun v => v) (baseArg hq z₀ x))
                (Sum.elim X (fun v => v) (Sum.inl i₀))
                (Sum.elim X (fun v => v) (baseArg hq z₀ z'))) :=
            funext fun X => by rw [baseArg_eval, baseArg_eval, ← hG]; rfl
          rw [heq]
          exact h1.mono (by
            have := hdeg_le (baseArg hq z₀ x); have := hdeg_le (baseArg hq z₀ z'); dsimp; omega)
        · by_cases hz : z' = pairV hq i₀
          · simp only [ite_eq_right hx, ite_eq_right hy, ite_eq_left hz]
            have h1 := isPolyMap_trilin_sum G (baseArg hq z₀ x) (baseArg hq z₀ y) (Sum.inl i₀)
            have heq : (fun X : Fin q → V => norm3Map T c a x y z'
                  (basePropVec hq X z₀ x) (basePropVec hq X z₀ y) (X i₀)) =
                fun X => toAdd (G (Sum.elim X (fun v => v) (baseArg hq z₀ x))
                  (Sum.elim X (fun v => v) (baseArg hq z₀ y))
                  (Sum.elim X (fun v => v) (Sum.inl i₀))) :=
              funext fun X => by rw [baseArg_eval, baseArg_eval, ← hG]; rfl
            rw [heq]
            exact h1.mono (by
              have := hdeg_le (baseArg hq z₀ x); have := hdeg_le (baseArg hq z₀ y); dsimp; omega)
          · simp only [ite_eq_right hx, ite_eq_right hy, ite_eq_right hz]
            exact (IsPolyMap.const 0).mono (by omega)
    · simp only [ite_eq_right hord]; exact (IsPolyMap.const 0).mono (by omega)

/-- Constant, linear, and quadratic `τ`-coefficients of `c0Eval` along a spare shift on `s₀`. -/
noncomputable def spareP1 (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (hq : 2 * q ≤ m)
    (c : Fin m → Fin m → Fin m → ℤ) (a : ℕ) (z₀ : Fin (m - 2 * q) → V) (X : Fin q → V) : ZMod p :=
  c0Eval T hq c a (basePropVec hq X z₀)

noncomputable def spareP2 (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (hq : 2 * q ≤ m)
    (c : Fin m → Fin m → Fin m → ℤ) (a : ℕ) (s₀ : Fin (m - 2 * q)) (w₀ : V)
    (z₀ : Fin (m - 2 * q) → V) (X : Fin q → V) : ZMod p :=
  (∑ j : Fin q,
    norm2Coeff T a (d2Coeff c (spareIdx hq s₀) (pairU hq j) (pairU hq j)) *
      r0Map T w₀ (X j)) +
  (∑ s : Fin (m - 2 * q), if s₀ ≠ s then
    norm2Coeff T a (d2Coeff c (spareIdx hq s₀) (spareIdx hq s) (spareIdx hq s)) *
      r0Map T w₀ (z₀ s) else 0) +
  (∑ x : Fin m, ∑ y : Fin m, ∑ z' : Fin m,
    if blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z' then
      if x = spareIdx hq s₀ then
        norm3Map T c a x y z' w₀ (basePropVec hq X z₀ y) (basePropVec hq X z₀ z')
      else if y = spareIdx hq s₀ then
        norm3Map T c a x y z' (basePropVec hq X z₀ x) w₀ (basePropVec hq X z₀ z')
      else if z' = spareIdx hq s₀ then
        norm3Map T c a x y z' (basePropVec hq X z₀ x) (basePropVec hq X z₀ y) w₀
      else 0
    else 0)

noncomputable def spareP3 (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (hq : 2 * q ≤ m)
    (c : Fin m → Fin m → Fin m → ℤ) (a : ℕ) (s₀ : Fin (m - 2 * q)) (w₀ : V)
    (z₀ : Fin (m - 2 * q) → V) (X : Fin q → V) : ZMod p :=
  (∑ i : Fin q,
    norm2Coeff T a (d2Coeff c (pairU hq i) (spareIdx hq s₀) (spareIdx hq s₀)) *
      r0Map T (X i) w₀) +
  (∑ r : Fin (m - 2 * q), if r ≠ s₀ then
    norm2Coeff T a (d2Coeff c (spareIdx hq r) (spareIdx hq s₀) (spareIdx hq s₀)) *
      r0Map T (z₀ r) w₀ else 0)

theorem spareP3_eq_sum [Fact p.Prime] {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    {hq : 2 * q ≤ m} {c : Fin m → Fin m → Fin m → ℤ} {a : ℕ} (ha : a < t)
    (hdiv : PropDivisible T hq c a) (s₀ : Fin (m - 2 * q)) (w₀ : V)
    (z₀ : Fin (m - 2 * q) → V) (X : Fin q → V) :
    spareP3 T hq c a s₀ w₀ z₀ X =
      ∑ r : Fin m, if blockOf hq r ≠ blockOf hq (spareIdx hq s₀) then
        divP p a ((d2Coeff c r (spareIdx hq s₀) (spareIdx hq s₀) : ZMod (p ^ t)) *
          rMap T (basePropVec hq X z₀ r) w₀) else 0 := by
  let S_u : Finset (Fin m) := Finset.univ.image (pairU hq)
  let S_v : Finset (Fin m) := Finset.univ.image (pairV hq)
  let S_s : Finset (Fin m) := Finset.univ.image (spareIdx hq)
  have hd1 : Disjoint S_u S_v := Finset.disjoint_left.mpr fun r h1 h2 => by
    obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨k₂, _, h⟩ := Finset.mem_image.mp h2
    have := congrArg Fin.val h; dsimp [pairU, pairV] at this; omega
  have hd2 : Disjoint (S_u ∪ S_v) S_s := Finset.disjoint_left.mpr fun r h1 h2 => by
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp h2
    rcases Finset.mem_union.mp h1 with h1 | h1 <;>
      (obtain ⟨k, _, h⟩ := Finset.mem_image.mp h1; have := congrArg Fin.val h;
        dsimp [pairU, pairV, spareIdx] at this; omega)
  have huniv : S_u ∪ S_v ∪ S_s = Finset.univ := by
    ext r; simp only [Finset.mem_univ, iff_true, Finset.mem_union]
    by_cases hr : r.val < 2 * q
    · left
      let k : Fin q := ⟨r.val / 2, by omega⟩
      by_cases hmod : r.val % 2 = 0
      · left
        exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, Fin.ext (by dsimp [pairU, k]; omega)⟩
      · right
        exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, Fin.ext (by dsimp [pairV, k]; omega)⟩
    · right
      exact Finset.mem_image.mpr ⟨⟨r.val - 2 * q, by omega⟩, Finset.mem_univ _,
        Fin.ext (by dsimp [spareIdx]; omega)⟩
  rw [← huniv, Finset.sum_union hd2, Finset.sum_union hd1,
    Finset.sum_image (fun k₁ _ k₂ _ h => Fin.ext (by
      have := congrArg Fin.val h; dsimp [pairU] at this; omega)),
    Finset.sum_image (fun k₁ _ k₂ _ h => Fin.ext (by
      have := congrArg Fin.val h; dsimp [pairV] at this; omega)),
    Finset.sum_image (fun s₁ _ s₂ _ h => Fin.ext (by
      have := congrArg Fin.val h; dsimp [spareIdx] at this; omega))]
  have hv0 : (∑ k : Fin q, if blockOf hq (pairV hq k) ≠ blockOf hq (spareIdx hq s₀) then
      divP p a ((d2Coeff c (pairV hq k) (spareIdx hq s₀) (spareIdx hq s₀) : ZMod (p ^ t)) *
        rMap T (basePropVec hq X z₀ (pairV hq k)) w₀) else 0) = 0 :=
    Finset.sum_eq_zero fun k _ => by
      dsimp only [basePropVec, rMap]; rw [propVec_pairV, zpow_zero, tAdd_one_left, mul_zero,
        divP_zero]
      split_ifs <;> rfl
  rw [hv0, add_zero]
  unfold spareP3
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hblk : blockOf hq (pairU hq i) ≠ blockOf hq (spareIdx hq s₀) := by
      rw [blockOf_pairU, blockOf_spareIdx]
      intro h; have := congrArg Fin.val h; dsimp [pairBlk, spareBlk] at this; omega
    rw [ite_eq_left hblk, divP_mul_rMap_eq_norm2Coeff ha (hdiv.1 _ _ hblk)]
    dsimp only [basePropVec]; rw [propVec_pairU, zpow_one]
  · refine Finset.sum_congr rfl fun r _ => ?_
    have hne_iff : blockOf hq (spareIdx hq r) ≠ blockOf hq (spareIdx hq s₀) ↔ r ≠ s₀ := by
      rw [blockOf_spareIdx, blockOf_spareIdx]
      exact ⟨fun h heq => h (congrArg _ heq), fun h hblk => h (Fin.ext (by
        have := congrArg Fin.val hblk; dsimp [spareBlk] at this; omega))⟩
    by_cases hr : r ≠ s₀
    · have hblk := hne_iff.mpr hr
      rw [ite_eq_left hr, ite_eq_left hblk, divP_mul_rMap_eq_norm2Coeff ha (hdiv.1 _ _ hblk)]
      dsimp only [basePropVec]; rw [propVec_spareIdx]
    · rw [ite_eq_right hr, ite_eq_right (mt hne_iff.mp hr)]

theorem c0Eval_spare_shift_decomp [Fact p.Prime] (ht : 1 ≤ t)
    {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0) {hq : 2 * q ≤ m}
    {c : Fin m → Fin m → Fin m → ℤ} {a : ℕ} (ha : a < t) (hdiv : PropDivisible T hq c a)
    (s₀ : Fin (m - 2 * q)) (w₀ : V) (z₀ : Fin (m - 2 * q) → V) (hz₀ : z₀ s₀ = 1)
    (X : Fin q → V) (τ : ℤ) :
    c0Eval T hq c a (fun r => basePropVec hq X z₀ r * spareStepVec hq s₀ w₀ r ^ τ) =
      spareP1 T hq c a z₀ X + spareP2 T hq c a s₀ w₀ z₀ X * (τ : ZMod p) +
        spareP3 T hq c a s₀ w₀ z₀ X * (τ : ZMod p) ^ 2 := by
  rw [basePropVec_mul_spareStep hq s₀ w₀ X z₀ hz₀, c0Eval_propVec ht hself hjac hnontriv ha hdiv]
  unfold spareP1 spareP2 spareP3 basePropVec
  rw [c0Eval_propVec ht hself hjac hnontriv ha hdiv]
  set τp : ZMod p := (τ : ZMod p)
  have h2 : (∑ i : Fin q, ∑ s : Fin (m - 2 * q),
        ((1 : ZMod p) * norm2Coeff T a (d2Coeff c (pairU hq i) (spareIdx hq s) (spareIdx hq s)) +
         (0 : ZMod p) * norm2Coeff T a (d2Coeff c (pairV hq i) (spareIdx hq s) (spareIdx hq s))) *
          r0Map T (X i) (if s = s₀ then w₀ ^ τ else z₀ s)) =
      (∑ i : Fin q, ∑ s : Fin (m - 2 * q),
        ((1 : ZMod p) * norm2Coeff T a (d2Coeff c (pairU hq i) (spareIdx hq s) (spareIdx hq s)) +
         (0 : ZMod p) * norm2Coeff T a (d2Coeff c (pairV hq i) (spareIdx hq s) (spareIdx hq s))) *
          r0Map T (X i) (z₀ s)) +
      (∑ i : Fin q,
        norm2Coeff T a (d2Coeff c (pairU hq i) (spareIdx hq s₀) (spareIdx hq s₀)) *
          r0Map T (X i) w₀) * τp ^ 2 := by
    have hsp : ∀ i s,
        ((1 : ZMod p) * norm2Coeff T a (d2Coeff c (pairU hq i) (spareIdx hq s) (spareIdx hq s)) +
         (0 : ZMod p) * norm2Coeff T a (d2Coeff c (pairV hq i) (spareIdx hq s) (spareIdx hq s))) *
          r0Map T (X i) (if s = s₀ then w₀ ^ τ else z₀ s) =
        ((1 : ZMod p) * norm2Coeff T a (d2Coeff c (pairU hq i) (spareIdx hq s) (spareIdx hq s)) +
         (0 : ZMod p) * norm2Coeff T a (d2Coeff c (pairV hq i) (spareIdx hq s) (spareIdx hq s))) *
          r0Map T (X i) (z₀ s) +
        (if s = s₀ then
          norm2Coeff T a (d2Coeff c (pairU hq i) (spareIdx hq s₀) (spareIdx hq s₀)) *
            r0Map T (X i) w₀ * τp ^ 2 else 0) := fun i s => by
      by_cases hs : s = s₀
      · subst hs
        rw [ite_eq_left rfl, ite_eq_left rfl, hz₀, r0Map_one_right, mul_zero, zero_add]
        by_cases hca : contentR T ≤ a
        · rw [r0Map_zpow_right T (by omega)]; ring
        · unfold norm2Coeff; simp [hca]
      · simp [hs]
    simp_rw [hsp, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single s₀]
    · simp
    · intro s _ hs; simp [hs]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h3 : (∑ s : Fin (m - 2 * q), ∑ j : Fin q,
        quadBlk T hq c a (spareIdx hq s) j 1 0 *
          r0Map T (if s = s₀ then w₀ ^ τ else z₀ s) (X j)) =
      (∑ s : Fin (m - 2 * q), ∑ j : Fin q,
        quadBlk T hq c a (spareIdx hq s) j 1 0 * r0Map T (z₀ s) (X j)) +
      (∑ j : Fin q,
        norm2Coeff T a (d2Coeff c (spareIdx hq s₀) (pairU hq j) (pairU hq j)) *
          r0Map T w₀ (X j)) * τp := by
    have hsp : ∀ s j,
        quadBlk T hq c a (spareIdx hq s) j 1 0 *
          r0Map T (if s = s₀ then w₀ ^ τ else z₀ s) (X j) =
        quadBlk T hq c a (spareIdx hq s) j 1 0 * r0Map T (z₀ s) (X j) +
        (if s = s₀ then
          norm2Coeff T a (d2Coeff c (spareIdx hq s₀) (pairU hq j) (pairU hq j)) *
            r0Map T w₀ (X j) * τp else 0) := fun s j => by
      by_cases hs : s = s₀
      · subst hs
        rw [ite_eq_left rfl, ite_eq_left rfl, hz₀, r0Map_one_left, mul_zero, zero_add]
        by_cases hca : contentR T ≤ a
        · rw [r0Map_zpow_left T (by omega)]; unfold quadBlk; ring
        · unfold quadBlk norm2Coeff; simp [hca]
      · simp [hs]
    simp_rw [hsp, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single s₀, Finset.sum_mul]
    · simp
    · intro s _ hs; exact Finset.sum_eq_zero fun j _ => by simp [hs]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h4 : (∑ r : Fin (m - 2 * q), ∑ s : Fin (m - 2 * q), if r ≠ s then
        norm2Coeff T a (d2Coeff c (spareIdx hq r) (spareIdx hq s) (spareIdx hq s)) *
          r0Map T (if r = s₀ then w₀ ^ τ else z₀ r) (if s = s₀ then w₀ ^ τ else z₀ s) else 0) =
      (∑ r : Fin (m - 2 * q), ∑ s : Fin (m - 2 * q), if r ≠ s then
        norm2Coeff T a (d2Coeff c (spareIdx hq r) (spareIdx hq s) (spareIdx hq s)) *
          r0Map T (z₀ r) (z₀ s) else 0) +
      (∑ s : Fin (m - 2 * q), if s₀ ≠ s then
        norm2Coeff T a (d2Coeff c (spareIdx hq s₀) (spareIdx hq s) (spareIdx hq s)) *
          r0Map T w₀ (z₀ s) else 0) * τp +
      (∑ r : Fin (m - 2 * q), if r ≠ s₀ then
        norm2Coeff T a (d2Coeff c (spareIdx hq r) (spareIdx hq s₀) (spareIdx hq s₀)) *
          r0Map T (z₀ r) w₀ else 0) * τp ^ 2 := by
    have hsp : ∀ r s,
        (if r ≠ s then
          norm2Coeff T a (d2Coeff c (spareIdx hq r) (spareIdx hq s) (spareIdx hq s)) *
            r0Map T (if r = s₀ then w₀ ^ τ else z₀ r) (if s = s₀ then w₀ ^ τ else z₀ s) else 0) =
        (if r ≠ s then
          norm2Coeff T a (d2Coeff c (spareIdx hq r) (spareIdx hq s) (spareIdx hq s)) *
            r0Map T (z₀ r) (z₀ s) else 0) +
        (if r = s₀ ∧ r ≠ s then
          norm2Coeff T a (d2Coeff c (spareIdx hq s₀) (spareIdx hq s) (spareIdx hq s)) *
            r0Map T w₀ (z₀ s) * τp else 0) +
        (if s = s₀ ∧ r ≠ s then
          norm2Coeff T a (d2Coeff c (spareIdx hq r) (spareIdx hq s₀) (spareIdx hq s₀)) *
            r0Map T (z₀ r) w₀ * τp ^ 2 else 0) := fun r s => by
      by_cases hrs : r ≠ s
      · by_cases hr : r = s₀
        · subst hr
          have hs : s ≠ r := hrs.symm
          rw [ite_eq_left hrs, ite_eq_left hrs, ite_eq_left rfl, ite_eq_right hs,
            ite_eq_left ⟨rfl, hrs⟩, ite_eq_right (fun h => hs h.1), hz₀, r0Map_one_left,
            mul_zero, zero_add, add_zero]
          by_cases hca : contentR T ≤ a
          · rw [r0Map_zpow_left T (by omega)]; ring
          · unfold norm2Coeff; simp [hca]
        · by_cases hs : s = s₀
          · subst hs
            rw [ite_eq_left hrs, ite_eq_left hrs, ite_eq_right hr, ite_eq_left rfl,
              ite_eq_right (fun h => hr h.1), ite_eq_left ⟨rfl, hrs⟩, hz₀, r0Map_one_right,
              mul_zero, zero_add, zero_add]
            by_cases hca : contentR T ≤ a
            · rw [r0Map_zpow_right T (by omega)]; ring
            · unfold norm2Coeff; simp [hca]
          · simp [hrs, hr, hs]
      · simp [hrs]
    simp_rw [hsp, Finset.sum_add_distrib]
    have hA : (∑ r : Fin (m - 2 * q), ∑ s : Fin (m - 2 * q), if r = s₀ ∧ r ≠ s then
        norm2Coeff T a (d2Coeff c (spareIdx hq s₀) (spareIdx hq s) (spareIdx hq s)) *
          r0Map T w₀ (z₀ s) * τp else 0) =
        (∑ s : Fin (m - 2 * q), if s₀ ≠ s then
          norm2Coeff T a (d2Coeff c (spareIdx hq s₀) (spareIdx hq s) (spareIdx hq s)) *
            r0Map T w₀ (z₀ s) else 0) * τp := by
      rw [Finset.sum_eq_single s₀, Finset.sum_mul]
      · refine Finset.sum_congr rfl fun s _ => by by_cases h : s₀ ≠ s <;> simp [h]
      · intro r _ hr; exact Finset.sum_eq_zero fun s _ => by simp [hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hB : (∑ r : Fin (m - 2 * q), ∑ s : Fin (m - 2 * q), if s = s₀ ∧ r ≠ s then
        norm2Coeff T a (d2Coeff c (spareIdx hq r) (spareIdx hq s₀) (spareIdx hq s₀)) *
          r0Map T (z₀ r) w₀ * τp ^ 2 else 0) =
        (∑ r : Fin (m - 2 * q), if r ≠ s₀ then
          norm2Coeff T a (d2Coeff c (spareIdx hq r) (spareIdx hq s₀) (spareIdx hq s₀)) *
            r0Map T (z₀ r) w₀ else 0) * τp ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single s₀]
      · by_cases h : r ≠ s₀ <;> simp [h]
      · intro s _ hs; simp [hs]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hA, hB]
  have h5 : (∑ x : Fin m, ∑ y : Fin m, ∑ z' : Fin m,
        if blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z' then
          norm3Map T c a x y z'
            (propVec hq X (fun _ => 1) (fun _ => 0) (fun s => if s = s₀ then w₀ ^ τ else z₀ s) x)
            (propVec hq X (fun _ => 1) (fun _ => 0) (fun s => if s = s₀ then w₀ ^ τ else z₀ s) y)
            (propVec hq X (fun _ => 1) (fun _ => 0) (fun s => if s = s₀ then w₀ ^ τ else z₀ s) z')
        else 0) =
      (∑ x : Fin m, ∑ y : Fin m, ∑ z' : Fin m,
        if blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z' then
          norm3Map T c a x y z'
            (propVec hq X (fun _ => 1) (fun _ => 0) z₀ x)
            (propVec hq X (fun _ => 1) (fun _ => 0) z₀ y)
            (propVec hq X (fun _ => 1) (fun _ => 0) z₀ z') else 0) +
      (∑ x : Fin m, ∑ y : Fin m, ∑ z' : Fin m,
        if blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z' then
          if x = spareIdx hq s₀ then
            norm3Map T c a x y z' w₀
              (propVec hq X (fun _ => 1) (fun _ => 0) z₀ y)
              (propVec hq X (fun _ => 1) (fun _ => 0) z₀ z')
          else if y = spareIdx hq s₀ then
            norm3Map T c a x y z'
              (propVec hq X (fun _ => 1) (fun _ => 0) z₀ x) w₀
              (propVec hq X (fun _ => 1) (fun _ => 0) z₀ z')
          else if z' = spareIdx hq s₀ then
            norm3Map T c a x y z'
              (propVec hq X (fun _ => 1) (fun _ => 0) z₀ x)
              (propVec hq X (fun _ => 1) (fun _ => 0) z₀ y) w₀
          else 0
        else 0) * τp := by
    rw [Finset.sum_mul]
    simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun z' _ => ?_
    by_cases hord : blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z'
    · rw [ite_eq_left hord, ite_eq_left hord, ite_eq_left hord]
      obtain ⟨G, hG⟩ := norm3Map_trilin ha hdiv hord.1 hord.2
      have hne1 : x ≠ y := fun h => ne_of_lt hord.1 (congrArg _ h)
      have hne2 : x ≠ z' := fun h => ne_of_lt (lt_trans hord.1 hord.2) (congrArg _ h)
      have hne3 : y ≠ z' := fun h => ne_of_lt hord.2 (congrArg _ h)
      have hne_val : ∀ r : Fin m, r ≠ spareIdx hq s₀ →
          propVec hq X (fun _ => 1) (fun _ => 0) (fun s => if s = s₀ then w₀ ^ τ else z₀ s) r =
          propVec hq X (fun _ => 1) (fun _ => 0) z₀ r := fun r hr => by
        have := congrFun (basePropVec_mul_spareStep hq s₀ w₀ X z₀ hz₀ τ) r
        dsimp only [basePropVec, spareStepVec] at this
        rw [ite_eq_right hr, one_zpow, mul_one] at this
        exact this.symm
      by_cases hx : x = spareIdx hq s₀
      · have hy : y ≠ spareIdx hq s₀ := hx ▸ hne1.symm
        have hz : z' ≠ spareIdx hq s₀ := hx ▸ hne2.symm
        rw [ite_eq_left hx, hne_val y hy, hne_val z' hz, ← hG, ← hG, ← hG, hx, propVec_spareIdx,
          propVec_spareIdx, ite_eq_left rfl, hz₀, map_one, MonoidHom.one_apply,
          MonoidHom.one_apply, toAdd_one, zero_add, map_zpow, MonoidHom.zpow_apply,
          MonoidHom.zpow_apply, toAdd_zpow, zsmul_eq_mul, mul_comm]
      · by_cases hy : y = spareIdx hq s₀
        · have hz : z' ≠ spareIdx hq s₀ := hy ▸ hne3.symm
          rw [ite_eq_right hx, ite_eq_left hy, hne_val x hx, hne_val z' hz, ← hG, ← hG, ← hG, hy,
            propVec_spareIdx, propVec_spareIdx, ite_eq_left rfl, hz₀, map_one,
            MonoidHom.one_apply, toAdd_one, zero_add, map_zpow, MonoidHom.zpow_apply, toAdd_zpow,
            zsmul_eq_mul, mul_comm]
        · by_cases hz : z' = spareIdx hq s₀
          · rw [ite_eq_right hx, ite_eq_right hy, ite_eq_left hz, hne_val x hx, hne_val y hy,
              ← hG, ← hG, ← hG, hz, propVec_spareIdx, propVec_spareIdx, ite_eq_left rfl, hz₀,
              map_one, toAdd_one, zero_add, map_zpow, toAdd_zpow, zsmul_eq_mul, mul_comm]
          · rw [ite_eq_right hx, ite_eq_right hy, ite_eq_right hz, hne_val x hx, hne_val y hy,
              hne_val z' hz, zero_mul, add_zero]
    · rw [ite_eq_right hord, ite_eq_right hord, ite_eq_right hord, zero_mul, add_zero]
  simp only [Int.cast_one, Int.cast_zero] at h2 h3 ⊢
  rw [h2, h3, h4, h5]
  ring

theorem isPolyMap_spareP2 [Fact p.Prime] {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    {hq : 2 * q ≤ m} {c : Fin m → Fin m → Fin m → ℤ} {a : ℕ} (ha : a < t)
    (hdiv : PropDivisible T hq c a) (s₀ : Fin (m - 2 * q)) (w₀ : V)
    (z₀ : Fin (m - 2 * q) → V) : IsPolyMap p 2 (spareP2 T hq c a s₀ w₀ z₀) := by
  unfold spareP2
  refine IsPolyMap.add (IsPolyMap.add ?_ ?_) ?_
  · refine IsPolyMap.sum Finset.univ fun j _ => ?_
    by_cases hca : contentR T ≤ a
    · have hc : contentR T < t := by omega
      have h1 := (isPolyMap_r0Map_right T hc w₀).comp (Pi.evalMonoidHom (fun _ => V) j)
      simpa using (IsPolyMap.const _).mul h1
    · have h0 : norm2Coeff T a (d2Coeff c (spareIdx hq s₀) (pairU hq j) (pairU hq j)) = 0 := by
        unfold norm2Coeff; rw [ite_eq_right hca]
      simp only [h0, zero_mul]; exact (IsPolyMap.const 0).mono (by omega)
  · exact (IsPolyMap.const _).mono (by omega)
  · refine IsPolyMap.sum Finset.univ fun x _ => IsPolyMap.sum Finset.univ fun y _ =>
      IsPolyMap.sum Finset.univ fun z' _ => ?_
    by_cases hord : blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z'
    · simp only [ite_eq_left hord]
      obtain ⟨G, hG⟩ := norm3Map_trilin ha hdiv hord.1 hord.2
      have hdeg_le : ∀ a : Fin q ⊕ V, Sum.elim (fun _ => (1 : ℕ)) (fun _ => 0) a ≤ 1 := fun a => by
        cases a <;> simp
      by_cases hx : x = spareIdx hq s₀
      · simp only [ite_eq_left hx]
        have h1 := isPolyMap_trilin_sum G (Sum.inr w₀) (baseArg hq z₀ y) (baseArg hq z₀ z')
        have heq : (fun X : Fin q → V => norm3Map T c a x y z' w₀
              (basePropVec hq X z₀ y) (basePropVec hq X z₀ z')) =
            fun X => toAdd (G (Sum.elim X (fun v => v) (Sum.inr w₀))
              (Sum.elim X (fun v => v) (baseArg hq z₀ y))
              (Sum.elim X (fun v => v) (baseArg hq z₀ z'))) :=
          funext fun X => by rw [baseArg_eval, baseArg_eval, ← hG]; rfl
        rw [heq]
        exact h1.mono (by
          have := hdeg_le (baseArg hq z₀ y); have := hdeg_le (baseArg hq z₀ z'); dsimp; omega)
      · by_cases hy : y = spareIdx hq s₀
        · simp only [ite_eq_right hx, ite_eq_left hy]
          have h1 := isPolyMap_trilin_sum G (baseArg hq z₀ x) (Sum.inr w₀) (baseArg hq z₀ z')
          have heq : (fun X : Fin q → V => norm3Map T c a x y z'
                (basePropVec hq X z₀ x) w₀ (basePropVec hq X z₀ z')) =
              fun X => toAdd (G (Sum.elim X (fun v => v) (baseArg hq z₀ x))
                (Sum.elim X (fun v => v) (Sum.inr w₀))
                (Sum.elim X (fun v => v) (baseArg hq z₀ z'))) :=
            funext fun X => by rw [baseArg_eval, baseArg_eval, ← hG]; rfl
          rw [heq]
          exact h1.mono (by
            have := hdeg_le (baseArg hq z₀ x); have := hdeg_le (baseArg hq z₀ z'); dsimp; omega)
        · by_cases hz : z' = spareIdx hq s₀
          · simp only [ite_eq_right hx, ite_eq_right hy, ite_eq_left hz]
            have h1 := isPolyMap_trilin_sum G (baseArg hq z₀ x) (baseArg hq z₀ y) (Sum.inr w₀)
            have heq : (fun X : Fin q → V => norm3Map T c a x y z'
                  (basePropVec hq X z₀ x) (basePropVec hq X z₀ y) w₀) =
                fun X => toAdd (G (Sum.elim X (fun v => v) (baseArg hq z₀ x))
                  (Sum.elim X (fun v => v) (baseArg hq z₀ y))
                  (Sum.elim X (fun v => v) (Sum.inr w₀))) :=
              funext fun X => by rw [baseArg_eval, baseArg_eval, ← hG]; rfl
            rw [heq]
            exact h1.mono (by
              have := hdeg_le (baseArg hq z₀ x); have := hdeg_le (baseArg hq z₀ y); dsimp; omega)
          · simp only [ite_eq_right hx, ite_eq_right hy, ite_eq_right hz]
            exact (IsPolyMap.const 0).mono (by omega)
    · simp only [ite_eq_right hord]; exact (IsPolyMap.const 0).mono (by omega)

theorem isPolyMap_spareP3 [Fact p.Prime] {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    {hq : 2 * q ≤ m} {c : Fin m → Fin m → Fin m → ℤ} {a : ℕ} (ha : a < t)
    (s₀ : Fin (m - 2 * q)) (w₀ : V) (z₀ : Fin (m - 2 * q) → V) :
    IsPolyMap p 1 (spareP3 T hq c a s₀ w₀ z₀) := by
  unfold spareP3
  refine IsPolyMap.add ?_ ((IsPolyMap.const _).mono (by omega))
  refine IsPolyMap.sum Finset.univ fun i _ => ?_
  by_cases hca : contentR T ≤ a
  · have hc : contentR T < t := by omega
    have h1 := (isPolyMap_r0Map_left T hc w₀).comp (Pi.evalMonoidHom (fun _ => V) i)
    simpa using (IsPolyMap.const _).mul h1
  · have h0 : norm2Coeff T a (d2Coeff c (pairU hq i) (spareIdx hq s₀) (spareIdx hq s₀)) = 0 := by
      unfold norm2Coeff; rw [ite_eq_right hca]
    simp only [h0, zero_mul]; exact (IsPolyMap.const 0).mono (by omega)

/-- Extracting the linear coefficient `P₂` from two matching quadratic `τ`-evaluations with known
equal quadratic coefficients (valid at all primes, including `p = 2`). -/
theorem eq_linear_of_quad_eval {f : ℤ → ZMod p} {a₀ a₁ a₂ b₀ b₁ b₂ : ZMod p}
    (hf1 : ∀ τ : ℤ, f τ = a₀ + a₁ * (τ : ZMod p) + a₂ * (τ : ZMod p) ^ 2)
    (hf2 : ∀ τ : ℤ, f τ = b₀ + b₁ * (τ : ZMod p) + b₂ * (τ : ZMod p) ^ 2)
    (h2 : a₂ = b₂) : a₁ = b₁ := by
  have h0 : a₀ = b₀ := by
    have h := (hf1 0).symm.trans (hf2 0); linear_combination h
  have h1 : a₀ + a₁ + a₂ = b₀ + b₁ + b₂ := by
    have h := (hf1 1).symm.trans (hf2 1); linear_combination h
  linear_combination h1 - h0 - h2

end ShiftExpansions

/-! ### 5. `kerLast` avoidance helpers and `exists_linear_tau_witness` (Cases 1–4) -/

section LinearTauWitness

variable {p t m q : ℕ} {V : Type*} [CommGroup V]

/-- `V / kerLast ht T` is a nontrivial finite elementary abelian `p`-group, so its order is
either `p` or at least `p ^ 2`. -/
theorem kerLast_index_eq_p_or_sq_le [Fact p.Prime] [Finite V] (ht : 1 ≤ t)
    (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0) :
    (kerLast ht T).index = p ∨ p ^ 2 ≤ (kerLast ht T).index := by
  have hp : p.Prime := Fact.out
  let K := kerLast ht T
  have hQ_p : IsPGroup p (V ⧸ K) := by
    intro q
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective K q
    refine ⟨1, ?_⟩
    rw [pow_one, ← map_pow, QuotientGroup.mk'_apply]
    exact (QuotientGroup.eq_one_iff _).mpr (pow_p_mem_kerLast ht T v)
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hQ_p
  have hcard : K.index = p ^ k := by change Nat.card (V ⧸ K) = p ^ k; exact hk
  have hk_ne0 : k ≠ 0 := by
    intro hk0
    rw [hk0, pow_zero] at hcard
    have hsub : Subsingleton (V ⧸ K) := Finite.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
    obtain ⟨x, y, z, hne⟩ := hnontriv
    have hmem : z ∈ K := (QuotientGroup.eq_one_iff z).mp (Subsingleton.elim _ _)
    exact hne (mem_kerLast.mp hmem x y)
  rcases Nat.eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hk_ne0) with rfl | hgt
  · left; simpa using hcard
  · right; rw [hcard]; exact Nat.pow_le_pow_right hp.pos hgt

/-- Any nonzero homomorphism `V →* Multiplicative (ZMod p)` is nonzero somewhere outside
`kerLast ht T`. -/
theorem exists_not_mem_kerLast_hom_ne [Fact p.Prime] (ht : 1 ≤ t)
    (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0)
    (φ : V →* Multiplicative (ZMod p)) (hφ : ∃ v : V, toAdd (φ v) ≠ 0) :
    ∃ v : V, v ∉ kerLast ht T ∧ toAdd (φ v) ≠ 0 := by
  obtain ⟨a, b, u, hu⟩ := hnontriv
  have hu_not : u ∉ kerLast ht T := fun h => hu (mem_kerLast.mp h a b)
  by_cases hfu : toAdd (φ u) ≠ 0
  · exact ⟨u, hu_not, hfu⟩
  · push Not at hfu
    obtain ⟨w, hw⟩ := hφ
    by_cases hwK : w ∈ kerLast ht T
    · have hnot : u * w ∉ kerLast ht T := fun h =>
        hu_not (by simpa using (kerLast ht T).mul_mem h ((kerLast ht T).inv_mem hwK))
      refine ⟨u * w, hnot, ?_⟩
      rw [map_mul, toAdd_mul, hfu, zero_add]; exact hw
    · exact ⟨w, hwK, hw⟩

/-- Witness avoiding `kerLast ht T` for any nonzero 2-block combination
`α * R₀(X₁, X₂) + β * R₀(X₂, X₁)`. -/
theorem exists_X_avoid_K_of_twoBlock [Fact p.Prime] [Finite V] (ht : 1 ≤ t)
    (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0) (hc : contentR T < t)
    {α β : ZMod p} (hαβ : α ≠ 0 ∨ β ≠ 0) :
    ∃ X₁ X₂ : V, X₁ ∉ kerLast ht T ∧ α * r0Map T X₁ X₂ + β * r0Map T X₂ X₁ ≠ 0 := by
  rcases kerLast_index_eq_p_or_sq_le ht T hnontriv with hK1 | hK2
  · obtain ⟨γ, ξ, hγ_ker, hsurj, hT1, hc0, _⟩ := rank_one_struct ht T hself hjac hnontriv hK1
    have hp : p.Prime := Fact.out
    have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
    have hr0_eq : ∀ x y : V, r0Map T x y =
        (toAdd (γ x) * toAdd (ξ y) - toAdd (ξ x) * toAdd (γ y)) * toAdd (γ y) := fun x y => by
      have h1 : r0Map T x y = tMod1 ht T x y y := by
        unfold r0Map divP tMod1 rMap
        rw [hc0, pow_zero, Nat.div_one]
        conv_rhs => rw [← ZMod.natCast_zmod_val (tAdd T x y y), map_natCast]
      rw [h1, hT1]
    obtain ⟨X₁, hX₁⟩ := hsurj (1, 0)
    have hX1_1 : toAdd (γ X₁) = 1 := congrArg Prod.fst hX₁
    have hX1_2 : toAdd (ξ X₁) = 0 := congrArg Prod.snd hX₁
    have hX₁_not : X₁ ∉ kerLast ht T := fun h => by
      have hγ1 := (hγ_ker X₁).mp h
      rw [hγ1, toAdd_one] at hX1_1; exact zero_ne_one hX1_1
    by_cases hβ : β ≠ 0
    · obtain ⟨X₂, hX₂⟩ := hsurj (0, 1)
      have hX2_1 : toAdd (γ X₂) = 0 := congrArg Prod.fst hX₂
      have hX2_2 : toAdd (ξ X₂) = 1 := congrArg Prod.snd hX₂
      refine ⟨X₁, X₂, hX₁_not, ?_⟩
      rw [hr0_eq, hr0_eq, hX1_1, hX1_2, hX2_1, hX2_2]
      have : α * ((1 * 1 - 0 * 0) * 0) + β * ((0 * 0 - 1 * 1) * 1) = -β := by ring
      rw [this]; exact neg_ne_zero.mpr hβ
    · push Not at hβ
      have hα : α ≠ 0 := hαβ.resolve_right (by simp [hβ])
      obtain ⟨X₂, hX₂⟩ := hsurj (1, 1)
      have hX2_1 : toAdd (γ X₂) = 1 := congrArg Prod.fst hX₂
      have hX2_2 : toAdd (ξ X₂) = 1 := congrArg Prod.snd hX₂
      refine ⟨X₁, X₂, hX₁_not, ?_⟩
      rw [hr0_eq, hr0_eq, hX1_1, hX1_2, hX2_1, hX2_2, hβ]
      have : α * ((1 * 1 - 0 * 1) * 1) + 0 * ((1 * 0 - 1 * 1) * 1) = α := by ring
      rw [this]; exact hα
  · by_cases hα : α ≠ 0
    · obtain ⟨x₀, y₀, hxy₀⟩ := exists_r0Map_ne_zero T hc
      obtain ⟨X₁, hX₁_not, hne, hkill⟩ :=
        exists_r0Map_kill_rev_avoid_K ht T hself hc hK2 ⟨x₀, hxy₀⟩
      refine ⟨X₁, y₀, hX₁_not, ?_⟩
      rw [hkill, mul_zero, add_zero]; exact mul_ne_zero hα hne
    · push Not at hα
      have hβ : β ≠ 0 := hαβ.resolve_left (by simp [hα])
      obtain ⟨X₂, X₁, hX₁_not, hne⟩ := exists_not_mem_kerLast_r0Map_ne ht T hself hjac hnontriv hc
      refine ⟨X₁, X₂, hX₁_not, ?_⟩
      rw [hα, zero_mul, zero_add]; exact mul_ne_zero hβ hne

/-- Finite `ZMod 2` witness for Case 1 when `p = 2`, `rank Γ₁ = 1`, and `0 ∉ {i, j}`. -/
private theorem zmod2_rank1_case1_witness (α β d₁ d₂ : ZMod 2) (hαβ : α ≠ 0 ∨ β ≠ 0) :
    ∃ x₀ gi xi gj xj : ZMod 2,
      α * ((gi * xj - xi * gj) * gj) + β * ((gj * xi - xj * gi) * gi) +
      d₁ * ((1 * xi - x₀ * gi) * gj) + d₂ * ((gi * xj - xi * gj) * 1) ≠ 0 := by
  by_cases hd1 : d₁ = 1
  · subst hd1
    exact ⟨1, 1, 0, 1, 0, by
      have : α * ((1 * 0 - 0 * 1) * 1) + β * ((1 * 0 - 0 * 1) * 1) +
          1 * ((1 * 0 - 1 * 1) * 1) + d₂ * ((1 * 0 - 0 * 1) * 1) = (-1 : ZMod 2) := by ring
      rw [this]; decide⟩
  · have hd1_0 : d₁ = 0 := zmod2_eq_zero_of_ne_one d₁ hd1
    subst hd1_0
    by_cases hα : α = 1
    · subst hα
      by_cases hβ : β = 1
      · subst hβ
        by_cases hd2 : d₂ = 0
        · subst hd2; exact ⟨0, 1, 0, 0, 1, by decide⟩
        · have := zmod2_eq_one_of_ne_zero d₂ hd2
          subst this; exact ⟨0, 1, 0, 1, 1, by decide⟩
      · have hβ0 : β = 0 := zmod2_eq_zero_of_ne_one β hβ
        subst hβ0
        by_cases hd2 : d₂ = 0
        · subst hd2; exact ⟨0, 0, 1, 1, 0, by decide⟩
        · have := zmod2_eq_one_of_ne_zero d₂ hd2
          subst this; exact ⟨0, 1, 0, 0, 1, by decide⟩
    · have hα0 : α = 0 := zmod2_eq_zero_of_ne_one α hα
      have hβ1 : β = 1 := zmod2_eq_one_of_ne_zero β (hαβ.resolve_left (by simp [hα0]))
      subst hα0; subst hβ1
      by_cases hd2 : d₂ = 0
      · subst hd2; exact ⟨0, 1, 0, 0, 1, by decide⟩
      · have := zmod2_eq_one_of_ne_zero d₂ hd2
        subst this; exact ⟨0, 0, 1, 1, 0, by decide⟩

/-- Witness avoiding `kerLast ht T` for Case 1 when `0 ∉ {i, j}`: given
`α R₀(Xi, Xj) + β R₀(Xj, Xi)`
plus a `(0, i, j)` 3-block trilinear term `norm3Map T c a x y z'`, finds `(X₀, Xi, Xj)` with
`X₀ ∉ kerLast ht T` making the sum nonzero (covering odd `p`, `p = 2` rank `≥ 2`, and `p = 2`
rank `1`). -/
theorem exists_X_avoid_K_case1_off0 [Fact p.Prime] [Finite V] (ht : 1 ≤ t)
    {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0) (hc : contentR T < t)
    {hq : 2 * q ≤ m} {c : Fin m → Fin m → Fin m → ℤ} {a : ℕ} (ha : a < t)
    (hdiv : PropDivisible T hq c a) {α β : ZMod p} (hαβ : α ≠ 0 ∨ β ≠ 0)
    (x y z' : Fin m) (hord : blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z')
    (isPerm : Bool) :
    let L : V → V → V → ZMod p := fun X₀ Xi Xj =>
      if isPerm then norm3Map T c a x y z' X₀ Xj Xi else norm3Map T c a x y z' X₀ Xi Xj
    ∃ X₀ Xi Xj : V, X₀ ∉ kerLast ht T ∧ α * r0Map T Xi Xj + β * r0Map T Xj Xi + L X₀ Xi Xj ≠ 0 := by
  intro L
  have hp : p.Prime := Fact.out
  obtain ⟨G, hG⟩ := norm3Map_trilin ha hdiv hord.1 hord.2
  have hL_hom : ∀ Xi Xj X₁ X₂ : V, L (X₁ * X₂) Xi Xj = L X₁ Xi Xj + L X₂ Xi Xj :=
    fun Xi Xj X₁ X₂ => by
    dsimp only [L]; split_ifs <;> rw [← hG, ← hG, ← hG, map_mul, MonoidHom.mul_apply,
      MonoidHom.mul_apply, toAdd_mul]
  have hL_inv : ∀ Xi Xj X₀ : V, L X₀⁻¹ Xi Xj = -L X₀ Xi Xj := fun Xi Xj X₀ => by
    dsimp only [L]; split_ifs <;> rw [← hG, ← hG, map_inv, MonoidHom.inv_apply,
      MonoidHom.inv_apply, toAdd_inv]
  -- Pick `(Xi₀, Xj₀)` with `f₀ := α R₀(Xi₀, Xj₀) + β R₀(Xj₀, Xi₀) ≠ 0`.
  obtain ⟨Xi₀, Xj₀, _, hf₀⟩ := exists_X_avoid_K_of_twoBlock ht T hself hjac hnontriv hc hαβ
  by_cases hp2 : p ≠ 2
  · obtain ⟨a₀, b₀, X₀, hX₀⟩ := hnontriv
    have hX₀_not : X₀ ∉ kerLast ht T := fun h => hX₀ (mem_kerLast.mp h a₀ b₀)
    have hX₀i_not : X₀⁻¹ ∉ kerLast ht T :=
      fun h => hX₀_not (by simpa using (kerLast ht T).inv_mem h)
    by_cases h1 : α * r0Map T Xi₀ Xj₀ + β * r0Map T Xj₀ Xi₀ + L X₀ Xi₀ Xj₀ ≠ 0
    · exact ⟨X₀, Xi₀, Xj₀, hX₀_not, h1⟩
    · refine ⟨X₀⁻¹, Xi₀, Xj₀, hX₀i_not, fun h2 => ?_⟩
      push Not at h1
      rw [hL_inv] at h2
      have hsum : (2 : ZMod p) * (α * r0Map T Xi₀ Xj₀ + β * r0Map T Xj₀ Xi₀) = 0 := by
        linear_combination h1 + h2
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h; exact hp2 (by
          have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
          have hle := Nat.le_of_dvd (by norm_num) hd; have hge := hp.two_le; omega)
      exact hf₀ ((mul_eq_zero.mp hsum).resolve_left h2ne)
  · push Not at hp2
    rcases kerLast_index_eq_p_or_sq_le ht T hnontriv with hK1 | hK2
    · -- `p = 2` and `rank Γ₁ = 1`: apply `rank_one_struct` and explicit `ZMod 2` witnesses.
      obtain ⟨γ, ξ, hγ_ker, hsurj, hT1, hc0, he_div⟩ :=
        rank_one_struct ht T hself hjac hnontriv hK1
      have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
      obtain ⟨hd1, hd2⟩ := he_div a ha.le (e1Coeff c x y z') (e2Coeff c x y z')
        (hdiv.2.2 x y z' hord.1 hord.2)
      obtain ⟨k₁, hk₁⟩ := hd1
      obtain ⟨k₂, hk₂⟩ := hd2
      have hnorm3 : ∀ X Y Z : V, norm3Map T c a x y z' X Y Z =
          (k₁ : ZMod p) * tMod1 ht T X Y Z + (k₂ : ZMod p) * tMod1 ht T Y Z X := fun X Y Z => by
        unfold norm3Map
        have hcast : ∀ (k : ℤ) (u : ZMod (p ^ t)),
            (((p ^ a : ℕ) : ℤ) * k : ℤ) * u =
              (p : ZMod (p ^ t)) ^ a * ((k * (u.val : ℤ) : ℤ) : ZMod (p ^ t)) := fun k u => by
          push_cast; rw [ZMod.natCast_zmod_val]; ring
        have hcomb : (e1Coeff c x y z' : ZMod (p ^ t)) * tAdd T X Y Z +
            (e2Coeff c x y z' : ZMod (p ^ t)) * tAdd T Y Z X =
            (p : ZMod (p ^ t)) ^ a *
              ((k₁ * ((tAdd T X Y Z).val : ℤ) + k₂ * ((tAdd T Y Z X).val : ℤ) : ℤ) :
                ZMod (p ^ t)) := by
          rw [hk₁, hk₂]; push_cast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
        rw [hcomb, divP_pow_mul_int ha]
        have ht1 : ∀ A B C : V, ((tAdd T A B C).val : ZMod p) = tMod1 ht T A B C :=
          fun A B C => by
            unfold tMod1
            conv_rhs => rw [← ZMod.natCast_zmod_val (tAdd T A B C), map_natCast]
        push_cast; rw [ht1, ht1]
      have hr0_eq : ∀ u v : V, r0Map T u v =
          (toAdd (γ u) * toAdd (ξ v) - toAdd (ξ u) * toAdd (γ v)) * toAdd (γ v) := fun u v => by
        have h1 : r0Map T u v = tMod1 ht T u v v := by
          unfold r0Map divP tMod1 rMap
          rw [hc0, pow_zero, Nat.div_one]
          conv_rhs => rw [← ZMod.natCast_zmod_val (tAdd T u v v), map_natCast]
        rw [h1, hT1]
      -- Express `L X₀ Xi Xj` as `d₁ * T₁(X₀, Xi, Xj) + d₂ * T₁(Xi, Xj, X₀)` using Jacobi / skew.
      have hL_form : ∃ d₁ d₂ : ZMod p, ∀ X₀ Xi Xj : V,
          L X₀ Xi Xj = d₁ * tMod1 ht T X₀ Xi Xj + d₂ * tMod1 ht T Xi Xj X₀ := by
        cases isPerm
        · exact ⟨(k₁ : ZMod p), (k₂ : ZMod p), fun X₀ Xi Xj => hnorm3 X₀ Xi Xj⟩
        · refine ⟨(k₁ : ZMod p), (k₁ : ZMod p) - (k₂ : ZMod p), fun X₀ Xi Xj => ?_⟩
          change norm3Map T c a x y z' X₀ Xj Xi = _
          rw [hnorm3 X₀ Xj Xi, hT1, hT1, hT1, hT1]; ring
      obtain ⟨d₁, d₂, hLf⟩ := hL_form
      -- Substitute `p = 2` and pull back explicit witnesses from `zmod2_rank1_case1_witness`.
      subst hp2
      obtain ⟨x₀, gi, xi, gj, xj, hw⟩ := zmod2_rank1_case1_witness α β d₁ d₂ hαβ
      obtain ⟨X₀, hX₀⟩ := hsurj (1, x₀)
      obtain ⟨Xi, hXi⟩ := hsurj (gi, xi)
      obtain ⟨Xj, hXj⟩ := hsurj (gj, xj)
      have hX0_1 : toAdd (γ X₀) = 1 := congrArg Prod.fst hX₀
      have hX0_2 : toAdd (ξ X₀) = x₀ := congrArg Prod.snd hX₀
      have hXi_1 : toAdd (γ Xi) = gi := congrArg Prod.fst hXi
      have hXi_2 : toAdd (ξ Xi) = xi := congrArg Prod.snd hXi
      have hXj_1 : toAdd (γ Xj) = gj := congrArg Prod.fst hXj
      have hXj_2 : toAdd (ξ Xj) = xj := congrArg Prod.snd hXj
      have hX₀_not : X₀ ∉ kerLast ht T := fun h => by
        rw [(hγ_ker X₀).mp h, toAdd_one] at hX0_1; exact zero_ne_one hX0_1
      refine ⟨X₀, Xi, Xj, hX₀_not, ?_⟩
      rw [hLf, hr0_eq, hr0_eq, hT1, hT1, hX0_1, hX0_2, hXi_1, hXi_2, hXj_1, hXj_2]
      simpa only [add_assoc] using hw
    · -- `p = 2` and `|V / K| ≥ 4`: find `a, b ∉ K` with `a * b ∉ K`.
      classical
      let K := kerLast ht T
      have hcard : 4 ≤ Nat.card (V ⧸ K) := by
        have h4 : 4 ≤ K.index := by
          calc 4 = 2 ^ 2 := by norm_num
            _ = p ^ 2 := by rw [hp2]
            _ ≤ K.index := hK2
        exact h4
      obtain ⟨a₁, b₁, v₁, hv₁⟩ := hnontriv
      have hv₁_not : v₁ ∉ K := fun h => hv₁ (mem_kerLast.mp h a₁ b₁)
      have hex2 : ∃ v₂ : V, v₂ ∉ K ∧ v₁ * v₂ ∉ K := by
        by_contra hall; push Not at hall
        -- Every `q : V ⧸ K` equals `1` or `mk' K v₁`, contradicting `4 ≤ |V ⧸ K|`.
        have : Fintype (V ⧸ K) := Fintype.ofFinite (V ⧸ K)
        have hsub : (Finset.univ : Finset (V ⧸ K)) ⊆ {1, QuotientGroup.mk' K v₁} := by
          intro q _
          obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective K q
          by_cases hv : v ∈ K
          · have h1 : QuotientGroup.mk' K v = 1 := (QuotientGroup.eq_one_iff v).mpr hv
            rw [h1]; exact Finset.mem_insert_self _ _
          · apply Finset.mem_insert_of_mem
            rw [Finset.mem_singleton]
            have hmul := hall v hv
            have h1 : QuotientGroup.mk' K v₁ * QuotientGroup.mk' K v = 1 := by
              rw [← map_mul, QuotientGroup.mk'_apply]; exact (QuotientGroup.eq_one_iff _).mpr hmul
            have hv1_sq : QuotientGroup.mk' K v₁ * QuotientGroup.mk' K v₁ = 1 := by
              rw [← map_mul, ← sq, ← hp2, QuotientGroup.mk'_apply]
              exact (QuotientGroup.eq_one_iff _).mpr (pow_p_mem_kerLast ht T v₁)
            calc QuotientGroup.mk' K v = 1 * QuotientGroup.mk' K v := (one_mul _).symm
              _ = (QuotientGroup.mk' K v₁ * QuotientGroup.mk' K v₁) * QuotientGroup.mk' K v := by
                  rw [hv1_sq]
              _ = QuotientGroup.mk' K v₁ * (QuotientGroup.mk' K v₁ * QuotientGroup.mk' K v) :=
                  mul_assoc _ _ _
              _ = QuotientGroup.mk' K v₁ := by rw [h1, mul_one]
        have hle := Finset.card_le_card hsub
        have hle2 : ({1, QuotientGroup.mk' K v₁} : Finset (V ⧸ K)).card ≤ 2 :=
          Finset.card_le_two
        rw [Nat.card_eq_fintype_card] at hcard
        exact absurd (hcard.trans (hle.trans hle2)) (by norm_num)
      obtain ⟨v₂, hv₂_not, hv12_not⟩ := hex2
      by_cases h1 : α * r0Map T Xi₀ Xj₀ + β * r0Map T Xj₀ Xi₀ + L v₁ Xi₀ Xj₀ ≠ 0
      · exact ⟨v₁, Xi₀, Xj₀, hv₁_not, h1⟩
      · by_cases h2 : α * r0Map T Xi₀ Xj₀ + β * r0Map T Xj₀ Xi₀ + L v₂ Xi₀ Xj₀ ≠ 0
        · exact ⟨v₂, Xi₀, Xj₀, hv₂_not, h2⟩
        · refine ⟨v₁ * v₂, Xi₀, Xj₀, hv12_not, fun h3 => ?_⟩
          push Not at h1 h2
          rw [hL_hom] at h3
          exact hf₀ (by linear_combination h1 + h2 - h3)

/-- Predicate: `c` has zero normalized 2-block components touching paired block `i₀`. -/
@[expose] def NoTwoBlockTouching (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hq : 2 * q ≤ m) (c : Fin m → Fin m → Fin m → ℤ) (a : ℕ) (i₀ : Fin q) : Prop :=
  (∀ j : Fin q, j ≠ i₀ → ¬ (pencilOf T hq c a i₀ j).Nonzero) ∧
  (∀ s : Fin (m - 2 * q),
    norm2Coeff T a (d2Coeff c (pairU hq i₀) (spareIdx hq s) (spareIdx hq s)) = 0 ∧
    norm2Coeff T a (d2Coeff c (pairV hq i₀) (spareIdx hq s) (spareIdx hq s)) = 0 ∧
    norm2Coeff T a (d2Coeff c (spareIdx hq s) (pairU hq i₀) (pairU hq i₀)) = 0 ∧
    norm2Coeff T a (d2Mix hq c (spareIdx hq s) i₀) = 0 ∧
    norm2Coeff T a (d2Coeff c (spareIdx hq s) (pairV hq i₀) (pairV hq i₀)) = 0)

/-- Evaluating `c0Eval` on a proportional vector supported on paired block `i` and spare `s`. -/
theorem c0Eval_propVec_pair_spare [Fact p.Prime] (ht : 1 ≤ t)
    {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0) {hq : 2 * q ≤ m}
    {c : Fin m → Fin m → Fin m → ℤ} {a : ℕ} (ha : a < t) (hdiv : PropDivisible T hq c a)
    (i : Fin q) (s : Fin (m - 2 * q)) (Xi Zs : V) (l₁ l₂ : Fin q → ℤ) :
    let X : Fin q → V := fun k => if k = i then Xi else 1
    let z : Fin (m - 2 * q) → V := fun r => if r = s then Zs else 1
    c0Eval T hq c a (propVec hq X l₁ l₂ z) =
      ((l₁ i : ZMod p) * norm2Coeff T a (d2Coeff c (pairU hq i) (spareIdx hq s) (spareIdx hq s)) +
       (l₂ i : ZMod p) * norm2Coeff T a (d2Coeff c (pairV hq i) (spareIdx hq s) (spareIdx hq s))) *
        r0Map T Xi Zs +
      quadBlk T hq c a (spareIdx hq s) i (l₁ i : ZMod p) (l₂ i : ZMod p) * r0Map T Zs Xi := by
  intro X z
  rw [c0Eval_propVec ht hself hjac hnontriv ha hdiv]
  have h1 : (∑ k₁ : Fin q, ∑ k₂ : Fin q, if k₁ ≠ k₂ then
      pairFormA T hq c a k₁ k₂ (l₁ k₁ : ZMod p) (l₂ k₁ : ZMod p)
        (l₁ k₂ : ZMod p) (l₂ k₂ : ZMod p) * r0Map T (X k₁) (X k₂) else 0) = 0 :=
    Finset.sum_eq_zero fun k₁ _ => Finset.sum_eq_zero fun k₂ _ => by
      by_cases hne : k₁ ≠ k₂
      · rw [ite_eq_left hne]
        by_cases h1 : k₁ = i
        · subst h1; simp [X, hne.symm, r0Map_one_right]
        · simp [X, h1, r0Map_one_left]
      · rw [ite_eq_right hne]
  have h2 : (∑ k : Fin q, ∑ r : Fin (m - 2 * q),
      ((l₁ k : ZMod p) * norm2Coeff T a (d2Coeff c (pairU hq k) (spareIdx hq r) (spareIdx hq r)) +
       (l₂ k : ZMod p) * norm2Coeff T a (d2Coeff c (pairV hq k) (spareIdx hq r) (spareIdx hq r))) *
        r0Map T (X k) (z r)) =
      ((l₁ i : ZMod p) * norm2Coeff T a (d2Coeff c (pairU hq i) (spareIdx hq s) (spareIdx hq s)) +
       (l₂ i : ZMod p) * norm2Coeff T a (d2Coeff c (pairV hq i) (spareIdx hq s) (spareIdx hq s))) *
        r0Map T Xi Zs := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single s]
      · simp [X, z]
      · intro r _ hr; simp [z, hr, r0Map_one_right]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk; exact Finset.sum_eq_zero fun r _ => by simp [X, hk, r0Map_one_left]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h3 : (∑ r : Fin (m - 2 * q), ∑ k : Fin q,
      quadBlk T hq c a (spareIdx hq r) k (l₁ k : ZMod p) (l₂ k : ZMod p) *
        r0Map T (z r) (X k)) =
      quadBlk T hq c a (spareIdx hq s) i (l₁ i : ZMod p) (l₂ i : ZMod p) * r0Map T Zs Xi := by
    rw [Finset.sum_eq_single s]
    · rw [Finset.sum_eq_single i]
      · simp [X, z]
      · intro k _ hk; simp [X, hk, r0Map_one_right]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r _ hr; exact Finset.sum_eq_zero fun k _ => by simp [z, hr, r0Map_one_left]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h4 : (∑ r : Fin (m - 2 * q), ∑ s' : Fin (m - 2 * q), if r ≠ s' then
      norm2Coeff T a (d2Coeff c (spareIdx hq r) (spareIdx hq s') (spareIdx hq s')) *
        r0Map T (z r) (z s') else 0) = 0 :=
    Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s' _ => by
      by_cases hne : r ≠ s'
      · rw [ite_eq_left hne]
        by_cases h1 : r = s
        · subst h1; simp [z, hne.symm, r0Map_one_right]
        · simp [z, h1, r0Map_one_left]
      · rw [ite_eq_right hne]
  have h5 : (∑ x : Fin m, ∑ y : Fin m, ∑ z' : Fin m,
      if blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z' then
        norm3Map T c a x y z' (propVec hq X l₁ l₂ z x) (propVec hq X l₁ l₂ z y)
          (propVec hq X l₁ l₂ z z') else 0) = 0 := by
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
      Finset.sum_eq_zero fun z' _ => ?_
    by_cases hord : blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z'
    · rw [ite_eq_left hord]
      have hw1 : ∀ r : Fin m, blockOf hq r ≠ pairBlk hq i → blockOf hq r ≠ spareBlk hq s →
          propVec hq X l₁ l₂ z r = 1 := fun r hri hrs => by
        unfold propVec
        by_cases hr : r.val < 2 * q
        · rw [dite_eq_left hr]
          let k : Fin q := ⟨r.val / 2, by omega⟩
          have hblk : blockOf hq r = pairBlk hq k := by unfold blockOf pairBlk; rw [dite_eq_left hr]
          have hki : k ≠ i := fun h => hri (hblk.trans (congrArg _ h))
          dsimp only [k] at hki; split_ifs <;> simp [X, hki]
        · rw [dite_eq_right hr]
          let sp : Fin (m - 2 * q) := ⟨r.val - 2 * q, by omega⟩
          have hblk : blockOf hq r = spareBlk hq sp := by
            unfold blockOf spareBlk; rw [dite_eq_right hr]; exact Fin.ext (by dsimp [sp]; omega)
          have hsp : sp ≠ s := fun h => hrs (hblk.trans (congrArg _ h))
          dsimp only [sp] at hsp; simp [z, hsp]
      have hne1 : blockOf hq x ≠ blockOf hq y := ne_of_lt hord.1
      have hne2 : blockOf hq x ≠ blockOf hq z' := ne_of_lt (lt_trans hord.1 hord.2)
      have hne3 : blockOf hq y ≠ blockOf hq z' := ne_of_lt hord.2
      have h3ne : (blockOf hq x ≠ pairBlk hq i ∧ blockOf hq x ≠ spareBlk hq s) ∨
          (blockOf hq y ≠ pairBlk hq i ∧ blockOf hq y ≠ spareBlk hq s) ∨
          (blockOf hq z' ≠ pairBlk hq i ∧ blockOf hq z' ≠ spareBlk hq s) := by
        by_contra h; push Not at h
        by_cases hxi : blockOf hq x = pairBlk hq i
        · exact hne3 ((h.2.1 fun he => hne1 (hxi.trans he.symm)).trans
            (h.2.2 fun he => hne2 (hxi.trans he.symm)).symm)
        · have hxs := h.1 hxi
          have hyi : blockOf hq y = pairBlk hq i := by
            by_contra hyi'; exact hne1 (hxs.trans (h.2.1 hyi').symm)
          have hzi : blockOf hq z' = pairBlk hq i := by
            by_contra hzi'; exact hne2 (hxs.trans (h.2.2 hzi').symm)
          exact hne3 (hyi.trans hzi.symm)
      rcases h3ne with ⟨hx1, hx2⟩ | ⟨hy1, hy2⟩ | ⟨hz1, hz2⟩
      · rw [hw1 x hx1 hx2]; unfold norm3Map
        rw [tAdd_one_left, tAdd_one_right, mul_zero, mul_zero, add_zero, divP_zero]
      · rw [hw1 y hy1 hy2]; unfold norm3Map
        rw [tAdd_one_mid, tAdd_one_left, mul_zero, mul_zero, add_zero, divP_zero]
      · rw [hw1 z' hz1 hz2]; unfold norm3Map
        rw [tAdd_one_right, tAdd_one_mid, mul_zero, mul_zero, add_zero, divP_zero]
    · rw [ite_eq_right hord]
  rw [h1, h2, h3, h4, h5]; ring

/-- If `c` has `NoTwoBlockTouching` at paired block `i₀`, then for ANY `IsBlockDiag` rotation `M`,
`partnerP3` of `transCoeff M c` at `i₀` vanishes identically! -/
theorem partnerP3_eq_zero_of_noTwoBlockTouching [Fact p.Prime] (ht : 1 ≤ t)
    {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0) {hq : 2 * q ≤ m}
    {c : Fin m → Fin m → Fin m → ℤ} {a : ℕ} (ha : a < t) (hdiv_c : PropDivisible T hq c a)
    {M : Matrix (Fin m) (Fin m) ℤ} (hbd : IsBlockDiag hq M)
    (hdiv_rot : PropDivisible T hq (transCoeff M c) a)
    {i₀ : Fin q} (hno : NoTwoBlockTouching T hq c a i₀) (z₀ : Fin (m - 2 * q) → V)
    (X : Fin q → V) : partnerP3 T hq (transCoeff M c) a i₀ z₀ X = 0 := by
  by_cases hca : contentR T ≤ a
  · have hc : contentR T < t := by omega
    obtain ⟨x₀, y₀, hxy₀⟩ := exists_r0Map_ne_zero T hc
    obtain ⟨u₀, hu_ne, hu_kill⟩ := exists_r0Map_kill_rev T hself hc ⟨x₀, hxy₀⟩
    unfold partnerP3
    have h1 : (∑ i : Fin q, if i ≠ i₀ then
        norm2Coeff T a (d2Coeff (transCoeff M c) (pairU hq i) (pairV hq i₀) (pairV hq i₀)) *
          r0Map T (X i) (X i₀) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i ≠ i₀
      · rw [ite_eq_left hi]
        let l₁ : Fin q → ℤ := fun k => if k = i then 1 else 0
        let l₂ : Fin q → ℤ := fun k => if k = i₀ then 1 else 0
        let Xv : Fin q → V := fun k => if k = i then u₀ else if k = i₀ then y₀ else 1
        have hL := c0Eval_propVec_two_pairs ht hself hjac hnontriv ha hdiv_rot hi u₀ y₀ l₁ l₂
        have hR := c0Eval_blockDiag_propVec T hself hjac hbd c a Xv l₁ l₂ (fun _ => 1)
        have hP0 : ¬ (pencilOf T hq c a i i₀).Nonzero := by
          rw [← pencilOf_swap]; exact Pencil.not_nonzero_swap (hno.1 i hi)
        have hR0 : c0Eval T hq c a (propVec hq Xv
            (fun k => M (pairU hq k) (pairU hq k) * l₁ k + M (pairU hq k) (pairV hq k) * l₂ k)
            (fun k => M (pairV hq k) (pairU hq k) * l₁ k + M (pairV hq k) (pairV hq k) * l₂ k)
            (fun _ => 1)) = 0 := by
          rw [c0Eval_propVec_two_pairs ht hself hjac hnontriv ha hdiv_c hi u₀ y₀,
            Pencil.evalA_eq_zero_of_not_nonzero hP0, Pencil.evalB_eq_zero_of_not_nonzero hP0]; ring
        have heq := hL.symm.trans (hR.trans hR0)
        rw [hu_kill, mul_zero, add_zero] at heq
        have hcoeff : (pencilOf T hq (transCoeff M c) a i i₀).evalA
            (l₁ i : ZMod p) (l₂ i : ZMod p) (l₁ i₀ : ZMod p) (l₂ i₀ : ZMod p) =
            norm2Coeff T a (d2Coeff (transCoeff M c) (pairU hq i) (pairV hq i₀) (pairV hq i₀)) := by
          unfold Pencil.evalA pencilOf; simp [l₁, l₂, hi, hi.symm]
        rw [hcoeff] at heq
        rw [(mul_eq_zero.mp heq).resolve_right hu_ne, zero_mul]
      · rw [ite_eq_right hi]
    have h2 : (∑ s : Fin (m - 2 * q),
        norm2Coeff T a (d2Coeff (transCoeff M c) (spareIdx hq s) (pairV hq i₀) (pairV hq i₀)) *
          r0Map T (z₀ s) (X i₀)) = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      let l₁ : Fin q → ℤ := fun _ => 0
      let l₂ : Fin q → ℤ := fun k => if k = i₀ then 1 else 0
      let Xv : Fin q → V := fun k => if k = i₀ then y₀ else 1
      let zv : Fin (m - 2 * q) → V := fun r => if r = s then u₀ else 1
      have hL := c0Eval_propVec_pair_spare ht hself hjac hnontriv ha hdiv_rot i₀ s y₀ u₀ l₁ l₂
      have hR := c0Eval_blockDiag_propVec T hself hjac hbd c a Xv l₁ l₂ zv
      have hR0 : c0Eval T hq c a (propVec hq Xv
          (fun k => M (pairU hq k) (pairU hq k) * l₁ k + M (pairU hq k) (pairV hq k) * l₂ k)
          (fun k => M (pairV hq k) (pairU hq k) * l₁ k + M (pairV hq k) (pairV hq k) * l₂ k)
          zv) = 0 := by
        rw [c0Eval_propVec_pair_spare ht hself hjac hnontriv ha hdiv_c i₀ s y₀ u₀]
        have hs := hno.2 s
        unfold quadBlk; simp [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2]
      have heq := hL.symm.trans (hR.trans hR0)
      rw [hu_kill, mul_zero, zero_add] at heq
      have hcoeff : quadBlk T hq (transCoeff M c) a (spareIdx hq s) i₀ (l₁ i₀ : ZMod p)
          (l₂ i₀ : ZMod p) =
          norm2Coeff T a
            (d2Coeff (transCoeff M c) (spareIdx hq s) (pairV hq i₀) (pairV hq i₀)) := by
        unfold quadBlk; simp [l₁, l₂]
      rw [hcoeff] at heq
      rw [(mul_eq_zero.mp heq).resolve_right hu_ne, zero_mul]
    rw [h1, h2, add_zero]
  · unfold partnerP3 norm2Coeff; simp [hca]

/-- **Universal 3-block partner-shift witness (used for Case 4a AND the Case 2 / Case 3 fallback):**
Given an orbit-minimal `c_cur` with `NoTwoBlockTouching` at paired block `i₀`, and a nonzero
3-block component `norm3Map T c_cur a x y z' X₀ Y₀ Z₀ ≠ 0` involving `pairBlk hq i₀`, rotates
into `L_rot` so partner shift on `i₀` has `partnerP3 ≡ 0` identically, `propVal = a`, and
`partnerP2 X* ≠ 0` (with `X* i₀ ∉ kerLast ht T` whenever `needI0 = true`, and if `i₀ ≠ 0` with
all 3-block terms on block `0` vanishing, `X* 0` can be chosen freely outside `kerLast ht T`). -/
private theorem fin_triple_uniq {α : Type*} {f : α → ℕ} {x y z a b d : α}
    (hxy : f x < f y) (hyz : f y < f z) (hab : f a < f b) (hbd : f b < f d)
    (ha : a = x ∨ a = y ∨ a = z) (hb : b = x ∨ b = y ∨ b = z) (hd : d = x ∨ d = y ∨ d = z) :
    a = x ∧ b = y ∧ d = z := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hd with rfl | rfl | rfl <;> first | exact ⟨rfl, rfl, rfl⟩ | omega

theorem exists_threeBlock_partner_witness [Fact p.Prime] (ht : 1 ≤ t)
    {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0) {hq : 2 * q ≤ m} (hq_pos : 0 < q)
    {diag : Fin q → ℤ} {E_exp : ℤ} {c_init : Fin m → Fin m → Fin m → ℤ}
    (hlt : minOrbitPropVal T hq diag E_exp c_init < t)
    (L_cur : List (SympStep hq diag E_exp))
    (hcur : propVal T hq (transCoeff (moveMat L_cur) c_init) =
      minOrbitPropVal T hq diag E_exp c_init)
    (i₀ : Fin q) (hno : NoTwoBlockTouching T hq (transCoeff (moveMat L_cur) c_init)
      (minOrbitPropVal T hq diag E_exp c_init) i₀)
    (x y z' : Fin m) (hord : blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z')
    (hmem : blockOf hq x = pairBlk hq i₀ ∨ blockOf hq y = pairBlk hq i₀ ∨
      blockOf hq z' = pairBlk hq i₀)
    (X₀ Y₀ Z₀ : V)
    (hne3 : norm3Map T (transCoeff (moveMat L_cur) c_init)
      (minOrbitPropVal T hq diag E_exp c_init) x y z' X₀ Y₀ Z₀ ≠ 0)
    (hfree0 : i₀ ≠ ⟨0, hq_pos⟩ →
      NoTwoBlockTouching T hq (transCoeff (moveMat L_cur) c_init)
        (minOrbitPropVal T hq diag E_exp c_init) ⟨0, hq_pos⟩ ∧
      ∀ a' b' d' : Fin m, blockOf hq a' < blockOf hq b' → blockOf hq b' < blockOf hq d' →
        (blockOf hq a' = pairBlk hq ⟨0, hq_pos⟩ ∨ blockOf hq b' = pairBlk hq ⟨0, hq_pos⟩ ∨
          blockOf hq d' = pairBlk hq ⟨0, hq_pos⟩) →
        ∀ u v w : V, norm3Map T (transCoeff (moveMat L_cur) c_init)
          (minOrbitPropVal T hq diag E_exp c_init) a' b' d' u v w = 0) :
    let a := minOrbitPropVal T hq diag E_exp c_init
    ∃ (L_next : List (SympStep hq diag E_exp)) (z₀ : Fin (m - 2 * q) → V) (X_star : Fin q → V),
      propVal T hq (transCoeff (moveMat L_next) c_init) = a ∧
      (∀ X : Fin q → V, partnerP3 T hq (transCoeff (moveMat L_next) c_init) a i₀ z₀ X = 0) ∧
      partnerP2 T hq (transCoeff (moveMat L_next) c_init) a i₀ z₀ X_star ≠ 0 ∧
      X_star ⟨0, hq_pos⟩ ∉ kerLast ht T := by
  set a := minOrbitPropVal T hq diag E_exp c_init
  set c := transCoeff (moveMat L_cur) c_init
  have hdiv_c : PropDivisible T hq c a := hcur ▸ propDivisible_propVal T hq c
  have hne_xy : blockOf hq x ≠ blockOf hq y := ne_of_lt hord.1
  have hne_xz : blockOf hq x ≠ blockOf hq z' := ne_of_lt (lt_trans hord.1 hord.2)
  have hne_yz : blockOf hq y ≠ blockOf hq z' := ne_of_lt hord.2
  -- For each paired block `k`, pick `SL₂` rotation `M_k`:
  -- - on `i₀`: `I₂` if the active letter in block `i₀` is `pairV i₀`, else `[[0, 1], [-1, 0]]`;
  -- - on `k ≠ i₀`: `[[0, -1], [1, 0]]` if `pairV k ∈ {x, y, z'}`, else `I₂`.
  classical
  let needSwapI0 : Prop := x = pairU hq i₀ ∨ y = pairU hq i₀ ∨ z' = pairU hq i₀
  let needSwapK (k : Fin q) : Prop := x = pairV hq k ∨ y = pairV hq k ∨ z' = pairV hq k
  let aF : Fin q → ZMod p := fun k =>
    if k = i₀ then (if needSwapI0 then 0 else 1) else (if needSwapK k then 0 else 1)
  let bF : Fin q → ZMod p := fun k =>
    if k = i₀ then (if needSwapI0 then 1 else 0) else (if needSwapK k then -1 else 0)
  let cF : Fin q → ZMod p := fun k =>
    if k = i₀ then (if needSwapI0 then -1 else 0) else (if needSwapK k then 1 else 0)
  let dF : Fin q → ZMod p := fun k =>
    if k = i₀ then (if needSwapI0 then 0 else 1) else (if needSwapK k then 0 else 1)
  have hdetF : ∀ k : Fin q, aF k * dF k - bF k * cF k = 1 := fun k => by
    dsimp only [aF, bF, cF, dF]
    by_cases hk : k = i₀
    · simp only [hk, ↓reduceIte]; by_cases h : needSwapI0 <;> simp [h]
    · simp only [hk, ↓reduceIte]; by_cases h : needSwapK k <;> simp [h]
  obtain ⟨L_rot, hbd_rot, hblk_rot⟩ :=
    exists_sl2Move_all_pairs_blockDiag (hq := hq) (diag := diag) (E_exp := E_exp) aF bF cF dF hdetF
  let L_next := L_cur ++ L_rot
  let c_rot := transCoeff (moveMat L_rot) c
  have hc_rot_orb : c_rot = transCoeff (moveMat L_next) c_init := by
    dsimp only [c_rot, c, L_next]; rw [moveMat_append, transCoeff_mul]
  have hge_rot : a ≤ propVal T hq c_rot := by
    rw [hc_rot_orb]; exact minOrbitPropVal_le T hq diag E_exp c_init _
  have hdiv_rot : PropDivisible T hq c_rot a :=
    propDivisible_mono hge_rot (propDivisible_propVal T hq c_rot)
  -- Define constant spare vector `z₀` and raw witness `X_raw : Fin q → V` carrying `(X₀, Y₀, Z₀)`.
  let z₀ : Fin (m - 2 * q) → V := fun s =>
    if spareIdx hq s = x then X₀ else if spareIdx hq s = y then Y₀
    else if spareIdx hq s = z' then Z₀ else 1
  -- Adjust the component in block `i₀` to avoid `kerLast ht T` when `i₀ = 0`, using trilinearity!
  obtain ⟨G, hG⟩ := norm3Map_trilin hlt hdiv_c hord.1 hord.2
  have hex_adj : ∃ X₀' Y₀' Z₀' : V,
      norm3Map T c a x y z' X₀' Y₀' Z₀' ≠ 0 ∧
      (blockOf hq x = pairBlk hq i₀ → X₀' ∉ kerLast ht T) ∧
      (blockOf hq y = pairBlk hq i₀ → Y₀' ∉ kerLast ht T) ∧
      (blockOf hq z' = pairBlk hq i₀ → Z₀' ∉ kerLast ht T) := by
    rcases hmem with hx | hy | hz
    · let φ : V →* Multiplicative (ZMod p) :=
        { toFun := fun v => G v Y₀ Z₀
          map_one' := by simp
          map_mul' := fun v₁ v₂ => by simp }
      obtain ⟨v, hv_not, hv_ne⟩ := exists_not_mem_kerLast_hom_ne ht T hnontriv φ
        ⟨X₀, by change toAdd (G X₀ Y₀ Z₀) ≠ 0; rw [hG]; exact hne3⟩
      exact ⟨v, Y₀, Z₀, by rw [← hG]; exact hv_ne, fun _ => hv_not,
        fun h => absurd (hx.trans h.symm) hne_xy, fun h => absurd (hx.trans h.symm) hne_xz⟩
    · let φ : V →* Multiplicative (ZMod p) :=
        { toFun := fun v => G X₀ v Z₀
          map_one' := by simp
          map_mul' := fun v₁ v₂ => by simp }
      obtain ⟨v, hv_not, hv_ne⟩ := exists_not_mem_kerLast_hom_ne ht T hnontriv φ
        ⟨Y₀, by change toAdd (G X₀ Y₀ Z₀) ≠ 0; rw [hG]; exact hne3⟩
      exact ⟨X₀, v, Z₀, by rw [← hG]; exact hv_ne,
        fun h => absurd (h.trans hy.symm) hne_xy, fun _ => hv_not,
        fun h => absurd (hy.trans h.symm) hne_yz⟩
    · obtain ⟨v, hv_not, hv_ne⟩ := exists_not_mem_kerLast_hom_ne ht T hnontriv (G X₀ Y₀)
        ⟨Z₀, by rw [hG]; exact hne3⟩
      exact ⟨X₀, Y₀, v, by rw [← hG]; exact hv_ne,
        fun h => absurd (h.trans hz.symm) hne_xz,
        fun h => absurd (h.trans hz.symm) hne_yz, fun _ => hv_not⟩
  obtain ⟨X₁, Y₁, Z₁, hne3', hX1K, hY1K, hZ1K⟩ := hex_adj
  -- Redefine `z₀` using `(X₁, Y₁, Z₁)` (identical on spares since `i₀` is a paired block!).
  let z₁ : Fin (m - 2 * q) → V := fun s =>
    if spareIdx hq s = x then X₁ else if spareIdx hq s = y then Y₁
    else if spareIdx hq s = z' then Z₁ else 1
  have ⟨a₀, b₀, vK, hvK⟩ := hnontriv
  have hvK_not : vK ∉ kerLast ht T := fun h => hvK (mem_kerLast.mp h a₀ b₀)
  let X_star : Fin q → V := fun k =>
    if pairBlk hq k = blockOf hq x then X₁
    else if pairBlk hq k = blockOf hq y then Y₁
    else if pairBlk hq k = blockOf hq z' then Z₁
    else if k = ⟨0, hq_pos⟩ then vK else 1
  have hXstar0 : X_star ⟨0, hq_pos⟩ ∉ kerLast ht T := by
    dsimp only [X_star]
    by_cases hi0 : i₀ = ⟨0, hq_pos⟩
    · by_cases h1 : pairBlk hq ⟨0, hq_pos⟩ = blockOf hq x
      · rw [ite_eq_left h1]; exact hX1K (hi0 ▸ h1.symm)
      · by_cases h2 : pairBlk hq ⟨0, hq_pos⟩ = blockOf hq y
        · rw [ite_eq_right h1, ite_eq_left h2]; exact hY1K (hi0 ▸ h2.symm)
        · by_cases h3 : pairBlk hq ⟨0, hq_pos⟩ = blockOf hq z'
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]; exact hZ1K (hi0 ▸ h3.symm)
          · exfalso; rcases hmem with h | h | h
            · exact h1 (hi0 ▸ h.symm)
            · exact h2 (hi0 ▸ h.symm)
            · exact h3 (hi0 ▸ h.symm)
    · have h0_not : pairBlk hq ⟨0, hq_pos⟩ ≠ blockOf hq x ∧
          pairBlk hq ⟨0, hq_pos⟩ ≠ blockOf hq y ∧ pairBlk hq ⟨0, hq_pos⟩ ≠ blockOf hq z' := by
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
        · exact hne3' ((hfree0 hi0).2 x y z' hord.1 hord.2 (Or.inl h.symm) X₁ Y₁ Z₁)
        · exact hne3' ((hfree0 hi0).2 x y z' hord.1 hord.2 (Or.inr (Or.inl h.symm)) X₁ Y₁ Z₁)
        · exact hne3' ((hfree0 hi0).2 x y z' hord.1 hord.2 (Or.inr (Or.inr h.symm)) X₁ Y₁ Z₁)
      rw [ite_eq_right h0_not.1, ite_eq_right h0_not.2.1, ite_eq_right h0_not.2.2,
        ite_eq_left rfl]
      exact hvK_not
  have hP3_zero : ∀ X : Fin q → V, partnerP3 T hq c_rot a i₀ z₁ X = 0 :=
    partnerP3_eq_zero_of_noTwoBlockTouching ht hself hjac hnontriv hlt hdiv_c hbd_rot
      hdiv_rot hno z₁
  -- Compute `c0Eval c_rot a` along `X_star` + `τ • partnerStep i₀` via `c0Eval_blockDiag_propVec`.
  have hlin_c : ∃ a₀_val : ZMod p, ∀ τ : ℤ,
      c0Eval T hq c_rot a (fun r => basePropVec hq X_star z₁ r *
          partnerStepVec hq i₀ X_star r ^ τ) =
        a₀_val + norm3Map T c a x y z' X₁ Y₁ Z₁ * (τ : ZMod p) := by
    let l₁_rot : ℤ → Fin q → ℤ := fun τ k =>
      moveMat L_rot (pairU hq k) (pairU hq k) * 1 +
      moveMat L_rot (pairU hq k) (pairV hq k) * (if k = i₀ then τ else 0)
    let l₂_rot : ℤ → Fin q → ℤ := fun τ k =>
      moveMat L_rot (pairV hq k) (pairU hq k) * 1 +
      moveMat L_rot (pairV hq k) (pairV hq k) * (if k = i₀ then τ else 0)
    have hpull : ∀ τ : ℤ,
        c0Eval T hq c_rot a (fun r => basePropVec hq X_star z₁ r *
            partnerStepVec hq i₀ X_star r ^ τ) =
        c0Eval T hq c a (propVec hq X_star (l₁_rot τ) (l₂_rot τ) z₁) := fun τ => by
      rw [basePropVec_mul_partnerStep]
      exact c0Eval_blockDiag_propVec T hself hjac hbd_rot c a X_star _ _ z₁
    -- Identify the `ZMod p` exponents `(l₁_rot τ k, l₂_rot τ k)` on every `k : Fin q`!
    have hl_i0 : ∀ τ : ℤ,
        ((l₁_rot τ i₀ : ZMod p) = if needSwapI0 then (τ : ZMod p) else 1) ∧
        ((l₂_rot τ i₀ : ZMod p) = if needSwapI0 then -1 else (τ : ZMod p)) := fun τ => by
      have hb := hblk_rot i₀
      simp only [aF, bF, cF, dF, ↓reduceIte] at hb
      simp only [l₁_rot, l₂_rot, ↓reduceIte]
      push_cast; rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
      by_cases h : needSwapI0 <;> simp [h]
    have hl_ne : ∀ (τ : ℤ) (k : Fin q), k ≠ i₀ →
        ((l₁_rot τ k : ZMod p) = if needSwapK k then 0 else 1) ∧
        ((l₂_rot τ k : ZMod p) = if needSwapK k then 1 else 0) := fun τ k hk => by
      have hb := hblk_rot k
      simp only [aF, bF, cF, dF, hk, ↓reduceIte] at hb
      simp only [l₁_rot, l₂_rot, hk, ↓reduceIte]
      push_cast; rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
      by_cases h : needSwapK k <;> simp [h]
    -- On `c0Eval_propVec` at `c`: every 2-block term has NO `τ`-dependence
    -- (since `NoTwoBlockTouching`
    -- kills all 2-block terms on `i₀`, and `l₁_rot τ k, l₂_rot τ k` for `k ≠ i₀` are independent of
    -- `τ`!). And among 3-block terms, the ONLY `τ`-dependent term is `(x, y, z')`!
    let w_const : Fin m → V := propVec hq X_star (l₁_rot 0) (l₂_rot 0) z₁
    -- For every `r : Fin m`, compare `w(τ) r` with `w_const r`:
    -- they agree on ALL `r` outside `pairBlk i₀`, AND inside `pairBlk i₀` one letter is constant
    -- while the active letter (`∈ {x, y, z'}`) carries `X_star i₀ ^ τ` (up to `p`-th power)!
    have hactive_i0 : ∀ r : Fin m, blockOf hq r = pairBlk hq i₀ →
        ((r = x ∨ r = y ∨ r = z') ↔
          (if needSwapI0 then r = pairU hq i₀ else r = pairV hq i₀)) := fun r hr => by
      have hsub := eq_pairU_or_pairV_of_blockOf_eq hq hr
      have hmem_l : ∃ l : Fin m, (l = x ∨ l = y ∨ l = z') ∧ blockOf hq l = pairBlk hq i₀ := by
        rcases hmem with h | h | h
        · exact ⟨x, Or.inl rfl, h⟩
        · exact ⟨y, Or.inr (Or.inl rfl), h⟩
        · exact ⟨z', Or.inr (Or.inr rfl), h⟩
      have huniq : ∀ l₁ l₂ : Fin m, (l₁ = x ∨ l₁ = y ∨ l₁ = z') →
          (l₂ = x ∨ l₂ = y ∨ l₂ = z') → blockOf hq l₁ = blockOf hq l₂ → l₁ = l₂ := by
        intro l₁ l₂ h1 h2 hblk
        rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
        all_goals first | rfl | exact absurd hblk hne_xy | exact absurd hblk hne_xz |
          exact absurd hblk hne_yz | exact absurd hblk.symm hne_xy |
          exact absurd hblk.symm hne_xz | exact absurd hblk.symm hne_yz
      by_cases hu : needSwapI0
      · rw [ite_eq_left hu]
        constructor
        · intro hrx
          rcases hu with h | h | h
          · exact huniq r (pairU hq i₀) hrx (Or.inl h.symm) (hr.trans (blockOf_pairU hq i₀).symm)
          · exact huniq r (pairU hq i₀) hrx (Or.inr (Or.inl h.symm))
              (hr.trans (blockOf_pairU hq i₀).symm)
          · exact huniq r (pairU hq i₀) hrx (Or.inr (Or.inr h.symm))
              (hr.trans (blockOf_pairU hq i₀).symm)
        · rintro rfl
          rcases hu with h | h | h
          · exact Or.inl h.symm
          · exact Or.inr (Or.inl h.symm)
          · exact Or.inr (Or.inr h.symm)
      · rw [ite_eq_right hu]
        obtain ⟨l, hl, hbl⟩ := hmem_l
        have hlv : l = pairV hq i₀ :=
          (eq_pairU_or_pairV_of_blockOf_eq hq hbl).resolve_left fun h =>
            hu (by
              rcases hl with rfl | rfl | rfl
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h))
        constructor
        · intro hrx; exact (huniq r l hrx hl (hr.trans hbl.symm)).trans hlv
        · rintro rfl; rw [← hlv]; exact hl
    -- For every `r : Fin m` with `blockOf r ≠ pairBlk i₀`, check `w(τ) r`:
    -- 1. independent of `τ`;
    -- 2. if `r ∉ {x, y, z'}` and `blockOf r ≠ pairBlk 0` (when `i₀ ≠ 0`),
    --    `w(τ) r` is a `p`-th power
    --    (in fact `= 1` modulo `p`-th powers, killing `norm3Map`!);
    -- 3. if `r ∈ {x, y, z'}`, `w(τ) r` equals `X₁` / `Y₁` / `Z₁` modulo `p`-th powers!
    have hnorm3_pow_p : ∀ (a' b' d' : Fin m) (hord' : blockOf hq a' < blockOf hq b' ∧
        blockOf hq b' < blockOf hq d') (u v w : V) (k : ℤ),
        norm3Map T c a a' b' d' (u ^ k) v w = (k : ZMod p) * norm3Map T c a a' b' d' u v w ∧
        norm3Map T c a a' b' d' u (v ^ k) w = (k : ZMod p) * norm3Map T c a a' b' d' u v w ∧
        norm3Map T c a a' b' d' u v (w ^ k) = (k : ZMod p) * norm3Map T c a a' b' d' u v w := by
      intro a' b' d' hord' u v w k
      obtain ⟨G', hG'⟩ := norm3Map_trilin hlt hdiv_c hord'.1 hord'.2
      refine ⟨?_, ?_, ?_⟩
      · rw [← hG', ← hG', map_zpow, MonoidHom.zpow_apply, MonoidHom.zpow_apply, toAdd_zpow,
          zsmul_eq_mul]
      · rw [← hG', ← hG', map_zpow, MonoidHom.zpow_apply, toAdd_zpow, zsmul_eq_mul]
      · rw [← hG', ← hG', map_zpow, toAdd_zpow, zsmul_eq_mul]
    -- Evaluate `c0Eval` at `c` on `w_rot τ := propVec hq X_star (l₁_rot τ) (l₂_rot τ) z₁`.
    let w_rot : ℤ → Fin m → V := fun τ => propVec hq X_star (l₁_rot τ) (l₂_rot τ) z₁
    -- Any `φ : V →* Multiplicative (ZMod p)` sees `w_rot τ r` cleanly (killing `p`-th powers!).
    have hphi_zpow : ∀ (φ : V →* Multiplicative (ZMod p)) (v : V) (k : ℤ),
        toAdd (φ (v ^ k)) = (k : ZMod p) * toAdd (φ v) := fun φ v k => by
      rw [map_zpow, toAdd_zpow, zsmul_eq_mul]
    have hphi_w : ∀ (φ : V →* Multiplicative (ZMod p)) (r : Fin m) (τ : ℤ),
        (r = x → toAdd (φ (w_rot τ r)) =
          (if blockOf hq x = pairBlk hq i₀ then (τ : ZMod p) else 1) * toAdd (φ X₁)) ∧
        (r = y → toAdd (φ (w_rot τ r)) =
          (if blockOf hq y = pairBlk hq i₀ then (τ : ZMod p) else 1) * toAdd (φ Y₁)) ∧
        (r = z' → toAdd (φ (w_rot τ r)) =
          (if blockOf hq z' = pairBlk hq i₀ then (τ : ZMod p) else 1) * toAdd (φ Z₁)) ∧
        (r ≠ x → r ≠ y → r ≠ z' →
          (blockOf hq r = pairBlk hq i₀ → toAdd (φ (w_rot τ r)) = toAdd (φ (w_rot 0 r))) ∧
          (blockOf hq r ≠ pairBlk hq i₀ → blockOf hq r ≠ pairBlk hq ⟨0, hq_pos⟩ →
            toAdd (φ (w_rot τ r)) = 0)) := by
      intro φ r τ
      by_cases hr : r.val < 2 * q
      · let k : Fin q := ⟨r.val / 2, by omega⟩
        have hblk : blockOf hq r = pairBlk hq k := by unfold blockOf pairBlk; rw [dite_eq_left hr]
        by_cases hmod : r.val % 2 = 0
        · have hru : r = pairU hq k := Fin.ext (by dsimp [pairU, k]; omega)
          have hval : toAdd (φ (w_rot τ r)) = (l₁_rot τ k : ZMod p) * toAdd (φ (X_star k)) := by
            dsimp only [w_rot]; rw [hru, propVec_pairU, hphi_zpow]
          have hval0 : toAdd (φ (w_rot 0 r)) = (l₁_rot 0 k : ZMod p) * toAdd (φ (X_star k)) := by
            dsimp only [w_rot]; rw [hru, propVec_pairU, hphi_zpow]
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro hrx
            have hX : X_star k = X₁ := by
              dsimp only [X_star]; rw [ite_eq_left (hblk.symm.trans (congrArg _ hrx))]
            rw [hval, hX]
            by_cases hk : k = i₀
            · subst hk
              have hsw : needSwapI0 := Or.inl (hrx.symm.trans hru)
              rw [ite_eq_left (hrx.symm ▸ hblk), (hl_i0 τ).1, ite_eq_left hsw]
            · have hbne : blockOf hq x ≠ pairBlk hq i₀ := fun h => hk (Fin.ext (by
                have := congrArg Fin.val (hblk.symm.trans (hrx ▸ h))
                dsimp [pairBlk] at this; exact this))
              have hns : ¬ needSwapK k := fun h => by
                rcases h with h | h | h
                · exact pairU_ne_pairV hq k (hru.symm.trans (hrx.trans h))
                · exact hne_xy ((hrx.symm ▸ hblk).trans (h ▸ blockOf_pairV hq k).symm)
                · exact hne_xz ((hrx.symm ▸ hblk).trans (h ▸ blockOf_pairV hq k).symm)
              rw [ite_eq_right hbne, (hl_ne τ k hk).1, ite_eq_right hns]
          · intro hry
            have hne1 : pairBlk hq k ≠ blockOf hq x := fun h =>
              hne_xy (h.symm.trans (hblk.symm.trans (congrArg _ hry)))
            have hX : X_star k = Y₁ := by
              dsimp only [X_star]
              rw [ite_eq_right hne1, ite_eq_left (hblk.symm.trans (congrArg _ hry))]
            rw [hval, hX]
            by_cases hk : k = i₀
            · subst hk
              have hsw : needSwapI0 := Or.inr (Or.inl (hry.symm.trans hru))
              rw [ite_eq_left (hry.symm ▸ hblk), (hl_i0 τ).1, ite_eq_left hsw]
            · have hbne : blockOf hq y ≠ pairBlk hq i₀ := fun h => hk (Fin.ext (by
                have := congrArg Fin.val (hblk.symm.trans (hry ▸ h))
                dsimp [pairBlk] at this; exact this))
              have hns : ¬ needSwapK k := fun h => by
                rcases h with h | h | h
                · exact hne_xy.symm ((hry.symm ▸ hblk).trans (h ▸ blockOf_pairV hq k).symm)
                · exact pairU_ne_pairV hq k (hru.symm.trans (hry.trans h))
                · exact hne_yz ((hry.symm ▸ hblk).trans (h ▸ blockOf_pairV hq k).symm)
              rw [ite_eq_right hbne, (hl_ne τ k hk).1, ite_eq_right hns]
          · intro hrz
            have hne1 : pairBlk hq k ≠ blockOf hq x := fun h =>
              hne_xz (h.symm.trans (hblk.symm.trans (congrArg _ hrz)))
            have hne2 : pairBlk hq k ≠ blockOf hq y := fun h =>
              hne_yz (h.symm.trans (hblk.symm.trans (congrArg _ hrz)))
            have hX : X_star k = Z₁ := by
              dsimp only [X_star]
              rw [ite_eq_right hne1, ite_eq_right hne2,
                ite_eq_left (hblk.symm.trans (congrArg _ hrz))]
            rw [hval, hX]
            by_cases hk : k = i₀
            · subst hk
              have hsw : needSwapI0 := Or.inr (Or.inr (hrz.symm.trans hru))
              rw [ite_eq_left (hrz.symm ▸ hblk), (hl_i0 τ).1, ite_eq_left hsw]
            · have hbne : blockOf hq z' ≠ pairBlk hq i₀ := fun h => hk (Fin.ext (by
                have := congrArg Fin.val (hblk.symm.trans (hrz ▸ h))
                dsimp [pairBlk] at this; exact this))
              have hns : ¬ needSwapK k := fun h => by
                rcases h with h | h | h
                · exact hne_xz.symm ((hrz.symm ▸ hblk).trans (h ▸ blockOf_pairV hq k).symm)
                · exact hne_yz.symm ((hrz.symm ▸ hblk).trans (h ▸ blockOf_pairV hq k).symm)
                · exact pairU_ne_pairV hq k (hru.symm.trans (hrz.trans h))
              rw [ite_eq_right hbne, (hl_ne τ k hk).1, ite_eq_right hns]
          · intro hnx hny hnz
            refine ⟨fun hbi => ?_, fun hbi hb0 => ?_⟩
            · have hki : k = i₀ := Fin.ext (by
                have := congrArg Fin.val (hblk.symm.trans hbi); dsimp [pairBlk] at this; exact this)
              subst hki
              have hns : ¬ needSwapI0 := fun h => by
                rcases h with h | h | h
                · exact hnx (hru.trans h.symm)
                · exact hny (hru.trans h.symm)
                · exact hnz (hru.trans h.symm)
              rw [hval, hval0, (hl_i0 τ).1, (hl_i0 0).1, ite_eq_right hns, ite_eq_right hns]
            · have hki : k ≠ i₀ := fun h => hbi (hblk.trans (congrArg _ h))
              rw [hval, (hl_ne τ k hki).1]
              by_cases hsw : needSwapK k
              · rw [ite_eq_left hsw, zero_mul]
              · have hne0 : k ≠ ⟨0, hq_pos⟩ := fun h => hb0 (hblk.trans (congrArg _ h))
                have hns : ¬ (x = pairV hq k ∨ y = pairV hq k ∨ z' = pairV hq k) := hsw
                have hb1 : pairBlk hq k ≠ blockOf hq x := fun h => by
                  rcases eq_pairU_or_pairV_of_blockOf_eq hq h.symm with h' | h'
                  · exact hnx (hru.trans h'.symm)
                  · exact hns (Or.inl h')
                have hb2 : pairBlk hq k ≠ blockOf hq y := fun h => by
                  rcases eq_pairU_or_pairV_of_blockOf_eq hq h.symm with h' | h'
                  · exact hny (hru.trans h'.symm)
                  · exact hns (Or.inr (Or.inl h'))
                have hb3 : pairBlk hq k ≠ blockOf hq z' := fun h => by
                  rcases eq_pairU_or_pairV_of_blockOf_eq hq h.symm with h' | h'
                  · exact hnz (hru.trans h'.symm)
                  · exact hns (Or.inr (Or.inr h'))
                have hX1 : X_star k = 1 := by
                  dsimp only [X_star]
                  rw [ite_eq_right hb1, ite_eq_right hb2, ite_eq_right hb3, ite_eq_right hne0]
                rw [hX1, map_one, toAdd_one, mul_zero]
        · have hrv : r = pairV hq k := Fin.ext (by dsimp [pairV, k]; omega)
          have hval : toAdd (φ (w_rot τ r)) = (l₂_rot τ k : ZMod p) * toAdd (φ (X_star k)) := by
            dsimp only [w_rot]; rw [hrv, propVec_pairV, hphi_zpow]
          have hval0 : toAdd (φ (w_rot 0 r)) = (l₂_rot 0 k : ZMod p) * toAdd (φ (X_star k)) := by
            dsimp only [w_rot]; rw [hrv, propVec_pairV, hphi_zpow]
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro hrx
            have hX : X_star k = X₁ := by
              dsimp only [X_star]; rw [ite_eq_left (hblk.symm.trans (congrArg _ hrx))]
            rw [hval, hX]
            by_cases hk : k = i₀
            · subst hk
              have hns : ¬ needSwapI0 := fun h => by
                rcases h with h | h | h
                · exact pairU_ne_pairV hq k (h.symm.trans (hrx.symm.trans hrv))
                · exact hne_xy ((hrx.symm ▸ hblk).trans (h ▸ blockOf_pairU hq k).symm)
                · exact hne_xz ((hrx.symm ▸ hblk).trans (h ▸ blockOf_pairU hq k).symm)
              rw [ite_eq_left (hrx.symm ▸ hblk), (hl_i0 τ).2, ite_eq_right hns]
            · have hbne : blockOf hq x ≠ pairBlk hq i₀ := fun h => hk (Fin.ext (by
                have := congrArg Fin.val (hblk.symm.trans (hrx ▸ h))
                dsimp [pairBlk] at this; exact this))
              have hsw : needSwapK k := Or.inl (hrx.symm.trans hrv)
              rw [ite_eq_right hbne, (hl_ne τ k hk).2, ite_eq_left hsw]
          · intro hry
            have hne1 : pairBlk hq k ≠ blockOf hq x := fun h =>
              hne_xy (h.symm.trans (hblk.symm.trans (congrArg _ hry)))
            have hX : X_star k = Y₁ := by
              dsimp only [X_star]
              rw [ite_eq_right hne1, ite_eq_left (hblk.symm.trans (congrArg _ hry))]
            rw [hval, hX]
            by_cases hk : k = i₀
            · subst hk
              have hns : ¬ needSwapI0 := fun h => by
                rcases h with h | h | h
                · exact hne_xy.symm ((hry.symm ▸ hblk).trans (h ▸ blockOf_pairU hq k).symm)
                · exact pairU_ne_pairV hq k (h.symm.trans (hry.symm.trans hrv))
                · exact hne_yz ((hry.symm ▸ hblk).trans (h ▸ blockOf_pairU hq k).symm)
              rw [ite_eq_left (hry.symm ▸ hblk), (hl_i0 τ).2, ite_eq_right hns]
            · have hbne : blockOf hq y ≠ pairBlk hq i₀ := fun h => hk (Fin.ext (by
                have := congrArg Fin.val (hblk.symm.trans (hry ▸ h))
                dsimp [pairBlk] at this; exact this))
              have hsw : needSwapK k := Or.inr (Or.inl (hry.symm.trans hrv))
              rw [ite_eq_right hbne, (hl_ne τ k hk).2, ite_eq_left hsw]
          · intro hrz
            have hne1 : pairBlk hq k ≠ blockOf hq x := fun h =>
              hne_xz (h.symm.trans (hblk.symm.trans (congrArg _ hrz)))
            have hne2 : pairBlk hq k ≠ blockOf hq y := fun h =>
              hne_yz (h.symm.trans (hblk.symm.trans (congrArg _ hrz)))
            have hX : X_star k = Z₁ := by
              dsimp only [X_star]
              rw [ite_eq_right hne1, ite_eq_right hne2,
                ite_eq_left (hblk.symm.trans (congrArg _ hrz))]
            rw [hval, hX]
            by_cases hk : k = i₀
            · subst hk
              have hns : ¬ needSwapI0 := fun h => by
                rcases h with h | h | h
                · exact hne_xz.symm ((hrz.symm ▸ hblk).trans (h ▸ blockOf_pairU hq k).symm)
                · exact hne_yz.symm ((hrz.symm ▸ hblk).trans (h ▸ blockOf_pairU hq k).symm)
                · exact pairU_ne_pairV hq k (h.symm.trans (hrz.symm.trans hrv))
              rw [ite_eq_left (hrz.symm ▸ hblk), (hl_i0 τ).2, ite_eq_right hns]
            · have hbne : blockOf hq z' ≠ pairBlk hq i₀ := fun h => hk (Fin.ext (by
                have := congrArg Fin.val (hblk.symm.trans (hrz ▸ h))
                dsimp [pairBlk] at this; exact this))
              have hsw : needSwapK k := Or.inr (Or.inr (hrz.symm.trans hrv))
              rw [ite_eq_right hbne, (hl_ne τ k hk).2, ite_eq_left hsw]
          · intro hnx hny hnz
            refine ⟨fun hbi => ?_, fun hbi hb0 => ?_⟩
            · have hki : k = i₀ := Fin.ext (by
                have := congrArg Fin.val (hblk.symm.trans hbi); dsimp [pairBlk] at this; exact this)
              subst hki
              have hsw : needSwapI0 := by
                by_contra hns
                have hiff := hactive_i0 r hbi
                rw [ite_eq_right hns] at hiff
                rcases hiff.mpr hrv with h | h | h
                · exact hnx h
                · exact hny h
                · exact hnz h
              rw [hval, hval0, (hl_i0 τ).2, (hl_i0 0).2, ite_eq_left hsw, ite_eq_left hsw]
            · have hki : k ≠ i₀ := fun h => hbi (hblk.trans (congrArg _ h))
              have hns : ¬ needSwapK k := fun h => by
                rcases h with h | h | h
                · exact hnx (hrv.trans h.symm)
                · exact hny (hrv.trans h.symm)
                · exact hnz (hrv.trans h.symm)
              rw [hval, (hl_ne τ k hki).2, ite_eq_right hns, zero_mul]
      · let sp : Fin (m - 2 * q) := ⟨r.val - 2 * q, by omega⟩
        have hrs : r = spareIdx hq sp := Fin.ext (by dsimp [spareIdx, sp]; omega)
        have hblk : blockOf hq r = spareBlk hq sp := hrs ▸ blockOf_spareIdx hq sp
        have hbne_i0 : blockOf hq r ≠ pairBlk hq i₀ := fun h => by
          have := congrArg Fin.val (hblk.symm.trans h); dsimp [spareBlk, pairBlk] at this; omega
        have hval : w_rot τ r = z₁ sp := by dsimp only [w_rot]; rw [hrs, propVec_spareIdx]
        refine ⟨fun hrx => ?_, fun hry => ?_, fun hrz => ?_, fun hnx hny hnz =>
          ⟨fun hbi => absurd hbi hbne_i0, fun _ _ => ?_⟩⟩
        · rw [ite_eq_right (hrx ▸ hbne_i0), one_mul, hval]; dsimp only [z₁]
          rw [ite_eq_left (hrs.symm.trans hrx)]
        · have hne1 : spareIdx hq sp ≠ x :=
            fun h => hne_xy (congrArg _ (h.symm.trans (hrs.symm.trans hry)))
          rw [ite_eq_right (hry ▸ hbne_i0), one_mul, hval]; dsimp only [z₁]
          rw [ite_eq_right hne1, ite_eq_left (hrs.symm.trans hry)]
        · have hne1 : spareIdx hq sp ≠ x :=
            fun h => hne_xz (congrArg _ (h.symm.trans (hrs.symm.trans hrz)))
          have hne2 : spareIdx hq sp ≠ y :=
            fun h => hne_yz (congrArg _ (h.symm.trans (hrs.symm.trans hrz)))
          rw [ite_eq_right (hrz ▸ hbne_i0), one_mul, hval]; dsimp only [z₁]
          rw [ite_eq_right hne1, ite_eq_right hne2, ite_eq_left (hrs.symm.trans hrz)]
        · rw [hval]; dsimp only [z₁]
          rw [ite_eq_right (hrs ▸ hnx), ite_eq_right (hrs ▸ hny), ite_eq_right (hrs ▸ hnz),
            map_one, toAdd_one]
    -- `c0Eval T hq c a (w_rot τ) - c0Eval T hq c a (w_rot 0) = τ * norm3Map T c a x y z' X₁ Y₁ Z₁`!
    refine ⟨c0Eval T hq c a (w_rot 0), fun τ => ?_⟩
    rw [hpull τ]
    change c0Eval T hq c a (w_rot τ) = _
    dsimp only [w_rot]
    rw [c0Eval_propVec ht hself hjac hnontriv hlt hdiv_c,
      c0Eval_propVec ht hself hjac hnontriv hlt hdiv_c]
    -- All 4 two-block sums are identical at `τ` and `0` (because `NoTwoBlockTouching` kills `i₀`,
    -- and for `k ≠ i₀`, `l₁_rot τ k = l₁_rot 0 k` and `l₂_rot τ k = l₂_rot 0 k`!).
    have hl_eq_ne : ∀ k : Fin q, k ≠ i₀ →
        (l₁_rot τ k : ZMod p) = (l₁_rot 0 k : ZMod p) ∧
        (l₂_rot τ k : ZMod p) = (l₂_rot 0 k : ZMod p) := fun k hk =>
      ⟨(hl_ne τ k hk).1.trans (hl_ne 0 k hk).1.symm, (hl_ne τ k hk).2.trans (hl_ne 0 k hk).2.symm⟩
    have h2_1 : (∑ i : Fin q, ∑ j : Fin q, if i ≠ j then
          pairFormA T hq c a i j (l₁_rot τ i : ZMod p) (l₂_rot τ i : ZMod p)
            (l₁_rot τ j : ZMod p) (l₂_rot τ j : ZMod p) * r0Map T (X_star i) (X_star j) else 0) =
        ∑ i : Fin q, ∑ j : Fin q, if i ≠ j then
          pairFormA T hq c a i j (l₁_rot 0 i : ZMod p) (l₂_rot 0 i : ZMod p)
            (l₁_rot 0 j : ZMod p) (l₂_rot 0 j : ZMod p) * r0Map T (X_star i) (X_star j) else 0 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i ≠ j
      · rw [ite_eq_left hij, ite_eq_left hij]
        by_cases hi : i = i₀
        · subst hi
          have hP0 := hno.1 j hij.symm
          have hA : ∀ u1 u2 v1 v2, pairFormA T hq c a i j u1 u2 v1 v2 = 0 := fun u1 u2 v1 v2 => by
            rw [← pencilOf_evalA]; exact Pencil.evalA_eq_zero_of_not_nonzero hP0 u1 u2 v1 v2
          rw [hA, hA]
        · by_cases hj : j = i₀
          · subst hj
            have hP0 := hno.1 i hi
            have hB : ∀ u1 u2 v1 v2, pairFormA T hq c a i j u1 u2 v1 v2 = 0 := fun u1 u2 v1 v2 => by
              rw [← pencilOf_evalB]; exact Pencil.evalB_eq_zero_of_not_nonzero hP0 v1 v2 u1 u2
            rw [hB, hB]
          · rw [(hl_eq_ne i hi).1, (hl_eq_ne i hi).2, (hl_eq_ne j hj).1, (hl_eq_ne j hj).2]
      · rw [ite_eq_right hij, ite_eq_right hij]
    have h2_2 : (∑ i : Fin q, ∑ s : Fin (m - 2 * q),
          ((l₁_rot τ i : ZMod p) *
            norm2Coeff T a (d2Coeff c (pairU hq i) (spareIdx hq s) (spareIdx hq s)) +
           (l₂_rot τ i : ZMod p) *
            norm2Coeff T a (d2Coeff c (pairV hq i) (spareIdx hq s) (spareIdx hq s))) *
            r0Map T (X_star i) (z₁ s)) =
        ∑ i : Fin q, ∑ s : Fin (m - 2 * q),
          ((l₁_rot 0 i : ZMod p) *
            norm2Coeff T a (d2Coeff c (pairU hq i) (spareIdx hq s) (spareIdx hq s)) +
           (l₂_rot 0 i : ZMod p) *
            norm2Coeff T a (d2Coeff c (pairV hq i) (spareIdx hq s) (spareIdx hq s))) *
            r0Map T (X_star i) (z₁ s) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
      by_cases hi : i = i₀
      · subst hi; rw [(hno.2 s).1, (hno.2 s).2.1]; ring
      · rw [(hl_eq_ne i hi).1, (hl_eq_ne i hi).2]
    have h2_3 : (∑ s : Fin (m - 2 * q), ∑ j : Fin q,
          quadBlk T hq c a (spareIdx hq s) j (l₁_rot τ j : ZMod p) (l₂_rot τ j : ZMod p) *
            r0Map T (z₁ s) (X_star j)) =
        ∑ s : Fin (m - 2 * q), ∑ j : Fin q,
          quadBlk T hq c a (spareIdx hq s) j (l₁_rot 0 j : ZMod p) (l₂_rot 0 j : ZMod p) *
            r0Map T (z₁ s) (X_star j) := by
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = i₀
      · subst hj; unfold quadBlk; rw [(hno.2 s).2.2.1, (hno.2 s).2.2.2.1, (hno.2 s).2.2.2.2]; ring
      · rw [(hl_eq_ne j hj).1, (hl_eq_ne j hj).2]
    -- Compare the 3-block sum at `τ` vs `0`: every `(a', b', d') ≠ (x, y, z')` is identical at `τ`
    -- and `0`, while `(x, y, z')` jumps by `τ * norm3Map T c a x y z' X₁ Y₁ Z₁`!
    have h3_diff : (∑ a' : Fin m, ∑ b' : Fin m, ∑ d' : Fin m,
          if blockOf hq a' < blockOf hq b' ∧ blockOf hq b' < blockOf hq d' then
            norm3Map T c a a' b' d' (w_rot τ a') (w_rot τ b') (w_rot τ d') else 0) =
        (∑ a' : Fin m, ∑ b' : Fin m, ∑ d' : Fin m,
          if blockOf hq a' < blockOf hq b' ∧ blockOf hq b' < blockOf hq d' then
            norm3Map T c a a' b' d' (w_rot 0 a') (w_rot 0 b') (w_rot 0 d') else 0) +
        norm3Map T c a x y z' X₁ Y₁ Z₁ * (τ : ZMod p) := by
      have hterm : ∀ a' b' d' : Fin m,
          (if blockOf hq a' < blockOf hq b' ∧ blockOf hq b' < blockOf hq d' then
            norm3Map T c a a' b' d' (w_rot τ a') (w_rot τ b') (w_rot τ d') else 0) =
          (if blockOf hq a' < blockOf hq b' ∧ blockOf hq b' < blockOf hq d' then
            norm3Map T c a a' b' d' (w_rot 0 a') (w_rot 0 b') (w_rot 0 d') else 0) +
          (if a' = x ∧ b' = y ∧ d' = z' then
            norm3Map T c a x y z' X₁ Y₁ Z₁ * (τ : ZMod p) else 0) := fun a' b' d' => by
        by_cases hord' : blockOf hq a' < blockOf hq b' ∧ blockOf hq b' < blockOf hq d'
        · rw [ite_eq_left hord', ite_eq_left hord']
          obtain ⟨G', hG'⟩ := norm3Map_trilin hlt hdiv_c hord'.1 hord'.2
          -- Helper homomorphisms for each of the 3 slots of `G'`.
          let φ1 (v w : V) : V →* Multiplicative (ZMod p) :=
            { toFun := fun u => G' u v w, map_one' := by simp, map_mul' := fun _ _ => by simp }
          let φ2 (u w : V) : V →* Multiplicative (ZMod p) :=
            { toFun := fun v => G' u v w, map_one' := by simp, map_mul' := fun _ _ => by simp }
          let φ3 (u v : V) : V →* Multiplicative (ZMod p) := G' u v
          -- If `(a', b', d') = (x, y, z')`, compute directly via `hphi_w`!
          by_cases hxyz : a' = x ∧ b' = y ∧ d' = z'
          · rcases hxyz with ⟨ha', hb', hd'⟩
            rw [ha', hb', hd'] at hG' ⊢
            rw [ite_eq_left ⟨rfl, rfl, rfl⟩]
            have h1 : ∀ τ' : ℤ, norm3Map T c a x y z' (w_rot τ' x) (w_rot τ' y) (w_rot τ' z') =
                (if blockOf hq x = pairBlk hq i₀ then (τ' : ZMod p) else 1) *
                (if blockOf hq y = pairBlk hq i₀ then (τ' : ZMod p) else 1) *
                (if blockOf hq z' = pairBlk hq i₀ then (τ' : ZMod p) else 1) *
                  norm3Map T c a x y z' X₁ Y₁ Z₁ := fun τ' => by
              have s1 : norm3Map T c a x y z' (w_rot τ' x) (w_rot τ' y) (w_rot τ' z') =
                  (if blockOf hq x = pairBlk hq i₀ then (τ' : ZMod p) else 1) *
                    norm3Map T c a x y z' X₁ (w_rot τ' y) (w_rot τ' z') := by
                rw [← hG', ← hG']; exact (hphi_w (φ1 (w_rot τ' y) (w_rot τ' z')) x τ').1 rfl
              have s2 : norm3Map T c a x y z' X₁ (w_rot τ' y) (w_rot τ' z') =
                  (if blockOf hq y = pairBlk hq i₀ then (τ' : ZMod p) else 1) *
                    norm3Map T c a x y z' X₁ Y₁ (w_rot τ' z') := by
                rw [← hG', ← hG']; exact (hphi_w (φ2 X₁ (w_rot τ' z')) y τ').2.1 rfl
              have s3 : norm3Map T c a x y z' X₁ Y₁ (w_rot τ' z') =
                  (if blockOf hq z' = pairBlk hq i₀ then (τ' : ZMod p) else 1) *
                    norm3Map T c a x y z' X₁ Y₁ Z₁ := by
                rw [← hG', ← hG']; exact (hphi_w (φ3 X₁ Y₁) z' τ').2.2.1 rfl
              rw [s1, s2, s3]; ring
            rw [h1 τ, h1 0]
            rcases hmem with hx | hy | hz
            · have hy : blockOf hq y ≠ pairBlk hq i₀ := fun h => hne_xy (hx.trans h.symm)
              have hz : blockOf hq z' ≠ pairBlk hq i₀ := fun h => hne_xz (hx.trans h.symm)
              simp [hx, hy, hz]; ring
            · have hx : blockOf hq x ≠ pairBlk hq i₀ := fun h => hne_xy (h.trans hy.symm)
              have hz : blockOf hq z' ≠ pairBlk hq i₀ := fun h => hne_yz (hy.trans h.symm)
              simp [hx, hy, hz]; ring
            · have hx : blockOf hq x ≠ pairBlk hq i₀ := fun h => hne_xz (h.trans hz.symm)
              have hy : blockOf hq y ≠ pairBlk hq i₀ := fun h => hne_yz (h.trans hz.symm)
              simp [hx, hy, hz]; ring
          · rw [ite_eq_right hxyz, add_zero]
            -- Show `norm3Map` at `τ` equals `norm3Map` at `0`!
            -- If `i₀ ≠ 0` and any of `a', b', d'` is in `pairBlk 0`, both are `0` by `hfree0`.
            by_cases hhit0 : i₀ ≠ ⟨0, hq_pos⟩ ∧ (blockOf hq a' = pairBlk hq ⟨0, hq_pos⟩ ∨
                blockOf hq b' = pairBlk hq ⟨0, hq_pos⟩ ∨ blockOf hq d' = pairBlk hq ⟨0, hq_pos⟩)
            · rw [(hfree0 hhit0.1).2 a' b' d' hord'.1 hord'.2 hhit0.2,
                (hfree0 hhit0.1).2 a' b' d' hord'.1 hord'.2 hhit0.2]
            · -- Next: for any slot `r`, if `r ∉ {x, y, z'}` and `blockOf r ≠ pairBlk i₀`, then
              -- `blockOf r ≠ pairBlk 0` (else `hhit0`), so `hphi_w` kills `G'` at BOTH `τ` and `0`!
              have hkill_out : ∀ r : Fin m, r ≠ x → r ≠ y → r ≠ z' →
                  blockOf hq r ≠ pairBlk hq i₀ →
                  (blockOf hq r = blockOf hq a' ∨ blockOf hq r = blockOf hq b' ∨
                    blockOf hq r = blockOf hq d') →
                  ∀ φ : V →* Multiplicative (ZMod p), ∀ τ' : ℤ, toAdd (φ (w_rot τ' r)) = 0 := by
                intro r hnx hny hnz hbi hmem_r φ τ'
                have hb0 : blockOf hq r ≠ pairBlk hq ⟨0, hq_pos⟩ := fun h => by
                  by_cases hi0 : i₀ = ⟨0, hq_pos⟩
                  · exact hbi (h.trans (congrArg _ hi0.symm))
                  · exact hhit0 ⟨hi0, by rcases hmem_r with he | he | he <;> simp [← he, h]⟩
                exact (hphi_w φ r τ').2.2.2 hnx hny hnz |>.2 hbi hb0
              -- Also, for any `r` with `blockOf r ≠ pairBlk i₀`,
              -- `toAdd (φ (w_rot τ r)) = toAdd (φ (w_rot 0 r))`!
              have hindep : ∀ r : Fin m, blockOf hq r ≠ pairBlk hq i₀ →
                  ∀ φ : V →* Multiplicative (ZMod p),
                    toAdd (φ (w_rot τ r)) = toAdd (φ (w_rot 0 r)) := by
                intro r hbi φ
                by_cases hr : r.val < 2 * q
                · let k : Fin q := ⟨r.val / 2, by omega⟩
                  have hblk : blockOf hq r = pairBlk hq k := by
                    unfold blockOf pairBlk; rw [dite_eq_left hr]
                  have hki : k ≠ i₀ := fun h => hbi (hblk.trans (congrArg _ h))
                  by_cases hmod : r.val % 2 = 0
                  · have hru : r = pairU hq k := Fin.ext (by dsimp [pairU, k]; omega)
                    dsimp only [w_rot]; rw [hru, propVec_pairU, propVec_pairU, hphi_zpow, hphi_zpow,
                      (hl_eq_ne k hki).1]
                  · have hrv : r = pairV hq k := Fin.ext (by dsimp [pairV, k]; omega)
                    dsimp only [w_rot]; rw [hrv, propVec_pairV, propVec_pairV, hphi_zpow, hphi_zpow,
                      (hl_eq_ne k hki).2]
                · let sp : Fin (m - 2 * q) := ⟨r.val - 2 * q, by omega⟩
                  have hrs : r = spareIdx hq sp := Fin.ext (by dsimp [spareIdx, sp]; omega)
                  dsimp only [w_rot]; rw [hrs, propVec_spareIdx, propVec_spareIdx]
              -- Case split: is any of `a', b', d'` in `pairBlk i₀` AND in `{x, y, z'}`?
              have hsame : ∀ r : Fin m,
                  ¬ ((r = x ∨ r = y ∨ r = z') ∧ blockOf hq r = pairBlk hq i₀) →
                  ∀ φ : V →* Multiplicative (ZMod p),
                    toAdd (φ (w_rot τ r)) = toAdd (φ (w_rot 0 r)) := fun r hnot φ => by
                by_cases hbi : blockOf hq r = pairBlk hq i₀
                · exact (hphi_w φ r τ).2.2.2 (fun h => hnot ⟨Or.inl h, hbi⟩)
                    (fun h => hnot ⟨Or.inr (Or.inl h), hbi⟩)
                    (fun h => hnot ⟨Or.inr (Or.inr h), hbi⟩) |>.1 hbi
                · exact hindep r hbi φ
              have hstep_all :
                  (∀ φ : V →* Multiplicative (ZMod p),
                    toAdd (φ (w_rot τ a')) = toAdd (φ (w_rot 0 a'))) →
                  (∀ φ : V →* Multiplicative (ZMod p),
                    toAdd (φ (w_rot τ b')) = toAdd (φ (w_rot 0 b'))) →
                  (∀ φ : V →* Multiplicative (ZMod p),
                    toAdd (φ (w_rot τ d')) = toAdd (φ (w_rot 0 d'))) →
                  norm3Map T c a a' b' d' (w_rot τ a') (w_rot τ b') (w_rot τ d') =
                  norm3Map T c a a' b' d' (w_rot 0 a') (w_rot 0 b') (w_rot 0 d') := by
                intro ha' hb' hd'
                rw [← hG', ← hG']
                calc toAdd (G' (w_rot τ a') (w_rot τ b') (w_rot τ d'))
                    = toAdd (G' (w_rot 0 a') (w_rot τ b') (w_rot τ d')) :=
                      ha' (φ1 (w_rot τ b') (w_rot τ d'))
                  _ = toAdd (G' (w_rot 0 a') (w_rot 0 b') (w_rot τ d')) :=
                      hb' (φ2 (w_rot 0 a') (w_rot τ d'))
                  _ = toAdd (G' (w_rot 0 a') (w_rot 0 b') (w_rot 0 d')) :=
                      hd' (φ3 (w_rot 0 a') (w_rot 0 b'))
              have h3_uniq : (a' = x ∨ a' = y ∨ a' = z') → (b' = x ∨ b' = y ∨ b' = z') →
                  (d' = x ∨ d' = y ∨ d' = z') → False := fun ha hb hd =>
                hxyz (fin_triple_uniq (f := fun r => (blockOf hq r).val)
                  hord.1 hord.2 hord'.1 hord'.2 ha hb hd)
              by_cases hA_act : (a' = x ∨ a' = y ∨ a' = z') ∧ blockOf hq a' = pairBlk hq i₀
              · -- `b'` and `d'` are outside `pairBlk i₀`; outside `{x, y, z'}` kills both sides.
                have hb_ne : blockOf hq b' ≠ pairBlk hq i₀ :=
                  fun h => ne_of_lt hord'.1 (hA_act.2.trans h.symm)
                have hd_ne : blockOf hq d' ≠ pairBlk hq i₀ :=
                  fun h => ne_of_lt (lt_trans hord'.1 hord'.2) (hA_act.2.trans h.symm)
                by_cases hb3 : b' = x ∨ b' = y ∨ b' = z'
                · by_cases hd3 : d' = x ∨ d' = y ∨ d' = z'
                  · exact (h3_uniq hA_act.1 hb3 hd3).elim
                  · push Not at hd3
                    rw [← hG', ← hG',
                      hkill_out d' hd3.1 hd3.2.1 hd3.2.2 hd_ne (Or.inr (Or.inr rfl)) (φ3 _ _) τ,
                      hkill_out d' hd3.1 hd3.2.1 hd3.2.2 hd_ne (Or.inr (Or.inr rfl)) (φ3 _ _) 0]
                · push Not at hb3
                  rw [← hG', ← hG']
                  exact (hkill_out b' hb3.1 hb3.2.1 hb3.2.2 hb_ne (Or.inr (Or.inl rfl))
                      (φ2 (w_rot τ a') (w_rot τ d')) τ).trans
                    (hkill_out b' hb3.1 hb3.2.1 hb3.2.2 hb_ne (Or.inr (Or.inl rfl))
                      (φ2 (w_rot 0 a') (w_rot 0 d')) 0).symm
              · by_cases hB_act : (b' = x ∨ b' = y ∨ b' = z') ∧ blockOf hq b' = pairBlk hq i₀
                · have ha_ne : blockOf hq a' ≠ pairBlk hq i₀ :=
                    fun h => ne_of_lt hord'.1 (h.trans hB_act.2.symm)
                  have hd_ne : blockOf hq d' ≠ pairBlk hq i₀ :=
                    fun h => ne_of_lt hord'.2 (hB_act.2.trans h.symm)
                  by_cases ha3 : a' = x ∨ a' = y ∨ a' = z'
                  · by_cases hd3 : d' = x ∨ d' = y ∨ d' = z'
                    · exact (h3_uniq ha3 hB_act.1 hd3).elim
                    · push Not at hd3
                      rw [← hG', ← hG',
                        hkill_out d' hd3.1 hd3.2.1 hd3.2.2 hd_ne (Or.inr (Or.inr rfl)) (φ3 _ _) τ,
                        hkill_out d' hd3.1 hd3.2.1 hd3.2.2 hd_ne (Or.inr (Or.inr rfl)) (φ3 _ _) 0]
                  · push Not at ha3
                    rw [← hG', ← hG']
                    exact (hkill_out a' ha3.1 ha3.2.1 ha3.2.2 ha_ne (Or.inl rfl)
                        (φ1 (w_rot τ b') (w_rot τ d')) τ).trans
                      (hkill_out a' ha3.1 ha3.2.1 ha3.2.2 ha_ne (Or.inl rfl)
                        (φ1 (w_rot 0 b') (w_rot 0 d')) 0).symm
                · by_cases hD_act : (d' = x ∨ d' = y ∨ d' = z') ∧ blockOf hq d' = pairBlk hq i₀
                  · have ha_ne : blockOf hq a' ≠ pairBlk hq i₀ := fun h =>
                      ne_of_lt (lt_trans hord'.1 hord'.2) (h.trans hD_act.2.symm)
                    have hb_ne : blockOf hq b' ≠ pairBlk hq i₀ :=
                      fun h => ne_of_lt hord'.2 (h.trans hD_act.2.symm)
                    by_cases ha3 : a' = x ∨ a' = y ∨ a' = z'
                    · by_cases hb3 : b' = x ∨ b' = y ∨ b' = z'
                      · exact (h3_uniq ha3 hb3 hD_act.1).elim
                      · push Not at hb3
                        rw [← hG', ← hG']
                        exact (hkill_out b' hb3.1 hb3.2.1 hb3.2.2 hb_ne (Or.inr (Or.inl rfl))
                            (φ2 (w_rot τ a') (w_rot τ d')) τ).trans
                          (hkill_out b' hb3.1 hb3.2.1 hb3.2.2 hb_ne (Or.inr (Or.inl rfl))
                            (φ2 (w_rot 0 a') (w_rot 0 d')) 0).symm
                    · push Not at ha3
                      rw [← hG', ← hG']
                      exact (hkill_out a' ha3.1 ha3.2.1 ha3.2.2 ha_ne (Or.inl rfl)
                          (φ1 (w_rot τ b') (w_rot τ d')) τ).trans
                        (hkill_out a' ha3.1 ha3.2.1 ha3.2.2 ha_ne (Or.inl rfl)
                          (φ1 (w_rot 0 b') (w_rot 0 d')) 0).symm
                  · exact hstep_all (hsame a' hA_act) (hsame b' hB_act) (hsame d' hD_act)
        · rw [ite_eq_right hord', ite_eq_right hord']
          have hnot : ¬ (a' = x ∧ b' = y ∧ d' = z') := by rintro ⟨rfl, rfl, rfl⟩; exact hord' hord
          rw [ite_eq_right hnot, add_zero]
      have hsum_pt : (∑ a' : Fin m, ∑ b' : Fin m, ∑ d' : Fin m,
            if a' = x ∧ b' = y ∧ d' = z' then
              norm3Map T c a x y z' X₁ Y₁ Z₁ * (τ : ZMod p) else 0) =
          norm3Map T c a x y z' X₁ Y₁ Z₁ * (τ : ZMod p) := by
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single y]
          · rw [Finset.sum_eq_single z']
            · simp
            · intro d' _ hd'; simp [hd']
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro b' _ hb'; exact Finset.sum_eq_zero fun d' _ => by simp [hb']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a' _ ha'
          exact Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun d' _ => by simp [ha']
        · intro h; exact absurd (Finset.mem_univ _) h
      have h0 : (∑ a' : Fin m, ∑ b' : Fin m, ∑ d' : Fin m,
            if blockOf hq a' < blockOf hq b' ∧ blockOf hq b' < blockOf hq d' then
              norm3Map T c a a' b' d' (w_rot τ a') (w_rot τ b') (w_rot τ d') else 0) =
          ∑ a' : Fin m, ∑ b' : Fin m, ∑ d' : Fin m,
            ((if blockOf hq a' < blockOf hq b' ∧ blockOf hq b' < blockOf hq d' then
              norm3Map T c a a' b' d' (w_rot 0 a') (w_rot 0 b') (w_rot 0 d') else 0) +
             (if a' = x ∧ b' = y ∧ d' = z' then
              norm3Map T c a x y z' X₁ Y₁ Z₁ * (τ : ZMod p) else 0)) :=
        Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
          Finset.sum_congr rfl fun d' _ => hterm a' b' d'
      rw [h0]
      simp_rw [Finset.sum_add_distrib]
      rw [hsum_pt]
    rw [h2_1, h2_2, h2_3, h3_diff]; ring
  obtain ⟨a₀_val, ha₀⟩ := hlin_c
  have hP2_eq : partnerP2 T hq c_rot a i₀ z₁ X_star = norm3Map T c a x y z' X₁ Y₁ Z₁ :=
    eq_linear_of_quad_eval
      (fun τ => c0Eval_partner_shift_decomp ht hself hjac hnontriv hlt hdiv_rot i₀ z₁ X_star τ)
      (fun τ => by rw [ha₀ τ]; ring)
      (hP3_zero X_star)
  have hP2_ne : partnerP2 T hq c_rot a i₀ z₁ X_star ≠ 0 := by rw [hP2_eq]; exact hne3'
  have hval_rot : propVal T hq c_rot = a := by
    by_cases h0 : c0Eval T hq c_rot a
        (fun r => basePropVec hq X_star z₁ r * partnerStepVec hq i₀ X_star r ^ (0 : ℤ)) ≠ 0
    · rw [hc_rot_orb]
      exact propVal_eq_min_of_c0Eval_ne ht hself hjac hnontriv hlt L_next _
        (by rw [← hc_rot_orb]; exact h0)
    · push Not at h0
      have h1 : c0Eval T hq c_rot a
          (fun r => basePropVec hq X_star z₁ r * partnerStepVec hq i₀ X_star r ^ (1 : ℤ)) ≠ 0 := by
        rw [c0Eval_partner_shift_decomp ht hself hjac hnontriv hlt hdiv_rot i₀ z₁ X_star 1,
          hP3_zero X_star]
        rw [c0Eval_partner_shift_decomp ht hself hjac hnontriv hlt hdiv_rot i₀ z₁ X_star 0] at h0
        have hp1 : partnerP1 T hq c_rot a z₁ X_star = 0 := by linear_combination h0
        rw [hp1]; simpa using hP2_ne
      rw [hc_rot_orb]
      exact propVal_eq_min_of_c0Eval_ne ht hself hjac hnontriv hlt L_next _
        (by rw [← hc_rot_orb]; exact h1)
  exact ⟨L_next, z₁, X_star, by rw [← hc_rot_orb]; exact hval_rot,
    by rw [← hc_rot_orb]; exact hP3_zero, by rw [← hc_rot_orb]; exact hP2_ne, hXstar0⟩

/-- Target witness package of Section 22.3: a moved word `L` at orbit-minimal valuation `a < t`,
either a partner shift (`r₀ = pairV i₀`, `dir X = X i₀`, `P₃ ≡ 0`, `d₂ = 3, d₃ = 0`) or a spare
shift (`r₀ = spareIdx s₀`, `dir X = w₀`, `z₀ s₀ = 1`, `d₂ = 2, d₃ = 1`), with `P₃(X*) = 0`,
`P₂(X*) ≠ 0`, and (when `needK = true`) `X* 0 ∉ kerLast ht T`. -/
@[expose] def HasLinearTauWitness (ht : 1 ≤ t)
    (T : V →* V →* V →* Multiplicative (ZMod (p ^ t))) (hq : 2 * q ≤ m) (hq_pos : 0 < q)
    (diag : Fin q → ℤ) (E_exp : ℤ) (c : Fin m → Fin m → Fin m → ℤ) (needK : Bool) : Prop :=
  let a := minOrbitPropVal T hq diag E_exp c
  ∃ (L : List (SympStep hq diag E_exp)) (z₀ : Fin (m - 2 * q) → V)
    (r₀ : Fin m) (dir : (Fin q → V) → V)
    (P₁ P₂ P₃ : (Fin q → V) → ZMod p) (d₂ d₃ : ℕ),
    propVal T hq (transCoeff (moveMat L) c) = a ∧
    d₂ + d₃ ≤ 3 ∧
    IsPolyMap p d₂ P₂ ∧ IsPolyMap p d₃ P₃ ∧
    (∀ X : Fin q → V,
      (∀ τ : ℤ, c0Eval T hq (transCoeff (moveMat L) c) a
        (fun r => basePropVec hq X z₀ r * (if r = r₀ then dir X else 1) ^ τ) =
        P₁ X + P₂ X * (τ : ZMod p) + P₃ X * (τ : ZMod p) ^ 2) ∧
      P₃ X = ∑ r : Fin m, if blockOf hq r ≠ blockOf hq r₀ then
        divP p a ((d2Coeff (transCoeff (moveMat L) c) r r₀ r₀ : ZMod (p ^ t)) *
          rMap T (basePropVec hq X z₀ r) (dir X)) else 0) ∧
    ((∃ i₀ : Fin q, r₀ = pairV hq i₀ ∧ dir = fun X => X i₀) ∨
      (∃ (s₀ : Fin (m - 2 * q)) (w₀ : V),
        r₀ = spareIdx hq s₀ ∧ dir = (fun _ => w₀) ∧ z₀ s₀ = 1)) ∧
    (∃ X_star : Fin q → V, P₃ X_star = 0 ∧ P₂ X_star ≠ 0 ∧
      (needK = true → X_star ⟨0, hq_pos⟩ ∉ kerLast ht T))

private theorem propVal_eq_min_of_P2_ne [Fact p.Prime] (ht : 1 ≤ t)
    {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0) {hq : 2 * q ≤ m} {diag : Fin q → ℤ}
    {E_exp : ℤ} {c_init : Fin m → Fin m → Fin m → ℤ}
    (hlt : minOrbitPropVal T hq diag E_exp c_init < t)
    (L : List (SympStep hq diag E_exp)) (w : ℤ → Fin m → V) {a₀ a₁ : ZMod p}
    (hquad : ∀ τ : ℤ,
      c0Eval T hq (transCoeff (moveMat L) c_init) (minOrbitPropVal T hq diag E_exp c_init) (w τ) =
        a₀ + a₁ * (τ : ZMod p))
    (ha₁ : a₁ ≠ 0) :
    propVal T hq (transCoeff (moveMat L) c_init) = minOrbitPropVal T hq diag E_exp c_init := by
  by_cases h0 : a₀ ≠ 0
  · exact propVal_eq_min_of_c0Eval_ne ht hself hjac hnontriv hlt L (w 0)
      (by rw [hquad 0]; simpa using h0)
  · push Not at h0
    exact propVal_eq_min_of_c0Eval_ne ht hself hjac hnontriv hlt L (w 1)
      (by rw [hquad 1, h0]; simpa using ha₁)

private theorem hasLinearTauWitness_of_partner [Fact p.Prime] (ht : 1 ≤ t)
    {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0) {hq : 2 * q ≤ m} (hq_pos : 0 < q)
    {diag : Fin q → ℤ} {E_exp : ℤ} {c : Fin m → Fin m → Fin m → ℤ} {needK : Bool}
    (hlt : minOrbitPropVal T hq diag E_exp c < t)
    (L : List (SympStep hq diag E_exp)) (i₀ : Fin q) (z₀ : Fin (m - 2 * q) → V)
    (X_star : Fin q → V)
    (hval : propVal T hq (transCoeff (moveMat L) c) = minOrbitPropVal T hq diag E_exp c)
    (hP3 : ∀ X : Fin q → V,
      partnerP3 T hq (transCoeff (moveMat L) c) (minOrbitPropVal T hq diag E_exp c) i₀ z₀ X = 0)
    (hP2 : partnerP2 T hq (transCoeff (moveMat L) c)
      (minOrbitPropVal T hq diag E_exp c) i₀ z₀ X_star ≠ 0)
    (hK : needK = true → X_star ⟨0, hq_pos⟩ ∉ kerLast ht T) :
    HasLinearTauWitness ht T hq hq_pos diag E_exp c needK := by
  set a := minOrbitPropVal T hq diag E_exp c
  set c' := transCoeff (moveMat L) c
  have hdiv : PropDivisible T hq c' a := hval ▸ propDivisible_propVal T hq c'
  refine ⟨L, z₀, pairV hq i₀, fun X => X i₀,
    partnerP1 T hq c' a z₀, partnerP2 T hq c' a i₀ z₀, partnerP3 T hq c' a i₀ z₀,
    3, 0, hval, by omega, isPolyMap_partnerP2 hlt hdiv i₀ z₀, ?_, fun X => ⟨?_, ?_⟩,
    Or.inl ⟨i₀, rfl, rfl⟩, ⟨X_star, hP3 X_star, hP2, hK⟩⟩
  · have heq : partnerP3 T hq c' a i₀ z₀ = fun _ => 0 := funext hP3
    rw [heq]; exact IsPolyMap.const 0
  · exact c0Eval_partner_shift_decomp ht hself hjac hnontriv hlt hdiv i₀ z₀ X
  · exact partnerP3_eq_sum hlt hdiv i₀ z₀ X

private theorem hasLinearTauWitness_of_spare [Fact p.Prime] (ht : 1 ≤ t)
    {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0) {hq : 2 * q ≤ m} (hq_pos : 0 < q)
    {diag : Fin q → ℤ} {E_exp : ℤ} {c : Fin m → Fin m → Fin m → ℤ} {needK : Bool}
    (hlt : minOrbitPropVal T hq diag E_exp c < t)
    (L : List (SympStep hq diag E_exp)) (s₀ : Fin (m - 2 * q)) (w₀ : V)
    (z₀ : Fin (m - 2 * q) → V) (hz₀ : z₀ s₀ = 1) (X_star : Fin q → V)
    (hval : propVal T hq (transCoeff (moveMat L) c) = minOrbitPropVal T hq diag E_exp c)
    (hP3 : spareP3 T hq (transCoeff (moveMat L) c)
      (minOrbitPropVal T hq diag E_exp c) s₀ w₀ z₀ X_star = 0)
    (hP2 : spareP2 T hq (transCoeff (moveMat L) c)
      (minOrbitPropVal T hq diag E_exp c) s₀ w₀ z₀ X_star ≠ 0)
    (hK : needK = true → X_star ⟨0, hq_pos⟩ ∉ kerLast ht T) :
    HasLinearTauWitness ht T hq hq_pos diag E_exp c needK := by
  set a := minOrbitPropVal T hq diag E_exp c
  set c' := transCoeff (moveMat L) c
  have hdiv : PropDivisible T hq c' a := hval ▸ propDivisible_propVal T hq c'
  refine ⟨L, z₀, spareIdx hq s₀, fun _ => w₀,
    spareP1 T hq c' a z₀, spareP2 T hq c' a s₀ w₀ z₀, spareP3 T hq c' a s₀ w₀ z₀,
    2, 1, hval, by omega, isPolyMap_spareP2 hlt hdiv s₀ w₀ z₀,
    isPolyMap_spareP3 hlt s₀ w₀ z₀, fun X => ⟨?_, ?_⟩,
    Or.inr ⟨s₀, w₀, rfl, rfl, hz₀⟩, ⟨X_star, hP3, hP2, hK⟩⟩
  · exact c0Eval_spare_shift_decomp ht hself hjac hnontriv hlt hdiv s₀ w₀ z₀ hz₀ X
  · exact spareP3_eq_sum hlt hdiv s₀ w₀ z₀ X

/-- `NoTwoBlockTouching` at `i₀` is preserved by any `IsBlockDiag` rotation `M`. -/
private theorem noTwoBlockTouching_of_blockDiag [Fact p.Prime] (ht : 1 ≤ t)
    {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0) {hq : 2 * q ≤ m}
    {c : Fin m → Fin m → Fin m → ℤ} {a : ℕ} (ha : a < t) (hdiv_c : PropDivisible T hq c a)
    {M : Matrix (Fin m) (Fin m) ℤ} (hbd : IsBlockDiag hq M)
    (hdiv_rot : PropDivisible T hq (transCoeff M c) a)
    {i₀ : Fin q} (hno : NoTwoBlockTouching T hq c a i₀) :
    NoTwoBlockTouching T hq (transCoeff M c) a i₀ := by
  by_cases hca : contentR T ≤ a
  · have hc : contentR T < t := by omega
    obtain ⟨x₀, y₀, hxy₀⟩ := exists_r0Map_ne_zero T hc
    obtain ⟨u₀, hu_ne, hu_kill⟩ := exists_r0Map_kill_rev T hself hc ⟨x₀, hxy₀⟩
    constructor
    · intro j hj
      have hP0 := hno.1 j hj
      have hAB : ∀ (u1 u2 v1 v2 : ZMod p),
          (pencilOf T hq (transCoeff M c) a i₀ j).evalA u1 u2 v1 v2 = 0 ∧
          (pencilOf T hq (transCoeff M c) a i₀ j).evalB u1 u2 v1 v2 = 0 := fun u1 u2 v1 v2 => by
        let l₁ : Fin q → ℤ :=
          fun k => if k = i₀ then (u1.val : ℤ) else if k = j then (v1.val : ℤ) else 0
        let l₂ : Fin q → ℤ :=
          fun k => if k = i₀ then (u2.val : ℤ) else if k = j then (v2.val : ℤ) else 0
        have hev : ∀ Xi Xj : V,
            (pencilOf T hq (transCoeff M c) a i₀ j).evalA u1 u2 v1 v2 * r0Map T Xi Xj +
            (pencilOf T hq (transCoeff M c) a i₀ j).evalB u1 u2 v1 v2 * r0Map T Xj Xi = 0 := by
          intro Xi Xj
          let Xv : Fin q → V := fun k => if k = i₀ then Xi else if k = j then Xj else 1
          have hL := c0Eval_propVec_two_pairs ht hself hjac hnontriv ha hdiv_rot hj.symm Xi Xj l₁ l₂
          have hR := c0Eval_blockDiag_propVec T hself hjac hbd c a Xv l₁ l₂ (fun _ => 1)
          rw [c0Eval_propVec_two_pairs ht hself hjac hnontriv ha hdiv_c hj.symm Xi Xj,
            Pencil.evalA_eq_zero_of_not_nonzero hP0, Pencil.evalB_eq_zero_of_not_nonzero hP0,
            zero_mul, zero_mul, add_zero] at hR
          have heq := hL.symm.trans hR
          have h1 : (l₁ i₀ : ZMod p) = u1 := by simp [l₁]
          have h2 : (l₂ i₀ : ZMod p) = u2 := by simp [l₂]
          have h3 : (l₁ j : ZMod p) = v1 := by simp [l₁, hj]
          have h4 : (l₂ j : ZMod p) = v2 := by simp [l₂, hj]
          rw [h1, h2, h3, h4] at heq; exact heq
        refine ⟨?_, ?_⟩
        · have h1 := hev u₀ y₀; rw [hu_kill, mul_zero, add_zero] at h1
          exact (mul_eq_zero.mp h1).resolve_right hu_ne
        · have h1 := hev y₀ u₀; rw [hu_kill, mul_zero, zero_add] at h1
          exact (mul_eq_zero.mp h1).resolve_right hu_ne
      have h0 := fun v1 v2 => (hAB 1 0 v1 v2).1
      have h1 := fun v1 v2 => (hAB 0 1 v1 v2).1
      have h2 := fun u1 u2 => (hAB u1 u2 1 0).2
      have h3 := fun u1 u2 => (hAB u1 u2 0 1).2
      simp only [Pencil.evalA, Pencil.evalB, one_mul, zero_mul, add_zero, zero_add] at h0 h1 h2 h3
      obtain ⟨ha00, ha01, ha02⟩ := (Pencil.eval_quad_eq_zero_iff _ _ _).mp h0
      obtain ⟨ha10, ha11, ha12⟩ := (Pencil.eval_quad_eq_zero_iff _ _ _).mp h1
      obtain ⟨hb00, hb01, hb02⟩ := (Pencil.eval_quad_eq_zero_iff _ _ _).mp h2
      obtain ⟨hb10, hb11, hb12⟩ := (Pencil.eval_quad_eq_zero_iff _ _ _).mp h3
      unfold Pencil.Nonzero; push Not
      exact ⟨ha00, ha01, ha02, ha10, ha11, ha12, hb00, hb01, hb02, hb10, hb11, hb12⟩
    · intro s
      have hs := hno.2 s
      have hev : ∀ (u1 u2 : ZMod p),
          (u1 * norm2Coeff T a
            (d2Coeff (transCoeff M c) (pairU hq i₀) (spareIdx hq s) (spareIdx hq s)) +
           u2 * norm2Coeff T a
            (d2Coeff (transCoeff M c) (pairV hq i₀) (spareIdx hq s) (spareIdx hq s))) = 0 ∧
          quadBlk T hq (transCoeff M c) a (spareIdx hq s) i₀ u1 u2 = 0 := fun u1 u2 => by
        let l₁ : Fin q → ℤ := fun k => if k = i₀ then (u1.val : ℤ) else 0
        let l₂ : Fin q → ℤ := fun k => if k = i₀ then (u2.val : ℤ) else 0
        have hsum0 : ∀ Xi Zs : V,
            (u1 * norm2Coeff T a
              (d2Coeff (transCoeff M c) (pairU hq i₀) (spareIdx hq s) (spareIdx hq s)) +
             u2 * norm2Coeff T a
              (d2Coeff (transCoeff M c) (pairV hq i₀) (spareIdx hq s) (spareIdx hq s))) *
              r0Map T Xi Zs +
            quadBlk T hq (transCoeff M c) a (spareIdx hq s) i₀ u1 u2 * r0Map T Zs Xi = 0 :=
          fun Xi Zs => by
          let Xv : Fin q → V := fun k => if k = i₀ then Xi else 1
          let zv : Fin (m - 2 * q) → V := fun r => if r = s then Zs else 1
          have hL := c0Eval_propVec_pair_spare ht hself hjac hnontriv ha hdiv_rot i₀ s Xi Zs l₁ l₂
          have hR := c0Eval_blockDiag_propVec T hself hjac hbd c a Xv l₁ l₂ zv
          rw [c0Eval_propVec_pair_spare ht hself hjac hnontriv ha hdiv_c i₀ s Xi Zs] at hR
          have hqb0 : ∀ u' v' : ZMod p, quadBlk T hq c a (spareIdx hq s) i₀ u' v' = 0 :=
            fun u' v' => by unfold quadBlk; rw [hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2]; ring
          rw [hs.1, hs.2.1, hqb0] at hR
          have hR0 : (((((M (pairU hq i₀) (pairU hq i₀) * l₁ i₀ +
                  M (pairU hq i₀) (pairV hq i₀) * l₂ i₀ : ℤ) : ZMod p) * 0 +
                ((M (pairV hq i₀) (pairU hq i₀) * l₁ i₀ +
                  M (pairV hq i₀) (pairV hq i₀) * l₂ i₀ : ℤ) : ZMod p) * 0) * r0Map T Xi Zs +
                0 * r0Map T Zs Xi) : ZMod p) = 0 := by ring
          have heq := hL.symm.trans (hR.trans hR0)
          change _ = 0 at heq
          have h1 : (l₁ i₀ : ZMod p) = u1 := by simp [l₁]
          have h2 : (l₂ i₀ : ZMod p) = u2 := by simp [l₂]
          rw [h1, h2] at heq; exact heq
        refine ⟨?_, ?_⟩
        · have h1 := hsum0 u₀ y₀; rw [hu_kill, mul_zero, add_zero] at h1
          exact (mul_eq_zero.mp h1).resolve_right hu_ne
        · have h1 := hsum0 y₀ u₀; rw [hu_kill, mul_zero, zero_add] at h1
          exact (mul_eq_zero.mp h1).resolve_right hu_ne
      have h10 := (hev 1 0).1; simp at h10
      have h01 := (hev 0 1).1; simp at h01
      obtain ⟨hb0, hb1, hb2⟩ := (Pencil.eval_quad_eq_zero_iff _ _ _).mp fun u1 u2 => (hev u1 u2).2
      exact ⟨h10, h01, hb0, hb1, hb2⟩
  · refine ⟨fun j _ => ?_, fun s => ?_⟩
    · unfold Pencil.Nonzero pencilOf norm2Coeff; simp [hca]
    · unfold norm2Coeff; simp [hca]

/-- **Universal Case 2 / Case 3 fallback for `needK = true`:**
Given an orbit-minimal `c_cur` with `NoTwoBlockTouching` at block `0`, and a partner shift
(`i₀ ≠ 0`)
or spare shift (`s₀`) whose `P₂` is nonzero at some `X_base` with `X_base 0 = 1`, either there is
`v ∉ kerLast ht T` keeping `P₂ ≠ 0` (and `P₃ = 0`), OR there exists a nonzero 3-block term
touching block `0` — in which case `exists_threeBlock_partner_witness` at `i₀ = 0` finishes! -/
private theorem fallback_partner_avoid_K [Fact p.Prime] (ht : 1 ≤ t)
    {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0) {hq : 2 * q ≤ m} (hq_pos : 0 < q)
    {diag : Fin q → ℤ} {E_exp : ℤ} {c_init : Fin m → Fin m → Fin m → ℤ} {needK : Bool}
    (hlt : minOrbitPropVal T hq diag E_exp c_init < t)
    (L_cur : List (SympStep hq diag E_exp))
    (hcur : propVal T hq (transCoeff (moveMat L_cur) c_init) =
      minOrbitPropVal T hq diag E_exp c_init)
    (hno0 : NoTwoBlockTouching T hq (transCoeff (moveMat L_cur) c_init)
      (minOrbitPropVal T hq diag E_exp c_init) ⟨0, hq_pos⟩)
    (i₀ : Fin q) (hi₀ : i₀ ≠ ⟨0, hq_pos⟩) (z₀ : Fin (m - 2 * q) → V) (X_base : Fin q → V)
    (hP3 : ∀ X : Fin q → V, partnerP3 T hq (transCoeff (moveMat L_cur) c_init)
      (minOrbitPropVal T hq diag E_exp c_init) i₀ z₀ X = 0)
    (hP2_base : partnerP2 T hq (transCoeff (moveMat L_cur) c_init)
      (minOrbitPropVal T hq diag E_exp c_init) i₀ z₀ X_base ≠ 0)
    (_hX0 : X_base ⟨0, hq_pos⟩ = 1) :
    HasLinearTauWitness ht T hq hq_pos diag E_exp c_init needK := by
  set a := minOrbitPropVal T hq diag E_exp c_init
  set c := transCoeff (moveMat L_cur) c_init
  by_cases hneed : needK = true
  · by_cases hex : ∃ v : V, v ∉ kerLast ht T ∧
        partnerP2 T hq c a i₀ z₀ (Function.update X_base ⟨0, hq_pos⟩ v) ≠ 0
    · obtain ⟨v, hvK, hne⟩ := hex
      exact hasLinearTauWitness_of_partner ht hself hjac hnontriv hq_pos hlt L_cur i₀ z₀
        (Function.update X_base ⟨0, hq_pos⟩ v) hcur hP3 hne (fun _ => by simpa using hvK)
    · push Not at hex
      have ⟨a₀, b₀, vK, hvK⟩ := hnontriv
      have hvK_not : vK ∉ kerLast ht T := fun h => hvK (mem_kerLast.mp h a₀ b₀)
      let X' := Function.update X_base ⟨0, hq_pos⟩ vK
      have hdiff_ne : partnerP2 T hq c a i₀ z₀ X' - partnerP2 T hq c a i₀ z₀ X_base ≠ 0 := by
        rw [hex vK hvK_not, zero_sub]; exact neg_ne_zero.mpr hP2_base
      -- Show all 2-block sums in `partnerP2` agree at `X'` and `X_base`, so some 3-block term
      -- containing `pairU 0` must be nonzero!
      have hX'_ne : ∀ k : Fin q, k ≠ ⟨0, hq_pos⟩ → X' k = X_base k := fun k hk =>
        Function.update_of_ne hk _ _
      have hno_p0 := hno0.1
      have h2_eq :
          ((∑ j : Fin q, if i₀ ≠ j then
              norm2Coeff T a (d2Coeff c (pairV hq i₀) (pairU hq j) (pairU hq j)) *
                r0Map T (X' i₀) (X' j) else 0) +
           (∑ i : Fin q, if i ≠ i₀ then
              norm2Coeff T a (d2Mix hq c (pairU hq i) i₀) * r0Map T (X' i) (X' i₀) else 0) +
           (∑ s : Fin (m - 2 * q),
              norm2Coeff T a (d2Coeff c (pairV hq i₀) (spareIdx hq s) (spareIdx hq s)) *
                r0Map T (X' i₀) (z₀ s)) +
           (∑ s : Fin (m - 2 * q),
              norm2Coeff T a (d2Mix hq c (spareIdx hq s) i₀) * r0Map T (z₀ s) (X' i₀))) =
          ((∑ j : Fin q, if i₀ ≠ j then
              norm2Coeff T a (d2Coeff c (pairV hq i₀) (pairU hq j) (pairU hq j)) *
                r0Map T (X_base i₀) (X_base j) else 0) +
           (∑ i : Fin q, if i ≠ i₀ then
              norm2Coeff T a (d2Mix hq c (pairU hq i) i₀) *
                r0Map T (X_base i) (X_base i₀) else 0) +
           (∑ s : Fin (m - 2 * q),
              norm2Coeff T a (d2Coeff c (pairV hq i₀) (spareIdx hq s) (spareIdx hq s)) *
                r0Map T (X_base i₀) (z₀ s)) +
           (∑ s : Fin (m - 2 * q),
              norm2Coeff T a (d2Mix hq c (spareIdx hq s) i₀) * r0Map T (z₀ s) (X_base i₀))) := by
        have hP0 : ¬ (pencilOf T hq c a ⟨0, hq_pos⟩ i₀).Nonzero := hno_p0 i₀ hi₀
        unfold Pencil.Nonzero pencilOf at hP0; dsimp only at hP0; push Not at hP0
        rcases hP0 with ⟨_, ha01, _, _, _, _, _, _, _, hb10, _, _⟩
        rw [hX'_ne i₀ hi₀]
        congr 1; congr 1; congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j = ⟨0, hq_pos⟩
          · subst hj; rw [ite_eq_left hi₀, ite_eq_left hi₀, hb10, zero_mul, zero_mul]
          · rw [hX'_ne j hj]
        · refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : i = ⟨0, hq_pos⟩
          · subst hi; rw [ite_eq_left hi₀.symm, ite_eq_left hi₀.symm, ha01, zero_mul, zero_mul]
          · rw [hX'_ne i hi]
      have h3_ne : ∃ x y z' : Fin m, (blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z') ∧
          (blockOf hq x = pairBlk hq ⟨0, hq_pos⟩ ∨ blockOf hq y = pairBlk hq ⟨0, hq_pos⟩ ∨
            blockOf hq z' = pairBlk hq ⟨0, hq_pos⟩) ∧
          ∃ X₀ Y₀ Z₀ : V, norm3Map T c a x y z' X₀ Y₀ Z₀ ≠ 0 := by
        by_contra hall; push Not at hall
        apply hdiff_ne
        unfold partnerP2
        have h3_eq : (∑ x : Fin m, ∑ y : Fin m, ∑ z' : Fin m,
              if blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z' then
                if x = pairV hq i₀ then
                  norm3Map T c a x y z' (X' i₀) (basePropVec hq X' z₀ y) (basePropVec hq X' z₀ z')
                else if y = pairV hq i₀ then
                  norm3Map T c a x y z' (basePropVec hq X' z₀ x) (X' i₀) (basePropVec hq X' z₀ z')
                else if z' = pairV hq i₀ then
                  norm3Map T c a x y z' (basePropVec hq X' z₀ x) (basePropVec hq X' z₀ y) (X' i₀)
                else 0
              else 0) =
            ∑ x : Fin m, ∑ y : Fin m, ∑ z' : Fin m,
              if blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z' then
                if x = pairV hq i₀ then
                  norm3Map T c a x y z' (X_base i₀) (basePropVec hq X_base z₀ y)
                    (basePropVec hq X_base z₀ z')
                else if y = pairV hq i₀ then
                  norm3Map T c a x y z' (basePropVec hq X_base z₀ x) (X_base i₀)
                    (basePropVec hq X_base z₀ z')
                else if z' = pairV hq i₀ then
                  norm3Map T c a x y z' (basePropVec hq X_base z₀ x)
                    (basePropVec hq X_base z₀ y) (X_base i₀)
                else 0
              else 0 := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
            Finset.sum_congr rfl fun z' _ => ?_
          by_cases hord : blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z'
          · rw [ite_eq_left hord, ite_eq_left hord]
            by_cases hm0 : blockOf hq x = pairBlk hq ⟨0, hq_pos⟩ ∨
                blockOf hq y = pairBlk hq ⟨0, hq_pos⟩ ∨ blockOf hq z' = pairBlk hq ⟨0, hq_pos⟩
            · split_ifs <;> simp [hall x y z' hord hm0]
            · push Not at hm0
              have hbase_eq : ∀ r : Fin m, blockOf hq r ≠ pairBlk hq ⟨0, hq_pos⟩ →
                  basePropVec hq X' z₀ r = basePropVec hq X_base z₀ r := fun r hr => by
                unfold basePropVec propVec
                by_cases hlt_r : r.val < 2 * q
                · rw [dite_eq_left hlt_r, dite_eq_left hlt_r]
                  let k : Fin q := ⟨r.val / 2, by omega⟩
                  have hk0 : k ≠ ⟨0, hq_pos⟩ := fun h => hr (by
                    unfold blockOf pairBlk; rw [dite_eq_left hlt_r]; exact congrArg (pairBlk hq) h)
                  dsimp only [k] at hk0; dsimp only; rw [hX'_ne _ hk0]
                · rw [dite_eq_right hlt_r, dite_eq_right hlt_r]
              rw [hX'_ne i₀ hi₀, hbase_eq x hm0.1, hbase_eq y hm0.2.1, hbase_eq z' hm0.2.2]
          · rw [ite_eq_right hord, ite_eq_right hord]
        rw [h2_eq, h3_eq, sub_self]
      obtain ⟨x, y, z', hord, hmem0, X₀, Y₀, Z₀, hne3⟩ := h3_ne
      obtain ⟨L_next, z₁, X_star, hval_n, hP3_n, hP2_n, hK_n⟩ :=
        exists_threeBlock_partner_witness ht hself hjac hnontriv hq_pos hlt L_cur hcur
          ⟨0, hq_pos⟩ hno0 x y z' hord hmem0 X₀ Y₀ Z₀ hne3 (fun h => absurd rfl h)
      exact hasLinearTauWitness_of_partner ht hself hjac hnontriv hq_pos hlt L_next
        ⟨0, hq_pos⟩ z₁ X_star hval_n hP3_n hP2_n (fun _ => hK_n)
  · exact hasLinearTauWitness_of_partner ht hself hjac hnontriv hq_pos hlt L_cur i₀ z₀
      X_base hcur hP3 hP2_base (fun h => absurd h hneed)

private theorem fallback_spare_avoid_K [Fact p.Prime] (ht : 1 ≤ t)
    {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0) {hq : 2 * q ≤ m} (hq_pos : 0 < q)
    {diag : Fin q → ℤ} {E_exp : ℤ} {c_init : Fin m → Fin m → Fin m → ℤ} {needK : Bool}
    (hlt : minOrbitPropVal T hq diag E_exp c_init < t)
    (L_cur : List (SympStep hq diag E_exp))
    (hcur : propVal T hq (transCoeff (moveMat L_cur) c_init) =
      minOrbitPropVal T hq diag E_exp c_init)
    (hno0 : NoTwoBlockTouching T hq (transCoeff (moveMat L_cur) c_init)
      (minOrbitPropVal T hq diag E_exp c_init) ⟨0, hq_pos⟩)
    (s₀ : Fin (m - 2 * q)) (w₀ : V) (z₀ : Fin (m - 2 * q) → V) (hz₀ : z₀ s₀ = 1)
    (X_base : Fin q → V)
    (hP3_base : spareP3 T hq (transCoeff (moveMat L_cur) c_init)
      (minOrbitPropVal T hq diag E_exp c_init) s₀ w₀ z₀ X_base = 0)
    (hP2_base : spareP2 T hq (transCoeff (moveMat L_cur) c_init)
      (minOrbitPropVal T hq diag E_exp c_init) s₀ w₀ z₀ X_base ≠ 0) :
    HasLinearTauWitness ht T hq hq_pos diag E_exp c_init needK := by
  set a := minOrbitPropVal T hq diag E_exp c_init
  set c := transCoeff (moveMat L_cur) c_init
  -- `spareP3` does not depend on `X ⟨0, hq_pos⟩` because `hno0` kills `(pairU 0, spareIdx s₀)`!
  have hP3_upd : ∀ v : V,
      spareP3 T hq c a s₀ w₀ z₀ (Function.update X_base ⟨0, hq_pos⟩ v) = 0 := fun v => by
    rw [← hP3_base]; unfold spareP3; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = ⟨0, hq_pos⟩
    · subst hi; rw [(hno0.2 s₀).1, zero_mul, zero_mul]
    · rw [Function.update_of_ne hi]
  by_cases hneed : needK = true
  · by_cases hex : ∃ v : V, v ∉ kerLast ht T ∧
        spareP2 T hq c a s₀ w₀ z₀ (Function.update X_base ⟨0, hq_pos⟩ v) ≠ 0
    · obtain ⟨v, hvK, hne⟩ := hex
      exact hasLinearTauWitness_of_spare ht hself hjac hnontriv hq_pos hlt L_cur s₀ w₀ z₀ hz₀
        (Function.update X_base ⟨0, hq_pos⟩ v) hcur (hP3_upd v) hne (fun _ => by simpa using hvK)
    · push Not at hex
      have ⟨a₀, b₀, vK, hvK⟩ := hnontriv
      have hvK_not : vK ∉ kerLast ht T := fun h => hvK (mem_kerLast.mp h a₀ b₀)
      let X' := Function.update X_base ⟨0, hq_pos⟩ vK
      have hdiff_ne : spareP2 T hq c a s₀ w₀ z₀ X' - spareP2 T hq c a s₀ w₀ z₀ X_base ≠ 0 := by
        rw [hex vK hvK_not, zero_sub]; exact neg_ne_zero.mpr hP2_base
      have h3_ne : ∃ x y z' : Fin m, (blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z') ∧
          (blockOf hq x = pairBlk hq ⟨0, hq_pos⟩ ∨ blockOf hq y = pairBlk hq ⟨0, hq_pos⟩ ∨
            blockOf hq z' = pairBlk hq ⟨0, hq_pos⟩) ∧
          ∃ X₀ Y₀ Z₀ : V, norm3Map T c a x y z' X₀ Y₀ Z₀ ≠ 0 := by
        by_contra hall; push Not at hall
        apply hdiff_ne
        unfold spareP2
        have h1_eq : (∑ j : Fin q,
            norm2Coeff T a (d2Coeff c (spareIdx hq s₀) (pairU hq j) (pairU hq j)) *
              r0Map T w₀ (X' j)) =
            ∑ j : Fin q,
              norm2Coeff T a (d2Coeff c (spareIdx hq s₀) (pairU hq j) (pairU hq j)) *
                r0Map T w₀ (X_base j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j = ⟨0, hq_pos⟩
          · subst hj; rw [(hno0.2 s₀).2.2.1, zero_mul, zero_mul]
          · dsimp only [X']; rw [Function.update_of_ne hj]
        have h3_eq : (∑ x : Fin m, ∑ y : Fin m, ∑ z' : Fin m,
              if blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z' then
                if x = spareIdx hq s₀ then
                  norm3Map T c a x y z' w₀ (basePropVec hq X' z₀ y) (basePropVec hq X' z₀ z')
                else if y = spareIdx hq s₀ then
                  norm3Map T c a x y z' (basePropVec hq X' z₀ x) w₀ (basePropVec hq X' z₀ z')
                else if z' = spareIdx hq s₀ then
                  norm3Map T c a x y z' (basePropVec hq X' z₀ x) (basePropVec hq X' z₀ y) w₀
                else 0
              else 0) =
            ∑ x : Fin m, ∑ y : Fin m, ∑ z' : Fin m,
              if blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z' then
                if x = spareIdx hq s₀ then
                  norm3Map T c a x y z' w₀ (basePropVec hq X_base z₀ y)
                    (basePropVec hq X_base z₀ z')
                else if y = spareIdx hq s₀ then
                  norm3Map T c a x y z' (basePropVec hq X_base z₀ x) w₀
                    (basePropVec hq X_base z₀ z')
                else if z' = spareIdx hq s₀ then
                  norm3Map T c a x y z' (basePropVec hq X_base z₀ x)
                    (basePropVec hq X_base z₀ y) w₀
                else 0
              else 0 := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
            Finset.sum_congr rfl fun z' _ => ?_
          by_cases hord : blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z'
          · rw [ite_eq_left hord, ite_eq_left hord]
            by_cases hm0 : blockOf hq x = pairBlk hq ⟨0, hq_pos⟩ ∨
                blockOf hq y = pairBlk hq ⟨0, hq_pos⟩ ∨ blockOf hq z' = pairBlk hq ⟨0, hq_pos⟩
            · split_ifs <;> simp [hall x y z' hord hm0]
            · push Not at hm0
              have hbase_eq : ∀ r : Fin m, blockOf hq r ≠ pairBlk hq ⟨0, hq_pos⟩ →
                  basePropVec hq X' z₀ r = basePropVec hq X_base z₀ r := fun r hr => by
                unfold basePropVec propVec
                by_cases hlt_r : r.val < 2 * q
                · rw [dite_eq_left hlt_r, dite_eq_left hlt_r]
                  let k : Fin q := ⟨r.val / 2, by omega⟩
                  have hk0 : k ≠ ⟨0, hq_pos⟩ := fun h => hr (by
                    unfold blockOf pairBlk; rw [dite_eq_left hlt_r]; exact congrArg (pairBlk hq) h)
                  dsimp only [k] at hk0; dsimp only [X']; rw [Function.update_of_ne hk0]
                · rw [dite_eq_right hlt_r, dite_eq_right hlt_r]
              rw [hbase_eq x hm0.1, hbase_eq y hm0.2.1, hbase_eq z' hm0.2.2]
          · rw [ite_eq_right hord, ite_eq_right hord]
        rw [h1_eq, h3_eq, sub_self]
      obtain ⟨x, y, z', hord, hmem0, X₀, Y₀, Z₀, hne3⟩ := h3_ne
      obtain ⟨L_next, z₁, X_star, hval_n, hP3_n, hP2_n, hK_n⟩ :=
        exists_threeBlock_partner_witness ht hself hjac hnontriv hq_pos hlt L_cur hcur
          ⟨0, hq_pos⟩ hno0 x y z' hord hmem0 X₀ Y₀ Z₀ hne3 (fun h => absurd rfl h)
      exact hasLinearTauWitness_of_partner ht hself hjac hnontriv hq_pos hlt L_next
        ⟨0, hq_pos⟩ z₁ X_star hval_n hP3_n hP2_n (fun _ => hK_n)
  · exact hasLinearTauWitness_of_spare ht hself hjac hnontriv hq_pos hlt L_cur s₀ w₀ z₀ hz₀
      X_base hcur hP3_base hP2_base (fun h => absurd h hneed)

/-- **Case 1 (some paired-paired 2-block component is nonzero):**
Given an orbit-minimal `c_cur` and a direct witness `(l₁, l₂, w₁, w₂, v₁, v₂)` on paired blocks
`(i, j)` (`i ≠ j`) such that either `0 ∈ {i, j}` or no paired-paired component touches block `0`,
constructs a partner-shift witness on `i`. -/
private theorem case1_from_direct1 [Fact p.Prime] [Finite V] (ht : 1 ≤ t)
    {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0) {hq : 2 * q ≤ m} (hq_pos : 0 < q)
    {diag : Fin q → ℤ} {E_exp : ℤ} {c_init : Fin m → Fin m → Fin m → ℤ} {needK : Bool}
    (hlt : minOrbitPropVal T hq diag E_exp c_init < t)
    (L_cur : List (SympStep hq diag E_exp))
    (hcur : propVal T hq (transCoeff (moveMat L_cur) c_init) =
      minOrbitPropVal T hq diag E_exp c_init)
    {i j : Fin q} (hij : i ≠ j)
    (hdir : (pencilOf T hq (transCoeff (moveMat L_cur) c_init)
      (minOrbitPropVal T hq diag E_exp c_init) i j).HasDirect1)
    (h0_or : i = ⟨0, hq_pos⟩ ∨ j = ⟨0, hq_pos⟩ ∨
      ∀ k : Fin q, k ≠ ⟨0, hq_pos⟩ → ¬ (pencilOf T hq (transCoeff (moveMat L_cur) c_init)
        (minOrbitPropVal T hq diag E_exp c_init) ⟨0, hq_pos⟩ k).Nonzero) :
    HasLinearTauWitness ht T hq hq_pos diag E_exp c_init needK := by
  set a := minOrbitPropVal T hq diag E_exp c_init
  set c := transCoeff (moveMat L_cur) c_init
  have hdiv_c : PropDivisible T hq c a := hcur ▸ propDivisible_propVal T hq c
  obtain ⟨l₁, l₂, w₁, w₂, v₁, v₂, hdet_i, hv_nz, hB0, hαβ⟩ := hdir
  set α : ZMod p := (pencilOf T hq c a i j).evalA w₁ w₂ v₁ v₂
  set β : ZMod p := (pencilOf T hq c a i j).polarB l₁ l₂ w₁ w₂ v₁ v₂
  -- Since `α ≠ 0 ∨ β ≠ 0`, `contentR T ≤ a < t`.
  have hca : contentR T ≤ a := by
    by_contra hlt_c
    have h0 : α = 0 ∧ β = 0 := by
      unfold α β Pencil.polarB Pencil.evalA Pencil.evalB pencilOf norm2Coeff; simp [hlt_c]
    rcases hαβ with h | h
    · exact h h0.1
    · exact h h0.2
  have hc : contentR T < t := by omega
  -- Build `SL₂` orientations on all `q` pairs:
  -- on `i`: `[[l₁, w₁], [l₂, w₂]]`; on `j`: first column `(v₁, v₂)`;
  -- on `k ∉ {i, j}`: first column kills `B_{ik}(w, ·) = 0`.
  have hpair_rot : ∀ k : Fin q, ∃ ak bk ck dk : ZMod p, ak * dk - bk * ck = 1 ∧
      (k = i → ak = l₁ ∧ bk = w₁ ∧ ck = l₂ ∧ dk = w₂) ∧
      (k = j → ak = v₁ ∧ ck = v₂) ∧
      (k ≠ i → k ≠ j → (pencilOf T hq c a i k).evalB w₁ w₂ ak ck = 0) := by
    intro k
    by_cases hki : k = i
    · exact ⟨l₁, w₁, l₂, w₂, hdet_i, fun _ => ⟨rfl, rfl, rfl, rfl⟩,
        fun hkj => absurd (hki.symm.trans hkj) hij, fun h _ => absurd hki h⟩
    · by_cases hkj : k = j
      · obtain ⟨vj1, vj2, hdet_j⟩ := exists_complete_sl2 v₁ v₂ hv_nz
        exact ⟨v₁, vj1, v₂, vj2, hdet_j, fun h => absurd h hki, fun _ => ⟨rfl, rfl⟩,
          fun _ h => absurd hkj h⟩
      · let P := pencilOf T hq c a i k
        obtain ⟨uk1, uk2, huk_nz, huk0⟩ := exists_nonzero_root_lin
          (P.b00 * w₁ ^ 2 + P.b01 * (w₁ * w₂) + P.b02 * w₂ ^ 2)
          (P.b10 * w₁ ^ 2 + P.b11 * (w₁ * w₂) + P.b12 * w₂ ^ 2)
        obtain ⟨vk1, vk2, hdet_k⟩ := exists_complete_sl2 uk1 uk2 huk_nz
        refine ⟨uk1, vk1, uk2, vk2, hdet_k, fun h => absurd h hki, fun h => absurd h hkj,
          fun _ _ => ?_⟩
        unfold Pencil.evalB; linear_combination huk0
  choose aF bF cF dF hdetF hFi hFj hFk using hpair_rot
  obtain ⟨L_rot, hbd_rot, hblk_rot⟩ :=
    exists_sl2Move_all_pairs_blockDiag (hq := hq) (diag := diag) (E_exp := E_exp) aF bF cF dF hdetF
  let L_next := L_cur ++ L_rot
  let c_rot := transCoeff (moveMat L_rot) c
  have hc_rot_orb : c_rot = transCoeff (moveMat L_next) c_init := by
    dsimp only [c_rot, c, L_next]; rw [moveMat_append, transCoeff_mul]
  have hge_rot : a ≤ propVal T hq c_rot := by
    rw [hc_rot_orb]; exact minOrbitPropVal_le T hq diag E_exp c_init _
  have hdiv_rot : PropDivisible T hq c_rot a :=
    propDivisible_mono hge_rot (propDivisible_propVal T hq c_rot)
  obtain ⟨x₀, y₀, hxy₀⟩ := exists_r0Map_ne_zero T hc
  obtain ⟨u₀, hu_ne, hu_kill⟩ := exists_r0Map_kill_rev T hself hc ⟨x₀, hxy₀⟩
  -- Prove `partnerP3 c_rot i (fun _ => 1) ≡ 0`!
  have hP3_zero : ∀ X : Fin q → V, partnerP3 T hq c_rot a i (fun _ => 1) X = 0 := fun X => by
    unfold partnerP3
    have hsp0 : (∑ s : Fin (m - 2 * q),
        norm2Coeff T a (d2Coeff c_rot (spareIdx hq s) (pairV hq i) (pairV hq i)) *
          r0Map T 1 (X i)) = 0 :=
      Finset.sum_eq_zero fun _ _ => by rw [r0Map_one_left, mul_zero]
    rw [hsp0, add_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : k ≠ i
    · rw [ite_eq_left hki]
      let l₁' : Fin q → ℤ := fun m' => if m' = k then 1 else 0
      let l₂' : Fin q → ℤ := fun m' => if m' = i then 1 else 0
      let Xv : Fin q → V := fun m' => if m' = k then u₀ else if m' = i then y₀ else 1
      have hL := c0Eval_propVec_two_pairs ht hself hjac hnontriv hlt hdiv_rot hki u₀ y₀ l₁' l₂'
      have hR := c0Eval_blockDiag_propVec T hself hjac hbd_rot c a Xv l₁' l₂' (fun _ => 1)
      rw [c0Eval_propVec_two_pairs ht hself hjac hnontriv hlt hdiv_c hki u₀ y₀] at hR
      have heq := hL.symm.trans hR
      rw [hu_kill, mul_zero, mul_zero, add_zero, add_zero] at heq
      have hL_c : (pencilOf T hq c_rot a k i).evalA (l₁' k : ZMod p) (l₂' k : ZMod p)
          (l₁' i : ZMod p) (l₂' i : ZMod p) =
          norm2Coeff T a (d2Coeff c_rot (pairU hq k) (pairV hq i) (pairV hq i)) := by
        unfold Pencil.evalA pencilOf; simp [l₁', l₂', hki, hki.symm]
      have hbk := hblk_rot k
      have hbi := hblk_rot i
      have h1k : ((moveMat L_rot (pairU hq k) (pairU hq k) * l₁' k +
          moveMat L_rot (pairU hq k) (pairV hq k) * l₂' k : ℤ) : ZMod p) = aF k := by
        push_cast; simp [l₁', l₂', hki, hbk.1, hbk.2.1]
      have h2k : ((moveMat L_rot (pairV hq k) (pairU hq k) * l₁' k +
          moveMat L_rot (pairV hq k) (pairV hq k) * l₂' k : ℤ) : ZMod p) = cF k := by
        push_cast; simp [l₁', l₂', hki, hbk.2.2.1, hbk.2.2.2]
      have h1i : ((moveMat L_rot (pairU hq i) (pairU hq i) * l₁' i +
          moveMat L_rot (pairU hq i) (pairV hq i) * l₂' i : ℤ) : ZMod p) = w₁ := by
        push_cast; simp [l₁', l₂', hki.symm, hbi.1, hbi.2.1, (hFi i rfl).2.1]
      have h2i : ((moveMat L_rot (pairV hq i) (pairU hq i) * l₁' i +
          moveMat L_rot (pairV hq i) (pairV hq i) * l₂' i : ℤ) : ZMod p) = w₂ := by
        push_cast; simp [l₁', l₂', hki.symm, hbi.2.2.1, hbi.2.2.2, (hFi i rfl).2.2.2]
      have hR_0 : (pencilOf T hq c a k i).evalA (aF k) (cF k) w₁ w₂ = 0 := by
        change (pencilOf T hq c a i k).evalB w₁ w₂ (aF k) (cF k) = 0
        by_cases hkj : k = j
        · subst hkj; rw [(hFj k rfl).1, (hFj k rfl).2]; exact hB0
        · exact hFk k hki hkj
      rw [hL_c, h1k, h2k, h1i, h2i, hR_0, zero_mul] at heq
      rw [(mul_eq_zero.mp heq).resolve_right hu_ne, zero_mul]
    · rw [ite_eq_right hki]
  -- Evaluate `partnerP2 c_rot i (fun _ => 1)` on any `X` supported on `{i, j}`!
  have hP2_pair : ∀ Xi Xj : V,
      partnerP2 T hq c_rot a i (fun _ => 1)
        (fun k => if k = i then Xi else if k = j then Xj else 1) =
        α * r0Map T Xi Xj + β * r0Map T Xj Xi := fun Xi Xj => by
    let Xv : Fin q → V := fun k => if k = i then Xi else if k = j then Xj else 1
    have hquad2 : ∀ τ : ℤ,
        c0Eval T hq c_rot a (fun r => basePropVec hq Xv (fun _ => 1) r *
            partnerStepVec hq i Xv r ^ τ) =
          ((pencilOf T hq c a i j).evalA l₁ l₂ v₁ v₂ * r0Map T Xi Xj +
           (pencilOf T hq c a i j).evalB l₁ l₂ v₁ v₂ * r0Map T Xj Xi) +
          (α * r0Map T Xi Xj + β * r0Map T Xj Xi) * (τ : ZMod p) + 0 * (τ : ZMod p) ^ 2 := by
      intro τ
      rw [basePropVec_mul_partnerStep,
        c0Eval_blockDiag_propVec T hself hjac hbd_rot c a Xv _ _ (fun _ => 1),
        c0Eval_propVec_two_pairs ht hself hjac hnontriv hlt hdiv_c hij Xi Xj]
      have hbi := hblk_rot i
      have hbj := hblk_rot j
      have h1i : ((moveMat L_rot (pairU hq i) (pairU hq i) * 1 +
          moveMat L_rot (pairU hq i) (pairV hq i) * (if i = i then τ else 0) : ℤ) : ZMod p) =
          l₁ + w₁ * (τ : ZMod p) := by
        push_cast; simp [hbi.1, hbi.2.1, (hFi i rfl).1, (hFi i rfl).2.1]
      have h2i : ((moveMat L_rot (pairV hq i) (pairU hq i) * 1 +
          moveMat L_rot (pairV hq i) (pairV hq i) * (if i = i then τ else 0) : ℤ) : ZMod p) =
          l₂ + w₂ * (τ : ZMod p) := by
        push_cast; simp [hbi.2.2.1, hbi.2.2.2, (hFi i rfl).2.2.1, (hFi i rfl).2.2.2]
      have h1j : ((moveMat L_rot (pairU hq j) (pairU hq j) * 1 +
          moveMat L_rot (pairU hq j) (pairV hq j) *
            (if j = i then τ else 0) : ℤ) : ZMod p) = v₁ := by
        push_cast; simp [hij.symm, hbj.1, hbj.2.1, (hFj j rfl).1]
      have h2j : ((moveMat L_rot (pairV hq j) (pairU hq j) * 1 +
          moveMat L_rot (pairV hq j) (pairV hq j) *
            (if j = i then τ else 0) : ℤ) : ZMod p) = v₂ := by
        push_cast; simp [hij.symm, hbj.2.2.1, hbj.2.2.2, (hFj j rfl).2]
      rw [h1i, h2i, h1j, h2j]
      have hA_exp : (pencilOf T hq c a i j).evalA (l₁ + w₁ * (τ : ZMod p)) (l₂ + w₂ * (τ : ZMod p))
          v₁ v₂ = (pencilOf T hq c a i j).evalA l₁ l₂ v₁ v₂ + α * (τ : ZMod p) := by
        unfold α Pencil.evalA; ring
      have hB_exp : (pencilOf T hq c a i j).evalB (l₁ + w₁ * (τ : ZMod p)) (l₂ + w₂ * (τ : ZMod p))
          v₁ v₂ = (pencilOf T hq c a i j).evalB l₁ l₂ v₁ v₂ + β * (τ : ZMod p) := by
        have hpol : β = (pencilOf T hq c a i j).polarB l₁ l₂ w₁ w₂ v₁ v₂ := rfl
        have hexp : (pencilOf T hq c a i j).evalB (l₁ + w₁ * (τ : ZMod p))
            (l₂ + w₂ * (τ : ZMod p)) v₁ v₂ =
            (pencilOf T hq c a i j).evalB l₁ l₂ v₁ v₂ +
            (pencilOf T hq c a i j).polarB l₁ l₂ w₁ w₂ v₁ v₂ * (τ : ZMod p) +
            (pencilOf T hq c a i j).evalB w₁ w₂ v₁ v₂ * (τ : ZMod p) ^ 2 := by
          unfold Pencil.polarB Pencil.evalB; ring
        rw [hexp, hB0, hpol]; ring
      rw [hA_exp, hB_exp]; ring
    exact eq_linear_of_quad_eval
      (fun τ => c0Eval_partner_shift_decomp ht hself hjac hnontriv hlt hdiv_rot i (fun _ => 1) Xv τ)
      hquad2 (hP3_zero Xv)
  -- Establish `propVal c_rot = a` from any `(Xi, Xj)` with `α R₀(Xi, Xj) + β R₀(Xj, Xi) ≠ 0`.
  obtain ⟨Xi_t, Xj_t, _, hne_t⟩ := exists_X_avoid_K_of_twoBlock ht T hself hjac hnontriv hc hαβ
  have hval_rot : propVal T hq c_rot = a := by
    let Xv : Fin q → V := fun k => if k = i then Xi_t else if k = j then Xj_t else 1
    rw [hc_rot_orb]
    exact propVal_eq_min_of_P2_ne ht hself hjac hnontriv hlt L_next
      (fun τ r => basePropVec hq Xv (fun _ => 1) r * partnerStepVec hq i Xv r ^ τ)
      (fun τ => by
        rw [← hc_rot_orb, c0Eval_partner_shift_decomp ht hself hjac hnontriv hlt hdiv_rot i
          (fun _ => 1) Xv τ, hP3_zero Xv, zero_mul, add_zero])
      (by rw [hP2_pair Xi_t Xj_t]; exact hne_t)
  -- Now produce `X_star` avoiding `K` when `needK = true`!
  rcases h0_or with hi0 | hj0 | hno0_pp
  · -- `i = 0`: `exists_X_avoid_K_of_twoBlock` gives `X_star 0 = Xi ∉ K`!
    obtain ⟨Xi, Xj, hXiK, hne⟩ := exists_X_avoid_K_of_twoBlock ht T hself hjac hnontriv hc hαβ
    let X_star : Fin q → V := fun k => if k = i then Xi else if k = j then Xj else 1
    exact hasLinearTauWitness_of_partner ht hself hjac hnontriv hq_pos hlt L_next i (fun _ => 1)
      X_star (by rw [← hc_rot_orb]; exact hval_rot) (by rw [← hc_rot_orb]; exact hP3_zero)
      (by rw [← hc_rot_orb, hP2_pair Xi Xj]; exact hne)
      (fun _ => by dsimp only [X_star]; rw [ite_eq_left hi0.symm]; exact hXiK)
  · -- `j = 0`: `exists_X_avoid_K_of_twoBlock` with `(β, α)` gives `X_star 0 = Xj ∉ K`!
    obtain ⟨Xj, Xi, hXjK, hne⟩ := exists_X_avoid_K_of_twoBlock ht T hself hjac hnontriv hc
      (hαβ.symm)
    let X_star : Fin q → V := fun k => if k = i then Xi else if k = j then Xj else 1
    exact hasLinearTauWitness_of_partner ht hself hjac hnontriv hq_pos hlt L_next i (fun _ => 1)
      X_star (by rw [← hc_rot_orb]; exact hval_rot) (by rw [← hc_rot_orb]; exact hP3_zero)
      (by rw [← hc_rot_orb, hP2_pair Xi Xj]; rw [add_comm]; exact hne)
      (fun _ => by
        dsimp only [X_star]
        rw [ite_eq_right (hj0 ▸ hij.symm), ite_eq_left hj0.symm]; exact hXjK)
  · -- `0 ∉ {i, j}` and NO paired-paired component touches block `0`:
    by_cases hneed : needK = true
    · by_cases hi0 : i = ⟨0, hq_pos⟩
      · obtain ⟨Xi, Xj, hXiK, hne⟩ := exists_X_avoid_K_of_twoBlock ht T hself hjac hnontriv hc hαβ
        let X_star : Fin q → V := fun k => if k = i then Xi else if k = j then Xj else 1
        exact hasLinearTauWitness_of_partner ht hself hjac hnontriv hq_pos hlt L_next i (fun _ => 1)
          X_star (by rw [← hc_rot_orb]; exact hval_rot) (by rw [← hc_rot_orb]; exact hP3_zero)
          (by rw [← hc_rot_orb, hP2_pair Xi Xj]; exact hne)
          (fun _ => by dsimp only [X_star]; rw [ite_eq_left hi0.symm]; exact hXiK)
      · by_cases hj0 : j = ⟨0, hq_pos⟩
        · obtain ⟨Xj, Xi, hXjK, hne⟩ := exists_X_avoid_K_of_twoBlock ht T hself hjac hnontriv hc
            hαβ.symm
          let X_star : Fin q → V := fun k => if k = i then Xi else if k = j then Xj else 1
          exact hasLinearTauWitness_of_partner ht hself hjac hnontriv hq_pos hlt L_next i
            (fun _ => 1) X_star (by rw [← hc_rot_orb]; exact hval_rot)
            (by rw [← hc_rot_orb]; exact hP3_zero)
            (by rw [← hc_rot_orb, hP2_pair Xi Xj]; rw [add_comm]; exact hne)
            (fun _ => by
              dsimp only [X_star]
              rw [ite_eq_right (hj0 ▸ hij.symm), ite_eq_left hj0.symm]; exact hXjK)
        · -- Truly `i ≠ 0, j ≠ 0`: check `pencilOf c_rot a 0 i` is zero, then evaluate `partnerP2`
          -- on `(X₀, Xi, Xj)` and apply `exists_X_avoid_K_case1_off0`!
          have hrot_0i : norm2Coeff T a (d2Coeff c_rot (pairV hq i) (pairU hq ⟨0, hq_pos⟩)
              (pairU hq ⟨0, hq_pos⟩)) = 0 ∧
              norm2Coeff T a (d2Mix hq c_rot (pairU hq ⟨0, hq_pos⟩) i) = 0 := by
            have hP0 : ¬ (pencilOf T hq c a ⟨0, hq_pos⟩ i).Nonzero := hno0_pp i hi0
            have hi0' : (⟨0, hq_pos⟩ : Fin q) ≠ i := Ne.symm hi0
            have hev0 : ∀ (X0 Xi : V) (l₁' l₂' : Fin q → ℤ),
                c0Eval T hq c_rot a (propVec hq (fun k => if k = ⟨0, hq_pos⟩ then X0
                  else if k = i then Xi else 1) l₁' l₂' (fun _ => 1)) = 0 := fun X0 Xi l₁' l₂' => by
              rw [c0Eval_blockDiag_propVec T hself hjac hbd_rot c a _ _ _ (fun _ => 1),
                c0Eval_propVec_two_pairs ht hself hjac hnontriv hlt hdiv_c hi0' X0 Xi,
                Pencil.evalA_eq_zero_of_not_nonzero hP0,
                Pencil.evalB_eq_zero_of_not_nonzero hP0]; ring
            have hA_c : norm2Coeff T a (d2Coeff c_rot (pairV hq i) (pairU hq ⟨0, hq_pos⟩)
                (pairU hq ⟨0, hq_pos⟩)) = 0 := by
              let l₁' : Fin q → ℤ := fun k => if k = ⟨0, hq_pos⟩ then 1 else 0
              let l₂' : Fin q → ℤ := fun k => if k = i then 1 else 0
              have h1 := hev0 y₀ u₀ l₁' l₂'
              rw [c0Eval_propVec_two_pairs ht hself hjac hnontriv hlt hdiv_rot hi0' y₀ u₀] at h1
              rw [hu_kill, mul_zero, zero_add] at h1
              have hcoeff : (pencilOf T hq c_rot a ⟨0, hq_pos⟩ i).evalB
                  (l₁' ⟨0, hq_pos⟩ : ZMod p) (l₂' ⟨0, hq_pos⟩ : ZMod p)
                  (l₁' i : ZMod p) (l₂' i : ZMod p) =
                  norm2Coeff T a (d2Coeff c_rot (pairV hq i) (pairU hq ⟨0, hq_pos⟩)
                    (pairU hq ⟨0, hq_pos⟩)) := by
                unfold Pencil.evalB pencilOf; simp [l₁', l₂', hi0, hi0']
              rw [hcoeff] at h1
              exact (mul_eq_zero.mp h1).resolve_right hu_ne
            have hM_c : norm2Coeff T a (d2Mix hq c_rot (pairU hq ⟨0, hq_pos⟩) i) = 0 := by
              let l₁' : Fin q → ℤ := fun k => if k = ⟨0, hq_pos⟩ then 1 else if k = i then 1 else 0
              let l₂' : Fin q → ℤ := fun k => if k = i then 1 else 0
              have h1 := hev0 u₀ y₀ l₁' l₂'
              rw [c0Eval_propVec_two_pairs ht hself hjac hnontriv hlt hdiv_rot hi0' u₀ y₀] at h1
              rw [hu_kill, mul_zero, add_zero] at h1
              have h10 := hev0 u₀ y₀ l₁' (fun _ => 0)
              rw [c0Eval_propVec_two_pairs ht hself hjac hnontriv hlt hdiv_rot
                hi0' u₀ y₀] at h10
              rw [hu_kill, mul_zero, add_zero] at h10
              have h01 := hev0 u₀ y₀ (fun k => if k = ⟨0, hq_pos⟩ then 1 else 0) l₂'
              rw [c0Eval_propVec_two_pairs ht hself hjac hnontriv hlt hdiv_rot
                hi0' u₀ y₀] at h01
              rw [hu_kill, mul_zero, add_zero] at h01
              have hc1 := (mul_eq_zero.mp h1).resolve_right hu_ne
              have hc10 := (mul_eq_zero.mp h10).resolve_right hu_ne
              have hc01 := (mul_eq_zero.mp h01).resolve_right hu_ne
              unfold Pencil.evalA pencilOf at hc1 hc10 hc01
              simp only [l₁', l₂', ↓reduceIte, hi0, hi0', Int.cast_one, Int.cast_zero,
                one_mul, zero_mul, add_zero, one_pow, mul_one, mul_zero] at hc1 hc10 hc01
              linear_combination hc1 - hc10 - hc01
            exact ⟨hA_c, hM_c⟩
          -- On `X = (X₀, Xi, Xj)` (all other coords `1`), `partnerP2` equals `α R₀(Xi, Xj) +
          -- β R₀(Xj, Xi) + norm3Map` on the unique ordered triple of `{pairU 0, pairV i, pairU j}`!
          have hP2_3 : ∀ X₀ Xi Xj : V,
              partnerP2 T hq c_rot a i (fun _ => 1)
                (fun k => if k = ⟨0, hq_pos⟩ then X₀ else if k = i then Xi
                  else if k = j then Xj else 1) =
                α * r0Map T Xi Xj + β * r0Map T Xj Xi +
                  if i < j then
                    norm3Map T c_rot a (pairU hq ⟨0, hq_pos⟩) (pairV hq i) (pairU hq j) X₀ Xi Xj
                  else
                    norm3Map T c_rot a (pairU hq ⟨0, hq_pos⟩) (pairU hq j)
                      (pairV hq i) X₀ Xj Xi := by
            intro X₀ Xi Xj
            let X3 : Fin q → V := fun k =>
              if k = ⟨0, hq_pos⟩ then X₀ else if k = i then Xi else if k = j then Xj else 1
            let X2 : Fin q → V := fun k => if k = i then Xi else if k = j then Xj else 1
            have hX3_ne0 : ∀ k : Fin q, k ≠ ⟨0, hq_pos⟩ → X3 k = X2 k := fun k hk => by
              dsimp only [X3, X2]; rw [ite_eq_right hk]
            have hdiff : partnerP2 T hq c_rot a i (fun _ => 1) X3 -
                partnerP2 T hq c_rot a i (fun _ => 1) X2 =
                if i < j then
                  norm3Map T c_rot a (pairU hq ⟨0, hq_pos⟩) (pairV hq i) (pairU hq j) X₀ Xi Xj
                else
                  norm3Map T c_rot a (pairU hq ⟨0, hq_pos⟩) (pairU hq j) (pairV hq i) X₀ Xj Xi := by
              unfold partnerP2
              have h2eq :
                  ((∑ k : Fin q, if i ≠ k then
                      norm2Coeff T a (d2Coeff c_rot (pairV hq i) (pairU hq k) (pairU hq k)) *
                        r0Map T (X3 i) (X3 k) else 0) +
                   (∑ k : Fin q, if k ≠ i then
                      norm2Coeff T a (d2Mix hq c_rot (pairU hq k) i) *
                        r0Map T (X3 k) (X3 i) else 0) +
                   (∑ s : Fin (m - 2 * q),
                      norm2Coeff T a (d2Coeff c_rot (pairV hq i) (spareIdx hq s) (spareIdx hq s)) *
                        r0Map T (X3 i) 1) +
                   (∑ s : Fin (m - 2 * q),
                      norm2Coeff T a (d2Mix hq c_rot (spareIdx hq s) i) * r0Map T 1 (X3 i))) =
                  ((∑ k : Fin q, if i ≠ k then
                      norm2Coeff T a (d2Coeff c_rot (pairV hq i) (pairU hq k) (pairU hq k)) *
                        r0Map T (X2 i) (X2 k) else 0) +
                   (∑ k : Fin q, if k ≠ i then
                      norm2Coeff T a (d2Mix hq c_rot (pairU hq k) i) *
                        r0Map T (X2 k) (X2 i) else 0) +
                   (∑ s : Fin (m - 2 * q),
                      norm2Coeff T a (d2Coeff c_rot (pairV hq i) (spareIdx hq s) (spareIdx hq s)) *
                        r0Map T (X2 i) 1) +
                   (∑ s : Fin (m - 2 * q),
                      norm2Coeff T a (d2Mix hq c_rot (spareIdx hq s) i) * r0Map T 1 (X2 i))) := by
                rw [hX3_ne0 i hi0]
                congr 1; congr 1; congr 1
                · refine Finset.sum_congr rfl fun k _ => ?_
                  by_cases hk : k = ⟨0, hq_pos⟩
                  · subst hk; simp [hrot_0i.1]
                  · rw [hX3_ne0 k hk]
                · refine Finset.sum_congr rfl fun k _ => ?_
                  by_cases hk : k = ⟨0, hq_pos⟩
                  · subst hk; simp [hrot_0i.2]
                  · rw [hX3_ne0 k hk]
              -- For `X2`, every 3-block term containing `pairV i` vanishes (2 nonzero blocks).
              have h3_X2 : (∑ x : Fin m, ∑ y : Fin m, ∑ z' : Fin m,
                  if blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z' then
                    if x = pairV hq i then
                      norm3Map T c_rot a x y z' (X2 i) (basePropVec hq X2 (fun _ => 1) y)
                        (basePropVec hq X2 (fun _ => 1) z')
                    else if y = pairV hq i then
                      norm3Map T c_rot a x y z' (basePropVec hq X2 (fun _ => 1) x) (X2 i)
                        (basePropVec hq X2 (fun _ => 1) z')
                    else if z' = pairV hq i then
                      norm3Map T c_rot a x y z' (basePropVec hq X2 (fun _ => 1) x)
                        (basePropVec hq X2 (fun _ => 1) y) (X2 i)
                    else 0
                  else 0) = 0 := by
                have hb2 : ∀ r : Fin m, r ≠ pairU hq i → r ≠ pairU hq j →
                    basePropVec hq X2 (fun _ => 1) r = 1 := fun r h1 h2 => by
                  unfold basePropVec propVec
                  by_cases hr : r.val < 2 * q
                  · rw [dite_eq_left hr]
                    by_cases hmod : r.val % 2 = 0
                    · rw [ite_eq_left hmod]
                      let k : Fin q := ⟨r.val / 2, by omega⟩
                      have hru : r = pairU hq k := Fin.ext (by dsimp [pairU, k]; omega)
                      have hki : k ≠ i := fun h => h1 (hru.trans (congrArg _ h))
                      have hkj : k ≠ j := fun h => h2 (hru.trans (congrArg _ h))
                      dsimp only [k] at hki hkj; simp [X2, hki, hkj]
                    · rw [ite_eq_right hmod]; simp
                  · rw [dite_eq_right hr]
                refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
                  Finset.sum_eq_zero fun z' _ => ?_
                by_cases hord : blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z'
                · rw [ite_eq_left hord]
                  have hne_xy : blockOf hq x ≠ blockOf hq y := ne_of_lt hord.1
                  have hne_xz : blockOf hq x ≠ blockOf hq z' := ne_of_lt (lt_trans hord.1 hord.2)
                  have hne_yz : blockOf hq y ≠ blockOf hq z' := ne_of_lt hord.2
                  by_cases hx : x = pairV hq i
                  · rw [ite_eq_left hx]
                    have hyi : y ≠ pairU hq i :=
                      fun h => hne_xy (by rw [hx, h, blockOf_pairV, blockOf_pairU])
                    have hzi : z' ≠ pairU hq i :=
                      fun h => hne_xz (by rw [hx, h, blockOf_pairV, blockOf_pairU])
                    by_cases hyj : y = pairU hq j
                    · have hzj : z' ≠ pairU hq j := fun h => hne_yz (by rw [hyj, h])
                      rw [hb2 z' hzi hzj]; unfold norm3Map
                      rw [tAdd_one_right, tAdd_one_mid, mul_zero, mul_zero, add_zero, divP_zero]
                    · rw [hb2 y hyi hyj]; unfold norm3Map
                      rw [tAdd_one_mid, tAdd_one_left, mul_zero, mul_zero, add_zero, divP_zero]
                  · by_cases hy : y = pairV hq i
                    · rw [ite_eq_right hx, ite_eq_left hy]
                      have hxi : x ≠ pairU hq i :=
                        fun h => hne_xy (by rw [h, hy, blockOf_pairU, blockOf_pairV])
                      have hzi : z' ≠ pairU hq i :=
                        fun h => hne_yz (by rw [hy, h, blockOf_pairV, blockOf_pairU])
                      by_cases hxj : x = pairU hq j
                      · have hzj : z' ≠ pairU hq j := fun h => hne_xz (by rw [hxj, h])
                        rw [hb2 z' hzi hzj]; unfold norm3Map
                        rw [tAdd_one_right, tAdd_one_mid, mul_zero, mul_zero, add_zero, divP_zero]
                      · rw [hb2 x hxi hxj]; unfold norm3Map
                        rw [tAdd_one_left, tAdd_one_right, mul_zero, mul_zero, add_zero, divP_zero]
                    · by_cases hz : z' = pairV hq i
                      · rw [ite_eq_right hx, ite_eq_right hy, ite_eq_left hz]
                        have hxi : x ≠ pairU hq i :=
                          fun h => hne_xz (by rw [h, hz, blockOf_pairU, blockOf_pairV])
                        have hyi : y ≠ pairU hq i :=
                          fun h => hne_yz (by rw [h, hz, blockOf_pairU, blockOf_pairV])
                        by_cases hxj : x = pairU hq j
                        · have hyj : y ≠ pairU hq j := fun h => hne_xy (by rw [hxj, h])
                          rw [hb2 y hyi hyj]; unfold norm3Map
                          rw [tAdd_one_mid, tAdd_one_left, mul_zero, mul_zero, add_zero, divP_zero]
                        · rw [hb2 x hxi hxj]; unfold norm3Map
                          rw [tAdd_one_left, tAdd_one_right, mul_zero, mul_zero,
                            add_zero, divP_zero]
                      · rw [ite_eq_right hx, ite_eq_right hy, ite_eq_right hz]
                · rw [ite_eq_right hord]
              -- For `X3`, the ONLY nonzero 3-block term containing `pairV i` is
              -- `(pairU 0, pairV i, pairU j)`
              -- (when `i < j`) or `(pairU 0, pairU j, pairV i)` (when `j < i`)!
              have hb3 : ∀ r : Fin m, r ≠ pairU hq ⟨0, hq_pos⟩ → r ≠ pairU hq i → r ≠ pairU hq j →
                  basePropVec hq X3 (fun _ => 1) r = 1 := fun r h0 h1 h2 => by
                unfold basePropVec propVec
                by_cases hr : r.val < 2 * q
                · rw [dite_eq_left hr]
                  by_cases hmod : r.val % 2 = 0
                  · rw [ite_eq_left hmod]
                    let k : Fin q := ⟨r.val / 2, by omega⟩
                    have hru : r = pairU hq k := Fin.ext (by dsimp [pairU, k]; omega)
                    have hk0 : k ≠ ⟨0, hq_pos⟩ := fun h => h0 (hru.trans (congrArg _ h))
                    have hki : k ≠ i := fun h => h1 (hru.trans (congrArg _ h))
                    have hkj : k ≠ j := fun h => h2 (hru.trans (congrArg _ h))
                    dsimp only [k] at hk0 hki hkj; simp [X3, hk0, hki, hkj]
                  · rw [ite_eq_right hmod]; simp
                · rw [dite_eq_right hr]
              have h3_X3 : (∑ x : Fin m, ∑ y : Fin m, ∑ z' : Fin m,
                  if blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z' then
                    if x = pairV hq i then
                      norm3Map T c_rot a x y z' (X3 i) (basePropVec hq X3 (fun _ => 1) y)
                        (basePropVec hq X3 (fun _ => 1) z')
                    else if y = pairV hq i then
                      norm3Map T c_rot a x y z' (basePropVec hq X3 (fun _ => 1) x) (X3 i)
                        (basePropVec hq X3 (fun _ => 1) z')
                    else if z' = pairV hq i then
                      norm3Map T c_rot a x y z' (basePropVec hq X3 (fun _ => 1) x)
                        (basePropVec hq X3 (fun _ => 1) y) (X3 i)
                    else 0
                  else 0) =
                  if i < j then
                    norm3Map T c_rot a (pairU hq ⟨0, hq_pos⟩) (pairV hq i) (pairU hq j) X₀ Xi Xj
                  else
                    norm3Map T c_rot a (pairU hq ⟨0, hq_pos⟩) (pairU hq j)
                      (pairV hq i) X₀ Xj Xi := by
                have hX3_0 : basePropVec hq X3 (fun _ => 1) (pairU hq ⟨0, hq_pos⟩) = X₀ := by
                  dsimp only [basePropVec]; rw [propVec_pairU, zpow_one]; simp [X3]
                have hX3_i : X3 i = Xi := by simp [X3, hi0]
                have hX3_j : basePropVec hq X3 (fun _ => 1) (pairU hq j) = Xj := by
                  dsimp only [basePropVec]; rw [propVec_pairU, zpow_one]; simp [X3, hj0, hij.symm]
                have h0_lt_i : blockOf hq (pairU hq ⟨0, hq_pos⟩) < blockOf hq (pairV hq i) := by
                  rw [blockOf_pairU, blockOf_pairV]; unfold pairBlk
                  have : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
                  exact Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero this)
                have h0_lt_j : blockOf hq (pairU hq ⟨0, hq_pos⟩) < blockOf hq (pairU hq j) := by
                  rw [blockOf_pairU, blockOf_pairU]; unfold pairBlk
                  have : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
                  exact Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero this)
                let target : Fin m × Fin m × Fin m :=
                  if i < j then (pairU hq ⟨0, hq_pos⟩, pairV hq i, pairU hq j)
                  else (pairU hq ⟨0, hq_pos⟩, pairU hq j, pairV hq i)
                have hsum_single : ∀ g : Fin m → Fin m → Fin m → ZMod p,
                    (∀ x y z', ¬ (x = target.1 ∧ y = target.2.1 ∧ z' = target.2.2) → g x y z' = 0) →
                    (∑ x, ∑ y, ∑ z', g x y z') = g target.1 target.2.1 target.2.2 := fun g hg => by
                  rw [Finset.sum_eq_single target.1]
                  · rw [Finset.sum_eq_single target.2.1]
                    · rw [Finset.sum_eq_single target.2.2]
                      · intro z' _ hz'; exact hg _ _ _ (fun h => hz' h.2.2)
                      · intro h; exact absurd (Finset.mem_univ _) h
                    · intro y _ hy
                      exact Finset.sum_eq_zero fun z' _ => hg _ _ _ (fun h => hy h.2.1)
                    · intro h; exact absurd (Finset.mem_univ _) h
                  · intro x _ hx
                    exact Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z' _ =>
                      hg _ _ _ (fun h => hx h.1)
                  · intro h; exact absurd (Finset.mem_univ _) h
                rw [hsum_single]
                · by_cases hlt_ij : i < j
                  · have hord_ij : blockOf hq (pairU hq ⟨0, hq_pos⟩) < blockOf hq (pairV hq i) ∧
                        blockOf hq (pairV hq i) < blockOf hq (pairU hq j) := by
                      refine ⟨h0_lt_i, ?_⟩
                      rw [blockOf_pairV, blockOf_pairU]; exact hlt_ij
                    have hne_0v : pairU hq ⟨0, hq_pos⟩ ≠ pairV hq i := fun h => by
                      have := congrArg Fin.val h; dsimp [pairU, pairV] at this; omega
                    rw [ite_eq_left hlt_ij]
                    simp only [target, hlt_ij, ↓reduceIte, hord_ij, and_self, hne_0v,
                      hX3_0, hX3_i, hX3_j]
                  · have hgt_ij : j < i := lt_of_le_of_ne (Nat.le_of_not_lt hlt_ij) hij.symm
                    have hord_ji : blockOf hq (pairU hq ⟨0, hq_pos⟩) < blockOf hq (pairU hq j) ∧
                        blockOf hq (pairU hq j) < blockOf hq (pairV hq i) := by
                      refine ⟨h0_lt_j, ?_⟩
                      rw [blockOf_pairU, blockOf_pairV]; exact hgt_ij
                    have hne_0v : pairU hq ⟨0, hq_pos⟩ ≠ pairV hq i := fun h => by
                      have := congrArg Fin.val h; dsimp [pairU, pairV] at this; omega
                    have hne_jv : pairU hq j ≠ pairV hq i := fun h => by
                      have := congrArg Fin.val h; dsimp [pairU, pairV] at this; omega
                    rw [ite_eq_right hlt_ij]
                    simp only [target, hlt_ij, ↓reduceIte, hord_ji, and_self, hne_0v, hne_jv,
                      hX3_0, hX3_i, hX3_j]
                · intro x y z' hne_t
                  by_cases hord : blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z'
                  · rw [ite_eq_left hord]
                    -- Any nonzero term needs one of `x, y, z'` = `pairV i` and the other two in
                    -- `{pairU 0, pairU j}` (since `pairU i` shares block with `pairV i`!).
                    have hne_xy : blockOf hq x ≠ blockOf hq y := ne_of_lt hord.1
                    have hne_xz : blockOf hq x ≠ blockOf hq z' := ne_of_lt (lt_trans hord.1 hord.2)
                    have hne_yz : blockOf hq y ≠ blockOf hq z' := ne_of_lt hord.2
                    have hkill_b : ∀ r : Fin m, r ≠ pairU hq ⟨0, hq_pos⟩ → r ≠ pairU hq j →
                        blockOf hq r ≠ pairBlk hq i →
                        basePropVec hq X3 (fun _ => 1) r = 1 := fun r h0 hj hbi =>
                      hb3 r h0 (fun h => hbi (h ▸ blockOf_pairU hq i)) hj
                    by_cases hx : x = pairV hq i
                    · rw [ite_eq_left hx]
                      -- Impossible: both `y, z' ∈ {pairU 0, pairU j}` contradicts
                      -- `blockOf (pairU 0) < blockOf (pairV i)`.
                      have hy0 : y ≠ pairU hq ⟨0, hq_pos⟩ := fun h =>
                        lt_asymm h0_lt_i (h ▸ hx ▸ hord.1)
                      have hz0 : z' ≠ pairU hq ⟨0, hq_pos⟩ := fun h =>
                        lt_asymm h0_lt_i (h ▸ hx ▸ lt_trans hord.1 hord.2)
                      have hyi : blockOf hq y ≠ pairBlk hq i :=
                        fun h => hne_xy ((hx ▸ blockOf_pairV hq i).trans h.symm)
                      have hzi : blockOf hq z' ≠ pairBlk hq i :=
                        fun h => hne_xz ((hx ▸ blockOf_pairV hq i).trans h.symm)
                      by_cases hyj : y = pairU hq j
                      · have hzj : z' ≠ pairU hq j := fun h => hne_yz (by rw [hyj, h])
                        rw [hkill_b z' hz0 hzj hzi]; unfold norm3Map
                        rw [tAdd_one_right, tAdd_one_mid, mul_zero, mul_zero, add_zero, divP_zero]
                      · rw [hkill_b y hy0 hyj hyi]; unfold norm3Map
                        rw [tAdd_one_mid, tAdd_one_left, mul_zero, mul_zero, add_zero, divP_zero]
                    · by_cases hy : y = pairV hq i
                      · rw [ite_eq_right hx, ite_eq_left hy]
                        have hxi : blockOf hq x ≠ pairBlk hq i :=
                          fun h => hne_xy (h.trans (hy ▸ blockOf_pairV hq i).symm)
                        have hzi : blockOf hq z' ≠ pairBlk hq i :=
                          fun h => hne_yz ((hy ▸ blockOf_pairV hq i).trans h.symm)
                        have hz0 : z' ≠ pairU hq ⟨0, hq_pos⟩ := fun h =>
                          lt_asymm h0_lt_i (h ▸ hy ▸ hord.2)
                        by_cases hx0 : x = pairU hq ⟨0, hq_pos⟩
                        · by_cases hzj : z' = pairU hq j
                          · exfalso
                            have hlt_ij : i < j := by
                              have h := hord.2; rw [hy, hzj, blockOf_pairV, blockOf_pairU] at h
                              exact h
                            apply hne_t
                            simp [target, hlt_ij, hx0, hy, hzj]
                          · rw [hkill_b z' hz0 hzj hzi]; unfold norm3Map
                            rw [tAdd_one_right, tAdd_one_mid, mul_zero, mul_zero,
                              add_zero, divP_zero]
                        · by_cases hxj : x = pairU hq j
                          · have hzj : z' ≠ pairU hq j := fun h => hne_xz (by rw [hxj, h])
                            rw [hkill_b z' hz0 hzj hzi]; unfold norm3Map
                            rw [tAdd_one_right, tAdd_one_mid, mul_zero, mul_zero,
                              add_zero, divP_zero]
                          · rw [hkill_b x hx0 hxj hxi]; unfold norm3Map
                            rw [tAdd_one_left, tAdd_one_right, mul_zero, mul_zero,
                              add_zero, divP_zero]
                      · by_cases hz : z' = pairV hq i
                        · rw [ite_eq_right hx, ite_eq_right hy, ite_eq_left hz]
                          have hxi : blockOf hq x ≠ pairBlk hq i :=
                            fun h => hne_xz (h.trans (hz ▸ blockOf_pairV hq i).symm)
                          have hyi : blockOf hq y ≠ pairBlk hq i :=
                            fun h => hne_yz (h.trans (hz ▸ blockOf_pairV hq i).symm)
                          have hy0 : y ≠ pairU hq ⟨0, hq_pos⟩ := fun h => by
                            have h1 := hord.1; rw [h, blockOf_pairU] at h1
                            have := Fin.lt_def.mp h1; dsimp [pairBlk] at this; omega
                          by_cases hx0 : x = pairU hq ⟨0, hq_pos⟩
                          · by_cases hyj : y = pairU hq j
                            · exfalso
                              have hgt_ij : ¬ i < j := by
                                have h := hord.2; rw [hyj, hz, blockOf_pairU, blockOf_pairV] at h
                                exact lt_asymm h
                              apply hne_t
                              simp [target, hgt_ij, hx0, hyj, hz]
                            · rw [hkill_b y hy0 hyj hyi]; unfold norm3Map
                              rw [tAdd_one_mid, tAdd_one_left, mul_zero, mul_zero,
                                add_zero, divP_zero]
                          · by_cases hxj : x = pairU hq j
                            · have hyj : y ≠ pairU hq j := fun h => hne_xy (by rw [hxj, h])
                              rw [hkill_b y hy0 hyj hyi]; unfold norm3Map
                              rw [tAdd_one_mid, tAdd_one_left, mul_zero, mul_zero,
                                add_zero, divP_zero]
                            · rw [hkill_b x hx0 hxj hxi]; unfold norm3Map
                              rw [tAdd_one_left, tAdd_one_right, mul_zero, mul_zero,
                                add_zero, divP_zero]
                        · rw [ite_eq_right hx, ite_eq_right hy, ite_eq_right hz]
                  · rw [ite_eq_right hord]
              rw [h2eq, h3_X2, h3_X3]; ring
            linear_combination hdiff + hP2_pair Xi Xj
          -- Apply `exists_X_avoid_K_case1_off0`!
          have h0_lt_i : blockOf hq (pairU hq ⟨0, hq_pos⟩) < blockOf hq (pairV hq i) := by
            rw [blockOf_pairU, blockOf_pairV]; unfold pairBlk
            have : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
            exact Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero this)
          have h0_lt_j : blockOf hq (pairU hq ⟨0, hq_pos⟩) < blockOf hq (pairU hq j) := by
            rw [blockOf_pairU, blockOf_pairU]; unfold pairBlk
            have : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
            exact Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero this)
          by_cases hlt_ij : i < j
          · have hord_ij : blockOf hq (pairU hq ⟨0, hq_pos⟩) < blockOf hq (pairV hq i) ∧
                blockOf hq (pairV hq i) < blockOf hq (pairU hq j) :=
              ⟨h0_lt_i, by rw [blockOf_pairV, blockOf_pairU]; exact hlt_ij⟩
            obtain ⟨X₀, Xi, Xj, hX0K, hne⟩ := exists_X_avoid_K_case1_off0 ht hself hjac hnontriv
              hc hlt hdiv_rot hαβ (pairU hq ⟨0, hq_pos⟩) (pairV hq i) (pairU hq j) hord_ij false
            let X_star : Fin q → V := fun k =>
              if k = ⟨0, hq_pos⟩ then X₀ else if k = i then Xi else if k = j then Xj else 1
            exact hasLinearTauWitness_of_partner ht hself hjac hnontriv hq_pos hlt L_next i
              (fun _ => 1) X_star (by rw [← hc_rot_orb]; exact hval_rot)
              (by rw [← hc_rot_orb]; exact hP3_zero)
              (by rw [← hc_rot_orb, hP2_3 X₀ Xi Xj, ite_eq_left hlt_ij]; exact hne)
              (fun _ => by simp [X_star, hX0K])
          · have hgt_ij : j < i := lt_of_le_of_ne (Nat.le_of_not_lt hlt_ij) hij.symm
            have hord_ji : blockOf hq (pairU hq ⟨0, hq_pos⟩) < blockOf hq (pairU hq j) ∧
                blockOf hq (pairU hq j) < blockOf hq (pairV hq i) :=
              ⟨h0_lt_j, by rw [blockOf_pairU, blockOf_pairV]; exact hgt_ij⟩
            obtain ⟨X₀, Xi, Xj, hX0K, hne⟩ := exists_X_avoid_K_case1_off0 ht hself hjac hnontriv
              hc hlt hdiv_rot hαβ (pairU hq ⟨0, hq_pos⟩) (pairU hq j) (pairV hq i) hord_ji true
            let X_star : Fin q → V := fun k =>
              if k = ⟨0, hq_pos⟩ then X₀ else if k = i then Xi else if k = j then Xj else 1
            exact hasLinearTauWitness_of_partner ht hself hjac hnontriv hq_pos hlt L_next i
              (fun _ => 1) X_star (by rw [← hc_rot_orb]; exact hval_rot)
              (by rw [← hc_rot_orb]; exact hP3_zero)
              (by rw [← hc_rot_orb, hP2_3 X₀ Xi Xj, ite_eq_right hlt_ij]; exact hne)
              (fun _ => by simp [X_star, hX0K])
    · let X_star : Fin q → V := fun k => if k = i then Xi_t else if k = j then Xj_t else 1
      exact hasLinearTauWitness_of_partner ht hself hjac hnontriv hq_pos hlt L_next i (fun _ => 1)
        X_star (by rw [← hc_rot_orb]; exact hval_rot) (by rw [← hc_rot_orb]; exact hP3_zero)
        (by rw [← hc_rot_orb, hP2_pair Xi_t Xj_t]; exact hne_t)
        (fun h => absurd h hneed)

/-- **Case 1 (full):** given an orbit-minimal `c_min` with some nonzero paired-paired pencil,
applies at most two symplectic shears (prioritizing block `0`) and calls `case1_from_direct1`. -/
private theorem case1_paired_paired [Fact p.Prime] [Finite V] (ht : 1 ≤ t)
    {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0) {hq : 2 * q ≤ m} (hq_pos : 0 < q)
    {diag : Fin q → ℤ} {E_exp : ℤ}
    (hdiag_div : ∀ i j : Fin q, i < j → ∃ η : ℤ, E_exp ∣ diag i * η - diag j)
    {c_init : Fin m → Fin m → Fin m → ℤ} {needK : Bool}
    (hlt : minOrbitPropVal T hq diag E_exp c_init < t)
    (L_min : List (SympStep hq diag E_exp))
    (hmin : propVal T hq (transCoeff (moveMat L_min) c_init) =
      minOrbitPropVal T hq diag E_exp c_init)
    (hpp : ∃ i j : Fin q, i ≠ j ∧ (pencilOf T hq (transCoeff (moveMat L_min) c_init)
      (minOrbitPropVal T hq diag E_exp c_init) i j).Nonzero) :
    HasLinearTauWitness ht T hq hq_pos diag E_exp c_init needK := by
  set a := minOrbitPropVal T hq diag E_exp c_init
  -- From any orbit-minimal `L_cur` with a nonzero `(0, j)` pencil, finish via at most 1 shear!
  have hsolve0 : ∀ (L_cur : List (SympStep hq diag E_exp)),
      propVal T hq (transCoeff (moveMat L_cur) c_init) = a →
      (∃ j : Fin q, j ≠ ⟨0, hq_pos⟩ ∧ (pencilOf T hq (transCoeff (moveMat L_cur) c_init)
        a ⟨0, hq_pos⟩ j).Nonzero) →
      HasLinearTauWitness ht T hq hq_pos diag E_exp c_init needK := by
    intro L_cur hcur ⟨j, hj0, hnz⟩
    rcases (pencilOf T hq (transCoeff (moveMat L_cur) c_init) a ⟨0, hq_pos⟩ j).classify hnz with
        hd1 | hd2 | he1 | he2
    · exact case1_from_direct1 ht hself hjac hnontriv hq_pos hlt L_cur hcur hj0.symm hd1
        (Or.inl rfl)
    · exact case1_from_direct1 ht hself hjac hnontriv hq_pos hlt L_cur hcur hj0 hd2
        (Or.inr (Or.inl rfl))
    · obtain ⟨L1, i', j', hpq, hval1, hd1⟩ := shear_escape_exceptional ht hself hjac hnontriv
        hdiag_div hlt L_cur hcur hj0.symm (Or.inl he1)
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact case1_from_direct1 ht hself hjac hnontriv hq_pos hlt L1 hval1 hj0.symm hd1
          (Or.inl rfl)
      · exact case1_from_direct1 ht hself hjac hnontriv hq_pos hlt L1 hval1 hj0 hd1
          (Or.inr (Or.inl rfl))
    · obtain ⟨L1, i', j', hpq, hval1, hd1⟩ := shear_escape_exceptional ht hself hjac hnontriv
        hdiag_div hlt L_cur hcur hj0.symm (Or.inr he2)
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact case1_from_direct1 ht hself hjac hnontriv hq_pos hlt L1 hval1 hj0.symm hd1
          (Or.inl rfl)
      · exact case1_from_direct1 ht hself hjac hnontriv hq_pos hlt L1 hval1 hj0 hd1
          (Or.inr (Or.inl rfl))
  by_cases h0 : ∃ j : Fin q, j ≠ ⟨0, hq_pos⟩ ∧
      (pencilOf T hq (transCoeff (moveMat L_min) c_init) a ⟨0, hq_pos⟩ j).Nonzero
  · exact hsolve0 L_min hmin h0
  · push Not at h0
    obtain ⟨i, j, hij, hnz⟩ := hpp
    rcases (pencilOf T hq (transCoeff (moveMat L_min) c_init) a i j).classify hnz with
        hd1 | hd2 | he1 | he2
    · exact case1_from_direct1 ht hself hjac hnontriv hq_pos hlt L_min hmin hij hd1
        (Or.inr (Or.inr h0))
    · exact case1_from_direct1 ht hself hjac hnontriv hq_pos hlt L_min hmin hij.symm hd2
        (Or.inr (Or.inr h0))
    · obtain ⟨L1, i', j', hpq, hval1, hd1⟩ := shear_escape_exceptional ht hself hjac hnontriv
        hdiag_div hlt L_min hmin hij (Or.inl he1)
      by_cases h0' : ∃ k : Fin q, k ≠ ⟨0, hq_pos⟩ ∧
          (pencilOf T hq (transCoeff (moveMat L1) c_init) a ⟨0, hq_pos⟩ k).Nonzero
      · exact hsolve0 L1 hval1 h0'
      · push Not at h0'
        have hij' : i' ≠ j' := by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hij; exact hij.symm
        exact case1_from_direct1 ht hself hjac hnontriv hq_pos hlt L1 hval1 hij' hd1
          (Or.inr (Or.inr h0'))
    · obtain ⟨L1, i', j', hpq, hval1, hd1⟩ := shear_escape_exceptional ht hself hjac hnontriv
        hdiag_div hlt L_min hmin hij (Or.inr he2)
      by_cases h0' : ∃ k : Fin q, k ≠ ⟨0, hq_pos⟩ ∧
          (pencilOf T hq (transCoeff (moveMat L1) c_init) a ⟨0, hq_pos⟩ k).Nonzero
      · exact hsolve0 L1 hval1 h0'
      · push Not at h0'
        have hij' : i' ≠ j' := by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hij; exact hij.symm
        exact case1_from_direct1 ht hself hjac hnontriv hq_pos hlt L1 hval1 hij' hd1
          (Or.inr (Or.inr h0'))

/-- Predicate: paired block `i` and spare `s` have a nonzero 2-block component at level `a`. -/
@[expose] def PairedSpareNonzero (T : V →* V →* V →* Multiplicative (ZMod (p ^ t)))
    (hq : 2 * q ≤ m) (c : Fin m → Fin m → Fin m → ℤ) (a : ℕ) (i : Fin q)
    (s : Fin (m - 2 * q)) : Prop :=
  norm2Coeff T a (d2Coeff c (pairU hq i) (spareIdx hq s) (spareIdx hq s)) ≠ 0 ∨
  norm2Coeff T a (d2Coeff c (pairV hq i) (spareIdx hq s) (spareIdx hq s)) ≠ 0 ∨
  norm2Coeff T a (d2Coeff c (spareIdx hq s) (pairU hq i) (pairU hq i)) ≠ 0 ∨
  norm2Coeff T a (d2Mix hq c (spareIdx hq s) i) ≠ 0 ∨
  norm2Coeff T a (d2Coeff c (spareIdx hq s) (pairV hq i) (pairV hq i)) ≠ 0

/-- **Case 2 (no paired-paired 2-block component; some paired-spare component is nonzero).** -/
private theorem case2_paired_spare [Fact p.Prime] [Finite V] (ht : 1 ≤ t)
    {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0) {hq : 2 * q ≤ m} (hq_pos : 0 < q)
    {diag : Fin q → ℤ} {E_exp : ℤ} {c_init : Fin m → Fin m → Fin m → ℤ} {needK : Bool}
    (hlt : minOrbitPropVal T hq diag E_exp c_init < t)
    (L_min : List (SympStep hq diag E_exp))
    (hmin : propVal T hq (transCoeff (moveMat L_min) c_init) =
      minOrbitPropVal T hq diag E_exp c_init)
    (hnopp : ∀ i j : Fin q, i ≠ j → ¬ (pencilOf T hq (transCoeff (moveMat L_min) c_init)
      (minOrbitPropVal T hq diag E_exp c_init) i j).Nonzero)
    (hps : ∃ (i : Fin q) (s : Fin (m - 2 * q)),
      PairedSpareNonzero T hq (transCoeff (moveMat L_min) c_init)
        (minOrbitPropVal T hq diag E_exp c_init) i s) :
    HasLinearTauWitness ht T hq hq_pos diag E_exp c_init needK := by
  set a := minOrbitPropVal T hq diag E_exp c_init
  set c := transCoeff (moveMat L_min) c_init
  have hdiv_c : PropDivisible T hq c a := hmin ▸ propDivisible_propVal T hq c
  -- Prioritize `i = 0` if available; otherwise `NoTwoBlockTouching` holds at block `0`.
  have hpick : ∃ (i : Fin q) (s : Fin (m - 2 * q)),
      PairedSpareNonzero T hq c a i s ∧
      (i ≠ ⟨0, hq_pos⟩ → NoTwoBlockTouching T hq c a ⟨0, hq_pos⟩) := by
    by_cases h0 : ∃ s : Fin (m - 2 * q), PairedSpareNonzero T hq c a ⟨0, hq_pos⟩ s
    · obtain ⟨s, hs⟩ := h0
      exact ⟨⟨0, hq_pos⟩, s, hs, fun h => absurd rfl h⟩
    · push Not at h0
      obtain ⟨i, s, his⟩ := hps
      refine ⟨i, s, his, fun _ => ⟨fun j hj => hnopp _ _ hj.symm, fun s' => ?_⟩⟩
      have h := h0 s'; unfold PairedSpareNonzero at h; push Not at h; exact h
  obtain ⟨i, s, his, hno0_of_ne⟩ := hpick
  -- Extract the 5 normalized coefficients of `(i, s)` and establish `contentR T < t`.
  let α₁ : ZMod p := norm2Coeff T a (d2Coeff c (pairU hq i) (spareIdx hq s) (spareIdx hq s))
  let α₂ : ZMod p := norm2Coeff T a (d2Coeff c (pairV hq i) (spareIdx hq s) (spareIdx hq s))
  let β₀ : ZMod p := norm2Coeff T a (d2Coeff c (spareIdx hq s) (pairU hq i) (pairU hq i))
  let β₁ : ZMod p := norm2Coeff T a (d2Mix hq c (spareIdx hq s) i)
  let β₂ : ZMod p := norm2Coeff T a (d2Coeff c (spareIdx hq s) (pairV hq i) (pairV hq i))
  have hca : contentR T ≤ a := by
    by_contra hlt_c
    have h0 : α₁ = 0 ∧ α₂ = 0 ∧ β₀ = 0 ∧ β₁ = 0 ∧ β₂ = 0 := by
      dsimp only [α₁, α₂, β₀, β₁, β₂]; unfold norm2Coeff; simp [hlt_c]
    rcases his with h | h | h | h | h
    · exact h h0.1
    · exact h h0.2.1
    · exact h h0.2.2.1
    · exact h h0.2.2.2.1
    · exact h h0.2.2.2.2
  have hc : contentR T < t := by omega
  obtain ⟨x₀, y₀, hxy₀⟩ := exists_r0Map_ne_zero T hc
  obtain ⟨u₀, hu_ne, hu_kill⟩ := exists_r0Map_kill_rev T hself hc ⟨x₀, hxy₀⟩
  let evA (u₁ u₂ : ZMod p) : ZMod p := u₁ * α₁ + u₂ * α₂
  let evB (u₁ u₂ : ZMod p) : ZMod p := β₀ * u₁ ^ 2 + β₁ * (u₁ * u₂) + β₂ * u₂ ^ 2
  -- Helper: given `SL₂` rotation `[[l₁, w₁], [l₂, w₂]]` on pair `i` with `evB w₁ w₂ = 0`,
  -- partner shift on `i` with `z₀ := fun r => if r = s then Zs else 1` has `partnerP3 ≡ 0`!
  have hpartner_rot : ∀ (l₁ w₁ l₂ w₂ : ZMod p) (hdet : l₁ * w₂ - w₁ * l₂ = 1),
      evB w₁ w₂ = 0 → ∀ (Xi Zs : V),
      evA w₁ w₂ * r0Map T Xi Zs +
        (evB (l₁ + w₁) (l₂ + w₂) - evB l₁ l₂ - evB w₁ w₂) * r0Map T Zs Xi ≠ 0 →
      (i = ⟨0, hq_pos⟩ → Xi ∉ kerLast ht T) →
      HasLinearTauWitness ht T hq hq_pos diag E_exp c_init needK := by
    intro l₁ w₁ l₂ w₂ hdet hBw0 Xi Zs hslope hXiK
    obtain ⟨L_rot, hbd_rot, hblk_i, hblk_ne⟩ := exists_sl2Move_pair_blockDiag (hq := hq)
      (diag := diag) (E_exp := E_exp) i l₁ w₁ l₂ w₂ hdet
    let L_next := L_min ++ L_rot
    let c_rot := transCoeff (moveMat L_rot) c
    have hc_rot_orb : c_rot = transCoeff (moveMat L_next) c_init := by
      dsimp only [c_rot, c, L_next]; rw [moveMat_append, transCoeff_mul]
    have hge_rot : a ≤ propVal T hq c_rot := by
      rw [hc_rot_orb]; exact minOrbitPropVal_le T hq diag E_exp c_init _
    have hdiv_rot : PropDivisible T hq c_rot a :=
      propDivisible_mono hge_rot (propDivisible_propVal T hq c_rot)
    let z₀ : Fin (m - 2 * q) → V := fun r => if r = s then Zs else 1
    -- `partnerP3 c_rot i z₀ ≡ 0` (no paired-paired, `z₀ r = 1` for `r ≠ s`, and `evB w₁ w₂ = 0`!).
    have hP3_zero : ∀ X : Fin q → V, partnerP3 T hq c_rot a i z₀ X = 0 := fun X => by
      unfold partnerP3
      have h1 : (∑ k : Fin q, if k ≠ i then
          norm2Coeff T a (d2Coeff c_rot (pairU hq k) (pairV hq i) (pairV hq i)) *
            r0Map T (X k) (X i) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : k ≠ i
        · rw [ite_eq_left hk]
          let l₁' : Fin q → ℤ := fun m' => if m' = k then 1 else 0
          let l₂' : Fin q → ℤ := fun m' => if m' = i then 1 else 0
          let Xv : Fin q → V := fun m' => if m' = k then u₀ else if m' = i then y₀ else 1
          have hL := c0Eval_propVec_two_pairs ht hself hjac hnontriv hlt hdiv_rot hk u₀ y₀ l₁' l₂'
          have hR := c0Eval_blockDiag_propVec T hself hjac hbd_rot c a Xv l₁' l₂' (fun _ => 1)
          have hP0 := hnopp k i hk
          rw [c0Eval_propVec_two_pairs ht hself hjac hnontriv hlt hdiv_c hk u₀ y₀,
            Pencil.evalA_eq_zero_of_not_nonzero hP0, Pencil.evalB_eq_zero_of_not_nonzero hP0,
            zero_mul, zero_mul, add_zero] at hR
          have heq := hL.symm.trans hR
          rw [hu_kill, mul_zero, add_zero] at heq
          have hL_c : (pencilOf T hq c_rot a k i).evalA (l₁' k : ZMod p) (l₂' k : ZMod p)
              (l₁' i : ZMod p) (l₂' i : ZMod p) =
              norm2Coeff T a (d2Coeff c_rot (pairU hq k) (pairV hq i) (pairV hq i)) := by
            unfold Pencil.evalA pencilOf; simp [l₁', l₂', hk, hk.symm]
          rw [hL_c] at heq
          rw [(mul_eq_zero.mp heq).resolve_right hu_ne, zero_mul]
        · rw [ite_eq_right hk]
      have h2 : (∑ r : Fin (m - 2 * q),
          norm2Coeff T a (d2Coeff c_rot (spareIdx hq r) (pairV hq i) (pairV hq i)) *
            r0Map T (z₀ r) (X i)) = 0 := by
        rw [Finset.sum_eq_single s]
        · let l₁' : Fin q → ℤ := fun _ => 0
          let l₂' : Fin q → ℤ := fun k => if k = i then 1 else 0
          let Xv : Fin q → V := fun k => if k = i then y₀ else 1
          let zv : Fin (m - 2 * q) → V := fun r => if r = s then u₀ else 1
          have hL := c0Eval_propVec_pair_spare ht hself hjac hnontriv hlt hdiv_rot i s y₀ u₀ l₁' l₂'
          have hR := c0Eval_blockDiag_propVec T hself hjac hbd_rot c a Xv l₁' l₂' zv
          rw [c0Eval_propVec_pair_spare ht hself hjac hnontriv hlt hdiv_c i s y₀ u₀] at hR
          have heq := hL.symm.trans hR
          rw [hu_kill, mul_zero, mul_zero, zero_add, zero_add] at heq
          have h1i : ((moveMat L_rot (pairU hq i) (pairU hq i) * l₁' i +
              moveMat L_rot (pairU hq i) (pairV hq i) * l₂' i : ℤ) : ZMod p) = w₁ := by
            push_cast; simp [l₁', l₂', hblk_i.1, hblk_i.2.1]
          have h2i : ((moveMat L_rot (pairV hq i) (pairU hq i) * l₁' i +
              moveMat L_rot (pairV hq i) (pairV hq i) * l₂' i : ℤ) : ZMod p) = w₂ := by
            push_cast; simp [l₁', l₂', hblk_i.2.2.1, hblk_i.2.2.2]
          have hLc : quadBlk T hq c_rot a (spareIdx hq s) i (l₁' i : ZMod p) (l₂' i : ZMod p) =
              norm2Coeff T a (d2Coeff c_rot (spareIdx hq s) (pairV hq i) (pairV hq i)) := by
            unfold quadBlk; simp [l₁', l₂']
          have hRc : quadBlk T hq c a (spareIdx hq s) i w₁ w₂ = evB w₁ w₂ := rfl
          rw [hLc, h1i, h2i, hRc, hBw0, zero_mul] at heq
          rw [(mul_eq_zero.mp heq).resolve_right hu_ne, zero_mul]
        · intro r _ hr; simp [z₀, hr, r0Map_one_left]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, h2, add_zero]
    -- Evaluate `partnerP2` at `X_base := fun k => if k = i then Xi else 1`.
    let X_base : Fin q → V := fun k => if k = i then Xi else 1
    have hP2_base : partnerP2 T hq c_rot a i z₀ X_base =
        evA w₁ w₂ * r0Map T Xi Zs +
          (evB (l₁ + w₁) (l₂ + w₂) - evB l₁ l₂ - evB w₁ w₂) * r0Map T Zs Xi := by
      have hq2 : ∀ τ : ℤ,
          c0Eval T hq c_rot a (fun r => basePropVec hq X_base z₀ r *
              partnerStepVec hq i X_base r ^ τ) =
            (evA l₁ l₂ * r0Map T Xi Zs + evB l₁ l₂ * r0Map T Zs Xi) +
            (evA w₁ w₂ * r0Map T Xi Zs +
              (evB (l₁ + w₁) (l₂ + w₂) - evB l₁ l₂ - evB w₁ w₂) * r0Map T Zs Xi) * (τ : ZMod p) +
            0 * (τ : ZMod p) ^ 2 := fun τ => by
        rw [basePropVec_mul_partnerStep,
          c0Eval_blockDiag_propVec T hself hjac hbd_rot c a X_base _ _ z₀,
          c0Eval_propVec_pair_spare ht hself hjac hnontriv hlt hdiv_c i s Xi Zs]
        have h1i : ((moveMat L_rot (pairU hq i) (pairU hq i) * 1 +
            moveMat L_rot (pairU hq i) (pairV hq i) * (if i = i then τ else 0) : ℤ) : ZMod p) =
            l₁ + w₁ * (τ : ZMod p) := by
          push_cast; simp [hblk_i.1, hblk_i.2.1]
        have h2i : ((moveMat L_rot (pairV hq i) (pairU hq i) * 1 +
            moveMat L_rot (pairV hq i) (pairV hq i) * (if i = i then τ else 0) : ℤ) : ZMod p) =
            l₂ + w₂ * (τ : ZMod p) := by
          push_cast; simp [hblk_i.2.2.1, hblk_i.2.2.2]
        rw [h1i, h2i]
        have hA_exp : ((l₁ + w₁ * (τ : ZMod p)) * α₁ + (l₂ + w₂ * (τ : ZMod p)) * α₂) =
            evA l₁ l₂ + evA w₁ w₂ * (τ : ZMod p) := by dsimp only [evA]; ring
        have hB_exp : quadBlk T hq c a (spareIdx hq s) i (l₁ + w₁ * (τ : ZMod p))
            (l₂ + w₂ * (τ : ZMod p)) =
            evB l₁ l₂ + (evB (l₁ + w₁) (l₂ + w₂) - evB l₁ l₂ - evB w₁ w₂) * (τ : ZMod p) +
              evB w₁ w₂ * (τ : ZMod p) ^ 2 := by
          unfold quadBlk; dsimp only [evB, β₀, β₁, β₂]; ring
        change (((l₁ + w₁ * (τ : ZMod p)) * α₁ + (l₂ + w₂ * (τ : ZMod p)) * α₂) * r0Map T Xi Zs +
          quadBlk T hq c a (spareIdx hq s) i _ _ * r0Map T Zs Xi) = _
        rw [hA_exp, hB_exp, hBw0]; ring
      exact eq_linear_of_quad_eval
        (fun τ => c0Eval_partner_shift_decomp ht hself hjac hnontriv hlt hdiv_rot i z₀ X_base τ)
        hq2 (hP3_zero X_base)
    have hP2_ne : partnerP2 T hq c_rot a i z₀ X_base ≠ 0 := by rw [hP2_base]; exact hslope
    have hval_rot : propVal T hq c_rot = a := by
      rw [hc_rot_orb]
      exact propVal_eq_min_of_P2_ne ht hself hjac hnontriv hlt L_next
        (fun τ r => basePropVec hq X_base z₀ r * partnerStepVec hq i X_base r ^ τ)
        (fun τ => by
          rw [← hc_rot_orb, c0Eval_partner_shift_decomp ht hself hjac hnontriv hlt hdiv_rot i z₀
            X_base τ, hP3_zero X_base, zero_mul, add_zero])
        hP2_ne
    by_cases hi0 : i = ⟨0, hq_pos⟩
    · exact hasLinearTauWitness_of_partner ht hself hjac hnontriv hq_pos hlt L_next i z₀ X_base
        (by rw [← hc_rot_orb]; exact hval_rot) (by rw [← hc_rot_orb]; exact hP3_zero)
        (by rw [← hc_rot_orb]; exact hP2_ne)
        (fun _ => by dsimp only [X_base]; rw [ite_eq_left hi0.symm]; exact hXiK hi0)
    · have hno0_rot := noTwoBlockTouching_of_blockDiag ht hself hjac hnontriv hlt hdiv_c hbd_rot
        hdiv_rot (hno0_of_ne hi0)
      exact fallback_partner_avoid_K ht hself hjac hnontriv hq_pos hlt L_next
        (by rw [← hc_rot_orb]; exact hval_rot) (by rw [← hc_rot_orb]; exact hno0_rot)
        i hi0 z₀ X_base (by rw [← hc_rot_orb]; exact hP3_zero)
        (by rw [← hc_rot_orb]; exact hP2_ne) (by simp [X_base, Ne.symm hi0])
  -- Helper: given `SL₂` rotation with first column `(u₁, u₂)` on pair `i`, spare shift on `s`
  -- with `z₀ = 1` and `(Xi, w₀)` where `evA u₁ u₂ * R₀(Xi, w₀) = 0` and
  -- `evB u₁ u₂ * R₀(w₀, Xi) ≠ 0`.
  have hspare_rot : ∀ (u₁ u₂ : ZMod p) (hu : u₁ ≠ 0 ∨ u₂ ≠ 0) (Xi w₀ : V),
      evA u₁ u₂ * r0Map T Xi w₀ = 0 → evB u₁ u₂ * r0Map T w₀ Xi ≠ 0 →
      (i = ⟨0, hq_pos⟩ → Xi ∉ kerLast ht T) →
      HasLinearTauWitness ht T hq hq_pos diag E_exp c_init needK := by
    intro u₁ u₂ hu Xi w₀ hP3_0 hslope hXiK
    obtain ⟨v₁, v₂, hdet⟩ := exists_complete_sl2 u₁ u₂ hu
    obtain ⟨L_rot, hbd_rot, hblk_i, _⟩ := exists_sl2Move_pair_blockDiag (hq := hq)
      (diag := diag) (E_exp := E_exp) i u₁ v₁ u₂ v₂ hdet
    let L_next := L_min ++ L_rot
    let c_rot := transCoeff (moveMat L_rot) c
    have hc_rot_orb : c_rot = transCoeff (moveMat L_next) c_init := by
      dsimp only [c_rot, c, L_next]; rw [moveMat_append, transCoeff_mul]
    have hge_rot : a ≤ propVal T hq c_rot := by
      rw [hc_rot_orb]; exact minOrbitPropVal_le T hq diag E_exp c_init _
    have hdiv_rot : PropDivisible T hq c_rot a :=
      propDivisible_mono hge_rot (propDivisible_propVal T hq c_rot)
    let X_base : Fin q → V := fun k => if k = i then Xi else 1
    -- Identify `norm2Coeff c_rot (pairU i, spareIdx s)` as `evA u₁ u₂` so `spareP3 X_base = 0`!
    have hcoeffA : norm2Coeff T a (d2Coeff c_rot (pairU hq i) (spareIdx hq s) (spareIdx hq s)) =
        evA u₁ u₂ := by
      let l₁' : Fin q → ℤ := fun k => if k = i then 1 else 0
      let l₂' : Fin q → ℤ := fun _ => 0
      let Xv : Fin q → V := fun k => if k = i then u₀ else 1
      let zv : Fin (m - 2 * q) → V := fun r => if r = s then y₀ else 1
      have hL := c0Eval_propVec_pair_spare ht hself hjac hnontriv hlt hdiv_rot i s u₀ y₀ l₁' l₂'
      have hR := c0Eval_blockDiag_propVec T hself hjac hbd_rot c a Xv l₁' l₂' zv
      rw [c0Eval_propVec_pair_spare ht hself hjac hnontriv hlt hdiv_c i s u₀ y₀] at hR
      have heq := hL.symm.trans hR
      have h1i : ((moveMat L_rot (pairU hq i) (pairU hq i) * l₁' i +
          moveMat L_rot (pairU hq i) (pairV hq i) * l₂' i : ℤ) : ZMod p) = u₁ := by
        push_cast; simp [l₁', l₂', hblk_i.1]
      have h2i : ((moveMat L_rot (pairV hq i) (pairU hq i) * l₁' i +
          moveMat L_rot (pairV hq i) (pairV hq i) * l₂' i : ℤ) : ZMod p) = u₂ := by
        push_cast; simp [l₁', l₂', hblk_i.2.2.1]
      rw [h1i, h2i, hu_kill, mul_zero, mul_zero, add_zero, add_zero] at heq
      have hL_s : ((l₁' i : ZMod p) *
            norm2Coeff T a (d2Coeff c_rot (pairU hq i) (spareIdx hq s) (spareIdx hq s)) +
          (l₂' i : ZMod p) *
            norm2Coeff T a (d2Coeff c_rot (pairV hq i) (spareIdx hq s) (spareIdx hq s))) =
          norm2Coeff T a (d2Coeff c_rot (pairU hq i) (spareIdx hq s) (spareIdx hq s)) := by
        simp [l₁', l₂']
      rw [hL_s] at heq
      exact mul_right_cancel₀ hu_ne heq
    have hP3_base : spareP3 T hq c_rot a s w₀ (fun _ => 1) X_base = 0 := by
      unfold spareP3
      have h2 : (∑ r : Fin (m - 2 * q), if r ≠ s then
          norm2Coeff T a (d2Coeff c_rot (spareIdx hq r) (spareIdx hq s) (spareIdx hq s)) *
            r0Map T 1 w₀ else 0) = 0 :=
        Finset.sum_eq_zero fun r _ => by split_ifs <;> simp [r0Map_one_left]
      rw [h2, add_zero, Finset.sum_eq_single i]
      · simp [X_base, hcoeffA, hP3_0]
      · intro k _ hk; simp [X_base, hk, r0Map_one_left]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hP2_base : spareP2 T hq c_rot a s w₀ (fun _ => 1) X_base = evB u₁ u₂ * r0Map T w₀ Xi := by
      have hq2 : ∀ τ : ℤ,
          c0Eval T hq c_rot a (fun r => basePropVec hq X_base (fun _ => 1) r *
              spareStepVec hq s w₀ r ^ τ) =
            0 + (evB u₁ u₂ * r0Map T w₀ Xi) * (τ : ZMod p) + 0 * (τ : ZMod p) ^ 2 := fun τ => by
        rw [basePropVec_mul_spareStep hq s w₀ X_base (fun _ => 1) rfl,
          c0Eval_blockDiag_propVec T hself hjac hbd_rot c a X_base _ _ _,
          c0Eval_propVec_pair_spare ht hself hjac hnontriv hlt hdiv_c i s Xi (w₀ ^ τ)]
        have h1i : ((moveMat L_rot (pairU hq i) (pairU hq i) * 1 +
            moveMat L_rot (pairU hq i) (pairV hq i) * 0 : ℤ) : ZMod p) = u₁ := by
          push_cast; simp [hblk_i.1]
        have h2i : ((moveMat L_rot (pairV hq i) (pairU hq i) * 1 +
            moveMat L_rot (pairV hq i) (pairV hq i) * 0 : ℤ) : ZMod p) = u₂ := by
          push_cast; simp [hblk_i.2.2.1]
        rw [h1i, h2i, r0Map_zpow_right T hc, r0Map_zpow_left T hc]
        have hA0 : evA u₁ u₂ * ((τ : ZMod p) ^ 2 * r0Map T Xi w₀) = 0 := by
          calc evA u₁ u₂ * ((τ : ZMod p) ^ 2 * r0Map T Xi w₀)
              = (τ : ZMod p) ^ 2 * (evA u₁ u₂ * r0Map T Xi w₀) := by ring
            _ = 0 := by rw [hP3_0, mul_zero]
        change evA u₁ u₂ * ((τ : ZMod p) ^ 2 * r0Map T Xi w₀) +
          evB u₁ u₂ * ((τ : ZMod p) * r0Map T w₀ Xi) = _
        rw [hA0]; ring
      exact eq_linear_of_quad_eval
        (fun τ => c0Eval_spare_shift_decomp ht hself hjac hnontriv hlt hdiv_rot s w₀ (fun _ => 1)
          rfl X_base τ)
        hq2 hP3_base
    have hP2_ne : spareP2 T hq c_rot a s w₀ (fun _ => 1) X_base ≠ 0 := by
      rw [hP2_base]; exact hslope
    have hval_rot : propVal T hq c_rot = a := by
      rw [hc_rot_orb]
      exact propVal_eq_min_of_P2_ne ht hself hjac hnontriv hlt L_next
        (fun τ r => basePropVec hq X_base (fun _ => 1) r * spareStepVec hq s w₀ r ^ τ)
        (fun τ => by
          rw [← hc_rot_orb, c0Eval_spare_shift_decomp ht hself hjac hnontriv hlt hdiv_rot s w₀
            (fun _ => 1) rfl X_base τ, hP3_base, zero_mul, add_zero])
        hP2_ne
    by_cases hi0 : i = ⟨0, hq_pos⟩
    · exact hasLinearTauWitness_of_spare ht hself hjac hnontriv hq_pos hlt L_next s w₀
        (fun _ => 1) rfl X_base (by rw [← hc_rot_orb]; exact hval_rot)
        (by rw [← hc_rot_orb]; exact hP3_base) (by rw [← hc_rot_orb]; exact hP2_ne)
        (fun _ => by dsimp only [X_base]; rw [ite_eq_left hi0.symm]; exact hXiK hi0)
    · have hno0_rot := noTwoBlockTouching_of_blockDiag ht hself hjac hnontriv hlt hdiv_c hbd_rot
        hdiv_rot (hno0_of_ne hi0)
      exact fallback_spare_avoid_K ht hself hjac hnontriv hq_pos hlt L_next
        (by rw [← hc_rot_orb]; exact hval_rot) (by rw [← hc_rot_orb]; exact hno0_rot)
        s w₀ (fun _ => 1) rfl X_base (by rw [← hc_rot_orb]; exact hP3_base)
        (by rw [← hc_rot_orb]; exact hP2_ne)
  -- Dispatch the 4 subcases `(2a)-(2d)` on `(evA, evB)`!
  by_cases hB0 : β₀ = 0 ∧ β₁ = 0 ∧ β₂ = 0
  · -- Subcase 2a: `B ≡ 0`, `A ≠ 0`.
    have hAnz : α₁ ≠ 0 ∨ α₂ ≠ 0 := by
      rcases his with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd hB0.1 h
      · exact absurd hB0.2.1 h
      · exact absurd hB0.2.2 h
    obtain ⟨w₁, w₂, hw_nz, hAw⟩ : ∃ w₁ w₂ : ZMod p, (w₁ ≠ 0 ∨ w₂ ≠ 0) ∧ evA w₁ w₂ ≠ 0 := by
      rcases hAnz with h | h
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp [evA, h]⟩
      · exact ⟨0, 1, Or.inr one_ne_zero, by simp [evA, h]⟩
    obtain ⟨l₂, l₁, hdet⟩ := exists_complete_sl2 w₂ w₁ hw_nz.symm
    obtain ⟨Xi, Zs, hXiK, hR⟩ := exists_X_avoid_K_of_twoBlock ht T hself hjac hnontriv hc
      (α := evA w₁ w₂) (β := 0) (Or.inl hAw)
    exact hpartner_rot l₁ w₁ l₂ w₂ (by linear_combination hdet) (by simp [evB, hB0]) Xi Zs
      (by simp [evB, hB0]; simpa using hR) (fun _ => hXiK)
  · -- `B ≠ 0`.
    by_cases h2b : ∃ u₁ u₂ : ZMod p, (u₁ ≠ 0 ∨ u₂ ≠ 0) ∧ evA u₁ u₂ = 0 ∧ evB u₁ u₂ ≠ 0
    · -- Subcase 2b: `∃ u ≠ 0, A(u) = 0 ∧ B(u) ≠ 0`.
      obtain ⟨u₁, u₂, hu, hAu, hBu⟩ := h2b
      obtain ⟨w₀, Xi, hXiK, hR⟩ := exists_not_mem_kerLast_r0Map_ne ht T hself hjac hnontriv hc
      exact hspare_rot u₁ u₂ hu Xi w₀ (by rw [hAu, zero_mul]) (mul_ne_zero hBu hR) (fun _ => hXiK)
    · push Not at h2b
      -- Every nonzero root of `A` kills `B`; hence `A ≠ 0` (else `B ≡ 0`).
      have hAnz : α₁ ≠ 0 ∨ α₂ ≠ 0 := by
        by_contra h0; push Not at h0
        have hall : ∀ u₁ u₂ : ZMod p, evB u₁ u₂ = 0 := fun u₁ u₂ => by
          by_cases hu : u₁ ≠ 0 ∨ u₂ ≠ 0
          · exact h2b u₁ u₂ hu (by simp [evA, h0.1, h0.2])
          · push Not at hu; simp [evB, hu.1, hu.2]
        exact hB0 ((Pencil.eval_quad_eq_zero_iff β₀ β₁ β₂).mp hall)
      let w₁ : ZMod p := α₂
      let w₂ : ZMod p := -α₁
      have hw_nz : w₁ ≠ 0 ∨ w₂ ≠ 0 := by
        rcases hAnz with h | h
        · exact Or.inr (neg_ne_zero.mpr h)
        · exact Or.inl h
      have hAw0 : evA w₁ w₂ = 0 := by dsimp only [evA, w₁, w₂]; ring
      have hBw0 : evB w₁ w₂ = 0 := h2b w₁ w₂ hw_nz hAw0
      obtain ⟨l₂, l₁, hdet⟩ := exists_complete_sl2 w₂ w₁ hw_nz.symm
      have hdet' : l₁ * w₂ - w₁ * l₂ = 1 := by linear_combination hdet
      by_cases hpol : evB (l₁ + w₁) (l₂ + w₂) - evB l₁ l₂ - evB w₁ w₂ ≠ 0
      · -- Subcase 2c: `w` is a simple root of `B`!
        obtain ⟨Zs, Xi, hXiK, hR⟩ := exists_not_mem_kerLast_r0Map_ne ht T hself hjac hnontriv hc
        exact hpartner_rot l₁ w₁ l₂ w₂ hdet' hBw0 Xi Zs
          (by rw [hAw0, zero_mul, zero_add]; exact mul_ne_zero hpol hR) (fun _ => hXiK)
      · -- Subcase 2d: `B` is a nonzero scalar multiple of `A²`, so `evB l₁ l₂ ≠ 0`!
        push Not at hpol
        have hBl_ne : evB l₁ l₂ ≠ 0 := by
          intro hBl0
          have hpol_eq :
              2 * β₀ * (l₁ * w₁) + β₁ * (l₁ * w₂ + l₂ * w₁) + 2 * β₂ * (l₂ * w₂) = 0 := by
            have : evB (l₁ + w₁) (l₂ + w₂) - evB l₁ l₂ - evB w₁ w₂ =
                2 * β₀ * (l₁ * w₁) + β₁ * (l₁ * w₂ + l₂ * w₁) + 2 * β₂ * (l₂ * w₂) := by
              dsimp only [evB]; ring
            linear_combination -this + hpol
          have hall := binary_quad_root_or_square β₀ β₁ β₂ l₁ l₂ w₁ w₂ hdet' hBw0 hpol_eq
          have hall0 : ∀ u₁ u₂, β₀ * u₁ ^ 2 + β₁ * (u₁ * u₂) + β₂ * u₂ ^ 2 = 0 := fun u₁ u₂ => by
            rw [hall u₁ u₂, show β₀ * l₁ ^ 2 + β₁ * (l₁ * l₂) + β₂ * l₂ ^ 2 = evB l₁ l₂ from rfl,
              hBl0, zero_mul]
          exact hB0 ((Pencil.eval_quad_eq_zero_iff β₀ β₁ β₂).mp hall0)
        have hl_nz : l₁ ≠ 0 ∨ l₂ ≠ 0 := by
          by_contra h0; push Not at h0
          rw [h0.1, h0.2] at hdet'; simp at hdet'
        obtain ⟨w_init, Xi, hXiK, hR_init⟩ :=
          exists_not_mem_kerLast_r0Map_ne ht T hself hjac hnontriv hc
        obtain ⟨w₀, hw₀_ne, hw₀_kill⟩ := exists_r0Map_kill_rev T hself hc ⟨w_init, hR_init⟩
        exact hspare_rot l₁ l₂ hl_nz Xi w₀ (by rw [hw₀_kill, mul_zero])
          (mul_ne_zero hBl_ne hw₀_ne) (fun _ => hXiK)

/-- **Case 3 (no 2-block component involves any paired block; some spare-spare component is
nonzero).** -/
private theorem case3_spare_spare [Fact p.Prime] [Finite V] (ht : 1 ≤ t)
    {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0) {hq : 2 * q ≤ m} (hq_pos : 0 < q)
    {diag : Fin q → ℤ} {E_exp : ℤ} {c_init : Fin m → Fin m → Fin m → ℤ} {needK : Bool}
    (hlt : minOrbitPropVal T hq diag E_exp c_init < t)
    (L_min : List (SympStep hq diag E_exp))
    (hmin : propVal T hq (transCoeff (moveMat L_min) c_init) =
      minOrbitPropVal T hq diag E_exp c_init)
    (hno_pair : ∀ i : Fin q, NoTwoBlockTouching T hq (transCoeff (moveMat L_min) c_init)
      (minOrbitPropVal T hq diag E_exp c_init) i)
    (hss : ∃ r s : Fin (m - 2 * q), r ≠ s ∧
      norm2Coeff T (minOrbitPropVal T hq diag E_exp c_init)
        (d2Coeff (transCoeff (moveMat L_min) c_init)
          (spareIdx hq r) (spareIdx hq s) (spareIdx hq s)) ≠ 0) :
    HasLinearTauWitness ht T hq hq_pos diag E_exp c_init needK := by
  set a := minOrbitPropVal T hq diag E_exp c_init
  set c := transCoeff (moveMat L_min) c_init
  have hdiv_c : PropDivisible T hq c a := hmin ▸ propDivisible_propVal T hq c
  obtain ⟨r, s, hrs, hα⟩ := hss
  have hca : contentR T ≤ a := by
    by_contra hlt_c; apply hα; unfold norm2Coeff; rw [ite_eq_right hlt_c]
  have hc : contentR T < t := by omega
  obtain ⟨x₀, y₀, hxy₀⟩ := exists_r0Map_ne_zero T hc
  obtain ⟨w₀, hw₀_ne, hw₀_kill⟩ := exists_r0Map_kill_rev T hself hc ⟨x₀, hxy₀⟩
  let z₀ : Fin (m - 2 * q) → V := fun s' => if s' = s then y₀ else 1
  have hz₀_r : z₀ r = 1 := by simp [z₀, hrs]
  let X_base : Fin q → V := fun _ => 1
  have hP3_base : spareP3 T hq c a r w₀ z₀ X_base = 0 := by
    unfold spareP3
    have h1 : (∑ i : Fin q,
        norm2Coeff T a (d2Coeff c (pairU hq i) (spareIdx hq r) (spareIdx hq r)) *
          r0Map T (X_base i) w₀) = 0 :=
      Finset.sum_eq_zero fun _ _ => by simp [X_base, r0Map_one_left]
    have h2 : (∑ s' : Fin (m - 2 * q), if s' ≠ r then
        norm2Coeff T a (d2Coeff c (spareIdx hq s') (spareIdx hq r) (spareIdx hq r)) *
          r0Map T (z₀ s') w₀ else 0) = 0 :=
      Finset.sum_eq_zero fun s' _ => by
        by_cases hs' : s' = s
        · subst hs'; simp [z₀, hw₀_kill]
        · simp [z₀, hs', r0Map_one_left]
    rw [h1, h2, add_zero]
  have hP2_base : spareP2 T hq c a r w₀ z₀ X_base ≠ 0 := by
    unfold spareP2
    have h1 : (∑ j : Fin q,
        norm2Coeff T a (d2Coeff c (spareIdx hq r) (pairU hq j) (pairU hq j)) *
          r0Map T w₀ (X_base j)) = 0 :=
      Finset.sum_eq_zero fun _ _ => by simp [X_base, r0Map_one_right]
    have h2 : (∑ s' : Fin (m - 2 * q), if r ≠ s' then
        norm2Coeff T a (d2Coeff c (spareIdx hq r) (spareIdx hq s') (spareIdx hq s')) *
          r0Map T w₀ (z₀ s') else 0) =
        norm2Coeff T a (d2Coeff c (spareIdx hq r) (spareIdx hq s) (spareIdx hq s)) *
          r0Map T w₀ y₀ := by
      rw [Finset.sum_eq_single s]
      · simp [z₀, hrs]
      · intro s' _ hs'; simp [z₀, hs', r0Map_one_right]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h3 : (∑ x : Fin m, ∑ y : Fin m, ∑ z' : Fin m,
        if blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z' then
          if x = spareIdx hq r then
            norm3Map T c a x y z' w₀ (basePropVec hq X_base z₀ y) (basePropVec hq X_base z₀ z')
          else if y = spareIdx hq r then
            norm3Map T c a x y z' (basePropVec hq X_base z₀ x) w₀ (basePropVec hq X_base z₀ z')
          else if z' = spareIdx hq r then
            norm3Map T c a x y z' (basePropVec hq X_base z₀ x) (basePropVec hq X_base z₀ y) w₀
          else 0
        else 0) = 0 := by
      have hb : ∀ l : Fin m, l ≠ spareIdx hq s → basePropVec hq X_base z₀ l = 1 := fun l hl => by
        unfold basePropVec propVec
        by_cases hlt_l : l.val < 2 * q
        · rw [dite_eq_left hlt_l]; split_ifs <;> simp [X_base]
        · rw [dite_eq_right hlt_l]
          have hsp : (⟨l.val - 2 * q, by omega⟩ : Fin (m - 2 * q)) ≠ s := fun h => hl (Fin.ext (by
            have := congrArg Fin.val h; dsimp [spareIdx] at this ⊢; omega))
          simp [z₀, hsp]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
        Finset.sum_eq_zero fun z' _ => ?_
      by_cases hord : blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z'
      · rw [ite_eq_left hord]
        have hne_xy : x ≠ y := fun h => ne_of_lt hord.1 (congrArg _ h)
        have hne_xz : x ≠ z' := fun h => ne_of_lt (lt_trans hord.1 hord.2) (congrArg _ h)
        have hne_yz : y ≠ z' := fun h => ne_of_lt hord.2 (congrArg _ h)
        by_cases hx : x = spareIdx hq r
        · rw [ite_eq_left hx]
          by_cases hy : y = spareIdx hq s
          · rw [hb z' (hy ▸ hne_yz.symm)]; unfold norm3Map
            rw [tAdd_one_right, tAdd_one_mid, mul_zero, mul_zero, add_zero, divP_zero]
          · rw [hb y hy]; unfold norm3Map
            rw [tAdd_one_mid, tAdd_one_left, mul_zero, mul_zero, add_zero, divP_zero]
        · by_cases hy : y = spareIdx hq r
          · rw [ite_eq_right hx, ite_eq_left hy]
            by_cases hxs : x = spareIdx hq s
            · rw [hb z' (hxs ▸ hne_xz.symm)]; unfold norm3Map
              rw [tAdd_one_right, tAdd_one_mid, mul_zero, mul_zero, add_zero, divP_zero]
            · rw [hb x hxs]; unfold norm3Map
              rw [tAdd_one_left, tAdd_one_right, mul_zero, mul_zero, add_zero, divP_zero]
          · by_cases hz : z' = spareIdx hq r
            · rw [ite_eq_right hx, ite_eq_right hy, ite_eq_left hz]
              by_cases hxs : x = spareIdx hq s
              · rw [hb y (hxs ▸ hne_xy.symm)]; unfold norm3Map
                rw [tAdd_one_mid, tAdd_one_left, mul_zero, mul_zero, add_zero, divP_zero]
              · rw [hb x hxs]; unfold norm3Map
                rw [tAdd_one_left, tAdd_one_right, mul_zero, mul_zero, add_zero, divP_zero]
            · rw [ite_eq_right hx, ite_eq_right hy, ite_eq_right hz]
      · rw [ite_eq_right hord]
    rw [h1, h2, h3, zero_add, add_zero]
    exact mul_ne_zero hα hw₀_ne
  exact fallback_spare_avoid_K ht hself hjac hnontriv hq_pos hlt L_min hmin
    (hno_pair ⟨0, hq_pos⟩) r w₀ z₀ hz₀_r X_base hP3_base hP2_base

/-- **Case 4 (no 2-block components at all; purely 3-block `C₀`).** -/
private theorem case4_pure_threeBlock [Fact p.Prime] (ht : 1 ≤ t)
    {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0) {hq : 2 * q ≤ m} (hq_pos : 0 < q)
    {diag : Fin q → ℤ} {E_exp : ℤ} {c_init : Fin m → Fin m → Fin m → ℤ} {needK : Bool}
    (hlt : minOrbitPropVal T hq diag E_exp c_init < t)
    (L_min : List (SympStep hq diag E_exp))
    (hmin : propVal T hq (transCoeff (moveMat L_min) c_init) =
      minOrbitPropVal T hq diag E_exp c_init)
    (hno_pair : ∀ i : Fin q, NoTwoBlockTouching T hq (transCoeff (moveMat L_min) c_init)
      (minOrbitPropVal T hq diag E_exp c_init) i)
    (hno_ss : ∀ r s : Fin (m - 2 * q), r ≠ s →
      norm2Coeff T (minOrbitPropVal T hq diag E_exp c_init)
        (d2Coeff (transCoeff (moveMat L_min) c_init)
          (spareIdx hq r) (spareIdx hq s) (spareIdx hq s)) = 0) :
    HasLinearTauWitness ht T hq hq_pos diag E_exp c_init needK := by
  set a := minOrbitPropVal T hq diag E_exp c_init
  set c := transCoeff (moveMat L_min) c_init
  have hdiv_c : PropDivisible T hq c a := hmin ▸ propDivisible_propVal T hq c
  have hnot_succ : ¬ PropDivisible T hq c (a + 1) := by
    rw [← hmin]; exact not_propDivisible_succ_propVal T hq c (hmin.symm ▸ hlt)
  -- Since all 2-block `norm2Coeff` vanish, both 2-block divisibility conditions hold at `a + 1`,
  -- forcing some 3-block `norm3Map` to be nonzero!
  have h3_ex : ∃ x y z' : Fin m, (blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z') ∧
      ∃ X₀ Y₀ Z₀ : V, norm3Map T c a x y z' X₀ Y₀ Z₀ ≠ 0 := by
    by_contra hall; push Not at hall
    apply hnot_succ
    refine ⟨fun r s hrs => ?_, fun r j hrj => ?_, fun x y z' h1 h2 X Y Z => ?_⟩
    · refine (norm2Coeff_eq_zero_iff hlt (hdiv_c.1 r s hrs)).mp ?_
      by_cases hr : r.val < 2 * q
      · let k : Fin q := ⟨r.val / 2, by omega⟩
        by_cases hs : s.val < 2 * q
        · let j : Fin q := ⟨s.val / 2, by omega⟩
          have hkj : k ≠ j := fun h => hrs (by
            unfold blockOf; rw [dite_eq_left hr, dite_eq_left hs]
            exact Fin.ext (by simpa [k, j] using congrArg Fin.val h))
          have hP0 := (hno_pair k).1 j hkj.symm
          unfold Pencil.Nonzero pencilOf at hP0; push Not at hP0
          by_cases hm1 : r.val % 2 = 0 <;> by_cases hm2 : s.val % 2 = 0
          · have hru : r = pairU hq k := Fin.ext (by dsimp [pairU, k]; omega)
            have hsu : s = pairU hq j := Fin.ext (by dsimp [pairU, j]; omega)
            rw [hru, hsu]; exact hP0.1
          · have hru : r = pairU hq k := Fin.ext (by dsimp [pairU, k]; omega)
            have hsv : s = pairV hq j := Fin.ext (by dsimp [pairV, j]; omega)
            rw [hru, hsv]; exact hP0.2.2.1
          · have hrv : r = pairV hq k := Fin.ext (by dsimp [pairV, k]; omega)
            have hsu : s = pairU hq j := Fin.ext (by dsimp [pairU, j]; omega)
            rw [hrv, hsu]; exact hP0.2.2.2.1
          · have hrv : r = pairV hq k := Fin.ext (by dsimp [pairV, k]; omega)
            have hsv : s = pairV hq j := Fin.ext (by dsimp [pairV, j]; omega)
            rw [hrv, hsv]; exact hP0.2.2.2.2.2.1
        · let sp : Fin (m - 2 * q) := ⟨s.val - 2 * q, by omega⟩
          have hsp : s = spareIdx hq sp := Fin.ext (by dsimp [spareIdx, sp]; omega)
          by_cases hm1 : r.val % 2 = 0
          · have hru : r = pairU hq k := Fin.ext (by dsimp [pairU, k]; omega)
            rw [hru, hsp]; exact ((hno_pair k).2 sp).1
          · have hrv : r = pairV hq k := Fin.ext (by dsimp [pairV, k]; omega)
            rw [hrv, hsp]; exact ((hno_pair k).2 sp).2.1
      · let sr : Fin (m - 2 * q) := ⟨r.val - 2 * q, by omega⟩
        have hsr : r = spareIdx hq sr := Fin.ext (by dsimp [spareIdx, sr]; omega)
        by_cases hs : s.val < 2 * q
        · let j : Fin q := ⟨s.val / 2, by omega⟩
          by_cases hm2 : s.val % 2 = 0
          · have hsu : s = pairU hq j := Fin.ext (by dsimp [pairU, j]; omega)
            rw [hsr, hsu]; exact ((hno_pair j).2 sr).2.2.1
          · have hsv : s = pairV hq j := Fin.ext (by dsimp [pairV, j]; omega)
            rw [hsr, hsv]; exact ((hno_pair j).2 sr).2.2.2.2
        · let ss : Fin (m - 2 * q) := ⟨s.val - 2 * q, by omega⟩
          have hss : s = spareIdx hq ss := Fin.ext (by dsimp [spareIdx, ss]; omega)
          have hne_s : sr ≠ ss := fun h => hrs (by rw [hsr, hss, h])
          rw [hsr, hss]; exact hno_ss sr ss hne_s
    · refine (norm2Coeff_eq_zero_iff hlt (hdiv_c.2.1 r j hrj)).mp ?_
      by_cases hr : r.val < 2 * q
      · let k : Fin q := ⟨r.val / 2, by omega⟩
        have hkj : k ≠ j := fun h => hrj (by
          unfold blockOf pairBlk; rw [dite_eq_left hr]
          exact Fin.ext (by simpa [k] using congrArg Fin.val h))
        have hP0 := (hno_pair k).1 j hkj.symm
        unfold Pencil.Nonzero pencilOf at hP0; push Not at hP0
        by_cases hm1 : r.val % 2 = 0
        · have hru : r = pairU hq k := Fin.ext (by dsimp [pairU, k]; omega)
          rw [hru]; exact hP0.2.1
        · have hrv : r = pairV hq k := Fin.ext (by dsimp [pairV, k]; omega)
          rw [hrv]; exact hP0.2.2.2.2.1
      · let sr : Fin (m - 2 * q) := ⟨r.val - 2 * q, by omega⟩
        have hsr : r = spareIdx hq sr := Fin.ext (by dsimp [spareIdx, sr]; omega)
        rw [hsr]; exact ((hno_pair j).2 sr).2.2.2.1
    · exact (divP_eq_zero_iff (hdiv_c.2.2 x y z' h1 h2 X Y Z)).mp (hall x y z' ⟨h1, h2⟩ X Y Z)
  -- Dispatch: (4a-0) 3-block touching block `0`; (4a-i) 3-block touching some paired block `i`;
  -- (4b) purely 3 spares!
  by_cases h0 : ∃ x y z' : Fin m, (blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z') ∧
      (blockOf hq x = pairBlk hq ⟨0, hq_pos⟩ ∨ blockOf hq y = pairBlk hq ⟨0, hq_pos⟩ ∨
        blockOf hq z' = pairBlk hq ⟨0, hq_pos⟩) ∧
      ∃ X₀ Y₀ Z₀ : V, norm3Map T c a x y z' X₀ Y₀ Z₀ ≠ 0
  · obtain ⟨x, y, z', hord, hmem, X₀, Y₀, Z₀, hne⟩ := h0
    obtain ⟨L_next, z₁, X_star, hval_n, hP3_n, hP2_n, hK_n⟩ :=
      exists_threeBlock_partner_witness ht hself hjac hnontriv hq_pos hlt L_min hmin
        ⟨0, hq_pos⟩ (hno_pair ⟨0, hq_pos⟩) x y z' hord hmem X₀ Y₀ Z₀ hne (fun h => absurd rfl h)
    exact hasLinearTauWitness_of_partner ht hself hjac hnontriv hq_pos hlt L_next
      ⟨0, hq_pos⟩ z₁ X_star hval_n hP3_n hP2_n (fun _ => hK_n)
  · push Not at h0
    by_cases hp : ∃ (i : Fin q) (x y z' : Fin m),
        (blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq z') ∧
        (blockOf hq x = pairBlk hq i ∨ blockOf hq y = pairBlk hq i ∨ blockOf hq z' = pairBlk hq i) ∧
        ∃ X₀ Y₀ Z₀ : V, norm3Map T c a x y z' X₀ Y₀ Z₀ ≠ 0
    · obtain ⟨i, x, y, z', hord, hmem, X₀, Y₀, Z₀, hne⟩ := hp
      obtain ⟨L_next, z₁, X_star, hval_n, hP3_n, hP2_n, hK_n⟩ :=
        exists_threeBlock_partner_witness ht hself hjac hnontriv hq_pos hlt L_min hmin
          i (hno_pair i) x y z' hord hmem X₀ Y₀ Z₀ hne
          (fun _ => ⟨hno_pair ⟨0, hq_pos⟩, fun a' b' d' h1 h2 hm => h0 a' b' d' ⟨h1, h2⟩ hm⟩)
      exact hasLinearTauWitness_of_partner ht hself hjac hnontriv hq_pos hlt L_next
        i z₁ X_star hval_n hP3_n hP2_n (fun _ => hK_n)
    · push Not at hp
      -- Subcase 4b: all three of `x, y, z'` are distinct spares `s₁, s₂, s₃`!
      obtain ⟨x, y, z', hord, X₀, Y₀, Z₀, hne⟩ := h3_ex
      have hsp_of : ∀ r : Fin m, (blockOf hq r = blockOf hq x ∨ blockOf hq r = blockOf hq y ∨
          blockOf hq r = blockOf hq z') → 2 * q ≤ r.val := fun r hr => by
        by_contra hlt_r
        push Not at hlt_r
        let k : Fin q := ⟨r.val / 2, by omega⟩
        have hblk : blockOf hq r = pairBlk hq k := by
          unfold blockOf pairBlk; rw [dite_eq_left hlt_r]
        exact hne (hp k x y z' hord (by rcases hr with h | h | h <;> simp [← h, hblk]) X₀ Y₀ Z₀)
      have hx_ge : 2 * q ≤ x.val := hsp_of x (Or.inl rfl)
      have hy_ge : 2 * q ≤ y.val := hsp_of y (Or.inr (Or.inl rfl))
      have hz_ge : 2 * q ≤ z'.val := hsp_of z' (Or.inr (Or.inr rfl))
      let s₁ : Fin (m - 2 * q) := ⟨x.val - 2 * q, by omega⟩
      let s₂ : Fin (m - 2 * q) := ⟨y.val - 2 * q, by omega⟩
      let s₃ : Fin (m - 2 * q) := ⟨z'.val - 2 * q, by omega⟩
      have hx_eq : x = spareIdx hq s₁ := Fin.ext (by dsimp [spareIdx, s₁]; omega)
      have hy_eq : y = spareIdx hq s₂ := Fin.ext (by dsimp [spareIdx, s₂]; omega)
      have hz_eq : z' = spareIdx hq s₃ := Fin.ext (by dsimp [spareIdx, s₃]; omega)
      have hs12 : s₁ ≠ s₂ := fun h => ne_of_lt hord.1 (by rw [hx_eq, hy_eq, h])
      have hs13 : s₁ ≠ s₃ := fun h => ne_of_lt (lt_trans hord.1 hord.2) (by rw [hx_eq, hz_eq, h])
      have hs23 : s₂ ≠ s₃ := fun h => ne_of_lt hord.2 (by rw [hy_eq, hz_eq, h])
      let z₀ : Fin (m - 2 * q) → V := fun s => if s = s₂ then Y₀ else if s = s₃ then Z₀ else 1
      have hz₀_1 : z₀ s₁ = 1 := by simp [z₀, hs12, hs13]
      have ⟨a₀, b₀, vK, hvK⟩ := hnontriv
      have hvK_not : vK ∉ kerLast ht T := fun h => hvK (mem_kerLast.mp h a₀ b₀)
      let X_star : Fin q → V := fun k => if k = ⟨0, hq_pos⟩ then vK else 1
      have hP3_0 : spareP3 T hq c a s₁ X₀ z₀ X_star = 0 := by
        unfold spareP3
        have h1 : (∑ i : Fin q,
            norm2Coeff T a (d2Coeff c (pairU hq i) (spareIdx hq s₁) (spareIdx hq s₁)) *
              r0Map T (X_star i) X₀) = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [((hno_pair i).2 s₁).1, zero_mul]
        have h2 : (∑ r : Fin (m - 2 * q), if r ≠ s₁ then
            norm2Coeff T a (d2Coeff c (spareIdx hq r) (spareIdx hq s₁) (spareIdx hq s₁)) *
              r0Map T (z₀ r) X₀ else 0) = 0 :=
          Finset.sum_eq_zero fun r _ => by
            by_cases hr : r ≠ s₁
            · rw [ite_eq_left hr, hno_ss r s₁ hr, zero_mul]
            · rw [ite_eq_right hr]
        rw [h1, h2, add_zero]
      have hP2_ne : spareP2 T hq c a s₁ X₀ z₀ X_star ≠ 0 := by
        unfold spareP2
        have h1 : (∑ j : Fin q,
            norm2Coeff T a (d2Coeff c (spareIdx hq s₁) (pairU hq j) (pairU hq j)) *
              r0Map T X₀ (X_star j)) = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [((hno_pair j).2 s₁).2.2.1, zero_mul]
        have h2 : (∑ s : Fin (m - 2 * q), if s₁ ≠ s then
            norm2Coeff T a (d2Coeff c (spareIdx hq s₁) (spareIdx hq s) (spareIdx hq s)) *
              r0Map T X₀ (z₀ s) else 0) = 0 :=
          Finset.sum_eq_zero fun s _ => by
            by_cases hs : s₁ ≠ s
            · rw [ite_eq_left hs, hno_ss s₁ s hs, zero_mul]
            · rw [ite_eq_right hs]
        have h3 : (∑ a' : Fin m, ∑ b' : Fin m, ∑ d' : Fin m,
            if blockOf hq a' < blockOf hq b' ∧ blockOf hq b' < blockOf hq d' then
              if a' = spareIdx hq s₁ then
                norm3Map T c a a' b' d' X₀ (basePropVec hq X_star z₀ b')
                  (basePropVec hq X_star z₀ d')
              else if b' = spareIdx hq s₁ then
                norm3Map T c a a' b' d' (basePropVec hq X_star z₀ a') X₀
                  (basePropVec hq X_star z₀ d')
              else if d' = spareIdx hq s₁ then
                norm3Map T c a a' b' d' (basePropVec hq X_star z₀ a')
                  (basePropVec hq X_star z₀ b') X₀
              else 0
            else 0) = norm3Map T c a x y z' X₀ Y₀ Z₀ := by
          rw [Finset.sum_eq_single x]
          · rw [Finset.sum_eq_single y]
            · rw [Finset.sum_eq_single z']
              · rw [ite_eq_left hord, ite_eq_left hx_eq]
                have hby : basePropVec hq X_star z₀ y = Y₀ := by
                  rw [hy_eq]; dsimp only [basePropVec]; rw [propVec_spareIdx]; simp [z₀]
                have hbz : basePropVec hq X_star z₀ z' = Z₀ := by
                  rw [hz_eq]; dsimp only [basePropVec]; rw [propVec_spareIdx]
                  simp [z₀, hs23.symm]
                rw [hby, hbz]
              · intro d' _ hd'
                by_cases hord' : blockOf hq x < blockOf hq y ∧ blockOf hq y < blockOf hq d'
                · rw [ite_eq_left hord', ite_eq_left hx_eq]
                  by_cases hd_p : d'.val < 2 * q
                  · let k : Fin q := ⟨d'.val / 2, by omega⟩
                    exact hp k x y d' hord'
                      (Or.inr (Or.inr (by unfold blockOf pairBlk; rw [dite_eq_left hd_p]))) _ _ _
                  · let sd : Fin (m - 2 * q) := ⟨d'.val - 2 * q, by omega⟩
                    have hsd : d' = spareIdx hq sd := Fin.ext (by dsimp [spareIdx, sd]; omega)
                    have hsd2 : sd ≠ s₂ := fun h => ne_of_lt hord'.2 (by rw [hy_eq, hsd, h])
                    have hsd3 : sd ≠ s₃ := fun h => hd' (hsd.trans (h ▸ hz_eq.symm))
                    have hbd : basePropVec hq X_star z₀ d' = 1 := by
                      rw [hsd]; dsimp only [basePropVec]; rw [propVec_spareIdx]
                      simp [z₀, hsd2, hsd3]
                    rw [hbd]; unfold norm3Map
                    rw [tAdd_one_right, tAdd_one_mid, mul_zero, mul_zero, add_zero, divP_zero]
                · rw [ite_eq_right hord']
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro b' _ hb'
              refine Finset.sum_eq_zero fun d' _ => ?_
              by_cases hord' : blockOf hq x < blockOf hq b' ∧ blockOf hq b' < blockOf hq d'
              · rw [ite_eq_left hord', ite_eq_left hx_eq]
                by_cases hb_p : b'.val < 2 * q
                · let k : Fin q := ⟨b'.val / 2, by omega⟩
                  exact hp k x b' d' hord'
                    (Or.inr (Or.inl (by unfold blockOf pairBlk; rw [dite_eq_left hb_p]))) _ _ _
                · by_cases hd_p : d'.val < 2 * q
                  · let k : Fin q := ⟨d'.val / 2, by omega⟩
                    exact hp k x b' d' hord'
                      (Or.inr (Or.inr (by unfold blockOf pairBlk; rw [dite_eq_left hd_p]))) _ _ _
                  · let sb : Fin (m - 2 * q) := ⟨b'.val - 2 * q, by omega⟩
                    let sd : Fin (m - 2 * q) := ⟨d'.val - 2 * q, by omega⟩
                    have hsb : b' = spareIdx hq sb := Fin.ext (by dsimp [spareIdx, sb]; omega)
                    have hsd : d' = spareIdx hq sd := Fin.ext (by dsimp [spareIdx, sd]; omega)
                    have hsb2 : sb ≠ s₂ := fun h => hb' (hsb.trans (h ▸ hy_eq.symm))
                    by_cases hsb3 : sb = s₃
                    · -- `b' = z'`, so `blockOf y < blockOf z' = blockOf b' < blockOf d'`,
                      -- hence `d' ∉ {y, z'}`!
                      have hbz' : b' = z' := hsb.trans (hsb3 ▸ hz_eq.symm)
                      have hsd2 : sd ≠ s₂ := fun h =>
                        ne_of_lt (lt_trans hord.2 (hbz' ▸ hord'.2)) (by rw [hsd, h, ← hy_eq])
                      have hsd3 : sd ≠ s₃ := fun h => ne_of_lt hord'.2 (by rw [hsb, hsb3, hsd, h])
                      have hbd : basePropVec hq X_star z₀ d' = 1 := by
                        rw [hsd]; dsimp only [basePropVec]; rw [propVec_spareIdx]
                        simp [z₀, hsd2, hsd3]
                      rw [hbd]; unfold norm3Map
                      rw [tAdd_one_right, tAdd_one_mid, mul_zero, mul_zero, add_zero, divP_zero]
                    · have hbb : basePropVec hq X_star z₀ b' = 1 := by
                        rw [hsb]; dsimp only [basePropVec]; rw [propVec_spareIdx]
                        simp [z₀, hsb2, hsb3]
                      rw [hbb]; unfold norm3Map
                      rw [tAdd_one_mid, tAdd_one_left, mul_zero, mul_zero, add_zero, divP_zero]
              · rw [ite_eq_right hord']
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro a' _ ha'
            refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun d' _ => ?_
            by_cases hord' : blockOf hq a' < blockOf hq b' ∧ blockOf hq b' < blockOf hq d'
            · rw [ite_eq_left hord', ite_eq_right (fun h => ha' (h.trans hx_eq.symm))]
              -- If `b' = x` or `d' = x`, then `blockOf a' < blockOf x`, so `a'` is either a paired
              -- block (killed by `hp`) or a spare `< s₁ < s₂ < s₃` (so `z₀ = 1`!).
              by_cases hbx : b' = spareIdx hq s₁
              · rw [ite_eq_left hbx]
                by_cases ha_p : a'.val < 2 * q
                · let k : Fin q := ⟨a'.val / 2, by omega⟩
                  exact hp k a' b' d' hord'
                    (Or.inl (by unfold blockOf pairBlk; rw [dite_eq_left ha_p])) _ _ _
                · let sa : Fin (m - 2 * q) := ⟨a'.val - 2 * q, by omega⟩
                  have hsa : a' = spareIdx hq sa := Fin.ext (by dsimp [spareIdx, sa]; omega)
                  have hbx' : b' = x := hbx.trans hx_eq.symm
                  have hsa2 : sa ≠ s₂ := fun h =>
                    ne_of_lt (lt_trans (hbx' ▸ hord'.1) hord.1) (by rw [hsa, h, ← hy_eq])
                  have hsa3 : sa ≠ s₃ := fun h =>
                    ne_of_lt (lt_trans (hbx' ▸ hord'.1) (lt_trans hord.1 hord.2))
                      (by rw [hsa, h, ← hz_eq])
                  have hba : basePropVec hq X_star z₀ a' = 1 := by
                    rw [hsa]; dsimp only [basePropVec]; rw [propVec_spareIdx]; simp [z₀, hsa2, hsa3]
                  rw [hba]; unfold norm3Map
                  rw [tAdd_one_left, tAdd_one_right, mul_zero, mul_zero, add_zero, divP_zero]
              · by_cases hdx : d' = spareIdx hq s₁
                · rw [ite_eq_right hbx, ite_eq_left hdx]
                  by_cases ha_p : a'.val < 2 * q
                  · let k : Fin q := ⟨a'.val / 2, by omega⟩
                    exact hp k a' b' d' hord'
                      (Or.inl (by unfold blockOf pairBlk; rw [dite_eq_left ha_p])) _ _ _
                  · let sa : Fin (m - 2 * q) := ⟨a'.val - 2 * q, by omega⟩
                    have hsa : a' = spareIdx hq sa := Fin.ext (by dsimp [spareIdx, sa]; omega)
                    have hdx' : d' = x := hdx.trans hx_eq.symm
                    have hsa2 : sa ≠ s₂ := fun h =>
                      ne_of_lt (lt_trans (hdx' ▸ lt_trans hord'.1 hord'.2) hord.1)
                        (by rw [hsa, h, ← hy_eq])
                    have hsa3 : sa ≠ s₃ := fun h =>
                      ne_of_lt (lt_trans (hdx' ▸ lt_trans hord'.1 hord'.2)
                        (lt_trans hord.1 hord.2)) (by rw [hsa, h, ← hz_eq])
                    have hba : basePropVec hq X_star z₀ a' = 1 := by
                      rw [hsa]; dsimp only [basePropVec]; rw [propVec_spareIdx]
                      simp [z₀, hsa2, hsa3]
                    rw [hba]; unfold norm3Map
                    rw [tAdd_one_left, tAdd_one_right, mul_zero, mul_zero, add_zero, divP_zero]
                · rw [ite_eq_right hbx, ite_eq_right hdx]
            · rw [ite_eq_right hord']
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1, h2, h3, zero_add, zero_add]; exact hne
      exact hasLinearTauWitness_of_spare ht hself hjac hnontriv hq_pos hlt L_min s₁ X₀ z₀ hz₀_1
        X_star hmin hP3_0 hP2_ne (fun _ => by simp [X_star, hvK_not])

/-- **Section 22.3 Main Lemma (Linear-in-`τ` proportional witness):**
Whenever `minOrbitPropVal T hq diag E_exp c < t`, produces a moved word `L` in the symplectic
orbit of `c` still at `propVal = minOrbitPropVal` together with either a partner shift (`P₃ ≡ 0`,
`deg P₂ ≤ 3`) or a spare shift (`deg P₃ ≤ 1`, `deg P₂ ≤ 2`) and a witness `X*` satisfying
`P₃(X*) = 0`, `P₂(X*) ≠ 0`, and (when `needK = true`) `X* 0 ∉ kerLast ht T`. -/
theorem exists_linear_tau_witness [Fact p.Prime] [Finite V] (ht : 1 ≤ t)
    {T : V →* V →* V →* Multiplicative (ZMod (p ^ t))}
    (hself : ∀ x z, T x x z = 1) (hjac : ∀ x y z, T x y z * T y z x * T z x y = 1)
    (hnontriv : ∃ x y z : V, tMod1 ht T x y z ≠ 0) {hq : 2 * q ≤ m} (hq_pos : 0 < q)
    {diag : Fin q → ℤ} {E_exp : ℤ}
    (hdiag_div : ∀ i j : Fin q, i < j → ∃ η : ℤ, E_exp ∣ diag i * η - diag j)
    (c : Fin m → Fin m → Fin m → ℤ)
    (hlt : minOrbitPropVal T hq diag E_exp c < t)
    (needK : Bool) :
    HasLinearTauWitness ht T hq hq_pos diag E_exp c needK := by
  obtain ⟨L_min, hmin⟩ := exists_minOrbitPropVal T hq diag E_exp c
  set a := minOrbitPropVal T hq diag E_exp c
  by_cases h1 : ∃ i j : Fin q, i ≠ j ∧
      (pencilOf T hq (transCoeff (moveMat L_min) c) a i j).Nonzero
  · exact case1_paired_paired ht hself hjac hnontriv hq_pos hdiag_div hlt L_min hmin h1
  · push Not at h1
    by_cases h2 : ∃ (i : Fin q) (s : Fin (m - 2 * q)),
        PairedSpareNonzero T hq (transCoeff (moveMat L_min) c) a i s
    · exact case2_paired_spare ht hself hjac hnontriv hq_pos hlt L_min hmin h1 h2
    · push Not at h2
      have hno_pair : ∀ i : Fin q, NoTwoBlockTouching T hq (transCoeff (moveMat L_min) c) a i :=
        fun i => ⟨fun j hj => h1 i j hj.symm, fun s => by
          have h := h2 i s; unfold PairedSpareNonzero at h; push Not at h; exact h⟩
      by_cases h3 : ∃ r s : Fin (m - 2 * q), r ≠ s ∧
          norm2Coeff T a (d2Coeff (transCoeff (moveMat L_min) c)
            (spareIdx hq r) (spareIdx hq s) (spareIdx hq s)) ≠ 0
      · exact case3_spare_spare ht hself hjac hnontriv hq_pos hlt L_min hmin hno_pair h3
      · push Not at h3
        exact case4_pure_threeBlock ht hself hjac hnontriv hq_pos hlt L_min hmin hno_pair h3

end LinearTauWitness

end AmitClass3Rank2
