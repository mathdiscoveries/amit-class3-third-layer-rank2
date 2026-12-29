/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.IntermThreeFourS3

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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Branch 3, §27.3 (Part 2): unified four-row construction (`s = 4`) and `(4, 5)` / `(4, 4)`-decomp

Implements the §27.3 four-row construction (Eq. `(27.3)`):
* `pJInE`, `KSub = nA + pJ̃`, exact `(nA + pJ̃)`-filling via `aToHab` and `v 1 ↦ v 1 * z^p`;
* `Jtilde`, `QQuot = E ⧸ (J̃ + D + nA)`, elementary `QJSub`, `DPrimePrime`, `JmodpJ`;
* `mem_DInE_sup_KSub_of_pspace_eq_zero` expresses injectivity of `J / pJ → P` on representatives
  in the case `s = 4, ρ(y) = 3`, `r ≥ 1` and `pʳ⁺¹ ∣ n`.
* `cost_four_row_s4_box`: unified fixed-`y`-row box bound with optional saved digit from either
  `β₊(b̄, c̄) = 0` or `Q_target ≤ QQuot` (`p * |Q_target| ≤ |QQuot|`);
* `cost_four_row_s4_y`: full fixed-`y` bound summed over all `y`-rows;
* Complete proofs of `fibreBoundWF_interm_s4_t5` (`s = 4, t = 5, m ≥ 5`) and
  `fibreBoundWF_interm_s4_t4_decomp` (`s = 4, t = 4, m ≥ 4`, decomposable branch).
-/

public section

namespace AmitClass3Rank2

open Multiplicative

/-! ### 1. `pJInE`, `KSub = nA + pJ̃`, and exact `(nA + pJ̃)`-filling -/

/-- `J̃(y) = {pairPowE y z | z ∈ V} ≤ ESub p h3 r`. -/
@[expose] def Jtilde (p : ℕ) [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) (y : G ⧸ commutator G) :
    letI := ESubCommGroup p h3 r
    Subgroup (ESub p h3 r) :=
  letI := ESubCommGroup p h3 r
  (pairPowE p h3 eD hr y).range

/-- `pJ̃(y) = {pairPowE y z ^ p | z ∈ V} ≤ ESub p h3 r`. -/
@[expose] def pJInE (p : ℕ) [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) (y : G ⧸ commutator G) :
    letI := ESubCommGroup p h3 r
    Subgroup (ESub p h3 r) :=
  letI := ESubCommGroup p h3 r
  ((powMonoidHom p : ESub p h3 r →* ESub p h3 r).comp (pairPowE p h3 eD hr y)).range

/-- `K(y) = nA + pJ̃(y) ≤ ESub p h3 r`. -/
@[expose] def KSub {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n)
    (y : G ⧸ commutator G) :
    letI := ESubCommGroup p h3 r
    Subgroup (ESub p h3 r) :=
  letI := ESubCommGroup p h3 r
  nAInE h3 hn ⊔ pJInE p h3 eD hr y

/-- Shifting `v 1 ↦ v 1 * z^p` in the divisible `x`-row case shifts `sliceValueHabE` by
`pairPowE (v 0) z ^ (p * f 0)` with zero linear, cubic, or other-pair side effects. -/
theorem sliceValueHabE_update_one_pow_p {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} (hq : 2 * q ≤ mW) (hq_pos : 0 < q) (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i)
    (x : Hab p G r) (v : Fin mW → G ⧸ commutator G) (z : G ⧸ commutator G) :
    letI := commutatorQuotientCommGroup G
    letI := ESubCommGroup p h3 r
    sliceValueHabE h3 eD hr hq W hpr1_n f x
      (Function.update v ⟨1, by omega⟩ (v ⟨1, by omega⟩ * z ^ p)) =
      (pairPowE p h3 eD hr (v ⟨0, by omega⟩) z ^ p) ^ f ⟨0, hq_pos⟩ *
        sliceValueHabE h3 eD hr hq W hpr1_n f x v := by
  let := commutatorQuotientCommGroup G
  let := ESubCommGroup p h3 r
  let := thirdLayerCommGroup h3
  let := commutatorQuotientCommGroup (HSub p G r)
  let i1 : Fin mW := ⟨1, by omega⟩
  let i0 : Fin mW := ⟨0, by omega⟩
  let dz : Fin mW → G ⧸ commutator G := fun i => if i = i1 then z ^ p else 1
  have hv' : Function.update v i1 (v i1 * z ^ p) = v * dz := by
    funext i
    by_cases hi : i = i1
    · subst hi; simp [dz]
    · simp [dz, hi]
  rw [hv']
  unfold sliceValueHabE slicePoly
  -- 1. Linear part: `bracketHabE x (z^p) ^ W.b i1 = (bracketHabE x z ^ W.b i1) ^ p = 1` in `DInE`.
  have hlin : linPart (bracketHabE h3 eD hr) W.b x (v * dz) =
      linPart (bracketHabE h3 eD hr) W.b x v := by
    rw [map_mul (linPart (bracketHabE h3 eD hr) W.b x)]
    have hdz1 : linPart (bracketHabE h3 eD hr) W.b x dz = 1 := by
      change ∏ i : Fin mW, bracketHabE h3 eD hr x (dz i) ^ W.b i = 1
      refine Finset.prod_eq_one fun i _ => ?_
      by_cases hi : i = i1
      · subst hi
        obtain ⟨x₀, rfl⟩ := QuotientGroup.mk'_surjective (commutator (HSub p G r)) x
        have hd : bracketHE h3 eD hr x₀ z ^ W.b i1 ∈ DInE p h3 r :=
          bracketHE_zpow_mem_DInE h3 eD hr x₀ z (hdiv i1)
        have hp1 : (bracketHE h3 eD hr x₀ z ^ W.b i1) ^ p = 1 :=
          congrArg Subtype.val (DInE_pow_p h3 eD r ⟨_, hd⟩)
        change bracketHE h3 eD hr x₀ (if i1 = i1 then z ^ p else 1) ^ W.b i1 = 1
        rw [ite_eq_left rfl, map_pow (bracketHE h3 eD hr x₀) z p, ← zpow_natCast, ← zpow_mul,
          mul_comm (p : ℤ) (W.b i1), zpow_mul, zpow_natCast, hp1]
      · change bracketHabE h3 eD hr x (if i = i1 then z ^ p else 1) ^ W.b i = 1
        rw [ite_eq_right hi, map_one, one_zpow]
    rw [hdz1, mul_one]
  -- 2. Cubic part: `z^p` kills every triple because `D` has exponent `p`.
  have hcub : cubicTailDInE p h3 r (fun a b c => W.c (a.succ, b.succ, c.succ))
      (v * dz) (v * dz) (v * dz) =
      cubicTailDInE p h3 r (fun a b c => W.c (a.succ, b.succ, c.succ)) v v v := by
    apply (DInE_equiv_thirdLayer p h3 r).injective
    change ∏ i : Fin mW, ∏ j : Fin mW, ∏ k : Fin mW,
        tripleV h3 ((v * dz) i) ((v * dz) j) ((v * dz) k) ^ W.c (i.succ, j.succ, k.succ) =
      ∏ i : Fin mW, ∏ j : Fin mW, ∏ k : Fin mW,
        tripleV h3 (v i) (v j) (v k) ^ W.c (i.succ, j.succ, k.succ)
    have hdz_kill : ∀ a b c : G ⧸ commutator G, ∀ i : Fin mW,
        tripleV h3 (dz i) b c = 1 ∧ tripleV h3 a (dz i) c = 1 ∧ tripleV h3 a b (dz i) = 1 := by
      intro a b c i
      by_cases hi : i = i1
      · simp only [dz, hi, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · rw [map_pow, MonoidHom.pow_apply, MonoidHom.pow_apply]; exact elemThirdLayer_pow_p eD _
        · rw [map_pow, MonoidHom.pow_apply]; exact elemThirdLayer_pow_p eD _
        · rw [map_pow]; exact elemThirdLayer_pow_p eD _
      · simp [dz, hi]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ =>
      Finset.prod_congr rfl fun k _ =>
        congrArg (fun x : thirdLayer (⊤ : Subgroup G) => x ^ W.c (i.succ, j.succ, k.succ)) ?_
    change tripleV h3 (v i * dz i) (v j * dz j) (v k * dz k) = tripleV h3 (v i) (v j) (v k)
    have h1 : ∀ a b, tripleV h3 (dz i) a b = 1 := fun a b => (hdz_kill (v i) a b i).1
    have h2 : ∀ a b, tripleV h3 a (dz j) b = 1 := fun a b => (hdz_kill a (v j) b j).2.1
    have h3' : ∀ a b, tripleV h3 a b (dz k) = 1 := fun a b => (hdz_kill a b (v k) k).2.2
    simp only [map_mul, MonoidHom.mul_apply, h1, h2, h3', mul_one]
  -- 3. Pair part: only `k = 0` has `2k + 1 = 1 = i1`; all other pairs see `dz = 1`.
  have hpair : pairPart hq (pairPowE p h3 eD hr) f (v * dz) (v * dz) =
      (pairPowE p h3 eD hr (v i0) z ^ p) ^ f ⟨0, hq_pos⟩ *
        pairPart hq (pairPowE p h3 eD hr) f v v := by
    change ∏ k : Fin q, pairPowE p h3 eD hr ((v * dz) ⟨2 * k.val, by omega⟩)
        ((v * dz) ⟨2 * k.val + 1, by omega⟩) ^ f k =
      (pairPowE p h3 eD hr (v i0) z ^ p) ^ f ⟨0, hq_pos⟩ *
        ∏ k : Fin q, pairPowE p h3 eD hr (v ⟨2 * k.val, by omega⟩)
          (v ⟨2 * k.val + 1, by omega⟩) ^ f k
    have hsplit : ∀ k : Fin q,
        pairPowE p h3 eD hr ((v * dz) ⟨2 * k.val, by omega⟩)
          ((v * dz) ⟨2 * k.val + 1, by omega⟩) ^ f k =
        (if k = ⟨0, hq_pos⟩ then (pairPowE p h3 eD hr (v i0) z ^ p) ^ f ⟨0, hq_pos⟩ else 1) *
          pairPowE p h3 eD hr (v ⟨2 * k.val, by omega⟩)
            (v ⟨2 * k.val + 1, by omega⟩) ^ f k := fun k => by
      have heven : dz ⟨2 * k.val, by omega⟩ = 1 := by
        refine ite_eq_right (fun h => ?_)
        have := congrArg Fin.val h; dsimp only [i1] at this; omega
      by_cases hk : k = ⟨0, hq_pos⟩
      · subst hk
        have hodd : dz ⟨2 * 0 + 1, by omega⟩ = z ^ p := ite_eq_left rfl
        simp only [Pi.mul_apply, heven, hodd, mul_one, ↓reduceIte, map_mul, map_pow, mul_zpow]
        ac_rfl
      · have hk_val : k.val ≠ 0 := fun h => hk (Fin.ext h)
        have hodd : dz ⟨2 * k.val + 1, by omega⟩ = 1 := by
          refine ite_eq_right (fun h => ?_)
          have := congrArg Fin.val h; dsimp only [i1] at this; omega
        simp only [Pi.mul_apply, heven, hodd, mul_one, hk, ↓reduceIte, one_mul]
    simp_rw [hsplit, Finset.prod_mul_distrib]
    congr 1
    simp
  rw [hlin, hcub, hpair]
  ac_rfl

/-- Exact `(nA + pJ̃(y))`-filling count on `{xv : Hab × V^mW | xv.2 0 = y}`. -/
theorem card_sliceValueHabE_mem_KSub {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} (hq : 2 * q ≤ mW) (hq_pos : 0 < q) (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ)
    (hf0 : ¬ (p : ℤ) ∣ f ⟨0, hq_pos⟩)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i) (y : G ⧸ commutator G) :
    Nat.card {xv : {xv : Hab p G r × (Fin mW → G ⧸ commutator G) //
        xv.2 ⟨0, by omega⟩ = y} //
      sliceValueHabE h3 eD hr hq W hpr1_n f xv.1.1 xv.1.2 ∈ KSub h3 eD hr hpr1_n y} =
      Nat.card (KSub h3 eD hr hpr1_n y) *
        Nat.card {xv : {xv : Hab p G r × (Fin mW → G ⧸ commutator G) //
            xv.2 ⟨0, by omega⟩ = y} //
          sliceValueHabE h3 eD hr hq W hpr1_n f xv.1.1 xv.1.2 = 1} := by
  let := commutatorQuotientCommGroup G
  let := derivedCommGroup h3
  let := ESubCommGroup p h3 r
  let := commutatorQuotientCommGroup (HSub p G r)
  have hp : p.Prime := Fact.out
  let Ω := {xv : Hab p G r × (Fin mW → G ⧸ commutator G) // xv.2 ⟨0, by omega⟩ = y}
  let S := commutator G × (G ⧸ commutator G)
  let act : S → Ω → Ω := fun s ω =>
    ⟨(ω.1.1 * aToHab p r s.1,
      Function.update ω.1.2 ⟨1, by omega⟩ (ω.1.2 ⟨1, by omega⟩ * s.2 ^ p)), by
      have h01 : (⟨0, by omega⟩ : Fin mW) ≠ ⟨1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      change Function.update ω.1.2 ⟨1, by omega⟩ (ω.1.2 ⟨1, by omega⟩ * s.2 ^ p) ⟨0, by omega⟩ = y
      rw [Function.update_of_ne h01]; exact ω.2⟩
  let ψ : S →* ESub p h3 r :=
    MonoidHom.mk' (fun s => nAHomE h3 hpr1_n s.1 * (pairPowE p h3 eD hr y s.2 ^ p) ^ f ⟨0, hq_pos⟩)
      fun s₁ s₂ => by
        change nAHomE h3 hpr1_n (s₁.1 * s₂.1) *
            (pairPowE p h3 eD hr y (s₁.2 * s₂.2) ^ p) ^ f ⟨0, hq_pos⟩ = _
        rw [map_mul, map_mul, mul_pow, mul_zpow]
        ac_rfl
  have hE_pg : IsPGroup p (ESub p h3 r) := (hP.to_subgroup (commutator G)).to_subgroup _
  have hψ_range : ψ.range = KSub h3 eD hr hpr1_n y := by
    apply le_antisymm
    · rintro _ ⟨⟨a, z⟩, rfl⟩
      unfold KSub
      exact Subgroup.mul_mem _
        (Subgroup.mem_sup_left (⟨a, rfl⟩ : nAHomE h3 hpr1_n a ∈ nAInE h3 hpr1_n))
        (Subgroup.mem_sup_right
          (zpow_mem (⟨z, rfl⟩ : pairPowE p h3 eD hr y z ^ p ∈ pJInE p h3 eD hr y) _))
    · rw [KSub, sup_le_iff]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨a, rfl⟩
        exact ⟨(a, 1), by simp [ψ]⟩
      · rintro _ ⟨z, rfl⟩
        -- Since `¬ p ∣ f 0` and `ESub` is a finite `p`-group, `e ↦ e ^ (f 0)` surjects on `pJInE`!
        obtain ⟨_, eE, _, heE⟩ := exists_orderOf_eq_exponent_pgroup hE_pg
        have hcop : Nat.Coprime (f ⟨0, hq_pos⟩).natAbs (Monoid.exponent (ESub p h3 r)) := by
          rw [heE]
          exact (hp.coprime_iff_not_dvd.mpr fun h => hf0 (Int.natCast_dvd.mpr h)).symm.pow_right eE
        have hbez := Int.gcd_eq_gcd_ab (f ⟨0, hq_pos⟩) (Monoid.exponent (ESub p h3 r))
        have hgcd1 : Int.gcd (f ⟨0, hq_pos⟩) (Monoid.exponent (ESub p h3 r)) = 1 := hcop
        rw [hgcd1] at hbez
        let inv_f : ℤ := Int.gcdA (f ⟨0, hq_pos⟩) (Monoid.exponent (ESub p h3 r))
        refine ⟨(1, z ^ inv_f), ?_⟩
        change nAHomE h3 hpr1_n 1 * (pairPowE p h3 eD hr y (z ^ inv_f) ^ p) ^ f ⟨0, hq_pos⟩ =
          pairPowE p h3 eD hr y z ^ p
        have hpow_swap : (pairPowE p h3 eD hr y (z ^ inv_f) ^ p) ^ f ⟨0, hq_pos⟩ =
            (pairPowE p h3 eD hr y z ^ p) ^ (f ⟨0, hq_pos⟩ * inv_f) := by
          rw [map_zpow, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
            ← zpow_natCast (pairPowE p h3 eD hr y z) p, ← zpow_mul]
          congr 1; ring
        rw [map_one, one_mul, hpow_swap]
        have hpow_exp :
            (pairPowE p h3 eD hr y z ^ p) ^ (Monoid.exponent (ESub p h3 r) : ℤ) = 1 := by
          rw [zpow_natCast]; exact Monoid.pow_exponent_eq_one _
        have heq : f ⟨0, hq_pos⟩ * inv_f =
            1 - (Monoid.exponent (ESub p h3 r) : ℤ) *
              Int.gcdB (f ⟨0, hq_pos⟩) (Monoid.exponent (ESub p h3 r)) := by
          dsimp only [inv_f]; push_cast at hbez; linarith
        rw [heq, zpow_sub, zpow_one, zpow_mul, hpow_exp, one_zpow, inv_one, mul_one]
  exact card_pred_mul_shift (KSub h3 eD hr hpr1_n y)
    (fun ω : Ω => sliceValueHabE h3 eD hr hq W hpr1_n f ω.1.1 ω.1.2)
    act
    (fun ω => Subtype.ext (Prod.ext
      (by change ω.1.1 * aToHab p r 1 = ω.1.1; rw [map_one, mul_one])
      (by funext i
          change Function.update ω.1.2 ⟨1, by omega⟩
            (ω.1.2 ⟨1, by omega⟩ * (1 : G ⧸ commutator G) ^ p) i = ω.1.2 i
          by_cases hi : i = ⟨1, by omega⟩
          · subst hi; rw [Function.update_self, one_pow, mul_one]
          · rw [Function.update_of_ne hi])))
    (fun s₁ s₂ ω => Subtype.ext (Prod.ext
      (by dsimp only [act]; rw [Prod.fst_mul, map_mul]; ac_rfl)
      (by funext i; dsimp only [act]
          by_cases hi : i = ⟨1, by omega⟩
          · subst hi; simp only [Function.update_self]; rw [Prod.snd_mul, mul_pow]; ac_rfl
          · simp only [Function.update_of_ne hi])))
    ψ hψ_range
    (fun s ω => by
      change sliceValueHabE h3 eD hr hq W hpr1_n f (ω.1.1 * aToHab p r s.1)
        (Function.update ω.1.2 ⟨1, by omega⟩ (ω.1.2 ⟨1, by omega⟩ * s.2 ^ p)) = _
      rw [sliceValueHabE_mul_aToHab h3 eD hr hq W hpr1_n f hdiv,
        sliceValueHabE_update_one_pow_p h3 eD hr hq hq_pos W hpr1_n f hdiv, ω.2]
      simp only [ψ, MonoidHom.mk'_apply]; ac_rfl)

/-! ### 2. `QQuot = Y ⧸ J`, elementary `QJSub`, `DPrimePrime`, `JmodpJ`, and `J ∩ pY = pJ` -/

/-- `Q(y) = E ⧸ (J̃(y) + D + nA) ≅ Y ⧸ J`. -/
abbrev QQuot {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n)
    (y : G ⧸ commutator G) : Type _ :=
  letI := ESubCommGroup p h3 r
  ESub p h3 r ⧸ (Jtilde p h3 eD hr y ⊔ DInE p h3 r ⊔ nAInE h3 hn)

/-- `E ⧸ K(y)` where `K(y) = nA + pJ̃(y)`. -/
abbrev EModK {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n)
    (y : G ⧸ commutator G) : Type _ :=
  letI := ESubCommGroup p h3 r
  ESub p h3 r ⧸ KSub h3 eD hr hn y

/-- `QJSub(y) = (J̃(y) + D + nA) ⧸ K(y) ≤ E ⧸ K(y)`: elementary abelian of exponent `p`. -/
@[expose] def QJSub {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n)
    (y : G ⧸ commutator G) :
    letI := ESubCommGroup p h3 r
    Subgroup (EModK h3 eD hr hn y) :=
  letI := ESubCommGroup p h3 r
  (Jtilde p h3 eD hr y ⊔ DInE p h3 r ⊔ nAInE h3 hn).map
    (QuotientGroup.mk' (KSub h3 eD hr hn y))

/-- `D''(y) = image of DInE in E ⧸ K(y)`, lying inside `QJSub(y)`. -/
@[expose] def DPrimePrime {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n)
    (y : G ⧸ commutator G) :
    letI := ESubCommGroup p h3 r
    Subgroup (EModK h3 eD hr hn y) :=
  letI := ESubCommGroup p h3 r
  (DInE p h3 r).map (QuotientGroup.mk' (KSub h3 eD hr hn y))

theorem DPrimePrime_le_QJSub {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n)
    (y : G ⧸ commutator G) :
    letI := ESubCommGroup p h3 r
    DPrimePrime h3 eD hr hn y ≤ QJSub h3 eD hr hn y := by
  let := ESubCommGroup p h3 r
  exact Subgroup.map_mono (le_trans le_sup_right le_sup_left)

theorem QJSub_pow_p {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n)
    (y : G ⧸ commutator G) (q : QJSub h3 eD hr hn y) :
    letI := ESubCommGroup p h3 r
    q ^ p = 1 := by
  let := ESubCommGroup p h3 r
  obtain ⟨e, he, hqe⟩ := q.2
  apply Subtype.ext
  change q.1 ^ p = 1
  rw [← hqe, ← map_pow]
  refine (QuotientGroup.eq_one_iff (e ^ p)).mpr ?_
  obtain ⟨jd, hjd, a, ha, rfl⟩ := Subgroup.mem_sup.mp he
  obtain ⟨j, hj, d, hd, rfl⟩ := Subgroup.mem_sup.mp hjd
  rw [mul_pow, mul_pow]
  have hj' : j ^ p ∈ pJInE p h3 eD hr y := by
    obtain ⟨v, rfl⟩ := hj; exact ⟨v, rfl⟩
  have hd' : d ^ p = 1 := congrArg Subtype.val (DInE_pow_p h3 eD r ⟨d, hd⟩)
  rw [hd', mul_one]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hj')
    (Subgroup.mem_sup_left (Subgroup.pow_mem _ ha p))

theorem card_DPrimePrime {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n)
    (y : G ⧸ commutator G) :
    ∃ δ'' : ℕ, δ'' ≤ 2 ∧ Nat.card (DPrimePrime h3 eD hr hn y) = p ^ δ'' := by
  let := ESubCommGroup p h3 r
  have hp : p.Prime := Fact.out
  have hpow : ∀ d : DPrimePrime h3 eD hr hn y, d ^ p = 1 := fun d => by
    have h1 := QJSub_pow_p h3 eD hr hn y ⟨d.1, DPrimePrime_le_QJSub h3 eD hr hn y d.2⟩
    exact Subtype.ext (show d.1 ^ p = 1 from congrArg Subtype.val h1)
  have hker : (powMonoidHom p : DPrimePrime h3 eD hr hn y →* _).ker = ⊤ :=
    eq_top_iff.mpr fun d _ => MonoidHom.mem_ker.mpr (hpow d)
  have hcard : Nat.card (DPrimePrime h3 eD hr hn y) =
      p ^ Module.finrank (ZMod p) (ModPVec p (DPrimePrime h3 eD hr hn y)) := by
    calc Nat.card (DPrimePrime h3 eD hr hn y)
        = Nat.card (⊤ : Subgroup (DPrimePrime h3 eD hr hn y)) :=
            (Nat.card_congr Subgroup.topEquiv.toEquiv).symm
      _ = Nat.card (powMonoidHom p : DPrimePrime h3 eD hr hn y →* _).ker := by rw [hker]
      _ = Nat.card (ModPVec p (DPrimePrime h3 eD hr hn y)) := (ModPVec.card_eq_card_ker p _).symm
      _ = p ^ Module.finrank (ZMod p) (ModPVec p (DPrimePrime h3 eD hr hn y)) :=
            ModPVec.card_eq_pow_finrank _
  have hle : Nat.card (DPrimePrime h3 eD hr hn y) ≤ p ^ 2 := by
    rw [← card_DInE h3 eD r]
    refine Nat.card_le_card_of_surjective
      (fun d : DInE p h3 r => (⟨QuotientGroup.mk' (KSub h3 eD hr hn y) d.1, ⟨d.1, d.2, rfl⟩⟩ :
        DPrimePrime h3 eD hr hn y)) ?_
    rintro ⟨_, e, he, rfl⟩; exact ⟨⟨e, he⟩, rfl⟩
  rw [hcard] at hle
  exact ⟨Module.finrank (ZMod p) (ModPVec p (DPrimePrime h3 eD hr hn y)),
    (Nat.pow_le_pow_iff_right hp.one_lt).mp hle, hcard⟩

/-- Projection `E ⧸ K(y) →* Q(y) = E ⧸ (J̃ + D + nA)` with kernel `QJSub(y)`. -/
@[expose] def eModKToQ {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n)
    (y : G ⧸ commutator G) :
    letI := ESubCommGroup p h3 r
    EModK h3 eD hr hn y →* QQuot h3 eD hr hn y :=
  letI := ESubCommGroup p h3 r
  QuotientGroup.lift (KSub h3 eD hr hn y)
    (QuotientGroup.mk' (Jtilde p h3 eD hr y ⊔ DInE p h3 r ⊔ nAInE h3 hn)) fun e he =>
      (QuotientGroup.eq_one_iff e).mpr (by
        obtain ⟨a, ha, j, hj, rfl⟩ := Subgroup.mem_sup.mp he
        refine Subgroup.mul_mem _ (Subgroup.mem_sup_right ha) ?_
        obtain ⟨v, rfl⟩ := hj
        exact Subgroup.mem_sup_left (Subgroup.mem_sup_left
          (Subgroup.pow_mem (Jtilde p h3 eD hr y) ⟨v, rfl⟩ p)))

theorem ker_eModKToQ {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n)
    (y : G ⧸ commutator G) :
    letI := ESubCommGroup p h3 r
    (eModKToQ h3 eD hr hn y).ker = QJSub h3 eD hr hn y := by
  let := ESubCommGroup p h3 r
  ext x
  obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective (KSub h3 eD hr hn y) x
  constructor
  · intro hx
    have hmem : e ∈ Jtilde p h3 eD hr y ⊔ DInE p h3 r ⊔ nAInE h3 hn :=
      (QuotientGroup.eq_one_iff e).mp hx
    exact ⟨e, hmem, rfl⟩
  · rintro ⟨e', he', heq⟩
    rw [MonoidHom.mem_ker, ← heq]
    exact (QuotientGroup.eq_one_iff e').mpr he'

/-- `J ⧸ pJ ≅ QJSub(y) ⧸ D''(y)`, an elementary abelian `p`-group. -/
abbrev JmodpJ {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n)
    (y : G ⧸ commutator G) : Type _ :=
  letI := ESubCommGroup p h3 r
  QJSub h3 eD hr hn y ⧸ (DPrimePrime h3 eD hr hn y).subgroupOf (QJSub h3 eD hr hn y)

theorem card_ESub_eq_card_KSub_mul_QQuot_JmodpJ_DPrimePrime {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n)
    (y : G ⧸ commutator G) :
    Nat.card (ESub p h3 r) =
      Nat.card (KSub h3 eD hr hn y) * Nat.card (QQuot h3 eD hr hn y) *
        Nat.card (JmodpJ h3 eD hr hn y) * Nat.card (DPrimePrime h3 eD hr hn y) := by
  let := ESubCommGroup p h3 r
  have hsurj : Function.Surjective (eModKToQ h3 eD hr hn y) := fun q => by
    obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective _ q
    exact ⟨QuotientGroup.mk' _ e, rfl⟩
  have h1 : Nat.card (EModK h3 eD hr hn y) =
      Nat.card (QQuot h3 eD hr hn y) * Nat.card (QJSub h3 eD hr hn y) := by
    rw [← ker_eModKToQ h3 eD hr hn y,
      ← Nat.card_congr
        (QuotientGroup.quotientKerEquivOfSurjective (eModKToQ h3 eD hr hn y) hsurj).toEquiv]
    exact Subgroup.card_eq_card_quotient_mul_card_subgroup (eModKToQ h3 eD hr hn y).ker
  have h2 : Nat.card (QJSub h3 eD hr hn y) =
      Nat.card (JmodpJ h3 eD hr hn y) * Nat.card (DPrimePrime h3 eD hr hn y) := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup
      ((DPrimePrime h3 eD hr hn y).subgroupOf (QJSub h3 eD hr hn y))]
    congr 1
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      (DPrimePrime_le_QJSub h3 eD hr hn y)).toEquiv
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (KSub h3 eD hr hn y), h1, h2]
  ring

/-- `|(QQuot y)[p]| = p ^ (tI - rhoI (lspaceMk y))`. -/
theorem card_QQuot_pTors {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n)
    (y : G ⧸ commutator G) :
    letI := ESubCommGroup p h3 r
    Nat.card (powMonoidHom p : QQuot h3 eD hr hn y →* QQuot h3 eD hr hn y).ker =
      p ^ (tI p h3 r - rhoI p h3 r (lspaceMk p r y)) := by
  let := ESubCommGroup p h3 r
  let := derivedCommGroup h3
  let := derivedThirdQuotCommGroup h3
  let K := Jtilde p h3 eD hr y ⊔ DInE p h3 r ⊔ nAInE h3 hn
  have hK : DInE p h3 r ⊔ nAInE h3 hn ≤ K := by
    rw [sup_le_iff]
    exact ⟨le_trans le_sup_right le_sup_left, le_sup_right⟩
  have h1 := card_quot_pTors_eq_card_Pspace_quot h3 hn K hK
  dsimp only at h1
  have hPK_eq : Submodule.span (ZMod p) {w : Pspace p h3 r |
      ∃ k ∈ K, ModPVec.mk p (ESubToPRW p h3 r k) = w} =
      LinearMap.range (betaPlus p h3 r (lspaceMk p r y)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro w ⟨k, hk, rfl⟩
      obtain ⟨jd, hjd, a, ha, rfl⟩ := Subgroup.mem_sup.mp hk
      obtain ⟨j, hj, d, hd, rfl⟩ := Subgroup.mem_sup.mp hjd
      rw [map_mul, map_mul, ModPVec.mk_mul, ModPVec.mk_mul]
      have hd0 : ESubToPRW p h3 r d = 1 :=
        MonoidHom.mem_ker.mp ((ker_ESubToPRW p h3 r).symm ▸ hd)
      have ha0 : ModPVec.mk p (ESubToPRW p h3 r a) = 0 := by
        obtain ⟨x, rfl⟩ := ha
        obtain ⟨q, hq⟩ := hn
        refine (ModPVec.mk_eq_zero_iff p _).mpr
          ⟨⟨QuotientGroup.mk' (derivedThirdLayer G) (x ^ (((p ^ r : ℕ) : ℤ) * q)),
            ⟨QuotientGroup.mk' (derivedThirdLayer G) (x ^ q), by
              rw [powMonoidHom_apply, ← map_pow, ← zpow_natCast, ← zpow_mul, mul_comm]⟩⟩, ?_⟩
        apply Subtype.ext
        change QuotientGroup.mk' (derivedThirdLayer G) (x ^ (((p ^ r : ℕ) : ℤ) * q)) ^ p =
          QuotientGroup.mk' (derivedThirdLayer G) (x ^ n)
        rw [← map_pow, ← zpow_natCast, ← zpow_mul, hq]
        congr 2; push_cast; rw [pow_succ]; ring
      obtain ⟨v, rfl⟩ := hj
      rw [hd0, ModPVec.mk_one, add_zero, ha0, add_zero]
      have hpv : ModPVec.mk p (ESubToPRW p h3 r (pairPowE p h3 eD hr y v)) =
          betaPlus p h3 r (lspaceMk p r y) (lspaceMk p r v) :=
        EspaceToPspace_pairPowE h3 eD hr y v
      rw [hpv]
      exact ⟨lspaceMk p r v, rfl⟩
    · rintro _ ⟨l, rfl⟩
      obtain ⟨v, rfl⟩ := lspaceMk_surjective p (G := G) r l
      refine Submodule.subset_span ⟨pairPowE p h3 eD hr y v,
        Subgroup.mem_sup_left (Subgroup.mem_sup_left ⟨v, rfl⟩), ?_⟩
      exact EspaceToPspace_pairPowE h3 eD hr y v
  rw [hPK_eq] at h1
  rw [h1]
  have hfin := Submodule.finrank_quotient_add_finrank
    (LinearMap.range (betaPlus p h3 r (lspaceMk p r y)))
  have hcardQ : Nat.card (Pspace p h3 r ⧸ LinearMap.range (betaPlus p h3 r (lspaceMk p r y))) =
      p ^ Module.finrank (ZMod p)
        (Pspace p h3 r ⧸ LinearMap.range (betaPlus p h3 r (lspaceMk p r y))) := by
    let b := Module.finBasis (ZMod p)
      (Pspace p h3 r ⧸ LinearMap.range (betaPlus p h3 r (lspaceMk p r y)))
    have e := b.repr.toEquiv.trans Finsupp.equivFunOnFinite
    rw [Nat.card_congr e, Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.card_zmod]
  rw [hcardQ]
  congr 1
  change _ + rhoI p h3 r (lspaceMk p r y) = tI p h3 r at hfin
  omega

/-- **Injectivity of `J ⧸ pJ → P` when `sI = 4` and `rhoI (lspaceMk y) = 3` (§27.3):**
Any element `e ∈ J̃(y) + D + nA` whose projection to `Pspace` vanishes already lies in
`DInE + KSub(y)` (i.e., vanishes in `JmodpJ y`). -/
theorem mem_DInE_sup_KSub_of_pspace_eq_zero {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n)
    (hs4 : sI p G r = 4) (y : G ⧸ commutator G)
    (hρ : rhoI p h3 r (lspaceMk p r y) = 3)
    {e : ESub p h3 r} (he : e ∈ Jtilde p h3 eD hr y ⊔ DInE p h3 r ⊔ nAInE h3 hn)
    (hP0 : letI := derivedThirdQuotCommGroup h3
      ModPVec.mk p (ESubToPRW p h3 r e) = 0) :
    letI := ESubCommGroup p h3 r
    QuotientGroup.mk' (KSub h3 eD hr hn y) e ∈ DPrimePrime h3 eD hr hn y := by
  classical
  let := commutatorQuotientCommGroup G
  let := derivedCommGroup h3
  let := derivedThirdQuotCommGroup h3
  let := ESubCommGroup p h3 r
  have hp : p.Prime := Fact.out
  -- `JmodpJ y` is elementary abelian of `finrank ≤ 3` (spanned by images of 3 complement vectors).
  have hJ_pow_p : ∀ q : JmodpJ h3 eD hr hn y, q ^ p = 1 := fun q => by
    obtain ⟨q₀, rfl⟩ := QuotientGroup.mk'_surjective _ q
    rw [← map_pow, QJSub_pow_p h3 eD hr hn y q₀, map_one]
  -- Pick a basis of `Lspace` with `ȳ` + 3 complement vectors `v₀, v₁, v₂ ∈ V`.
  have hy_ne : lspaceMk p r y ≠ 0 := by
    intro h0
    have hρ0 : rhoI p h3 r (lspaceMk p r y) = 0 := by
      unfold rhoI; rw [h0, map_zero, LinearMap.range_zero, finrank_bot]
    omega
  obtain ⟨S, hScompl⟩ := Submodule.exists_isCompl (ZMod p ∙ lspaceMk p r y)
  have hdimS : Module.finrank (ZMod p) S = 3 := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hScompl
    rw [finrank_span_singleton hy_ne] at hadd
    change 1 + Module.finrank (ZMod p) S = sI p G r at hadd
    omega
  let bS : Module.Basis (Fin 3) (ZMod p) S :=
    (Module.finBasis (ZMod p) S).reindex (finCongr hdimS)
  choose gS hgS using fun i : Fin 3 => lspaceMk_surjective p (G := G) r (bS i).1
  let g4 : Fin 4 → G ⧸ commutator G := Fin.cons y gS
  have hg4_span : Submodule.span (ZMod p) (Set.range (fun i => lspaceMk p r (g4 i))) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx_mem : x ∈ (ZMod p ∙ lspaceMk p r y) ⊔ S := by
      rw [hScompl.codisjoint.eq_top]; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx_mem
    rw [← hab]
    refine Submodule.add_mem _ ?_ ?_
    · rw [Submodule.mem_span_singleton] at ha
      obtain ⟨c, rfl⟩ := ha
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, rfl⟩)
    · have hb' := bS.sum_repr ⟨b, hb⟩
      have hb_eq : b = ∑ i : Fin 3, bS.repr ⟨b, hb⟩ i • lspaceMk p r (gS i) := by
        have h1 := congrArg Subtype.val hb'
        rw [AddSubmonoidClass.coe_finsetSum] at h1
        simpa [hgS] using h1.symm
      rw [hb_eq]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.succ, rfl⟩)
  -- Use `pairToJ` and the three complement vectors to span `ModPVec p (JmodpJ y)`.
  let πK := QuotientGroup.mk' (KSub h3 eD hr hn y)
  let πJ : QJSub h3 eD hr hn y →* JmodpJ h3 eD hr hn y :=
    QuotientGroup.mk' ((DPrimePrime h3 eD hr hn y).subgroupOf (QJSub h3 eD hr hn y))
  let pairToJ : (G ⧸ commutator G) →* JmodpJ h3 eD hr hn y :=
    MonoidHom.mk' (fun v => πJ ⟨πK (pairPowE p h3 eD hr y v),
      ⟨pairPowE p h3 eD hr y v, Subgroup.mem_sup_left (Subgroup.mem_sup_left ⟨v, rfl⟩), rfl⟩⟩)
      fun v₁ v₂ => by
        rw [← map_mul]; congr 1; apply Subtype.ext
        change πK (pairPowE p h3 eD hr y (v₁ * v₂)) = _
        rw [map_mul, map_mul]; rfl
  have hpairToJ_surj : Function.Surjective pairToJ := fun q => by
    obtain ⟨⟨_, e₀, he₀, rfl⟩, rfl⟩ := QuotientGroup.mk'_surjective _ q
    obtain ⟨jd, hjd, a, ha, rfl⟩ := Subgroup.mem_sup.mp he₀
    obtain ⟨j, hj, d, hd, rfl⟩ := Subgroup.mem_sup.mp hjd
    obtain ⟨v, rfl⟩ := hj
    refine ⟨v, ?_⟩
    symm
    refine (QuotientGroup.eq).mpr ?_
    rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, ← map_inv, ← map_mul]
    have hsimp : (pairPowE p h3 eD hr y v * d * a)⁻¹ * pairPowE p h3 eD hr y v = d⁻¹ * a⁻¹ := by
      rw [mul_inv_rev, mul_inv_rev, mul_assoc, mul_assoc, inv_mul_cancel, mul_one, mul_comm]
    have ha1 : πK a = 1 := (QuotientGroup.eq_one_iff a).mpr (Subgroup.mem_sup_left ha)
    rw [hsimp, map_mul, map_inv (QuotientGroup.mk' (KSub h3 eD hr hn y)) a,
      show QuotientGroup.mk' (KSub h3 eD hr hn y) a = 1 from ha1, inv_one, mul_one]
    exact ⟨d⁻¹, inv_mem hd, rfl⟩
  -- `pairToJ` kills `y` and `torsV`!
  have hpairToJ_y : pairToJ y = 1 := by
    change πJ ⟨πK (pairPowE p h3 eD hr y y), _⟩ = 1
    have h1 : (⟨πK (pairPowE p h3 eD hr y y),
        ⟨pairPowE p h3 eD hr y y, Subgroup.mem_sup_left (Subgroup.mem_sup_left ⟨y, rfl⟩), rfl⟩⟩ :
        QJSub h3 eD hr hn y) = 1 :=
      Subtype.ext (show πK (pairPowE p h3 eD hr y y) = 1 by rw [pairPowE_self, map_one])
    rw [h1, map_one]
  have hpairToJ_tors : ∀ v ∈ torsV p G r, pairToJ v = 1 := fun v hv => by
    refine (QuotientGroup.eq_one_iff _).mpr ?_
    exact ⟨pairPowE p h3 eD hr y v, (pairPowE_mem_DInE_of_torsV h3 eD hr hv y).2, rfl⟩
  have hdimJ_le : Module.finrank (ZMod p) (ModPVec p (JmodpJ h3 eD hr hn y)) ≤ 3 := by
    let gen : Fin 3 → ModPVec p (JmodpJ h3 eD hr hn y) := fun i => ModPVec.mk p (pairToJ (gS i))
    have hspan_J : Submodule.span (ZMod p) (Set.range gen) = ⊤ := by
      rw [eq_top_iff]; intro x _
      obtain ⟨q, rfl⟩ := ModPVec.mk_surjective p (M := JmodpJ h3 eD hr hn y) x
      obtain ⟨v, rfl⟩ := hpairToJ_surj q
      obtain ⟨⟨c, sh⟩, hcov⟩ := burnsideCoverHom_surjective hP r g4 hg4_span v
      have hv_eq : (∏ i : Fin 4, g4 i ^ (toAdd c i).val) * sh.1 = v := hcov
      have hmul1 : pairToJ (∏ i : Fin 4, g4 i ^ (toAdd c i).val) * 1 =
          pairToJ (∏ i : Fin 4, g4 i ^ (toAdd c i).val) := by
        convert mul_one (pairToJ (∏ i : Fin 4, g4 i ^ (toAdd c i).val))
      rw [← hv_eq, map_mul pairToJ, hpairToJ_tors sh.1 sh.2, hmul1,
        Fin.prod_univ_succ, map_mul, map_pow]
      have hg40 : g4 0 = y := rfl
      rw [hg40, hpairToJ_y, one_pow, one_mul, map_prod, ModPVec.mk_prod]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_pow, ModPVec.mk_pow, ← Nat.cast_smul_eq_nsmul (ZMod p)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have := Fintype.ofFinite (Set.range gen)
    rw [← finrank_top (R := ZMod p), ← hspan_J]
    exact (finrank_span_le_card (Set.range gen)).trans (by
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by simp))
  -- Build `jLin` into `Pspace` and show its image contains `range (betaPlus (lspaceMk y))`.
  have hP0_K : ∀ k ∈ KSub h3 eD hr hn y, ModPVec.mk p (ESubToPRW p h3 r k) = 0 := fun k hk => by
    obtain ⟨a, ha, j, hj, rfl⟩ := Subgroup.mem_sup.mp hk
    rw [map_mul, ModPVec.mk_mul]
    have ha0 : ModPVec.mk p (ESubToPRW p h3 r a) = 0 := by
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨q, hq⟩ := hn
      refine (ModPVec.mk_eq_zero_iff p _).mpr
        ⟨⟨QuotientGroup.mk' (derivedThirdLayer G) (x ^ (((p ^ r : ℕ) : ℤ) * q)),
          ⟨QuotientGroup.mk' (derivedThirdLayer G) (x ^ q), by
            rw [powMonoidHom_apply, ← map_pow, ← zpow_natCast, ← zpow_mul, mul_comm]⟩⟩, ?_⟩
      apply Subtype.ext
      change QuotientGroup.mk' (derivedThirdLayer G) (x ^ (((p ^ r : ℕ) : ℤ) * q)) ^ p =
        QuotientGroup.mk' (derivedThirdLayer G) (x ^ n)
      rw [← map_pow, ← zpow_natCast, ← zpow_mul, hq]
      congr 2; push_cast; rw [pow_succ]; ring
    have hj0 : ModPVec.mk p (ESubToPRW p h3 r j) = 0 := by
      obtain ⟨v, rfl⟩ := hj
      refine (ModPVec.mk_eq_zero_iff p _).mpr ⟨ESubToPRW p h3 r (pairPowE p h3 eD hr y v), ?_⟩
      exact (map_pow (ESubToPRW p h3 r) _ p).symm
    rw [ha0, hj0, add_zero]
  let eModKToP : EModK h3 eD hr hn y →* Multiplicative (Pspace p h3 r) :=
    QuotientGroup.lift (KSub h3 eD hr hn y)
      ((ModPVec.mkHom p (pRW p h3 r)).comp (ESubToPRW p h3 r)) fun k hk =>
        toAdd.injective (by rw [toAdd_one]; exact hP0_K k hk)
  let qjToP : QJSub h3 eD hr hn y →* Multiplicative (Pspace p h3 r) :=
    eModKToP.comp (QJSub h3 eD hr hn y).subtype
  have hqjToP_D : ∀ d ∈ (DPrimePrime h3 eD hr hn y).subgroupOf (QJSub h3 eD hr hn y),
      qjToP d = 1 := fun d hd => by
    obtain ⟨e₀, he₀, heq⟩ := hd
    change eModKToP ((QJSub h3 eD hr hn y).subtype d) = 1
    rw [← heq]
    apply toAdd.injective
    rw [toAdd_one]
    change ModPVec.mk p (ESubToPRW p h3 r e₀) = 0
    have h0 : ESubToPRW p h3 r e₀ = 1 := MonoidHom.mem_ker.mp ((ker_ESubToPRW p h3 r).symm ▸ he₀)
    rw [h0, ModPVec.mk_one]
  let jToP : JmodpJ h3 eD hr hn y →* Multiplicative (Pspace p h3 r) :=
    QuotientGroup.lift _ qjToP hqjToP_D
  let jLin : ModPVec p (JmodpJ h3 eD hr hn y) →ₗ[ZMod p] Pspace p h3 r :=
    ModPVec.liftLinear jToP
  have hjLin_range : LinearMap.range (betaPlus p h3 r (lspaceMk p r y)) ≤ LinearMap.range jLin := by
    rintro _ ⟨l, rfl⟩
    obtain ⟨v, rfl⟩ := lspaceMk_surjective p (G := G) r l
    refine ⟨ModPVec.mk p (pairToJ v), ?_⟩
    change ModPVec.mk p (ESubToPRW p h3 r (pairPowE p h3 eD hr y v)) = _
    exact EspaceToPspace_pairPowE h3 eD hr y v
  have hker_dim : Module.finrank (ZMod p) (LinearMap.ker jLin) = 0 := by
    have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker jLin)
    rw [LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange jLin)] at h1
    have hge : 3 ≤ Module.finrank (ZMod p) (LinearMap.range jLin) :=
      hρ ▸ Submodule.finrank_mono hjLin_range
    omega
  have hjLin_inj : Function.Injective jLin :=
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker_dim)
  have hmk0 : ModPVec.mk p (πJ ⟨πK e, ⟨e, he, rfl⟩⟩) = 0 := by
    apply hjLin_inj
    rw [map_zero]
    exact hP0
  have hπJ1 : πJ ⟨πK e, ⟨e, he, rfl⟩⟩ = 1 :=
    (modPVec_mk_eq_zero_of_pow_p hJ_pow_p _).mp hmk0
  exact Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp hπJ1)

/-! ### 3. Unified four-row box theorem (`cost_four_row_s4_box` and `cost_four_row_s4_y`) -/

private lemma cost_four_row_s4_step1 {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    {r : ℕ} (hr : 1 ≤ r) {u : ℤ}
    (he : diag ⟨0, hq_pos⟩ = ((p ^ r : ℕ) : ℤ) * u)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (y α : G ⧸ commutator G)
    (δ' : ℕ) (hcardD' : Nat.card (DPrime h3 hpr1_n) = p ^ δ')
    (c_y : Multiplicative (Fin mW → ZMod (Monoid.exponent (G ⧸ commutator G)))) :
    letI := commutatorQuotientCommGroup G
    letI := ESubCommGroup p h3 r
    let MV := Monoid.exponent (G ⧸ commutator G)
    let f : Fin q → ℤ := fun k => diag k / ((p ^ r : ℕ) : ℤ)
    let qk : Fin q → ℤ := fun k => diag k / diag ⟨0, hq_pos⟩
    let Row := Multiplicative (Fin mW → ZMod MV)
    let yBase : Fin mW → G ⧸ commutator G := fun i => if i.val = 0 then y else 1
    let yRow : Fin mW → G ⧸ commutator G := fun i =>
      if i.val = 0 then 1 else y ^ (toAdd c_y i).val
    let cα1 : Row → ZMod MV := fun c_α =>
      - ∑ k : Fin q, if k.val = 0 then 0 else
        (qk k : ZMod MV) *
          (toAdd c_y ⟨2 * k.val, by omega⟩ * toAdd c_α ⟨2 * k.val + 1, by omega⟩ -
           toAdd c_α ⟨2 * k.val, by omega⟩ * toAdd c_y ⟨2 * k.val + 1, by omega⟩)
    let vStep1 : Row → Fin mW → G ⧸ commutator G := fun c_α i =>
      yBase i * yRow i *
        (if i.val = 1 then α ^ (cα1 c_α).val
         else if 2 ≤ i.val then α ^ (toAdd c_α i).val else 1)
    (∀ c_α : Row, pairPart hq (pairPowE p h3 eD hr) f (vStep1 c_α) (vStep1 c_α) = 1) ∧
    Nat.card Row ≤ p ^ (δ' + 1) *
      Nat.card {c_α : Row // sliceValueHabE h3 eD hr hq W hpr1_n f 1 (vStep1 c_α) ∈
        nAInE h3 hpr1_n} := by
  classical
  have hp : p.Prime := Fact.out
  let := commutatorQuotientCommGroup G
  let := derivedCommGroup h3
  let := thirdLayerCommGroup h3
  let := ESubCommGroup p h3 r
  let V := G ⧸ commutator G
  have hV_pg : IsPGroup p V := hP.to_quotient _
  let MV := Monoid.exponent V
  have hMV_pos : 0 < MV := exponent_pos_of_finite'
  have : NeZero MV := ⟨hMV_pos.ne'⟩
  obtain ⟨_, eV, _, heV⟩ := exists_orderOf_eq_exponent_pgroup hV_pg
  let Row := Multiplicative (Fin mW → ZMod MV)
  have hRow_pg : IsPGroup p Row := by
    refine IsPGroup.of_card (n := mW * eV) ?_
    rw [Nat.card_congr toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    rw [show MV = p ^ eV from heV, ← pow_mul, mul_comm]
  let f : Fin q → ℤ := fun k => diag k / ((p ^ r : ℕ) : ℤ)
  have hf : ∀ k, diag k = ((p ^ r : ℕ) : ℤ) * f k := fun k =>
    (Int.mul_ediv_cancel' (dvd_diag_of_smith hsmith hq_pos ⟨u, he⟩ k)).symm
  let qk : Fin q → ℤ := fun k => diag k / diag ⟨0, hq_pos⟩
  have hfk_eq : ∀ k : Fin q, f k = f ⟨0, hq_pos⟩ * qk k := fun k => by
    have hpr_ne : ((p ^ r : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (pow_ne_zero r hp.ne_zero)
    have hdvd : diag ⟨0, hq_pos⟩ ∣ diag k := hsmith.2.1 ⟨0, hq_pos⟩ k (Nat.zero_le _)
    have h1 : diag k = diag ⟨0, hq_pos⟩ * qk k := (Int.mul_ediv_cancel' hdvd).symm
    apply mul_left_cancel₀ hpr_ne
    rw [← hf k, h1, hf ⟨0, hq_pos⟩, mul_assoc]
  have hpow_MV : ∀ (g : V) (a b : ZMod MV),
      g ^ (a + b).val = g ^ a.val * g ^ b.val := fun g a b => by
    rw [← pow_add, ZMod.val_add]
    have hdiv' : (a.val + b.val) % MV + MV * ((a.val + b.val) / MV) = a.val + b.val :=
      Nat.mod_add_div _ MV
    conv_rhs => rw [← hdiv']
    rw [pow_add, pow_mul, Monoid.pow_exponent_eq_one g, one_pow, mul_one]
  let yBase : Fin mW → V := fun i => if i.val = 0 then y else 1
  let yRow : Fin mW → V := fun i => if i.val = 0 then 1 else y ^ (toAdd c_y i).val
  let yFixed : Fin mW → V := yBase * yRow
  let cα1Hom : Row →* Multiplicative (ZMod MV) :=
    MonoidHom.mk' (fun c_α => ofAdd (- ∑ k : Fin q, if k.val = 0 then 0 else
      (qk k : ZMod MV) *
        (toAdd c_y ⟨2 * k.val, by omega⟩ * toAdd c_α ⟨2 * k.val + 1, by omega⟩ -
         toAdd c_α ⟨2 * k.val, by omega⟩ * toAdd c_y ⟨2 * k.val + 1, by omega⟩)))
      fun a b => by
        apply toAdd.injective
        have hab : toAdd (a * b) = toAdd a + toAdd b := toAdd_mul a b
        simp only [hab, toAdd_mul, toAdd_ofAdd, Pi.add_apply]
        rw [← neg_add, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs
        · simp
        · ring
  let αStep1 : Row →* (Fin mW → V) :=
    MonoidHom.mk' (fun c_α i =>
      if i.val = 1 then α ^ (toAdd (cα1Hom c_α)).val
      else if 2 ≤ i.val then α ^ (toAdd c_α i).val else 1)
      fun a b => funext fun i => by
        change (if i.val = 1 then α ^ (toAdd (cα1Hom (a * b))).val
          else if 2 ≤ i.val then α ^ (toAdd (a * b) i).val else 1) =
          (if i.val = 1 then α ^ (toAdd (cα1Hom a)).val
            else if 2 ≤ i.val then α ^ (toAdd a i).val else 1) *
          (if i.val = 1 then α ^ (toAdd (cα1Hom b)).val
            else if 2 ≤ i.val then α ^ (toAdd b i).val else 1)
        split_ifs
        · rw [map_mul, toAdd_mul]; exact hpow_MV α _ _
        · rw [toAdd_mul, Pi.add_apply]; exact hpow_MV α _ _
        · rw [mul_one]
  let vStep1 : Row → Fin mW → V := fun c_α => yFixed * αStep1 c_α
  have hpair_cancel : ∀ c_α : Row,
      pairPart hq (pairPowE p h3 eD hr) f (vStep1 c_α) (vStep1 c_α) = 1 := by
    intro c_α
    have hterm : ∀ k : Fin q,
        pairPowE p h3 eD hr (vStep1 c_α ⟨2 * k.val, by omega⟩)
          (vStep1 c_α ⟨2 * k.val + 1, by omega⟩) ^ f k =
        pairPowE p h3 eD hr y α ^ (f ⟨0, hq_pos⟩ *
          (if k.val = 0 then ((toAdd (cα1Hom c_α)).val : ℤ)
           else qk k * (((toAdd c_y ⟨2 * k.val, by omega⟩).val : ℤ) *
              ((toAdd c_α ⟨2 * k.val + 1, by omega⟩).val : ℤ) -
            ((toAdd c_α ⟨2 * k.val, by omega⟩).val : ℤ) *
              ((toAdd c_y ⟨2 * k.val + 1, by omega⟩).val : ℤ)))) := fun k => by
      have hskew : pairPowE p h3 eD hr α y = (pairPowE p h3 eD hr y α)⁻¹ := by
        have h := pairPowE_self h3 eD hr (y * α)
        rw [map_mul (pairPowE p h3 eD hr), MonoidHom.mul_apply, map_mul, map_mul,
          pairPowE_self, pairPowE_self, one_mul, mul_one] at h
        exact eq_inv_of_mul_eq_one_right h
      by_cases hk : k.val = 0
      · have hk0 : k = ⟨0, hq_pos⟩ := Fin.ext hk
        subst hk0
        have he0 : vStep1 c_α ⟨2 * 0, by omega⟩ = y := by
          simp [vStep1, yFixed, yBase, yRow, αStep1]
        have ho0 : vStep1 c_α ⟨2 * 0 + 1, by omega⟩ =
            y ^ (toAdd c_y ⟨2 * 0 + 1, by omega⟩).val * α ^ (toAdd (cα1Hom c_α)).val := by
          simp [vStep1, yFixed, yBase, yRow, αStep1]
        simp only [↓reduceIte]
        rw [he0, ho0, map_mul, map_pow, map_pow, pairPowE_self, one_pow,
          one_mul, ← zpow_natCast, ← zpow_mul, mul_comm]
      · have hge2a : 2 ≤ 2 * k.val := by omega
        have hge2b : 2 ≤ 2 * k.val + 1 := by omega
        have hne0a : 2 * k.val ≠ 0 := by omega
        have hne1a : 2 * k.val ≠ 1 := by omega
        have hek : vStep1 c_α ⟨2 * k.val, by omega⟩ =
            y ^ (toAdd c_y ⟨2 * k.val, by omega⟩).val *
              α ^ (toAdd c_α ⟨2 * k.val, by omega⟩).val := by
          simp [vStep1, yFixed, yBase, yRow, αStep1, hne0a, hne1a, hge2a]
        have hok : vStep1 c_α ⟨2 * k.val + 1, by omega⟩ =
            y ^ (toAdd c_y ⟨2 * k.val + 1, by omega⟩).val *
              α ^ (toAdd c_α ⟨2 * k.val + 1, by omega⟩).val := by
          simp [vStep1, yFixed, yBase, yRow, αStep1, hk, hge2b]
        have hpow_yα : ∀ a b : ℕ, pairPowE p h3 eD hr (y ^ a) (α ^ b) =
            pairPowE p h3 eD hr y α ^ (a * b : ℕ) := fun a b => by
          rw [map_pow (pairPowE p h3 eD hr) y a, MonoidHom.pow_apply, map_pow, ← pow_mul, mul_comm]
        have hpow_αy : ∀ a b : ℕ, pairPowE p h3 eD hr (α ^ a) (y ^ b) =
            (pairPowE p h3 eD hr y α ^ (a * b : ℕ))⁻¹ := fun a b => by
          rw [map_pow (pairPowE p h3 eD hr) α a, MonoidHom.pow_apply, map_pow, hskew,
            inv_pow, inv_pow, ← pow_mul, mul_comm]
        have hpow_yy : ∀ a b : ℕ, pairPowE p h3 eD hr (y ^ a) (y ^ b) = 1 := fun a b => by
          rw [map_pow (pairPowE p h3 eD hr) y a, MonoidHom.pow_apply, map_pow, pairPowE_self,
            one_pow, one_pow]
        have hpow_αα : ∀ a b : ℕ, pairPowE p h3 eD hr (α ^ a) (α ^ b) = 1 := fun a b => by
          rw [map_pow (pairPowE p h3 eD hr) α a, MonoidHom.pow_apply, map_pow, pairPowE_self,
            one_pow, one_pow]
        rw [hek, hok, ite_eq_right hk, hfk_eq k,
          map_mul (pairPowE p h3 eD hr), MonoidHom.mul_apply, map_mul, map_mul,
          hpow_yy, hpow_αα, hpow_yα, hpow_αy, one_mul, mul_one,
          mul_zpow, inv_zpow,
          ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_neg, ← zpow_add]
        congr 1; push_cast; ring
    change ∏ k ∈ (Finset.univ : Finset (Fin q)),
        pairPowE p h3 eD hr (vStep1 c_α ⟨2 * k.val, by omega⟩)
          (vStep1 c_α ⟨2 * k.val + 1, by omega⟩) ^ f k = 1
    simp_rw [hterm]
    have hprod_zpow : ∀ (s : Finset (Fin q)) (g : ESub p h3 r) (e : Fin q → ℤ),
        ∏ i ∈ s, g ^ e i = g ^ ∑ i ∈ s, e i := fun s g e => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]
    refine (hprod_zpow Finset.univ (pairPowE p h3 eD hr y α) _).trans ?_
    have hexp_MV : pairPowE p h3 eD hr y α ^ (MV : ℤ) = 1 := by
      rw [zpow_natCast, ← map_pow, Monoid.pow_exponent_eq_one α, map_one]
    have hdvd_MV : (MV : ℤ) ∣ ∑ k : Fin q, f ⟨0, hq_pos⟩ *
        (if k.val = 0 then ((toAdd (cα1Hom c_α)).val : ℤ)
         else qk k * (((toAdd c_y ⟨2 * k.val, by omega⟩).val : ℤ) *
            ((toAdd c_α ⟨2 * k.val + 1, by omega⟩).val : ℤ) -
          ((toAdd c_α ⟨2 * k.val, by omega⟩).val : ℤ) *
            ((toAdd c_y ⟨2 * k.val + 1, by omega⟩).val : ℤ))) := by
      let term : Fin q → ℤ := fun k =>
        if k.val = 0 then ((toAdd (cα1Hom c_α)).val : ℤ)
        else qk k * (((toAdd c_y ⟨2 * k.val, by omega⟩).val : ℤ) *
            ((toAdd c_α ⟨2 * k.val + 1, by omega⟩).val : ℤ) -
          ((toAdd c_α ⟨2 * k.val, by omega⟩).val : ℤ) *
            ((toAdd c_y ⟨2 * k.val + 1, by omega⟩).val : ℤ))
      change (MV : ℤ) ∣ ∑ k : Fin q, f ⟨0, hq_pos⟩ * term k
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← Finset.mul_sum, Int.cast_mul]
      suffices h0 : ((∑ k : Fin q, term k : ℤ) : ZMod MV) = 0 by
        rw [h0, mul_zero]
      rw [Int.cast_sum]
      have hsplit0 := Finset.add_sum_erase Finset.univ (fun k : Fin q => (term k : ZMod MV))
        (Finset.mem_univ (⟨0, hq_pos⟩ : Fin q))
      rw [← hsplit0]
      have hfirst : (term ⟨0, hq_pos⟩ : ZMod MV) = toAdd (cα1Hom c_α) := by
        simp [term]
      have hrest : ∑ k ∈ Finset.univ.erase (⟨0, hq_pos⟩ : Fin q), (term k : ZMod MV) =
          ∑ k : Fin q, if k.val = 0 then (0 : ZMod MV) else
            (qk k : ZMod MV) *
              (toAdd c_y ⟨2 * k.val, by omega⟩ * toAdd c_α ⟨2 * k.val + 1, by omega⟩ -
               toAdd c_α ⟨2 * k.val, by omega⟩ * toAdd c_y ⟨2 * k.val + 1, by omega⟩) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hq_pos⟩ : Fin q))]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkne : k.val ≠ 0 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
        simp [term, hkne]
      rw [hfirst, hrest]
      change -(∑ k : Fin q, _) + ∑ k : Fin q, _ = 0
      rw [neg_add_cancel]
    obtain ⟨t, ht⟩ := hdvd_MV
    rw [ht, zpow_mul, hexp_MV, one_zpow]
  refine And.intro hpair_cancel ?_
  let πNA : ESub p h3 r →* EModNA h3 hpr1_n := QuotientGroup.mk' (nAInE h3 hpr1_n)
  let val1 : Row → DPrime h3 hpr1_n := fun c_α =>
    ⟨πNA (sliceValueHabE h3 eD hr hq W hpr1_n f 1 (vStep1 c_α)), by
      rw [sliceValueHabE_one_left, hpair_cancel c_α, one_mul]
      exact ⟨_, SetLike.coe_mem _, rfl⟩⟩
  have hval1_one : val1 1 = 1 := by
    apply Subtype.ext
    change πNA (sliceValueHabE h3 eD hr hq W hpr1_n f 1 (vStep1 1)) = 1
    rw [sliceValueHabE_one_left, hpair_cancel 1, one_mul]
    have hα1 : αStep1 1 = 1 := map_one αStep1
    have hv1 : vStep1 1 = yFixed := by simp [vStep1, hα1]
    rw [hv1]
    have htr1 : (cubicTailDInE p h3 r (fun a b c => W.c (a.succ, b.succ, c.succ))
        yFixed yFixed yFixed : ESub p h3 r) = 1 := by
      apply Subtype.ext; apply Subtype.ext
      change (cubicTail h3 (fun a b c => W.c (a.succ, b.succ, c.succ)) yFixed yFixed yFixed : G) = 1
      have h0 :
          cubicTail h3 (fun a b c => W.c (a.succ, b.succ, c.succ)) yFixed yFixed yFixed = 1 := by
        change ∏ i : Fin mW, ∏ j : Fin mW, ∏ k : Fin mW,
          tripleV h3 (yFixed i) (yFixed j) (yFixed k) ^ W.c (i.succ, j.succ, k.succ) = 1
        refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ =>
          Finset.prod_eq_one fun k _ => ?_
        have hyi : ∃ n : ℕ, yFixed i = y ^ n := by
          by_cases hi : i.val = 0
          · exact ⟨1, by simp [yFixed, yBase, yRow, hi]⟩
          · exact ⟨(toAdd c_y i).val, by simp [yFixed, yBase, yRow, hi]⟩
        have hyj : ∃ n : ℕ, yFixed j = y ^ n := by
          by_cases hj : j.val = 0
          · exact ⟨1, by simp [yFixed, yBase, yRow, hj]⟩
          · exact ⟨(toAdd c_y j).val, by simp [yFixed, yBase, yRow, hj]⟩
        obtain ⟨ni, hni⟩ := hyi; obtain ⟨nj, hnj⟩ := hyj
        rw [hni, hnj, map_pow (tripleV h3), MonoidHom.pow_apply, MonoidHom.pow_apply, map_pow,
          MonoidHom.pow_apply, tripleV_self, one_pow, one_pow, one_zpow]
      rw [h0]; rfl
    rw [htr1, map_one]
  let dStar : DPrime h3 hpr1_n :=
    ⟨πNA (((DInE_equiv_thirdLayer p h3 r).symm (tripleV h3 y α α) : DInE p h3 r) : ESub p h3 r),
     ⟨_, SetLike.coe_mem _, rfl⟩⟩
  have hval1_poly : ∀ χ : ModPVec p (DPrime h3 hpr1_n) →ₗ[ZMod p] ZMod p,
      IsPolyMap p 2 (fun c_α : Row => χ (ModPVec.mk p (val1 c_α))) ∧
      (χ (ModPVec.mk p dStar) = 0 →
        IsPolyMap p 1 (fun c_α : Row => χ (ModPVec.mk p (val1 c_α)))) := by
    intro χ
    let cubToD' : thirdLayer (⊤ : Subgroup G) →* DPrime h3 hpr1_n :=
      MonoidHom.mk' (fun d => ⟨πNA (((DInE_equiv_thirdLayer p h3 r).symm d : DInE p h3 r) :
        ESub p h3 r), ⟨_, SetLike.coe_mem _, rfl⟩⟩) fun _ _ => by
        apply Subtype.ext; change πNA _ = πNA _ * πNA _; rw [← map_mul]; rfl
    let χD : thirdLayer (⊤ : Subgroup G) →* Multiplicative (ZMod p) :=
      MonoidHom.mk' (fun d => ofAdd (χ (ModPVec.mk p (cubToD' d)))) fun _ _ => by
        rw [map_mul, ModPVec.mk_mul, map_add, ofAdd_add]
    let T := cubicTail h3 (fun a b c => W.c (a.succ, b.succ, c.succ))
    let Tχ := (MonoidHom.compHom (MonoidHom.compHom χD)).comp T
    have hval1_eq : ∀ c_α : Row,
        χ (ModPVec.mk p (val1 c_α)) =
          toAdd (χD (T (yFixed * αStep1 c_α) (yFixed * αStep1 c_α) (yFixed * αStep1 c_α))) :=
      fun c_α => by
        have h1 : val1 c_α = cubToD' (T (yFixed * αStep1 c_α) (yFixed * αStep1 c_α)
            (yFixed * αStep1 c_α)) := by
          apply Subtype.ext
          change πNA (sliceValueHabE h3 eD hr hq W hpr1_n f 1 (vStep1 c_α)) = _
          rw [sliceValueHabE_one_left, hpair_cancel c_α, one_mul]
          rfl
        rw [h1]; rfl
    have hTyy : ∀ w : Fin mW → V, T yFixed yFixed w = 1 := fun w => by
      change ∏ i : Fin mW, ∏ j : Fin mW, ∏ k : Fin mW,
        tripleV h3 (yFixed i) (yFixed j) (w k) ^ W.c (i.succ, j.succ, k.succ) = 1
      refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ =>
        Finset.prod_eq_one fun k _ => ?_
      have hyi : ∃ n : ℕ, yFixed i = y ^ n := by
        by_cases hi : i.val = 0
        · exact ⟨1, by simp [yFixed, yBase, yRow, hi]⟩
        · exact ⟨(toAdd c_y i).val, by simp [yFixed, yBase, yRow, hi]⟩
      have hyj : ∃ n : ℕ, yFixed j = y ^ n := by
        by_cases hj : j.val = 0
        · exact ⟨1, by simp [yFixed, yBase, yRow, hj]⟩
        · exact ⟨(toAdd c_y j).val, by simp [yFixed, yBase, yRow, hj]⟩
      obtain ⟨ni, hni⟩ := hyi; obtain ⟨nj, hnj⟩ := hyj
      rw [hni, hnj, map_pow (tripleV h3), MonoidHom.pow_apply, MonoidHom.pow_apply, map_pow,
        MonoidHom.pow_apply, tripleV_self, one_pow, one_pow, one_zpow]
    have hTαα : ∀ c_α : Row, ∀ w : Fin mW → V, T (αStep1 c_α) (αStep1 c_α) w = 1 := fun c_α w => by
      change ∏ i : Fin mW, ∏ j : Fin mW, ∏ k : Fin mW,
        tripleV h3 (αStep1 c_α i) (αStep1 c_α j) (w k) ^ W.c (i.succ, j.succ, k.succ) = 1
      refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ =>
        Finset.prod_eq_one fun k _ => ?_
      have hαi : ∃ n : ℕ, αStep1 c_α i = α ^ n := by
        change ∃ n : ℕ, (if i.val = 1 then α ^ (toAdd (cα1Hom c_α)).val
          else if 2 ≤ i.val then α ^ (toAdd c_α i).val else 1) = α ^ n
        split_ifs
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
        · exact ⟨0, (pow_zero α).symm⟩
      have hαj : ∃ n : ℕ, αStep1 c_α j = α ^ n := by
        change ∃ n : ℕ, (if j.val = 1 then α ^ (toAdd (cα1Hom c_α)).val
          else if 2 ≤ j.val then α ^ (toAdd c_α j).val else 1) = α ^ n
        split_ifs
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
        · exact ⟨0, (pow_zero α).symm⟩
      obtain ⟨ni, hni⟩ := hαi; obtain ⟨nj, hnj⟩ := hαj
      rw [hni, hnj, map_pow (tripleV h3), MonoidHom.pow_apply, MonoidHom.pow_apply, map_pow,
        MonoidHom.pow_apply, tripleV_self, one_pow, one_pow, one_zpow]
    have hexpand : ∀ c_α : Row,
        χ (ModPVec.mk p (val1 c_α)) =
          toAdd (Tχ yFixed (αStep1 c_α) yFixed) + toAdd (Tχ (αStep1 c_α) yFixed yFixed) +
          toAdd (Tχ yFixed (αStep1 c_α) (αStep1 c_α)) +
          toAdd (Tχ (αStep1 c_α) yFixed (αStep1 c_α)) := fun c_α => by
      rw [hval1_eq c_α]
      have h1 : T (yFixed * αStep1 c_α) (yFixed * αStep1 c_α) (yFixed * αStep1 c_α) =
          T yFixed (αStep1 c_α) yFixed * T (αStep1 c_α) yFixed yFixed *
          T yFixed (αStep1 c_α) (αStep1 c_α) * T (αStep1 c_α) yFixed (αStep1 c_α) := by
        simp only [map_mul, MonoidHom.mul_apply, hTyy, hTαα, one_mul, mul_one]
        ac_rfl
      rw [h1, map_mul χD, map_mul χD, map_mul χD, toAdd_mul, toAdd_mul, toAdd_mul]; rfl
    have hlin_a : IsPolyMap p 1 (fun c_α : Row => toAdd (Tχ yFixed (αStep1 c_α) yFixed)) :=
      IsPolyMap.hom (MonoidHom.mk' (fun c_α => Tχ yFixed (αStep1 c_α) yFixed) fun _ _ => by
        simp only [map_mul, MonoidHom.mul_apply])
    have hlin_b : IsPolyMap p 1 (fun c_α : Row => toAdd (Tχ (αStep1 c_α) yFixed yFixed)) :=
      IsPolyMap.hom (MonoidHom.mk' (fun c_α => Tχ (αStep1 c_α) yFixed yFixed) fun _ _ => by
        simp only [map_mul, MonoidHom.mul_apply])
    have hquad_a : IsPolyMap p 2 (fun c_α : Row =>
        toAdd (Tχ yFixed (αStep1 c_α) (αStep1 c_α))) :=
      IsPolyMap.bilin (Tχ yFixed) αStep1 αStep1
    have hquad_b : IsPolyMap p 2 (fun c_α : Row =>
        toAdd (Tχ (αStep1 c_α) yFixed (αStep1 c_α))) :=
      IsPolyMap.bilin (MonoidHom.mk' (fun u => MonoidHom.mk' (fun w => Tχ u yFixed w)
        fun w₁ w₂ => map_mul (Tχ u yFixed) w₁ w₂)
        fun u₁ u₂ => MonoidHom.ext fun w => by
          change Tχ (u₁ * u₂) yFixed w = Tχ u₁ yFixed w * Tχ u₂ yFixed w
          simp only [map_mul, MonoidHom.mul_apply])
        αStep1 αStep1
    constructor
    · rw [funext hexpand]
      exact (((hlin_a.mono (by norm_num)).add (hlin_b.mono (by norm_num))).add hquad_a).add hquad_b
    · intro hkill
      have hkillD : χD (tripleV h3 y α α) = 1 := by
        apply toAdd.injective; rw [toAdd_one]; exact hkill
      have hkillD' : χD (tripleV h3 α y α) = 1 := by
        have hskew : tripleV h3 α y α = (tripleV h3 y α α)⁻¹ := by
          have h := tripleV_self h3 (y * α) α
          rw [map_mul (tripleV h3), MonoidHom.mul_apply, MonoidHom.mul_apply,
            map_mul, MonoidHom.mul_apply, map_mul, MonoidHom.mul_apply,
            tripleV_self, tripleV_self, one_mul, mul_one] at h
          exact eq_inv_of_mul_eq_one_right h
        rw [hskew, map_inv, hkillD, inv_one]
      have hα_pow : ∀ (c_α : Row) (i : Fin mW), ∃ n : ℕ, αStep1 c_α i = α ^ n := fun c_α i => by
        change ∃ n : ℕ, (if i.val = 1 then α ^ (toAdd (cα1Hom c_α)).val
          else if 2 ≤ i.val then α ^ (toAdd c_α i).val else 1) = α ^ n
        split_ifs
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
        · exact ⟨0, (pow_zero α).symm⟩
      have hy_pow : ∀ i : Fin mW, ∃ n : ℕ, yFixed i = y ^ n := fun i => by
        by_cases hi : i.val = 0
        · exact ⟨1, by simp [yFixed, yBase, yRow, hi]⟩
        · exact ⟨(toAdd c_y i).val, by simp [yFixed, yBase, yRow, hi]⟩
      have htr_pow : ∀ (u₁ u₂ u₃ : V) (a₁ a₂ a₃ : ℕ),
          tripleV h3 (u₁ ^ a₁) (u₂ ^ a₂) (u₃ ^ a₃) = ((tripleV h3 u₁ u₂ u₃ ^ a₃) ^ a₂) ^ a₁ :=
        fun u₁ u₂ u₃ a₁ a₂ a₃ => by
          rw [map_pow (tripleV h3) u₁ a₁, MonoidHom.pow_apply, MonoidHom.pow_apply,
            map_pow (tripleV h3 u₁) u₂ a₂, MonoidHom.pow_apply,
            map_pow (tripleV h3 u₁ u₂) u₃ a₃]
      have hq1_0 : ∀ c_α : Row, toAdd (Tχ yFixed (αStep1 c_α) (αStep1 c_α)) = 0 := fun c_α => by
        have h1 : Tχ yFixed (αStep1 c_α) (αStep1 c_α) = 1 := by
          change χD (∏ i : Fin mW, ∏ j : Fin mW, ∏ k : Fin mW,
            tripleV h3 (yFixed i) (αStep1 c_α j) (αStep1 c_α k) ^ _) = 1
          rw [map_prod]; refine Finset.prod_eq_one fun i _ => ?_
          rw [map_prod]; refine Finset.prod_eq_one fun j _ => ?_
          rw [map_prod]; refine Finset.prod_eq_one fun k _ => ?_
          obtain ⟨ni, hni⟩ := hy_pow i
          obtain ⟨nj, hnj⟩ := hα_pow c_α j
          obtain ⟨nk, hnk⟩ := hα_pow c_α k
          rw [hni, hnj, hnk, htr_pow, map_zpow χD, map_pow χD, map_pow χD, map_pow χD,
            hkillD, one_pow, one_pow, one_pow, one_zpow]
        rw [h1, toAdd_one]
      have hq2_0 : ∀ c_α : Row, toAdd (Tχ (αStep1 c_α) yFixed (αStep1 c_α)) = 0 := fun c_α => by
        have h1 : Tχ (αStep1 c_α) yFixed (αStep1 c_α) = 1 := by
          change χD (∏ i : Fin mW, ∏ j : Fin mW, ∏ k : Fin mW,
            tripleV h3 (αStep1 c_α i) (yFixed j) (αStep1 c_α k) ^ _) = 1
          rw [map_prod]; refine Finset.prod_eq_one fun i _ => ?_
          rw [map_prod]; refine Finset.prod_eq_one fun j _ => ?_
          rw [map_prod]; refine Finset.prod_eq_one fun k _ => ?_
          obtain ⟨ni, hni⟩ := hα_pow c_α i
          obtain ⟨nj, hnj⟩ := hy_pow j
          obtain ⟨nk, hnk⟩ := hα_pow c_α k
          rw [hni, hnj, hnk, htr_pow, map_zpow χD, map_pow χD, map_pow χD, map_pow χD,
            hkillD', one_pow, one_pow, one_pow, one_zpow]
        rw [h1, toAdd_one]
      have hfun : (fun c_α : Row => χ (ModPVec.mk p (val1 c_α))) =
          fun c_α => toAdd (Tχ yFixed (αStep1 c_α) yFixed) +
            toAdd (Tχ (αStep1 c_α) yFixed yFixed) := funext fun c_α => by
        rw [hexpand c_α, hq1_0, hq2_0, add_zero, add_zero]
      rw [hfun]
      exact hlin_a.add hlin_b
  have hstep1 : Nat.card Row ≤ p ^ (δ' + 1) * Nat.card {c_α : Row // val1 c_α = 1} := by
    have h := card_zeros_elem_poly_one_distinguished hRow_pg (DPrime_pow_p h3 eD hpr1_n)
      δ' hcardD' (d_lo := 1) (d_hi := 2) (by norm_num) dStar val1 hval1_one
      (fun χ => (hval1_poly χ).1) (fun χ hk => (hval1_poly χ).2 hk)
    simpa [one_mul] using h
  refine hstep1.trans (Nat.mul_le_mul_left _ (le_of_eq (Nat.card_congr
    (Equiv.subtypeEquivRight fun c_α => by
      constructor
      · intro h; exact (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val h)
      · intro h; exact Subtype.ext ((QuotientGroup.eq_one_iff _).mpr h)))))

private lemma cost_four_row_s4_step2_poly {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {W : WordForm mW}
    {r : ℕ} (hr : 1 ≤ r) (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (f : Fin q → ℤ) (y : G ⧸ commutator G)
    (v0 : Fin mW → G ⧸ commutator G)
    {K : Type*} [CommGroup K]
    (projX : K →* Hab p G r)
    (projLong projSh projAll : letI := commutatorQuotientCommGroup G
      K →* (Fin mW → G ⧸ commutator G))
    (hpair_sh_R : letI := commutatorQuotientCommGroup G; letI := ESubCommGroup p h3 r
      ∀ (v : Fin mW → G ⧸ commutator G) (w : K),
      pairPart hq (pairPowE p h3 eD hr) f v (projSh w) ∈ DInE p h3 r)
    (hpair_sh_L : letI := commutatorQuotientCommGroup G; letI := ESubCommGroup p h3 r
      ∀ (w : K) (v : Fin mW → G ⧸ commutator G),
      pairPart hq (pairPowE p h3 eD hr) f (projSh w) v ∈ DInE p h3 r)
    (hlin_DInE : letI := commutatorQuotientCommGroup G; letI := ESubCommGroup p h3 r
      letI := commutatorQuotientCommGroup (HSub p G r)
      ∀ (x : Hab p G r) (v : Fin mW → G ⧸ commutator G),
      linPart (bracketHabE h3 eD hr) W.b x v ∈ DInE p h3 r)
    (homA1 : letI := ESubCommGroup p h3 r; K →* QJSub h3 eD hr hpr1_n y)
    (e_bc : letI := ESubCommGroup p h3 r; QJSub h3 eD hr hpr1_n y)
    (quadBC : K → ℤ) (hquadBC_poly : IsPolyMap p 2 fun w : K => (quadBC w : ZMod p))
    (χ : letI := ESubCommGroup p h3 r; ModPVec p (QJSub h3 eD hr hpr1_n y) →ₗ[ZMod p] ZMod p) :
    letI := commutatorQuotientCommGroup G
    letI := ESubCommGroup p h3 r
    letI := commutatorQuotientCommGroup (HSub p G r)
    let πK : ESub p h3 r →* EModK h3 eD hr hpr1_n y := QuotientGroup.mk' (KSub h3 eD hr hpr1_n y)
    let toD'' : DInE p h3 r →* QJSub h3 eD hr hpr1_n y :=
      MonoidHom.mk' (fun d => ⟨πK d.1, ⟨d.1, Subgroup.mem_sup_left (Subgroup.mem_sup_right d.2),
        rfl⟩⟩) fun a b => Subtype.ext (map_mul πK a.1 b.1)
    let T := cubicTailDInE p h3 r (fun a b c => W.c (a.succ, b.succ, c.succ))
    let val2 : K → QJSub h3 eD hr hpr1_n y := fun w =>
      homA1 w * e_bc ^ quadBC w *
      toD'' ⟨linPart (bracketHabE h3 eD hr) W.b (projX w) (v0 * projAll w), hlin_DInE _ _⟩ *
      toD'' ⟨pairPart hq (pairPowE p h3 eD hr) f (v0 * projLong w) (projSh w), hpair_sh_R _ _⟩ *
      toD'' ⟨pairPart hq (pairPowE p h3 eD hr) f (projSh w) (v0 * projAll w), hpair_sh_L _ _⟩ *
      toD'' (T (v0 * projAll w) (v0 * projAll w) (v0 * projAll w))
    IsPolyMap p 3 (fun w : K => χ (ModPVec.mk p (val2 w))) ∧
    ((∀ d : DInE p h3 r, χ (ModPVec.mk p (toD'' d)) = 0) →
      IsPolyMap p 2 (fun w : K => χ (ModPVec.mk p (val2 w)))) := by
  let := commutatorQuotientCommGroup G
  let := ESubCommGroup p h3 r
  let := commutatorQuotientCommGroup (HSub p G r)
  let V := G ⧸ commutator G
  let πK : ESub p h3 r →* EModK h3 eD hr hpr1_n y := QuotientGroup.mk' (KSub h3 eD hr hpr1_n y)
  let toD'' : DInE p h3 r →* QJSub h3 eD hr hpr1_n y :=
    MonoidHom.mk' (fun d => ⟨πK d.1, ⟨d.1, Subgroup.mem_sup_left (Subgroup.mem_sup_right d.2),
      rfl⟩⟩) fun a b => Subtype.ext (map_mul πK a.1 b.1)
  let T := cubicTailDInE p h3 r (fun a b c => W.c (a.succ, b.succ, c.succ))
  let val2 : K → QJSub h3 eD hr hpr1_n y := fun w =>
    homA1 w * e_bc ^ quadBC w *
    toD'' ⟨linPart (bracketHabE h3 eD hr) W.b (projX w) (v0 * projAll w), hlin_DInE _ _⟩ *
    toD'' ⟨pairPart hq (pairPowE p h3 eD hr) f (v0 * projLong w) (projSh w), hpair_sh_R _ _⟩ *
    toD'' ⟨pairPart hq (pairPowE p h3 eD hr) f (projSh w) (v0 * projAll w), hpair_sh_L _ _⟩ *
    toD'' (T (v0 * projAll w) (v0 * projAll w) (v0 * projAll w))
  let χQ : QJSub h3 eD hr hpr1_n y →* Multiplicative (ZMod p) :=
    MonoidHom.mk' (fun q => ofAdd (χ (ModPVec.mk p q))) fun _ _ => by
      rw [ModPVec.mk_mul, map_add, ofAdd_add]
  let χD : DInE p h3 r →* Multiplicative (ZMod p) := χQ.comp toD''
  have hsplit : ∀ w : K, χ (ModPVec.mk p (val2 w)) =
      toAdd (χQ (homA1 w)) +
      (quadBC w : ZMod p) * χ (ModPVec.mk p e_bc) +
      toAdd (χD ⟨linPart (bracketHabE h3 eD hr) W.b (projX w) (v0 * projAll w), hlin_DInE _ _⟩) +
      toAdd (χD ⟨pairPart hq (pairPowE p h3 eD hr) f (v0 * projLong w) (projSh w),
        hpair_sh_R _ _⟩) +
      toAdd (χD ⟨pairPart hq (pairPowE p h3 eD hr) f (projSh w) (v0 * projAll w),
        hpair_sh_L _ _⟩) +
      toAdd (χD (T (v0 * projAll w) (v0 * projAll w) (v0 * projAll w))) := fun w => by
    simp only [val2, ModPVec.mk_mul, ModPVec.mk_zpow, map_add,
      ← Int.cast_smul_eq_zsmul (ZMod p), map_smul, smul_eq_mul]
    rfl
  have hp1 : IsPolyMap p 2 fun w : K => toAdd (χQ (homA1 w)) :=
    (IsPolyMap.hom (χQ.comp homA1)).mono (by norm_num)
  have hp2 : IsPolyMap p 2 fun w : K => (quadBC w : ZMod p) * χ (ModPVec.mk p e_bc) :=
    (hquadBC_poly.mul (IsPolyMap.const _)).mono (by norm_num)
  let linD : Hab p G r →* (Fin mW → V) →* Multiplicative (ZMod p) :=
    MonoidHom.mk' (fun x => MonoidHom.mk' (fun v =>
      χD ⟨linPart (bracketHabE h3 eD hr) W.b x v, hlin_DInE x v⟩)
      fun _ _ => by rw [← map_mul χD]; congr 1; apply Subtype.ext; exact map_mul _ _ _)
      fun x₁ x₂ => MonoidHom.ext fun v => by
        change χD _ = χD _ * χD _
        rw [← map_mul χD]; congr 1; apply Subtype.ext
        exact DFunLike.congr_fun (map_mul (linPart (bracketHabE h3 eD hr) W.b) x₁ x₂) v
  have hpLin : IsPolyMap p 2 fun w : K => toAdd (linD (projX w) (v0 * projAll w)) := by
    simpa only [one_mul] using IsPolyMap.bilin_affine linD 1 v0 projX projAll
  let pairRD : (Fin mW → V) →* K →* Multiplicative (ZMod p) :=
    MonoidHom.mk' (fun v => MonoidHom.mk' (fun z =>
      χD ⟨pairPart hq (pairPowE p h3 eD hr) f v (projSh z), hpair_sh_R v z⟩)
      fun z₁ z₂ => by
        rw [← map_mul χD]; congr 1; apply Subtype.ext
        change pairPart hq (pairPowE p h3 eD hr) f v (projSh (z₁ * z₂)) = _
        rw [map_mul projSh, map_mul]; rfl)
      fun v₁ v₂ => MonoidHom.ext fun z => by
        change χD _ = χD _ * χD _
        rw [← map_mul χD]; congr 1; apply Subtype.ext
        exact DFunLike.congr_fun
          (map_mul (pairPart hq (pairPowE p h3 eD hr) f) v₁ v₂) (projSh z)
  let pairLD : K →* (Fin mW → V) →* Multiplicative (ZMod p) :=
    MonoidHom.mk' (fun z => MonoidHom.mk' (fun v =>
      χD ⟨pairPart hq (pairPowE p h3 eD hr) f (projSh z) v, hpair_sh_L z v⟩)
      fun v₁ v₂ => by
        rw [← map_mul χD]; congr 1; apply Subtype.ext; exact map_mul _ v₁ v₂)
      fun z₁ z₂ => MonoidHom.ext fun v => by
        change χD _ = χD _ * χD _
        rw [← map_mul χD]; congr 1; apply Subtype.ext
        change pairPart hq (pairPowE p h3 eD hr) f (projSh (z₁ * z₂)) v = _
        rw [map_mul projSh]
        exact DFunLike.congr_fun
          (map_mul (pairPart hq (pairPowE p h3 eD hr) f) (projSh z₁) (projSh z₂)) v
  have hpPairR : IsPolyMap p 2 fun w : K => toAdd (pairRD (v0 * projLong w) w) := by
    simpa only [one_mul, MonoidHom.id_apply] using
      IsPolyMap.bilin_affine pairRD v0 1 projLong (MonoidHom.id K)
  have hpPairL : IsPolyMap p 2 fun w : K => toAdd (pairLD w (v0 * projAll w)) := by
    simpa only [one_mul, MonoidHom.id_apply] using
      IsPolyMap.bilin_affine pairLD 1 v0 (MonoidHom.id K) projAll
  have hpCub : IsPolyMap p 3 fun w : K =>
      toAdd (χD (T (v0 * projAll w) (v0 * projAll w) (v0 * projAll w))) :=
    IsPolyMap.trilin_affine ((MonoidHom.compHom (MonoidHom.compHom χD)).comp T)
      v0 v0 v0 projAll projAll projAll
  constructor
  · rw [funext hsplit]
    exact (((((hp1.mono (by norm_num)).add (hp2.mono (by norm_num))).add
      (hpLin.mono (by norm_num))).add (hpPairR.mono (by norm_num))).add
      (hpPairL.mono (by norm_num))).add hpCub
  · intro hkillD
    have hχD1 : ∀ d : DInE p h3 r, toAdd (χD d) = 0 := fun d => hkillD d
    have hfun : (fun w : K => χ (ModPVec.mk p (val2 w))) =
        fun w => toAdd (χQ (homA1 w)) + (quadBC w : ZMod p) * χ (ModPVec.mk p e_bc) :=
      funext fun w => by
        rw [hsplit w, hχD1, hχD1, hχD1, hχD1, add_zero, add_zero, add_zero, add_zero]
    rw [hfun]
    exact hp1.add hp2

private lemma cost_four_row_s4_step2_layer3 {p : ℕ} [Fact p.Prime]
    {Q : Type*} [CommGroup Q] [Finite Q] (hQ_pow_p : ∀ q : Q, q ^ p = 1)
    (D'' : Subgroup Q) (δ'' q_loss : ℕ) (hcardD'' : Nat.card D'' = p ^ δ'')
    {K : Type*} [CommGroup K] [Finite K] (hK_pg : IsPGroup p K)
    (homA1 : K →* Q) (e_bc : Q) (quadBC : K → ℤ)
    (val2 : K → Q) (hval2_one : val2 1 = 1)
    (hπJ_val2 : ∀ w : K,
      QuotientGroup.mk' D'' (val2 w) =
        QuotientGroup.mk' D'' (homA1 w) * QuotientGroup.mk' D'' e_bc ^ quadBC w)
    (hebc_qloss : QuotientGroup.mk' D'' e_bc ≠ 1 → q_loss = 1)
    (hval2_poly : ∀ χ : ModPVec p Q →ₗ[ZMod p] ZMod p,
      IsPolyMap p 3 (fun w : K => χ (ModPVec.mk p (val2 w))) ∧
      ((∀ d : D'', χ (ModPVec.mk p d.1) = 0) →
        IsPolyMap p 2 (fun w : K => χ (ModPVec.mk p (val2 w))))) :
    Nat.card K ≤ Nat.card (Q ⧸ D'') * p ^ (q_loss + 3 * δ'') * Nat.card {w : K // val2 w = 1} := by
  classical
  have hp : p.Prime := Fact.out
  let πJ : Q →* Q ⧸ D'' := QuotientGroup.mk' D''
  by_cases hbc0 : πJ e_bc = 1
  · let LJ : K →* Q ⧸ D'' := πJ.comp homA1
    have hπJ_eq : ∀ w : K, πJ (val2 w) = LJ w := fun w => by
      rw [hπJ_val2 w, hbc0, one_zpow]
      convert mul_one (LJ w)
    let KR := LJ.ker
    have hKR_pg : IsPGroup p KR := hK_pg.to_subgroup KR
    have hLJ_cost : Nat.card K ≤ Nat.card (Q ⧸ D'') * Nat.card KR := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup LJ.ker
      rw [h1, Nat.card_congr (QuotientGroup.quotientKerEquivRange LJ).toEquiv]
      exact Nat.mul_le_mul_right _
        (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
    let valR : KR → D'' := fun w =>
      ⟨val2 w.1, (QuotientGroup.eq_one_iff (val2 w.1)).mp
        ((hπJ_eq w.1).trans (MonoidHom.mem_ker.mp w.2))⟩
    have hD''_pow_p : ∀ d : D'', d ^ p = 1 := fun d => Subtype.ext (hQ_pow_p d.1)
    have hvalR_poly : ∀ χ : ModPVec p D'' →ₗ[ZMod p] ZMod p,
        IsPolyMap p 3 fun w : KR => χ (ModPVec.mk p (valR w)) := by
      intro χ
      let incLin : ModPVec p D'' →ₗ[ZMod p] ModPVec p Q :=
        ModPVec.liftLinear ((ModPVec.mkHom p Q).comp D''.subtype)
      have hinc_inj : Function.Injective incLin := by
        rw [injective_iff_map_eq_zero]
        intro z hz
        obtain ⟨d, rfl⟩ := ModPVec.mk_surjective p (M := D'') z
        have h1 : d.1 = 1 := (modPVec_mk_eq_zero_of_pow_p hQ_pow_p d.1).mp hz
        have h2 : d = 1 := Subtype.ext h1
        rw [h2, ModPVec.mk_one]
      obtain ⟨W', hW'⟩ := Submodule.exists_isCompl (LinearMap.range incLin)
      let πD := Submodule.projectionOnto (LinearMap.range incLin) W' hW'
      let eqv := LinearEquiv.ofInjective incLin hinc_inj
      let χExt : ModPVec p Q →ₗ[ZMod p] ZMod p := χ.comp (eqv.symm.toLinearMap.comp πD)
      have hχExt_eq : ∀ w : KR,
          χ (ModPVec.mk p (valR w)) = χExt (ModPVec.mk p (val2 w.1)) := fun w => by
        have hmem : ModPVec.mk p (val2 w.1) = incLin (ModPVec.mk p (valR w)) := rfl
        change _ = χ (eqv.symm (πD (ModPVec.mk p (val2 w.1))))
        rw [hmem]
        have hproj : πD (incLin (ModPVec.mk p (valR w))) =
            ⟨incLin (ModPVec.mk p (valR w)), LinearMap.mem_range_self _ _⟩ :=
          Submodule.projectionOnto_apply_left hW' ⟨_, LinearMap.mem_range_self _ _⟩
        rw [hproj]
        congr 1
        exact (eqv.symm_apply_apply (ModPVec.mk p (valR w))).symm
      rw [funext hχExt_eq]
      exact IsPolyMap.comp (hval2_poly χExt).1 KR.subtype
    have hvalR_one : valR 1 = 1 := Subtype.ext hval2_one
    have hKR_cost : Nat.card KR ≤ p ^ (3 * δ'') * Nat.card {w : KR // valR w = 1} :=
      card_zeros_elem_poly_uniform hKR_pg hD''_pow_p δ'' hcardD'' valR hvalR_one hvalR_poly
    have hinjR : Nat.card {w : KR // valR w = 1} ≤ Nat.card {w : K // val2 w = 1} :=
      Nat.card_le_card_of_injective
        (fun w => ⟨w.1.1, congrArg (Subtype.val : D'' → Q) w.2⟩)
        fun a b h => Subtype.ext (Subtype.ext
          (congrArg (Subtype.val : {w : K // val2 w = 1} → K) h))
    calc Nat.card K
        ≤ Nat.card (Q ⧸ D'') * Nat.card KR := hLJ_cost
      _ ≤ Nat.card (Q ⧸ D'') * (p ^ (3 * δ'') * Nat.card {w : KR // valR w = 1}) :=
            Nat.mul_le_mul_left _ hKR_cost
      _ ≤ Nat.card (Q ⧸ D'') * p ^ (q_loss + 3 * δ'') * Nat.card {w : K // val2 w = 1} := by
            have hpow : p ^ (3 * δ'') ≤ p ^ (q_loss + 3 * δ'') :=
              Nat.pow_le_pow_right hp.pos (by omega)
            calc Nat.card (Q ⧸ D'') * (p ^ (3 * δ'') * Nat.card {w : KR // valR w = 1})
                = Nat.card (Q ⧸ D'') * p ^ (3 * δ'') * Nat.card {w : KR // valR w = 1} := by ring
              _ ≤ Nat.card (Q ⧸ D'') * p ^ (q_loss + 3 * δ'') *
                    Nat.card {w : K // val2 w = 1} :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow) hinjR
  · have hqloss1 : q_loss = 1 := hebc_qloss hbc0
    have hJ_pow_p : ∀ q : Q ⧸ D'', q ^ p = 1 := fun q => by
      obtain ⟨q₀, rfl⟩ := QuotientGroup.mk'_surjective D'' q
      rw [← map_pow, hQ_pow_p q₀, map_one]
    have hw_ne : ModPVec.mk p (πJ e_bc) ≠ 0 := fun h0 =>
      hbc0 ((modPVec_mk_eq_zero_of_pow_p hJ_pow_p _).mp h0)
    let Lw : Submodule (ZMod p) (ModPVec p (Q ⧸ D'')) := ZMod p ∙ ModPVec.mk p (πJ e_bc)
    obtain ⟨R, hRcompl⟩ := Submodule.exists_isCompl Lw
    let πR := Submodule.projectionOnto R Lw hRcompl.symm
    let toR_J : Q ⧸ D'' →* Multiplicative R :=
      (AddMonoidHom.toMultiplicative πR.toAddMonoidHom).comp (ModPVec.mkHom p (Q ⧸ D''))
    let LR : K →* Multiplicative R := toR_J.comp (πJ.comp homA1)
    let KR := LR.ker
    have hKR_pg : IsPGroup p KR := hK_pg.to_subgroup KR
    have hcardR_mul : p * Nat.card R = Nat.card (Q ⧸ D'') := by
      have hfin_add := Submodule.finrank_add_eq_of_isCompl hRcompl
      rw [finrank_span_singleton hw_ne] at hfin_add
      have hcardJ : Nat.card (Q ⧸ D'') = p ^ Module.finrank (ZMod p) (ModPVec p (Q ⧸ D'')) := by
        rw [← ModPVec.card_eq_pow_finrank]
        refine Nat.card_congr (Equiv.ofBijective (ModPVec.mk p (M := Q ⧸ D''))
          ⟨?_, ModPVec.mk_surjective p⟩)
        intro a b hab
        have h1 : ModPVec.mk p (a * b⁻¹) = 0 := by
          rw [ModPVec.mk_mul, ModPVec.mk_inv, hab, add_neg_cancel]
        exact mul_inv_eq_one.mp ((modPVec_mk_eq_zero_of_pow_p hJ_pow_p _).mp h1)
      have hcardR : Nat.card R = p ^ Module.finrank (ZMod p) R := by
        let bR := Module.finBasis (ZMod p) R
        have eR := bR.repr.toEquiv.trans Finsupp.equivFunOnFinite
        rw [Nat.card_congr eR, Nat.card_pi, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, Nat.card_zmod]
      rw [hcardJ, hcardR, ← hfin_add, pow_add, pow_one]
    have hLR_cost : p * Nat.card K ≤ Nat.card (Q ⧸ D'') * Nat.card KR := by
      have h1 : Nat.card K ≤ Nat.card R * Nat.card KR := by
        have hq := Subgroup.card_eq_card_quotient_mul_card_subgroup LR.ker
        rw [hq, Nat.card_congr (QuotientGroup.quotientKerEquivRange LR).toEquiv]
        refine Nat.mul_le_mul_right _ ?_
        calc Nat.card LR.range
            ≤ Nat.card (Multiplicative R) :=
              Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
          _ = Nat.card R := Nat.card_congr toAdd
      have h2 := Nat.mul_le_mul_left p h1
      rwa [← mul_assoc, hcardR_mul] at h2
    have htoR_val2 : ∀ w : KR, toR_J (πJ (val2 w.1)) = 1 := fun w => by
      have hbcR : toR_J (πJ e_bc) = 1 := by
        apply toAdd.injective; rw [toAdd_one]
        exact Submodule.projectionOnto_apply_right hRcompl.symm
          ⟨ModPVec.mk p (πJ e_bc), Submodule.mem_span_singleton_self _⟩
      rw [hπJ_val2 w.1, map_mul, map_zpow, hbcR, one_zpow, mul_one]
      exact MonoidHom.mem_ker.mp w.2
    let πLw := Submodule.projectionOnto Lw R hRcompl
    have hdimLw : Module.finrank (ZMod p) Lw = 1 := finrank_span_singleton hw_ne
    let bLw : Module.Basis (Fin 1) (ZMod p) Lw :=
      (Module.finBasis (ZMod p) Lw).reindex (finCongr hdimLw)
    let χ0_J : ModPVec p (Q ⧸ D'') →ₗ[ZMod p] ZMod p := (bLw.coord 0).comp πLw
    let πJLin : ModPVec p Q →ₗ[ZMod p] ModPVec p (Q ⧸ D'') :=
      ModPVec.liftLinear ((ModPVec.mkHom p (Q ⧸ D'')).comp πJ)
    let χ0 : ModPVec p Q →ₗ[ZMod p] ZMod p := χ0_J.comp πJLin
    have hχ0_killD : ∀ d : D'', χ0 (ModPVec.mk p d.1) = 0 := fun d => by
      change χ0_J (ModPVec.mk p (πJ d.1)) = 0
      have h1 : πJ d.1 = 1 := (QuotientGroup.eq_one_iff d.1).mpr d.2
      rw [h1, ModPVec.mk_one, map_zero]
    have hfin_kerJ : Module.finrank (ZMod p) (LinearMap.ker πJLin) = δ'' := by
      have hcard_ker : Nat.card (LinearMap.ker πJLin) = p ^ δ'' := by
        rw [← hcardD'']
        refine Nat.card_congr
          { toFun := fun ⟨z, hz⟩ => by
              let q : Q := (ModPVec.mk_surjective p z).choose
              have hq : ModPVec.mk p q = z := (ModPVec.mk_surjective p z).choose_spec
              have hπq : πJ q = 1 := (modPVec_mk_eq_zero_of_pow_p hJ_pow_p _).mp (by
                change πJLin (ModPVec.mk p q) = 0; rw [hq]; exact LinearMap.mem_ker.mp hz)
              exact ⟨q, (QuotientGroup.eq_one_iff q).mp hπq⟩
            invFun := fun d => ⟨ModPVec.mk p d.1,
              LinearMap.mem_ker.mpr (by
                change ModPVec.mk p (πJ d.1) = 0
                have h1 : πJ d.1 = 1 := (QuotientGroup.eq_one_iff d.1).mpr d.2
                rw [h1, ModPVec.mk_one])⟩
            left_inv := fun ⟨z, _⟩ => Subtype.ext (ModPVec.mk_surjective p z).choose_spec
            right_inv := fun d => Subtype.ext (by
              dsimp only
              have hq := (ModPVec.mk_surjective p (ModPVec.mk p d.1)).choose_spec
              have hdiff : ModPVec.mk p
                  ((ModPVec.mk_surjective p (ModPVec.mk p d.1)).choose * d.1⁻¹) = 0 := by
                rw [ModPVec.mk_mul, ModPVec.mk_inv, hq, add_neg_cancel]
              exact mul_inv_eq_one.mp ((modPVec_mk_eq_zero_of_pow_p hQ_pow_p _).mp hdiff)) }
      have hcard_fin : Nat.card (LinearMap.ker πJLin) =
          p ^ Module.finrank (ZMod p) (LinearMap.ker πJLin) := by
        let bk := Module.finBasis (ZMod p) (LinearMap.ker πJLin)
        have ek := bk.repr.toEquiv.trans Finsupp.equivFunOnFinite
        rw [Nat.card_congr ek, Nat.card_pi, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, Nat.card_zmod]
      exact Nat.pow_right_injective hp.two_le (hcard_fin.symm.trans hcard_ker)
    obtain ⟨W'', hW''⟩ := Submodule.exists_isCompl (LinearMap.ker πJLin)
    let πKer := Submodule.projectionOnto (LinearMap.ker πJLin) W'' hW''
    let bKer : Module.Basis (Fin δ'') (ZMod p) (LinearMap.ker πJLin) :=
      (Module.finBasis (ZMod p) (LinearMap.ker πJLin)).reindex (finCongr hfin_kerJ)
    let χD_list : Fin δ'' → (ModPVec p Q →ₗ[ZMod p] ZMod p) := fun j => (bKer.coord j).comp πKer
    let fSys : Option (Fin δ'') → KR → ZMod p := fun o w =>
      o.elim (χ0 (ModPVec.mk p (val2 w.1))) (fun j => χD_list j (ModPVec.mk p (val2 w.1)))
    let degSys : Option (Fin δ'') → ℕ := fun o => o.elim 2 (fun _ => 3)
    have hsys := card_zeros_system_ge hKR_pg (f := fSys) (k := degSys)
      (fun o => by
        cases o with
        | none => exact IsPolyMap.comp ((hval2_poly χ0).2 hχ0_killD) KR.subtype
        | some j => exact IsPolyMap.comp (hval2_poly (χD_list j)).1 KR.subtype)
      1 (fun o => by cases o <;> simp [fSys, hval2_one, ModPVec.mk_one])
    have hsum_deg : ∑ o : Option (Fin δ''), degSys o = 2 + 3 * δ'' := by
      rw [Fintype.sum_option]
      simp only [degSys, Option.elim_none, Option.elim_some, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_comm δ'' 3]
    rw [hsum_deg] at hsys
    have hsub_eq : Nat.card {w : KR // ∀ o : Option (Fin δ''), fSys o w = 0} ≤
        Nat.card {w : K // val2 w = 1} := by
      refine Nat.card_le_card_of_injective (fun w => ⟨w.1.1, ?_⟩)
        fun a b h => Subtype.ext (Subtype.ext
          (congrArg (Subtype.val : {w : K // val2 w = 1} → K) h))
      rw [← modPVec_mk_eq_zero_of_pow_p hQ_pow_p]
      have hLw0 : πLw (πJLin (ModPVec.mk p (val2 w.1.1))) = 0 := by
        apply bLw.repr.injective; apply Finsupp.ext; intro i; fin_cases i
        rw [map_zero, Finsupp.zero_apply]; exact w.2 none
      have hR0 : πR (πJLin (ModPVec.mk p (val2 w.1.1))) = 0 := by
        have h1 := congrArg toAdd (htoR_val2 w.1)
        change πR (ModPVec.mk p (πJ (val2 w.1.1))) = 0
        exact h1
      have hπJ0 : πJLin (ModPVec.mk p (val2 w.1.1)) = 0 := by
        have hmem : πJLin (ModPVec.mk p (val2 w.1.1)) ∈ Lw ⊔ R := by
          rw [hRcompl.codisjoint.eq_top]; trivial
        obtain ⟨a, ha, b', hb', hab⟩ := Submodule.mem_sup.mp hmem
        have ha0 : a = 0 := by
          have h1 : πLw (a + b') = ⟨a, ha⟩ := by
            rw [map_add, Submodule.projectionOnto_apply_left hRcompl ⟨a, ha⟩,
              Submodule.projectionOnto_apply_right hRcompl ⟨b', hb'⟩, add_zero]
          rw [hab, hLw0] at h1; exact congrArg Subtype.val h1.symm
        have hb0 : b' = 0 := by
          have h1 : πR (a + b') = ⟨b', hb'⟩ := by
            rw [map_add, Submodule.projectionOnto_apply_right hRcompl.symm ⟨a, ha⟩,
              Submodule.projectionOnto_apply_left hRcompl.symm ⟨b', hb'⟩, zero_add]
          rw [hab, hR0] at h1; exact congrArg Subtype.val h1.symm
        rw [← hab, ha0, hb0, add_zero]
      have hmemKer : ModPVec.mk p (val2 w.1.1) ∈ LinearMap.ker πJLin :=
        LinearMap.mem_ker.mpr hπJ0
      have hprojK : πKer (ModPVec.mk p (val2 w.1.1)) = ⟨ModPVec.mk p (val2 w.1.1), hmemKer⟩ :=
        Submodule.projectionOnto_apply_left hW'' ⟨_, hmemKer⟩
      have hKer0 : πKer (ModPVec.mk p (val2 w.1.1)) = 0 := by
        apply bKer.repr.injective; ext j
        rw [map_zero, Finsupp.zero_apply]; exact w.2 (some j)
      rw [hprojK] at hKer0
      exact congrArg Subtype.val hKer0
    have hKR_final : Nat.card KR ≤ p ^ (2 + 3 * δ'') * Nat.card {w : K // val2 w = 1} :=
      hsys.trans (Nat.mul_le_mul_left _ hsub_eq)
    have hmul_p : p * Nat.card K ≤
        p * (Nat.card (Q ⧸ D'') * p ^ (q_loss + 3 * δ'') * Nat.card {w : K // val2 w = 1}) := by
      calc p * Nat.card K
          ≤ Nat.card (Q ⧸ D'') * Nat.card KR := hLR_cost
        _ ≤ Nat.card (Q ⧸ D'') * (p ^ (2 + 3 * δ'') * Nat.card {w : K // val2 w = 1}) :=
              Nat.mul_le_mul_left _ hKR_final
        _ = p * (Nat.card (Q ⧸ D'') * p ^ (q_loss + 3 * δ'') * Nat.card {w : K // val2 w = 1}) := by
              rw [hqloss1, show 2 + 3 * δ'' = (1 + 3 * δ'') + 1 by omega, pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left hmul_p hp.pos

private lemma cost_four_row_s4_step2 {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {W : WordForm mW} (hq_pos : 0 < q)
    {r : ℕ} (hr : 1 ≤ r)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i)
    (hs4 : sI p G r = 4) (f : Fin q → ℤ) (y α b c : G ⧸ commutator G)
    (hρ : rhoI p h3 r (lspaceMk p r y) = 3)
    (hbc_Q : pairPowE p h3 eD hr b c ∈
      Jtilde p h3 eD hr y ⊔ DInE p h3 r ⊔ nAInE h3 hpr1_n)
    (δ'' : ℕ) (hcardD'' : Nat.card (DPrimePrime h3 eD hr hpr1_n y) = p ^ δ'')
    (Q_target : letI := ESubCommGroup p h3 r; Subgroup (QQuot h3 eD hr hpr1_n y))
    (T_short : Subgroup (G ⧸ commutator G)) (hT_short : T_short ≤ torsV p G r)
    (v0 : Fin mW → G ⧸ commutator G)
    (hv0_zero : v0 ⟨0, by omega⟩ = y)
    (hv0_pair : letI := commutatorQuotientCommGroup G; letI := ESubCommGroup p h3 r
      pairPart hq (pairPowE p h3 eD hr) f v0 v0 = 1)
    (hv0_nA : sliceValueHabE h3 eD hr hq W hpr1_n f 1 v0 ∈ nAInE h3 hpr1_n)
    (hQ_x : letI := ESubCommGroup p h3 r
      ∀ x : Hab p G r,
      QuotientGroup.mk' (Jtilde p h3 eD hr y ⊔ DInE p h3 r ⊔ nAInE h3 hpr1_n)
        (powNHomHab h3 eD hr hpr1_n x) ∈ Q_target)
    (hQ_pair0 : letI := ESubCommGroup p h3 r
      ∀ (k : Fin q), 1 ≤ k.val → ∀ w : G ⧸ commutator G,
        QuotientGroup.mk' (Jtilde p h3 eD hr y ⊔ DInE p h3 r ⊔ nAInE h3 hpr1_n)
          (pairPowE p h3 eD hr (v0 ⟨2 * k.val, by omega⟩) w ^ f k) ∈ Q_target ∧
        QuotientGroup.mk' (Jtilde p h3 eD hr y ⊔ DInE p h3 r ⊔ nAInE h3 hpr1_n)
          (pairPowE p h3 eD hr w (v0 ⟨2 * k.val + 1, by omega⟩) ^ f k) ∈ Q_target) :
    letI := commutatorQuotientCommGroup G
    letI := ESubCommGroup p h3 r
    letI := Classical.decEq (Pspace p h3 r)
    let MV := Monoid.exponent (G ⧸ commutator G)
    let Row := Multiplicative (Fin mW → ZMod MV)
    let Short := Fin mW → T_short
    let Z2 := Hab p G r × Multiplicative (ZMod MV) × Row × Row × Short
    let q_loss := if betaPlus p h3 r (lspaceMk p r b) (lspaceMk p r c) = 0 then 0 else 1
    let step2Vec : Z2 → Fin mW → G ⧸ commutator G := fun w i =>
      v0 i * ((if i.val = 1 then α ^ (toAdd w.2.1).val else 1) *
        (if i.val = 0 then 1 else b ^ (toAdd w.2.2.1 i).val) *
        (if i.val = 0 then 1 else c ^ (toAdd w.2.2.2.1 i).val) *
        (if i.val = 0 then 1 else (w.2.2.2.2 i).1))
    Nat.card Z2 ≤
      (Nat.card Q_target * Nat.card (JmodpJ h3 eD hr hpr1_n y) *
          p ^ (q_loss + 3 * δ'')) *
        Nat.card {w₂ : Z2 //
          sliceValueHabE h3 eD hr hq W hpr1_n f w₂.1 (step2Vec w₂) ∈
            KSub h3 eD hr hpr1_n y} := by
  classical
  have hp : p.Prime := Fact.out
  let := commutatorQuotientCommGroup G
  let := derivedCommGroup h3
  let := thirdLayerCommGroup h3
  let := ESubCommGroup p h3 r
  let := commutatorQuotientCommGroup (HSub p G r)
  let V := G ⧸ commutator G
  have hV_pg : IsPGroup p V := hP.to_quotient _
  let MV := Monoid.exponent V
  have hMV_pos : 0 < MV := exponent_pos_of_finite'
  have : NeZero MV := ⟨hMV_pos.ne'⟩
  obtain ⟨_, eV, _, heV⟩ := exists_orderOf_eq_exponent_pgroup hV_pg
  let Row := Multiplicative (Fin mW → ZMod MV)
  let Short := Fin mW → T_short
  let Z2 := Hab p G r × Multiplicative (ZMod MV) × Row × Row × Short
  have hRow_pg : IsPGroup p Row := by
    refine IsPGroup.of_card (n := mW * eV) ?_
    rw [Nat.card_congr toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    rw [show MV = p ^ eV from heV, ← pow_mul, mul_comm]
  have hZMod_pg : IsPGroup p (Multiplicative (ZMod MV)) := by
    refine IsPGroup.of_card (n := eV) ?_
    rw [Nat.card_congr toAdd, Nat.card_zmod]; exact heV
  have hShort_pg : IsPGroup p Short := isPGroup_tuple (hV_pg.to_subgroup T_short)
  have hHab_pg : IsPGroup p (Hab p G r) := (hP.to_subgroup (HSub p G r)).to_quotient _
  have hZ2_pg : IsPGroup p Z2 :=
    isPGroup_prod hHab_pg (isPGroup_prod hZMod_pg (isPGroup_prod hRow_pg
      (isPGroup_prod hRow_pg hShort_pg)))
  have hpow_MV : ∀ (g : V) (a b : ZMod MV),
      g ^ (a + b).val = g ^ a.val * g ^ b.val := fun g a b => by
    rw [← pow_add, ZMod.val_add]
    have hdiv' : (a.val + b.val) % MV + MV * ((a.val + b.val) / MV) = a.val + b.val :=
      Nat.mod_add_div _ MV
    conv_rhs => rw [← hdiv']
    rw [pow_add, pow_mul, Monoid.pow_exponent_eq_one g, one_pow, mul_one]
  let πK : ESub p h3 r →* EModK h3 eD hr hpr1_n y := QuotientGroup.mk' (KSub h3 eD hr hpr1_n y)
  let πQ : ESub p h3 r →* QQuot h3 eD hr hpr1_n y :=
    QuotientGroup.mk' (Jtilde p h3 eD hr y ⊔ DInE p h3 r ⊔ nAInE h3 hpr1_n)
  let q_loss := if betaPlus p h3 r (lspaceMk p r b) (lspaceMk p r c) = 0 then 0 else 1
  let Δα1 : Multiplicative (ZMod MV) →* (Fin mW → V) :=
    MonoidHom.mk' (fun d i => if i.val = 1 then α ^ (toAdd d).val else 1) fun a b =>
      funext fun i => by
        change (if i.val = 1 then α ^ (toAdd (a * b)).val else 1) =
          (if i.val = 1 then α ^ (toAdd a).val else 1) *
            (if i.val = 1 then α ^ (toAdd b).val else 1)
        split_ifs
        · rw [toAdd_mul]; exact hpow_MV α _ _
        · rw [mul_one]
  let rowFrom1 : V → Row →* (Fin mW → V) := fun g =>
    MonoidHom.mk' (fun c_g i => if i.val = 0 then 1 else g ^ (toAdd c_g i).val) fun a b =>
      funext fun i => by
        change (if i.val = 0 then 1 else g ^ (toAdd (a * b) i).val) =
          (if i.val = 0 then 1 else g ^ (toAdd a i).val) *
            (if i.val = 0 then 1 else g ^ (toAdd b i).val)
        split_ifs
        · rw [mul_one]
        · rw [toAdd_mul, Pi.add_apply]; exact hpow_MV g _ _
  let shFrom1 : Short →* (Fin mW → V) :=
    MonoidHom.mk' (fun sh i => if i.val = 0 then 1 else (sh i).1) fun a b =>
      funext fun i => by
        change (if i.val = 0 then 1 else ((a * b) i).1) =
          (if i.val = 0 then 1 else (a i).1) * (if i.val = 0 then 1 else (b i).1)
        split_ifs
        · rw [mul_one]
        · rfl
  let Δlong : Z2 →* (Fin mW → V) :=
    MonoidHom.mk' (fun w => Δα1 w.2.1 * rowFrom1 b w.2.2.1 * rowFrom1 c w.2.2.2.1) fun a b' => by
      change Δα1 (a.2.1 * b'.2.1) * rowFrom1 b (a.2.2.1 * b'.2.2.1) *
          rowFrom1 c (a.2.2.2.1 * b'.2.2.2.1) = _
      rw [map_mul, map_mul, map_mul]; ac_rfl
  let Δsh : Z2 →* (Fin mW → V) := shFrom1.comp
    ((MonoidHom.snd _ _).comp ((MonoidHom.snd _ _).comp ((MonoidHom.snd _ _).comp
      (MonoidHom.snd _ _))))
  let Δall : Z2 →* (Fin mW → V) := Δlong * Δsh
  let A1 : Z2 →* ESub p h3 r :=
    MonoidHom.mk' (fun w => powNHomHab h3 eD hr hpr1_n w.1 *
      pairPart hq (pairPowE p h3 eD hr) f v0 (Δlong w) *
      pairPart hq (pairPowE p h3 eD hr) f (Δlong w) v0) fun a b' => by
        change powNHomHab h3 eD hr hpr1_n (a.1 * b'.1) *
            pairPart hq (pairPowE p h3 eD hr) f v0 (Δlong (a * b')) *
            pairPart hq (pairPowE p h3 eD hr) f (Δlong (a * b')) v0 = _
        rw [map_mul, map_mul Δlong, map_mul, map_mul (pairPart _ _ _), MonoidHom.mul_apply]
        have hmc : ∀ u₁ u₂ u₃ w₁ w₂ w₃ : ESub p h3 r,
            (u₁ * w₁) * (u₂ * w₂) * (u₃ * w₃) = (u₁ * u₂ * u₃) * (w₁ * w₂ * w₃) :=
          fun _ _ _ _ _ _ => by ac_rfl
        exact hmc _ _ _ _ _ _
  let LQ : Z2 →* QQuot h3 eD hr hpr1_n y := πQ.comp A1
  have hLQ_range : ∀ w : Z2, LQ w ∈ Q_target := fun w => by
    change πQ (powNHomHab h3 eD hr hpr1_n w.1 *
      pairPart hq (pairPowE p h3 eD hr) f v0 (Δlong w) *
      pairPart hq (pairPowE p h3 eD hr) f (Δlong w) v0) ∈ Q_target
    rw [map_mul, map_mul]
    refine Q_target.mul_mem (Q_target.mul_mem (hQ_x w.1) ?_) ?_
    · change πQ (∏ k : Fin q, pairPowE p h3 eD hr (v0 ⟨2 * k.val, by omega⟩)
          (Δlong w ⟨2 * k.val + 1, by omega⟩) ^ f k) ∈ Q_target
      rw [map_prod]
      refine Q_target.prod_mem fun k _ => ?_
      by_cases hk : k.val = 0
      · have hv00 : v0 ⟨2 * k.val, by omega⟩ = y := by
          have heq : (⟨2 * k.val, by omega⟩ : Fin mW) = ⟨0, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [heq]; exact hv0_zero
        rw [hv00]
        have h1 : πQ (pairPowE p h3 eD hr y (Δlong w ⟨2 * k.val + 1, by omega⟩) ^ f k) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_left (Subgroup.mem_sup_left
            (zpow_mem (⟨_, rfl⟩ : _ ∈ Jtilde p h3 eD hr y) _)))
        rw [h1]; exact Q_target.one_mem
      · exact (hQ_pair0 k (by omega) _).1
    · change πQ (∏ k : Fin q, pairPowE p h3 eD hr (Δlong w ⟨2 * k.val, by omega⟩)
          (v0 ⟨2 * k.val + 1, by omega⟩) ^ f k) ∈ Q_target
      rw [map_prod]
      refine Q_target.prod_mem fun k _ => ?_
      by_cases hk : k.val = 0
      · have hΔ0 : Δlong w ⟨2 * k.val, by omega⟩ = 1 := by
          simp [Δlong, Δα1, rowFrom1, hk]
        rw [hΔ0, map_one (pairPowE p h3 eD hr), MonoidHom.one_apply, one_zpow, map_one]
        exact Q_target.one_mem
      · exact (hQ_pair0 k (by omega) _).2
  let KQ := LQ.ker
  have hKQ_pg : IsPGroup p KQ := hZ2_pg.to_subgroup KQ
  have hLQ_cost : Nat.card Z2 ≤ Nat.card Q_target * Nat.card KQ := by
    have h1 := card_le_mul_card_ker Q_target LQ hLQ_range
    exact h1.trans (Nat.mul_le_mul_left _ (le_of_eq (Nat.card_congr
      (Equiv.subtypeEquivRight fun _ => MonoidHom.mem_ker.symm))))
  have hpair_Δlong : ∀ w : Z2,
      pairPart hq (pairPowE p h3 eD hr) f (Δlong w) (Δlong w) =
        pairPowE p h3 eD hr b c ^ (∑ k : Fin q, if k.val = 0 then (0 : ℤ) else
          f k * (((toAdd w.2.2.1 ⟨2 * k.val, by omega⟩).val : ℤ) *
              ((toAdd w.2.2.2.1 ⟨2 * k.val + 1, by omega⟩).val : ℤ) -
            ((toAdd w.2.2.2.1 ⟨2 * k.val, by omega⟩).val : ℤ) *
              ((toAdd w.2.2.1 ⟨2 * k.val + 1, by omega⟩).val : ℤ))) := fun w => by
    have hskew_bc : pairPowE p h3 eD hr c b = (pairPowE p h3 eD hr b c)⁻¹ := by
      have h := pairPowE_self h3 eD hr (b * c)
      rw [map_mul (pairPowE p h3 eD hr), MonoidHom.mul_apply, map_mul, map_mul,
        pairPowE_self, pairPowE_self, one_mul, mul_one] at h
      exact eq_inv_of_mul_eq_one_right h
    have hpow_bc : ∀ a₁ a₂ : ℕ, pairPowE p h3 eD hr (b ^ a₁) (c ^ a₂) =
        pairPowE p h3 eD hr b c ^ (a₁ * a₂ : ℕ) := fun a₁ a₂ => by
      rw [map_pow (pairPowE p h3 eD hr) b a₁, MonoidHom.pow_apply, map_pow, ← pow_mul, mul_comm]
    have hpow_cb : ∀ a₁ a₂ : ℕ, pairPowE p h3 eD hr (c ^ a₁) (b ^ a₂) =
        (pairPowE p h3 eD hr b c ^ (a₁ * a₂ : ℕ))⁻¹ := fun a₁ a₂ => by
      rw [map_pow (pairPowE p h3 eD hr) c a₁, MonoidHom.pow_apply, map_pow, hskew_bc,
        inv_pow, inv_pow, ← pow_mul, mul_comm]
    have hpow_bb : ∀ a₁ a₂ : ℕ, pairPowE p h3 eD hr (b ^ a₁) (b ^ a₂) = 1 := fun a₁ a₂ => by
      rw [map_pow (pairPowE p h3 eD hr) b a₁, MonoidHom.pow_apply, map_pow, pairPowE_self,
        one_pow, one_pow]
    have hpow_cc : ∀ a₁ a₂ : ℕ, pairPowE p h3 eD hr (c ^ a₁) (c ^ a₂) = 1 := fun a₁ a₂ => by
      rw [map_pow (pairPowE p h3 eD hr) c a₁, MonoidHom.pow_apply, map_pow, pairPowE_self,
        one_pow, one_pow]
    have hterm : ∀ k : Fin q,
        pairPowE p h3 eD hr (Δlong w ⟨2 * k.val, by omega⟩)
          (Δlong w ⟨2 * k.val + 1, by omega⟩) ^ f k =
        pairPowE p h3 eD hr b c ^ (if k.val = 0 then (0 : ℤ) else
          f k * (((toAdd w.2.2.1 ⟨2 * k.val, by omega⟩).val : ℤ) *
              ((toAdd w.2.2.2.1 ⟨2 * k.val + 1, by omega⟩).val : ℤ) -
            ((toAdd w.2.2.2.1 ⟨2 * k.val, by omega⟩).val : ℤ) *
              ((toAdd w.2.2.1 ⟨2 * k.val + 1, by omega⟩).val : ℤ))) := fun k => by
      by_cases hk : k.val = 0
      · have h0 : Δlong w ⟨2 * k.val, by omega⟩ = 1 := by simp [Δlong, Δα1, rowFrom1, hk]
        rw [h0, ite_eq_left hk, map_one (pairPowE p h3 eD hr), MonoidHom.one_apply,
          one_zpow, zpow_zero]
      · have hne0a : 2 * k.val ≠ 0 := by omega
        have hne1a : 2 * k.val ≠ 1 := by omega
        have ha : Δlong w ⟨2 * k.val, by omega⟩ =
            b ^ (toAdd w.2.2.1 ⟨2 * k.val, by omega⟩).val *
              c ^ (toAdd w.2.2.2.1 ⟨2 * k.val, by omega⟩).val := by
          simp [Δlong, Δα1, rowFrom1, hne0a, hne1a]
        have hb : Δlong w ⟨2 * k.val + 1, by omega⟩ =
            b ^ (toAdd w.2.2.1 ⟨2 * k.val + 1, by omega⟩).val *
              c ^ (toAdd w.2.2.2.1 ⟨2 * k.val + 1, by omega⟩).val := by
          simp [Δlong, Δα1, rowFrom1, hk]
        rw [ha, hb, ite_eq_right hk,
          map_mul (pairPowE p h3 eD hr), MonoidHom.mul_apply, map_mul, map_mul,
          hpow_bb, hpow_cc, hpow_bc, hpow_cb, one_mul, mul_one,
          mul_zpow, inv_zpow,
          ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_neg, ← zpow_add]
        congr 1; push_cast; ring
    change ∏ k ∈ (Finset.univ : Finset (Fin q)),
        pairPowE p h3 eD hr (Δlong w ⟨2 * k.val, by omega⟩)
          (Δlong w ⟨2 * k.val + 1, by omega⟩) ^ f k = _
    simp_rw [hterm]
    have hprod_zpow : ∀ (s : Finset (Fin q)) (g : ESub p h3 r) (e : Fin q → ℤ),
        ∏ i ∈ s, g ^ e i = g ^ ∑ i ∈ s, e i := fun s g e => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]
    exact hprod_zpow Finset.univ (pairPowE p h3 eD hr b c) _
  have hpair_sh_L : ∀ (w : KQ) (v : Fin mW → V),
      pairPart hq (pairPowE p h3 eD hr) f ((Δsh.comp KQ.subtype) w) v ∈ DInE p h3 r := fun w v => by
    change ∏ k : Fin q, pairPowE p h3 eD hr (Δsh w.1 ⟨2 * k.val, by omega⟩)
      (v ⟨2 * k.val + 1, by omega⟩) ^ f k ∈ DInE p h3 r
    refine Subgroup.prod_mem _ fun k _ => zpow_mem ?_ _
    change pairPowE p h3 eD hr
      (if (⟨2 * k.val, by omega⟩ : Fin mW).val = 0 then 1
       else (w.1.2.2.2.2 ⟨2 * k.val, by omega⟩).1)
      (v ⟨2 * k.val + 1, by omega⟩) ∈ DInE p h3 r
    by_cases hk : (⟨2 * k.val, by omega⟩ : Fin mW).val = 0
    · rw [ite_eq_left hk, map_one (pairPowE p h3 eD hr), MonoidHom.one_apply]
      exact Subgroup.one_mem _
    · rw [ite_eq_right hk]
      exact (pairPowE_mem_DInE_of_torsV h3 eD hr (hT_short (w.1.2.2.2.2 _).2) _).1
  have hpair_sh_R : ∀ (v : Fin mW → V) (w : KQ),
      pairPart hq (pairPowE p h3 eD hr) f v ((Δsh.comp KQ.subtype) w) ∈ DInE p h3 r := fun v w => by
    change ∏ k : Fin q, pairPowE p h3 eD hr (v ⟨2 * k.val, by omega⟩)
      (Δsh w.1 ⟨2 * k.val + 1, by omega⟩) ^ f k ∈ DInE p h3 r
    refine Subgroup.prod_mem _ fun k _ => zpow_mem ?_ _
    change pairPowE p h3 eD hr (v ⟨2 * k.val, by omega⟩)
      (if (⟨2 * k.val + 1, by omega⟩ : Fin mW).val = 0 then 1
       else (w.1.2.2.2.2 ⟨2 * k.val + 1, by omega⟩).1) ∈ DInE p h3 r
    have hne : (⟨2 * k.val + 1, by omega⟩ : Fin mW).val ≠ 0 := by dsimp only; omega
    rw [ite_eq_right hne]
    exact (pairPowE_mem_DInE_of_torsV h3 eD hr (hT_short (w.1.2.2.2.2 _).2) _).2
  have hlin_DInE : ∀ (x : Hab p G r) (v : Fin mW → V),
      linPart (bracketHabE h3 eD hr) W.b x v ∈ DInE p h3 r := fun x v => by
    obtain ⟨x₀, rfl⟩ := QuotientGroup.mk'_surjective (commutator (HSub p G r)) x
    exact Subgroup.prod_mem _ fun i _ => bracketHE_zpow_mem_DInE h3 eD hr x₀ (v i) (hdiv i)
  let e_bc : QJSub h3 eD hr hpr1_n y := ⟨πK (pairPowE p h3 eD hr b c), ⟨_, hbc_Q, rfl⟩⟩
  let quadBC : KQ → ℤ := fun w => ∑ k : Fin q, if k.val = 0 then (0 : ℤ) else
    f k * (((toAdd w.1.2.2.1 ⟨2 * k.val, by omega⟩).val : ℤ) *
        ((toAdd w.1.2.2.2.1 ⟨2 * k.val + 1, by omega⟩).val : ℤ) -
      ((toAdd w.1.2.2.2.1 ⟨2 * k.val, by omega⟩).val : ℤ) *
        ((toAdd w.1.2.2.1 ⟨2 * k.val + 1, by omega⟩).val : ℤ))
  let toD'' : DInE p h3 r →* QJSub h3 eD hr hpr1_n y :=
    MonoidHom.mk' (fun d => ⟨πK d.1, ⟨d.1, Subgroup.mem_sup_left (Subgroup.mem_sup_right d.2),
      rfl⟩⟩) fun a b => Subtype.ext (map_mul πK a.1 b.1)
  let homA1 : KQ →* QJSub h3 eD hr hpr1_n y :=
    MonoidHom.mk' (fun w => ⟨πK (A1 w.1), by
      rw [← ker_eModKToQ h3 eD hr hpr1_n y, MonoidHom.mem_ker]
      exact MonoidHom.mem_ker.mp w.2⟩) fun a b => Subtype.ext (by
        change πK (A1 (a.1 * b.1)) = πK (A1 a.1) * πK (A1 b.1)
        rw [map_mul A1, map_mul πK])
  let projX : KQ →* Hab p G r := (MonoidHom.fst _ _).comp KQ.subtype
  let projLong : KQ →* (Fin mW → V) := Δlong.comp KQ.subtype
  let projSh : KQ →* (Fin mW → V) := Δsh.comp KQ.subtype
  let projAll : KQ →* (Fin mW → V) := Δall.comp KQ.subtype
  let T := cubicTailDInE p h3 r (fun a b c => W.c (a.succ, b.succ, c.succ))
  let val2 : KQ → QJSub h3 eD hr hpr1_n y := fun w =>
    homA1 w * e_bc ^ quadBC w *
    toD'' ⟨linPart (bracketHabE h3 eD hr) W.b (projX w) (v0 * projAll w), hlin_DInE _ _⟩ *
    toD'' ⟨pairPart hq (pairPowE p h3 eD hr) f (v0 * projLong w) (projSh w), hpair_sh_R _ _⟩ *
    toD'' ⟨pairPart hq (pairPowE p h3 eD hr) f (projSh w) (v0 * projAll w), hpair_sh_L _ _⟩ *
    toD'' (T (v0 * projAll w) (v0 * projAll w) (v0 * projAll w))
  have hval2_coe : ∀ w : KQ,
      (val2 w : EModK h3 eD hr hpr1_n y) =
        πK (sliceValueHabE h3 eD hr hq W hpr1_n f w.1.1 (v0 * Δall w.1)) := fun w => by
    have hpair_exp : pairPart hq (pairPowE p h3 eD hr) f (v0 * Δall w.1) (v0 * Δall w.1) =
        pairPart hq (pairPowE p h3 eD hr) f v0 v0 *
        pairPart hq (pairPowE p h3 eD hr) f v0 (Δlong w.1) *
        pairPart hq (pairPowE p h3 eD hr) f (Δlong w.1) v0 *
        pairPart hq (pairPowE p h3 eD hr) f (Δlong w.1) (Δlong w.1) *
        pairPart hq (pairPowE p h3 eD hr) f (v0 * Δlong w.1) (Δsh w.1) *
        pairPart hq (pairPowE p h3 eD hr) f (Δsh w.1) (v0 * Δall w.1) := by
      change pairPart hq (pairPowE p h3 eD hr) f (v0 * (Δlong w.1 * Δsh w.1))
          (v0 * (Δlong w.1 * Δsh w.1)) =
        pairPart hq (pairPowE p h3 eD hr) f v0 v0 *
        pairPart hq (pairPowE p h3 eD hr) f v0 (Δlong w.1) *
        pairPart hq (pairPowE p h3 eD hr) f (Δlong w.1) v0 *
        pairPart hq (pairPowE p h3 eD hr) f (Δlong w.1) (Δlong w.1) *
        pairPart hq (pairPowE p h3 eD hr) f (v0 * Δlong w.1) (Δsh w.1) *
        pairPart hq (pairPowE p h3 eD hr) f (Δsh w.1) (v0 * (Δlong w.1 * Δsh w.1))
      simp only [map_mul, MonoidHom.mul_apply, mul_assoc]
      have h9 : ∀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ : ESub p h3 r,
          a₁ * (a₄ * (a₇ * (a₂ * (a₅ * (a₈ * (a₃ * (a₆ * a₉))))))) =
          a₁ * (a₂ * (a₄ * (a₅ * (a₃ * (a₆ * (a₇ * (a₈ * a₉))))))) :=
        fun _ _ _ _ _ _ _ _ _ => by ac_rfl
      exact h9 _ _ _ _ _ _ _ _ _
    unfold sliceValueHabE slicePoly
    rw [hpair_exp, hv0_pair, one_mul, hpair_Δlong w.1]
    simp only [val2, Subgroup.coe_mul, Subgroup.coe_zpow, homA1, e_bc, toD'', A1,
      projX, projLong, projSh, projAll, quadBC, MonoidHom.mk'_apply, MonoidHom.comp_apply,
      MonoidHom.coe_fst, Subgroup.coe_subtype, map_mul, map_zpow]
    ac_rfl
  have hval2_one : val2 1 = 1 := by
    apply Subtype.ext
    rw [hval2_coe 1]
    change πK (sliceValueHabE h3 eD hr hq W hpr1_n f 1 (v0 * Δall 1)) = 1
    rw [map_one, mul_one]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_left hv0_nA)
  have hquadBC_poly : IsPolyMap p 2 fun w : KQ => (quadBC w : ZMod p) := by
    have hcast_eq : ∀ w : KQ, (quadBC w : ZMod p) =
        ∑ k : Fin q, if k.val = 0 then (0 : ZMod p) else
          (f k : ZMod p) *
            (((toAdd w.1.2.2.1 ⟨2 * k.val, by omega⟩).val : ZMod p) *
             ((toAdd w.1.2.2.2.1 ⟨2 * k.val + 1, by omega⟩).val : ZMod p) -
             ((toAdd w.1.2.2.2.1 ⟨2 * k.val, by omega⟩).val : ZMod p) *
             ((toAdd w.1.2.2.1 ⟨2 * k.val + 1, by omega⟩).val : ZMod p)) := fun w => by
      dsimp only [quadBC]
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp
    rw [funext hcast_eq]
    have hcoord_b : ∀ i : Fin mW, IsPolyMap p 1 fun w : KQ =>
        ((toAdd w.1.2.2.1 i).val : ZMod p) := fun i => by
      by_cases hpd : p ∣ MV
      · let φb : KQ →* Multiplicative (ZMod p) :=
          MonoidHom.mk' (fun w : KQ => ofAdd (ZMod.castHom hpd (ZMod p) (toAdd w.1.2.2.1 i)))
            fun a b => by rw [← ofAdd_add, ← map_add]; rfl
        have hfeq : (fun w : KQ => ((toAdd w.1.2.2.1 i).val : ZMod p)) = fun w => toAdd (φb w) :=
          funext fun w => by
            change ((toAdd w.1.2.2.1 i).val : ZMod p) =
              ZMod.castHom hpd (ZMod p) (toAdd w.1.2.2.1 i)
            rw [← map_natCast (ZMod.castHom hpd (ZMod p)), ZMod.natCast_zmod_val]
        rw [hfeq]; exact IsPolyMap.hom φb
      · have heV0 : eV = 0 := by
          by_contra hne
          exact hpd (by rw [show MV = p ^ eV from heV]; exact dvd_pow_self p hne)
        have hMV1 : MV = 1 := by rw [show MV = p ^ eV from heV, heV0, pow_zero]
        have h0 : ∀ w : KQ, ((toAdd w.1.2.2.1 i).val : ZMod p) = 0 := fun w => by
          have hlt : (toAdd w.1.2.2.1 i).val < 1 := hMV1 ▸ (toAdd w.1.2.2.1 i).val_lt
          have : (toAdd w.1.2.2.1 i).val = 0 := by omega
          rw [this, Nat.cast_zero]
        rw [funext h0]; exact (IsPolyMap.const 0).mono (Nat.zero_le 1)
    have hcoord_c : ∀ i : Fin mW, IsPolyMap p 1 fun w : KQ =>
        ((toAdd w.1.2.2.2.1 i).val : ZMod p) := fun i => by
      by_cases hpd : p ∣ MV
      · let φc : KQ →* Multiplicative (ZMod p) :=
          MonoidHom.mk' (fun w : KQ => ofAdd (ZMod.castHom hpd (ZMod p) (toAdd w.1.2.2.2.1 i)))
            fun a b => by rw [← ofAdd_add, ← map_add]; rfl
        have hfeq : (fun w : KQ => ((toAdd w.1.2.2.2.1 i).val : ZMod p)) =
            fun w => toAdd (φc w) := funext fun w => by
          change ((toAdd w.1.2.2.2.1 i).val : ZMod p) =
            ZMod.castHom hpd (ZMod p) (toAdd w.1.2.2.2.1 i)
          rw [← map_natCast (ZMod.castHom hpd (ZMod p)), ZMod.natCast_zmod_val]
        rw [hfeq]; exact IsPolyMap.hom φc
      · have heV0 : eV = 0 := by
          by_contra hne
          exact hpd (by rw [show MV = p ^ eV from heV]; exact dvd_pow_self p hne)
        have hMV1 : MV = 1 := by rw [show MV = p ^ eV from heV, heV0, pow_zero]
        have h0 : ∀ w : KQ, ((toAdd w.1.2.2.2.1 i).val : ZMod p) = 0 := fun w => by
          have hlt : (toAdd w.1.2.2.2.1 i).val < 1 := hMV1 ▸ (toAdd w.1.2.2.2.1 i).val_lt
          have : (toAdd w.1.2.2.2.1 i).val = 0 := by omega
          rw [this, Nat.cast_zero]
        rw [funext h0]; exact (IsPolyMap.const 0).mono (Nat.zero_le 1)
    have hsub : ∀ {f₁ f₂ : KQ → ZMod p} {d : ℕ},
        IsPolyMap p d f₁ → IsPolyMap p d f₂ → IsPolyMap p d fun w => f₁ w - f₂ w :=
      fun {f₁ f₂ _} hf₁ hf₂ => by
        have h1 : (fun w => f₁ w - f₂ w) = fun w => f₁ w + (-1 : ZMod p) * f₂ w :=
          funext fun w => by ring
        rw [h1]
        exact hf₁.add (((IsPolyMap.const (-1 : ZMod p)).mul hf₂).mono (by omega))
    refine IsPolyMap.sum Finset.univ fun k _ => ?_
    by_cases hk : k.val = 0
    · simp only [hk, ↓reduceIte]; exact (IsPolyMap.const 0).mono (Nat.zero_le 2)
    · simp only [hk, ↓reduceIte]
      exact ((IsPolyMap.const (f k : ZMod p)).mul
        (hsub ((hcoord_b _).mul (hcoord_c _)) ((hcoord_c _).mul (hcoord_b _)))).mono (by norm_num)
  have hval2_poly : ∀ χ : ModPVec p (QJSub h3 eD hr hpr1_n y) →ₗ[ZMod p] ZMod p,
      IsPolyMap p 3 (fun w : KQ => χ (ModPVec.mk p (val2 w))) ∧
      ((∀ d : DInE p h3 r, χ (ModPVec.mk p (toD'' d)) = 0) →
        IsPolyMap p 2 (fun w : KQ => χ (ModPVec.mk p (val2 w)))) := fun χ =>
    cost_four_row_s4_step2_poly h3 eD hr hpr1_n f y v0 projX projLong projSh projAll
      hpair_sh_R hpair_sh_L hlin_DInE homA1 e_bc quadBC hquadBC_poly χ
  let πJ : QJSub h3 eD hr hpr1_n y →* JmodpJ h3 eD hr hpr1_n y :=
    QuotientGroup.mk' ((DPrimePrime h3 eD hr hpr1_n y).subgroupOf (QJSub h3 eD hr hpr1_n y))
  have hπJ_val2 : ∀ w : KQ, πJ (val2 w) = πJ (homA1 w) * πJ e_bc ^ quadBC w := fun w => by
    have hD0 : ∀ d : DInE p h3 r, πJ (toD'' d) = 1 := fun d =>
      (QuotientGroup.eq_one_iff _).mpr ⟨d.1, d.2, rfl⟩
    have hm1 : ∀ q : JmodpJ h3 eD hr hpr1_n y, q * 1 = q := fun q => by convert mul_one q
    simp only [val2, map_mul, map_zpow, hD0, hm1]
  have hebc_qloss : πJ e_bc ≠ 1 → q_loss = 1 := fun hbc0 => by
    dsimp only [q_loss]
    refine ite_eq_right fun hβ0 => hbc0 ?_
    refine (QuotientGroup.eq_one_iff _).mpr ?_
    refine mem_DInE_sup_KSub_of_pspace_eq_zero hP h3 eD hr hpr1_n hs4 y hρ hbc_Q ?_
    change pspaceMk p h3 r (ESubToPRW p h3 r (pairPowE p h3 eD hr b c)) = 0
    rw [← EspaceToPspace_mk, EspaceToPspace_pairPowE, hβ0]
  let D''Sub : Subgroup (QJSub h3 eD hr hpr1_n y) :=
    (DPrimePrime h3 eD hr hpr1_n y).subgroupOf (QJSub h3 eD hr hpr1_n y)
  have hcardD''Sub : Nat.card D''Sub = p ^ δ'' := by
    rw [← hcardD'']
    exact Nat.card_congr
      { toFun := fun d => ⟨d.1.1, d.2⟩
        invFun := fun d => ⟨⟨d.1, DPrimePrime_le_QJSub h3 eD hr hpr1_n y d.2⟩, d.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hstep2_KQ : Nat.card KQ ≤
      Nat.card (JmodpJ h3 eD hr hpr1_n y) * p ^ (q_loss + 3 * δ'') *
        Nat.card {w : KQ // val2 w = 1} :=
    cost_four_row_s4_step2_layer3 (QJSub_pow_p h3 eD hr hpr1_n y) D''Sub δ'' q_loss
      hcardD''Sub hKQ_pg homA1 e_bc quadBC val2 hval2_one hπJ_val2 hebc_qloss fun χ =>
        ⟨(hval2_poly χ).1, fun hkill =>
          (hval2_poly χ).2 fun d => hkill ⟨toD'' d, ⟨d.1, d.2, rfl⟩⟩⟩
  have hinj_KQ : Nat.card {w : KQ // val2 w = 1} ≤
      Nat.card {w₂ : Z2 //
        sliceValueHabE h3 eD hr hq W hpr1_n f w₂.1 (v0 * Δall w₂) ∈ KSub h3 eD hr hpr1_n y} :=
    Nat.card_le_card_of_injective
      (fun w => ⟨w.1.1, (QuotientGroup.eq_one_iff _).mp (by
        change πK (sliceValueHabE h3 eD hr hq W hpr1_n f w.1.1.1 (v0 * Δall w.1.1)) = 1
        rw [← hval2_coe w.1, w.2]; rfl)⟩)
      fun a b h => Subtype.ext (Subtype.ext
        (congrArg (Subtype.val : {w₂ : Z2 //
          sliceValueHabE h3 eD hr hq W hpr1_n f w₂.1 (v0 * Δall w₂) ∈ KSub h3 eD hr hpr1_n y} → Z2)
          h))
  calc Nat.card Z2
      ≤ Nat.card Q_target * Nat.card KQ := hLQ_cost
    _ ≤ Nat.card Q_target *
          (Nat.card (JmodpJ h3 eD hr hpr1_n y) * p ^ (q_loss + 3 * δ'') *
            Nat.card {w : KQ // val2 w = 1}) := Nat.mul_le_mul_left _ hstep2_KQ
    _ ≤ (Nat.card Q_target * Nat.card (JmodpJ h3 eD hr hpr1_n y) * p ^ (q_loss + 3 * δ'')) *
          Nat.card {w₂ : Z2 //
            sliceValueHabE h3 eD hr hq W hpr1_n f w₂.1 (v0 * Δall w₂) ∈
              KSub h3 eD hr hpr1_n y} := by
          have := Nat.mul_le_mul_left
            (Nat.card Q_target * Nat.card (JmodpJ h3 eD hr hpr1_n y) * p ^ (q_loss + 3 * δ''))
            hinj_KQ
          linarith

/-- **Unified §27.3 four-row box bound (Eq. `(27.3)`):**
For `sI = 4`, `y : V` with `lspaceMk y ≠ 0` and `rhoI (lspaceMk y) = 3`, complement directions
`α, b, c : V` with `pairPowE b c ∈ J̃(y) + D + nA`, and any fixed `y`-row `c_y`:
if `Q_target ≤ QQuot y` contains all `πQ (powNHomHab x)` and Step-1 `πQ (pairPowE (v0 j) w ^ f k)`
on every Step-1 zero `c_α`, then inside the `c_y`-box the zero density mod `K(y) = nA + pJ̃(y)`
costs at most `|Q_target| · |J ⧸ pJ| · p ^ (δ' + 1 + q_loss + 3 δ'')`, where
`q_loss = 0` if `betaPlus (lspaceMk b) (lspaceMk c) = 0` and `1` otherwise. -/
theorem cost_four_row_s4_box {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    {r : ℕ} (hr : 1 ≤ r) {u : ℤ} (_hu : ¬ (p : ℤ) ∣ u)
    (he : diag ⟨0, hq_pos⟩ = ((p ^ r : ℕ) : ℤ) * u)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i)
    (hs4 : sI p G r = 4) (y α b c : G ⧸ commutator G)
    (hρ : rhoI p h3 r (lspaceMk p r y) = 3)
    (hbc_Q : pairPowE p h3 eD hr b c ∈
      Jtilde p h3 eD hr y ⊔ DInE p h3 r ⊔ nAInE h3 hpr1_n)
    (δ' δ'' : ℕ) (hcardD' : Nat.card (DPrime h3 hpr1_n) = p ^ δ')
    (hcardD'' : Nat.card (DPrimePrime h3 eD hr hpr1_n y) = p ^ δ'')
    (Q_target : letI := ESubCommGroup p h3 r
      Subgroup (QQuot h3 eD hr hpr1_n y))
    (T_short : Subgroup (G ⧸ commutator G)) (hT_short : T_short ≤ torsV p G r)
    (c_y : Multiplicative (Fin mW → ZMod (Monoid.exponent (G ⧸ commutator G))))
    (hQ_x : letI := ESubCommGroup p h3 r
      ∀ x : Hab p G r,
      QuotientGroup.mk' (Jtilde p h3 eD hr y ⊔ DInE p h3 r ⊔ nAInE h3 hpr1_n)
        (powNHomHab h3 eD hr hpr1_n x) ∈ Q_target)
    (hQ_pair :
      letI := commutatorQuotientCommGroup G
      letI := ESubCommGroup p h3 r
      let MV := Monoid.exponent (G ⧸ commutator G)
      let f : Fin q → ℤ := fun k => diag k / ((p ^ r : ℕ) : ℤ)
      let qk : Fin q → ℤ := fun k => diag k / diag ⟨0, hq_pos⟩
      let yBase : Fin mW → G ⧸ commutator G := fun i => if i.val = 0 then y else 1
      let yRow : Fin mW → G ⧸ commutator G := fun i =>
        if i.val = 0 then 1 else y ^ (toAdd c_y i).val
      let cα1 : Multiplicative (Fin mW → ZMod MV) → ZMod MV := fun c_α =>
        - ∑ k : Fin q, if k.val = 0 then 0 else
          (qk k : ZMod MV) *
            (toAdd c_y ⟨2 * k.val, by omega⟩ * toAdd c_α ⟨2 * k.val + 1, by omega⟩ -
             toAdd c_α ⟨2 * k.val, by omega⟩ * toAdd c_y ⟨2 * k.val + 1, by omega⟩)
      let vStep1 : Multiplicative (Fin mW → ZMod MV) → Fin mW → G ⧸ commutator G := fun c_α i =>
        yBase i * yRow i *
          (if i.val = 1 then α ^ (cα1 c_α).val
           else if 2 ≤ i.val then α ^ (toAdd c_α i).val else 1)
      ∀ c_α : Multiplicative (Fin mW → ZMod MV),
        sliceValueHabE h3 eD hr hq W hpr1_n f 1 (vStep1 c_α) ∈ nAInE h3 hpr1_n →
        ∀ (k : Fin q), 1 ≤ k.val → ∀ w : G ⧸ commutator G,
          QuotientGroup.mk' (Jtilde p h3 eD hr y ⊔ DInE p h3 r ⊔ nAInE h3 hpr1_n)
            (pairPowE p h3 eD hr (vStep1 c_α ⟨2 * k.val, by omega⟩) w ^ f k) ∈ Q_target ∧
          QuotientGroup.mk' (Jtilde p h3 eD hr y ⊔ DInE p h3 r ⊔ nAInE h3 hpr1_n)
            (pairPowE p h3 eD hr w (vStep1 c_α ⟨2 * k.val + 1, by omega⟩) ^ f k) ∈ Q_target) :
    letI := commutatorQuotientCommGroup G
    letI := ESubCommGroup p h3 r
    letI := Classical.decEq (Pspace p h3 r)
    let MV := Monoid.exponent (G ⧸ commutator G)
    let f : Fin q → ℤ := fun k => diag k / ((p ^ r : ℕ) : ℤ)
    let Row := Multiplicative (Fin mW → ZMod MV)
    let Short := Fin mW → T_short
    let q_loss := if betaPlus p h3 r (lspaceMk p r b) (lspaceMk p r c) = 0 then 0 else 1
    let boxVec : Row × (Hab p G r × Multiplicative (ZMod MV) × Row × Row × Short) →
        Fin mW → G ⧸ commutator G := fun w i =>
      if i.val = 0 then y
      else y ^ (toAdd c_y i).val *
        (if i.val = 1 then α ^ (toAdd w.2.2.1).val else α ^ (toAdd w.1 i).val) *
        b ^ (toAdd w.2.2.2.1 i).val * c ^ (toAdd w.2.2.2.2.1 i).val * (w.2.2.2.2.2 i).1
    Nat.card (Row × (Hab p G r × Multiplicative (ZMod MV) × Row × Row × Short)) ≤
      (Nat.card Q_target * Nat.card (JmodpJ h3 eD hr hpr1_n y) *
          p ^ (δ' + 1 + q_loss + 3 * δ'')) *
        Nat.card {w : Row × (Hab p G r × Multiplicative (ZMod MV) × Row × Row × Short) //
          sliceValueHabE h3 eD hr hq W hpr1_n f w.2.1 (boxVec w) ∈ KSub h3 eD hr hpr1_n y} := by
  classical
  let := commutatorQuotientCommGroup G
  let := ESubCommGroup p h3 r
  let V := G ⧸ commutator G
  let MV := Monoid.exponent V
  let f : Fin q → ℤ := fun k => diag k / ((p ^ r : ℕ) : ℤ)
  let qk : Fin q → ℤ := fun k => diag k / diag ⟨0, hq_pos⟩
  let Row := Multiplicative (Fin mW → ZMod MV)
  let Short := Fin mW → T_short
  let Z2 := Hab p G r × Multiplicative (ZMod MV) × Row × Row × Short
  let q_loss := if betaPlus p h3 r (lspaceMk p r b) (lspaceMk p r c) = 0 then 0 else 1
  let yBase : Fin mW → V := fun i => if i.val = 0 then y else 1
  let yRow : Fin mW → V := fun i => if i.val = 0 then 1 else y ^ (toAdd c_y i).val
  let cα1 : Row → ZMod MV := fun c_α =>
    - ∑ k : Fin q, if k.val = 0 then 0 else
      (qk k : ZMod MV) *
        (toAdd c_y ⟨2 * k.val, by omega⟩ * toAdd c_α ⟨2 * k.val + 1, by omega⟩ -
         toAdd c_α ⟨2 * k.val, by omega⟩ * toAdd c_y ⟨2 * k.val + 1, by omega⟩)
  let vStep1 : Row → Fin mW → V := fun c_α i =>
    yBase i * yRow i *
      (if i.val = 1 then α ^ (cα1 c_α).val
       else if 2 ≤ i.val then α ^ (toAdd c_α i).val else 1)
  have ⟨hpair_cancel, hstep1⟩ :=
    cost_four_row_s4_step1 hP h3 eD hsmith hq_pos hr he hpr1_n y α δ' hcardD' c_y
  have hpow_MV : ∀ (g : V) (a b : ZMod MV),
      g ^ (a + b).val = g ^ a.val * g ^ b.val := fun g a b => by
    rw [← pow_add, ZMod.val_add]
    have hdiv' : (a.val + b.val) % MV + MV * ((a.val + b.val) / MV) = a.val + b.val :=
      Nat.mod_add_div _ MV
    conv_rhs => rw [← hdiv']
    rw [pow_add, pow_mul, Monoid.pow_exponent_eq_one g, one_pow, mul_one]
  let S1 := {c_α : Row // sliceValueHabE h3 eD hr hq W hpr1_n f 1 (vStep1 c_α) ∈ nAInE h3 hpr1_n}
  let step2Vec : Row → Z2 → Fin mW → V := fun c_α w i =>
    vStep1 c_α i * ((if i.val = 1 then α ^ (toAdd w.2.1).val else 1) *
      (if i.val = 0 then 1 else b ^ (toAdd w.2.2.1 i).val) *
      (if i.val = 0 then 1 else c ^ (toAdd w.2.2.2.1 i).val) *
      (if i.val = 0 then 1 else (w.2.2.2.2 i).1))
  have hstep2 : ∀ c_α : S1,
      Nat.card Z2 ≤
        (Nat.card Q_target * Nat.card (JmodpJ h3 eD hr hpr1_n y) * p ^ (q_loss + 3 * δ'')) *
          Nat.card {w₂ : Z2 //
            sliceValueHabE h3 eD hr hq W hpr1_n f w₂.1 (step2Vec c_α.1 w₂) ∈
              KSub h3 eD hr hpr1_n y} := fun c_α =>
    cost_four_row_s4_step2 hP h3 eD hq_pos hr hpr1_n hdiv hs4 f y α b c hρ hbc_Q
      δ'' hcardD'' Q_target T_short hT_short (vStep1 c_α.1)
      (by simp [vStep1, yBase, yRow]) (hpair_cancel c_α.1) c_α.2 hQ_x (hQ_pair c_α.1 c_α.2)
  let boxVec : Row × Z2 → Fin mW → V := fun w i =>
    if i.val = 0 then y
    else y ^ (toAdd c_y i).val *
      (if i.val = 1 then α ^ (toAdd w.2.2.1).val else α ^ (toAdd w.1 i).val) *
      b ^ (toAdd w.2.2.2.1 i).val * c ^ (toAdd w.2.2.2.2.1 i).val * (w.2.2.2.2.2 i).1
  have hshift_eq : ∀ (c_α : Row) (w₂ : Z2),
      step2Vec c_α w₂ =
        boxVec (c_α, (w₂.1, ofAdd (cα1 c_α) * w₂.2.1, w₂.2.2.1, w₂.2.2.2.1, w₂.2.2.2.2)) := by
    intro c_α w₂; funext i
    by_cases h0 : i.val = 0
    · simp [step2Vec, vStep1, yBase, yRow, boxVec, h0]
    · by_cases h1 : i.val = 1
      · simp only [step2Vec, vStep1, yBase, yRow, boxVec, h1, Nat.one_ne_zero, ↓reduceIte, one_mul]
        rw [toAdd_mul, toAdd_ofAdd, hpow_MV α]
        simp only [mul_assoc]
      · have hge2 : 2 ≤ i.val := by omega
        simp only [step2Vec, vStep1, yBase, yRow, boxVec, h0, h1, hge2, ↓reduceIte, one_mul]
        simp only [mul_assoc]
  have hsum_S1 : Nat.card S1 * Nat.card Z2 ≤
      (Nat.card Q_target * Nat.card (JmodpJ h3 eD hr hpr1_n y) * p ^ (q_loss + 3 * δ'')) *
        Nat.card {w : Row × Z2 //
          sliceValueHabE h3 eD hr hq W hpr1_n f w.2.1 (boxVec w) ∈ KSub h3 eD hr hpr1_n y} := by
    have hsum := Finset.sum_le_sum fun c_α (_ : c_α ∈ (Finset.univ : Finset S1)) => hstep2 c_α
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      ← Finset.mul_sum] at hsum
    refine hsum.trans (Nat.mul_le_mul_left _ ?_)
    rw [← Nat.card_sigma]
    refine Nat.card_le_card_of_injective
      (fun p' : (c_α : S1) × {w₂ : Z2 //
          sliceValueHabE h3 eD hr hq W hpr1_n f w₂.1 (step2Vec c_α.1 w₂) ∈
            KSub h3 eD hr hpr1_n y} =>
        ⟨(p'.1.1, (p'.2.1.1, ofAdd (cα1 p'.1.1) * p'.2.1.2.1, p'.2.1.2.2.1, p'.2.1.2.2.2.1,
          p'.2.1.2.2.2.2)), by rw [← hshift_eq p'.1.1 p'.2.1]; exact p'.2.2⟩) ?_
    rintro ⟨c₁, ⟨w₁, hw₁⟩⟩ ⟨c₂, ⟨w₂, hw₂⟩⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    rcases h with ⟨h1, h2⟩
    have hc : c₁ = c₂ := Subtype.ext h1
    subst hc
    have h2_1 := congrArg (fun x : Z2 => x.1) h2
    have h2_2 := congrArg (fun x : Z2 => x.2.1) h2
    have h2_3 := congrArg (fun x : Z2 => x.2.2.1) h2
    have h2_4 := congrArg (fun x : Z2 => x.2.2.2.1) h2
    have h2_5 := congrArg (fun x : Z2 => x.2.2.2.2) h2
    have hd : w₁.2.1 = w₂.2.1 := mul_left_cancel h2_2
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Prod.ext h2_1
      (Prod.ext hd (Prod.ext h2_3 (Prod.ext h2_4 h2_5))))))
  calc Nat.card (Row × Z2)
      = Nat.card Row * Nat.card Z2 := Nat.card_prod _ _
    _ ≤ (p ^ (δ' + 1) * Nat.card S1) * Nat.card Z2 := Nat.mul_le_mul_right _ hstep1
    _ = p ^ (δ' + 1) * (Nat.card S1 * Nat.card Z2) := by ring
    _ ≤ p ^ (δ' + 1) *
          ((Nat.card Q_target * Nat.card (JmodpJ h3 eD hr hpr1_n y) * p ^ (q_loss + 3 * δ'')) *
            Nat.card {w : Row × Z2 //
              sliceValueHabE h3 eD hr hq W hpr1_n f w.2.1 (boxVec w) ∈ KSub h3 eD hr hpr1_n y}) :=
          Nat.mul_le_mul_left _ hsum_S1
    _ = (Nat.card Q_target * Nat.card (JmodpJ h3 eD hr hpr1_n y) *
          p ^ (δ' + 1 + q_loss + 3 * δ'')) *
          Nat.card {w : Row × Z2 //
            sliceValueHabE h3 eD hr hq W hpr1_n f w.2.1 (boxVec w) ∈ KSub h3 eD hr hpr1_n y} := by
          let N := Nat.card {w : Row × Z2 //
            sliceValueHabE h3 eD hr hq W hpr1_n f w.2.1 (boxVec w) ∈ KSub h3 eD hr hpr1_n y}
          have hpow : p ^ (δ' + 1) * p ^ (q_loss + 3 * δ'') =
              p ^ (δ' + 1 + q_loss + 3 * δ'') := by rw [← pow_add]; congr 1; omega
          calc p ^ (δ' + 1) *
                (Nat.card Q_target * Nat.card (JmodpJ h3 eD hr hpr1_n y) *
                  p ^ (q_loss + 3 * δ'') * N)
              = Nat.card Q_target * Nat.card (JmodpJ h3 eD hr hpr1_n y) *
                  (p ^ (δ' + 1) * p ^ (q_loss + 3 * δ'')) * N := by ring
            _ = Nat.card Q_target * Nat.card (JmodpJ h3 eD hr hpr1_n y) *
                  p ^ (δ' + 1 + q_loss + 3 * δ'') * N := by rw [hpow]

/-- **Full fixed-`y` four-row bound (`Q_target = ⊤`, summed over all `y`-rows `c_y`):**
Gives `|Hab × {v | v 0 = y}| ≤ |ESub| · p ^ (7 + q_loss) · |{v 0 = y, sliceValueHabE = 1}|`! -/
theorem cost_four_row_s4_y {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    {r : ℕ} (hr : 1 ≤ r) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u)
    (he : diag ⟨0, hq_pos⟩ = ((p ^ r : ℕ) : ℤ) * u)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i)
    (hs4 : sI p G r = 4) (y α b c : G ⧸ commutator G)
    (hρ : rhoI p h3 r (lspaceMk p r y) = 3)
    (hspan4 : Submodule.span (ZMod p)
      ({lspaceMk p r y, lspaceMk p r α, lspaceMk p r b, lspaceMk p r c} :
        Set (Lspace p G r)) = ⊤)
    (hbc_Q : pairPowE p h3 eD hr b c ∈
      Jtilde p h3 eD hr y ⊔ DInE p h3 r ⊔ nAInE h3 hpr1_n) :
    letI := Classical.decEq (Pspace p h3 r)
    let f : Fin q → ℤ := fun k => diag k / ((p ^ r : ℕ) : ℤ)
    let q_loss := if betaPlus p h3 r (lspaceMk p r b) (lspaceMk p r c) = 0 then 0 else 1
    Nat.card {xv : Hab p G r × (Fin mW → G ⧸ commutator G) // xv.2 ⟨0, by omega⟩ = y} ≤
      (Nat.card (ESub p h3 r) * p ^ (7 + q_loss)) *
        Nat.card {xv : Hab p G r × (Fin mW → G ⧸ commutator G) //
          xv.2 ⟨0, by omega⟩ = y ∧ sliceValueHabE h3 eD hr hq W hpr1_n f xv.1 xv.2 = 1} := by
  classical
  have hp : p.Prime := Fact.out
  let := commutatorQuotientCommGroup G
  let := ESubCommGroup p h3 r
  let := commutatorQuotientCommGroup (HSub p G r)
  let V := G ⧸ commutator G
  let MV := Monoid.exponent V
  have hMV_pos : 0 < MV := exponent_pos_of_finite'
  have : NeZero MV := ⟨hMV_pos.ne'⟩
  let f : Fin q → ℤ := fun k => diag k / ((p ^ r : ℕ) : ℤ)
  have hf0 : ¬ (p : ℤ) ∣ f ⟨0, hq_pos⟩ := by
    have hpr_ne : ((p ^ r : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (pow_ne_zero r hp.ne_zero)
    have hf0_eq : f ⟨0, hq_pos⟩ = u := by
      dsimp only [f]; rw [he, Int.mul_ediv_cancel_left u hpr_ne]
    rwa [hf0_eq]
  obtain ⟨δ', hδ'_le, hcardD'⟩ := card_DPrime h3 eD hpr1_n
  obtain ⟨δ'', hδ''_le, hcardD''⟩ := card_DPrimePrime h3 eD hr hpr1_n y
  let Row := Multiplicative (Fin mW → ZMod MV)
  let Short := Fin mW → torsV p G r
  let Z2 := Hab p G r × Multiplicative (ZMod MV) × Row × Row × Short
  let q_loss := if betaPlus p h3 r (lspaceMk p r b) (lspaceMk p r c) = 0 then 0 else 1
  let boxVec : Row → Row × Z2 → Fin mW → V := fun c_y w i =>
    if i.val = 0 then y
    else y ^ (toAdd c_y i).val *
      (if i.val = 1 then α ^ (toAdd w.2.2.1).val else α ^ (toAdd w.1 i).val) *
      b ^ (toAdd w.2.2.2.1 i).val * c ^ (toAdd w.2.2.2.2.1 i).val * (w.2.2.2.2.2 i).1
  -- Sum `cost_four_row_s4_box` with `Q_target = ⊤` over all `c_y : Row`!
  have hbox_all : ∀ c_y : Row,
      Nat.card (Row × Z2) ≤
        (Nat.card (QQuot h3 eD hr hpr1_n y) * Nat.card (JmodpJ h3 eD hr hpr1_n y) *
            p ^ (δ' + 1 + q_loss + 3 * δ'')) *
          Nat.card {w : Row × Z2 //
            sliceValueHabE h3 eD hr hq W hpr1_n f w.2.1 (boxVec c_y w) ∈
              KSub h3 eD hr hpr1_n y} := fun c_y => by
    have h := cost_four_row_s4_box hP h3 eD hsmith hq_pos hr hu he hpr1_n hdiv hs4 y α b c hρ
      hbc_Q δ' δ'' hcardD' hcardD'' ⊤ (torsV p G r) le_rfl c_y (fun _ => Subgroup.mem_top _)
      (fun _ _ _ _ _ => ⟨Subgroup.mem_top _, Subgroup.mem_top _⟩)
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv] at h
    exact h
  have hsum_cy : Nat.card (Row × Row × Z2) ≤
      (Nat.card (QQuot h3 eD hr hpr1_n y) * Nat.card (JmodpJ h3 eD hr hpr1_n y) *
          p ^ (δ' + 1 + q_loss + 3 * δ'')) *
        Nat.card {p' : Row × Row × Z2 //
          sliceValueHabE h3 eD hr hq W hpr1_n f p'.2.2.1 (boxVec p'.1 p'.2) ∈
            KSub h3 eD hr hpr1_n y} := by
    have hsum := Finset.sum_le_sum fun c_y (_ : c_y ∈ (Finset.univ : Finset Row)) => hbox_all c_y
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      ← Nat.card_prod, ← Finset.mul_sum] at hsum
    refine hsum.trans (Nat.mul_le_mul_left _ (le_of_eq ?_))
    rw [← Nat.card_sigma]
    exact Nat.card_congr
      { toFun := fun ⟨c_y, ⟨w, hw⟩⟩ => ⟨(c_y, w), hw⟩
        invFun := fun ⟨⟨c_y, w⟩, hw⟩ => ⟨c_y, ⟨w, hw⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  -- Pull back via surj hom `Row × Row × Z2 →* Hab × (Fin (mW - 1) → V) ≃ {xv | v 0 = y}`!
  have hm : 0 < mW := by omega
  let Ω := {xv : Hab p G r × (Fin mW → V) // xv.2 ⟨0, hm⟩ = y}
  let Vrest : Subgroup (Fin mW → V) :=
    { carrier := {v : Fin mW → V | v ⟨0, hm⟩ = 1}
      mul_mem' := fun {u w} hu hw => show u ⟨0, hm⟩ * w ⟨0, hm⟩ = 1 by rw [hu, hw, mul_one]
      one_mem' := rfl
      inv_mem' := fun {u} hu => show (u ⟨0, hm⟩)⁻¹ = 1 by rw [hu, inv_one] }
  have hpow_MV : ∀ (g : V) (a b : ZMod MV),
      g ^ (a + b).val = g ^ a.val * g ^ b.val := fun g a b => by
    rw [← pow_add, ZMod.val_add]
    have hdiv' : (a.val + b.val) % MV + MV * ((a.val + b.val) / MV) = a.val + b.val :=
      Nat.mod_add_div _ MV
    conv_rhs => rw [← hdiv']
    rw [pow_add, pow_mul, Monoid.pow_exponent_eq_one g, one_pow, mul_one]
  have hrow_pow : ∀ (g : V) (r₁ r₂ : Row) (i : Fin mW),
      g ^ (toAdd (r₁ * r₂) i).val = g ^ (toAdd r₁ i).val * g ^ (toAdd r₂ i).val :=
    fun g r₁ r₂ i => by rw [toAdd_mul, Pi.add_apply, hpow_MV]
  let Φ0 : Row × Row × Z2 →* Hab p G r × Vrest :=
    MonoidHom.mk' (fun p' => (p'.2.2.1, ⟨fun i => if i.val = 0 then 1 else
      y ^ (toAdd p'.1 i).val *
        (if i.val = 1 then α ^ (toAdd p'.2.2.2.1).val else α ^ (toAdd p'.2.1 i).val) *
        b ^ (toAdd p'.2.2.2.2.1 i).val * c ^ (toAdd p'.2.2.2.2.2.1 i).val *
        (p'.2.2.2.2.2.2 i).1, ite_eq_left rfl⟩))
      fun a b' => Prod.ext rfl (Subtype.ext (funext fun i => by
        change (if i.val = 0 then 1 else
          y ^ (toAdd (a.1 * b'.1) i).val *
            (if i.val = 1 then α ^ (toAdd (a.2.2.2.1 * b'.2.2.2.1)).val
             else α ^ (toAdd (a.2.1 * b'.2.1) i).val) *
            b ^ (toAdd (a.2.2.2.2.1 * b'.2.2.2.2.1) i).val *
            c ^ (toAdd (a.2.2.2.2.2.1 * b'.2.2.2.2.2.1) i).val *
            ((a.2.2.2.2.2.2 i).1 * (b'.2.2.2.2.2.2 i).1)) =
          (if i.val = 0 then 1 else
            y ^ (toAdd a.1 i).val *
              (if i.val = 1 then α ^ (toAdd a.2.2.2.1).val else α ^ (toAdd a.2.1 i).val) *
              b ^ (toAdd a.2.2.2.2.1 i).val * c ^ (toAdd a.2.2.2.2.2.1 i).val *
              (a.2.2.2.2.2.2 i).1) *
          (if i.val = 0 then 1 else
            y ^ (toAdd b'.1 i).val *
              (if i.val = 1 then α ^ (toAdd b'.2.2.2.1).val else α ^ (toAdd b'.2.1 i).val) *
              b ^ (toAdd b'.2.2.2.2.1 i).val * c ^ (toAdd b'.2.2.2.2.2.1 i).val *
              (b'.2.2.2.2.2.2 i).1)
        by_cases h0 : i.val = 0
        · simp [h0]
        · by_cases h1 : i.val = 1
          · simp only [h1, Nat.one_ne_zero, ↓reduceIte, toAdd_mul, hpow_MV, hrow_pow]
            ac_rfl
          · simp only [h0, h1, ↓reduceIte, hrow_pow]
            ac_rfl))
  have hΦ0_surj : Function.Surjective Φ0 := by
    rintro ⟨x, ⟨v, hv0⟩⟩
    let g4 : Fin 4 → V := ![y, α, b, c]
    have hg4_span : Submodule.span (ZMod p) (Set.range (fun i => lspaceMk p r (g4 i))) = ⊤ := by
      have hr' : Set.range (fun i : Fin 4 => lspaceMk p r (g4 i)) =
          {lspaceMk p r y, lspaceMk p r α, lspaceMk p r b, lspaceMk p r c} := by
        ext z; constructor
        · rintro ⟨i, rfl⟩; fin_cases i <;> simp [g4]
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
      rw [hr', hspan4]
    have hcov := burnsideCoverHom_surjective hP r g4 hg4_span
    choose q hq using fun i : Fin mW => hcov (v i)
    refine ⟨(ofAdd fun i => toAdd (q i).1 0,
      ofAdd fun i => toAdd (q i).1 1,
      (x, ofAdd (toAdd (q ⟨1, by omega⟩).1 1),
       ofAdd fun i => toAdd (q i).1 2,
       ofAdd fun i => toAdd (q i).1 3,
       fun i => (q i).2)), Prod.ext rfl (Subtype.ext (funext fun i => ?_))⟩
    by_cases h0 : i.val = 0
    · have hi0 : i = ⟨0, hm⟩ := Fin.ext h0
      rw [hi0]; simpa [Φ0] using hv0.symm
    · have hi := hq i
      change (∏ j : Fin 4, g4 j ^ (toAdd (q i).1 j).val) * (q i).2.1 = v i at hi
      rw [Fin.prod_univ_four] at hi
      by_cases h1 : i.val = 1
      · have hi1 : i = ⟨1, by omega⟩ := Fin.ext h1
        rw [hi1] at hi ⊢
        simpa [Φ0, g4, h0, h1, mul_assoc] using hi
      · simpa [Φ0, g4, h0, h1, mul_assoc] using hi
  let yBase : Fin mW → V := fun i => if i.val = 0 then y else 1
  let eΩ : Hab p G r × Vrest ≃ Ω :=
    { toFun := fun q => ⟨(q.1, yBase * q.2.1), by
        change yBase ⟨0, hm⟩ * q.2.1 ⟨0, hm⟩ = y
        have hq0 : q.2.1 ⟨0, hm⟩ = 1 := q.2.2
        simp [yBase, hq0]⟩
      invFun := fun ω => (ω.1.1, ⟨yBase⁻¹ * ω.1.2, by
        change (yBase ⟨0, hm⟩)⁻¹ * ω.1.2 ⟨0, hm⟩ = 1
        simp [yBase, ω.2]⟩)
      left_inv := fun ⟨x, ⟨v, hv⟩⟩ => Prod.ext rfl (Subtype.ext (inv_mul_cancel_left yBase v))
      right_inv := fun ⟨⟨x, v⟩, hv⟩ => Subtype.ext (Prod.ext rfl (mul_inv_cancel_left yBase v)) }
  have hΦ0_box : ∀ p' : Row × Row × Z2,
      (eΩ (Φ0 p')).1.2 = boxVec p'.1 p'.2 := fun p' => funext fun i => by
    by_cases h0 : i.val = 0
    · simp [eΩ, Φ0, yBase, boxVec, h0]
    · simp [eΩ, Φ0, yBase, boxVec, h0]
  have hK_bound : Nat.card Ω ≤
      (Nat.card (QQuot h3 eD hr hpr1_n y) * Nat.card (JmodpJ h3 eD hr hpr1_n y) *
          p ^ (δ' + 1 + q_loss + 3 * δ'')) *
        Nat.card {ω : Ω //
          sliceValueHabE h3 eD hr hq W hpr1_n f ω.1.1 ω.1.2 ∈ KSub h3 eD hr hpr1_n y} := by
    have hdens := (density_of_pullback Φ0 hΦ0_surj
      (fun q => sliceValueHabE h3 eD hr hq W hpr1_n f (eΩ q).1.1 (eΩ q).1.2 ∈
        KSub h3 eD hr hpr1_n y)
      (Nat.card (QQuot h3 eD hr hpr1_n y) * Nat.card (JmodpJ h3 eD hr hpr1_n y) *
        p ^ (δ' + 1 + q_loss + 3 * δ''))).mp (by
      refine hsum_cy.trans (Nat.mul_le_mul_left _ (le_of_eq (Nat.card_congr
        (Equiv.subtypeEquivRight fun p' => by rw [hΦ0_box p']; rfl)))))
    rw [← Nat.card_congr eΩ]
    refine hdens.trans (Nat.mul_le_mul_left _ (le_of_eq (Nat.card_congr ?_)))
    exact
      { toFun := fun ⟨q, hq⟩ => ⟨eΩ q, hq⟩
        invFun := fun ⟨ω, hω⟩ => ⟨eΩ.symm ω, by simpa using hω⟩
        left_inv := fun ⟨q, _⟩ => Subtype.ext (eΩ.symm_apply_apply q)
        right_inv := fun ⟨ω, _⟩ => Subtype.ext (eΩ.apply_symm_apply ω) }
  rw [card_sliceValueHabE_mem_KSub hP h3 eD hr hq hq_pos W hpr1_n f hf0 hdiv y] at hK_bound
  have hpow_le : p ^ (δ' + 1 + q_loss + 2 * δ'') ≤ p ^ (7 + q_loss) :=
    Nat.pow_le_pow_right hp.pos (by omega)
  calc Nat.card Ω
      ≤ Nat.card (QQuot h3 eD hr hpr1_n y) * Nat.card (JmodpJ h3 eD hr hpr1_n y) *
          p ^ (δ' + 1 + q_loss + 3 * δ'') *
          (Nat.card (KSub h3 eD hr hpr1_n y) *
            Nat.card {ω : Ω // sliceValueHabE h3 eD hr hq W hpr1_n f ω.1.1 ω.1.2 = 1}) :=
        hK_bound
    _ = Nat.card (ESub p h3 r) * p ^ (δ' + 1 + q_loss + 2 * δ'') *
          Nat.card {ω : Ω // sliceValueHabE h3 eD hr hq W hpr1_n f ω.1.1 ω.1.2 = 1} := by
          rw [card_ESub_eq_card_KSub_mul_QQuot_JmodpJ_DPrimePrime h3 eD hr hpr1_n y, hcardD'']
          have hpow' : p ^ (δ' + 1 + q_loss + 3 * δ'') =
              p ^ δ'' * p ^ (δ' + 1 + q_loss + 2 * δ'') := by
            rw [← pow_add]; congr 1; omega
          rw [hpow']; ring
    _ ≤ (Nat.card (ESub p h3 r) * p ^ (7 + q_loss)) *
          Nat.card {ω : Ω // sliceValueHabE h3 eD hr hq W hpr1_n f ω.1.1 ω.1.2 = 1} :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow_le)
    _ = (Nat.card (ESub p h3 r) * p ^ (7 + q_loss)) *
          Nat.card {xv : Hab p G r × (Fin mW → V) //
            xv.2 ⟨0, by omega⟩ = y ∧ sliceValueHabE h3 eD hr hq W hpr1_n f xv.1 xv.2 = 1} := by
          congr 1
          exact Nat.card_congr
            { toFun := fun ⟨⟨xv, h1⟩, h2⟩ => ⟨xv, ⟨h1, h2⟩⟩
              invFun := fun ⟨xv, ⟨h1, h2⟩⟩ => ⟨⟨xv, h1⟩, h2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }

/-! ### 4. Direct closures for `(s = 4, t = 5, m ≥ 5)` and `(s = 4, t = 4, m ≥ 4)` decomposable -/

/-- Helper: summing fixed-`y` fibre bounds over a subset `Good : Lspace p G r → Prop` with
`|Good| ≥ p^3` closes `FibreBoundWF` whenever `C ≤ mI + 3`. -/
theorem fibreBoundWF_of_good_y_cost_s4 {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    {r : ℕ} (hr : 1 ≤ r) {u : ℤ} (_hu : ¬ (p : ℤ) ∣ u)
    (he : diag ⟨0, hq_pos⟩ = ((p ^ r : ℕ) : ℤ) * u)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (hs4 : sI p G r = 4) (Good : Lspace p G r → Prop)
    (hgood : p ^ 3 ≤ Nat.card {l : Lspace p G r // Good l})
    (C : ℕ) (hC : C ≤ mI p h3 r + 3)
    (hy_cost :
      let f : Fin q → ℤ := fun k => diag k / ((p ^ r : ℕ) : ℤ)
      ∀ y : G ⧸ commutator G, Good (lspaceMk p r y) →
        Nat.card {xv : Hab p G r × (Fin mW → G ⧸ commutator G) // xv.2 ⟨0, by omega⟩ = y} ≤
          (Nat.card (ESub p h3 r) * p ^ C) *
            Nat.card {xv : Hab p G r × (Fin mW → G ⧸ commutator G) //
              xv.2 ⟨0, by omega⟩ = y ∧
              sliceValueHabE h3 eD hr hq W hpr1_n f xv.1 xv.2 = 1}) :
    FibreBoundWF G h3 W := by
  classical
  have hp : p.Prime := Fact.out
  let := commutatorQuotientCommGroup G
  let V := G ⧸ commutator G
  let f : Fin q → ℤ := fun k => diag k / ((p ^ r : ℕ) : ℤ)
  have hf : ∀ k, diag k = ((p ^ r : ℕ) : ℤ) * f k := fun k =>
    (Int.mul_ediv_cancel' (dvd_diag_of_smith hsmith hq_pos ⟨u, he⟩ k)).symm
  -- Fiber count over `y ∈ {y : V | Good (lspaceMk y)}`:
  let GoodV := {y : V // Good (lspaceMk p r y)}
  have hV_good : Nat.card V * p ^ 3 ≤ p ^ 4 * Nat.card GoodV := by
    let πL : V →* Multiplicative (Lspace p G r) :=
      (ModPVec.mkHom p ((G ⧸ commutator G) ⧸ torsV p G r)).comp (QuotientGroup.mk' (torsV p G r))
    have hsurj : Function.Surjective πL := fun x => by
      obtain ⟨v, hv⟩ := lspaceMk_surjective p (G := G) r (toAdd x)
      exact ⟨v, toAdd.injective hv⟩
    have hpull := card_pullback_mul πL hsurj (fun l => Good (toAdd l))
    rw [Nat.card_congr toAdd, card_Lspace p G r, hs4] at hpull
    have hgood_eq : Nat.card {l : Multiplicative (Lspace p G r) // Good (toAdd l)} =
        Nat.card {l : Lspace p G r // Good l} :=
      Nat.card_congr (Equiv.subtypeEquiv toAdd fun _ => Iff.rfl)
    rw [hgood_eq] at hpull
    have hGV_eq : Nat.card {v : V // Good (toAdd (πL v))} = Nat.card GoodV := rfl
    rw [hGV_eq] at hpull
    calc Nat.card V * p ^ 3
        ≤ Nat.card V * Nat.card {l : Lspace p G r // Good l} := Nat.mul_le_mul_left _ hgood
      _ = p ^ 4 * Nat.card GoodV := hpull.symm
  -- Every `y : V` has the SAME slice cardinality `Nat.card (Hab × (Fin mW → V)) / Nat.card V`!
  have hslice_eq : ∀ y : V,
      Nat.card V * Nat.card {xv : Hab p G r × (Fin mW → V) // xv.2 ⟨0, by omega⟩ = y} =
        Nat.card (Hab p G r × (Fin mW → V)) := fun y => by
    let e : (V × {xv : Hab p G r × (Fin mW → V) // xv.2 ⟨0, by omega⟩ = y}) ≃
        (Hab p G r × (Fin mW → V)) :=
      { toFun := fun ⟨y', ⟨⟨x, v⟩, _⟩⟩ => (x, Function.update v ⟨0, by omega⟩ y')
        invFun := fun ⟨x, v⟩ => (v ⟨0, by omega⟩, ⟨(x, Function.update v ⟨0, by omega⟩ y), by simp⟩)
        left_inv := fun ⟨y', ⟨⟨x, v⟩, hv⟩⟩ => Prod.ext (by simp) (Subtype.ext (Prod.ext rfl (by
          funext i; by_cases hi : i = ⟨0, by omega⟩
          · subst hi; simp only [Function.update_self]; exact hv.symm
          · simp [hi])))
        right_inv := fun ⟨x, v⟩ => Prod.ext rfl (by
          funext i; by_cases hi : i = ⟨0, by omega⟩
          · subst hi; simp
          · simp [hi]) }
    rw [← Nat.card_prod, Nat.card_congr e]
  -- Sum `hy_cost` over `GoodV`:
  have := Fintype.ofFinite GoodV
  have hsum : ∑ y : GoodV,
      Nat.card {xv : Hab p G r × (Fin mW → V) // xv.2 ⟨0, by omega⟩ = y.1} ≤
      ∑ y : GoodV, (Nat.card (ESub p h3 r) * p ^ C) *
        Nat.card {xv : Hab p G r × (Fin mW → V) //
          xv.2 ⟨0, by omega⟩ = y.1 ∧ sliceValueHabE h3 eD hr hq W hpr1_n f xv.1 xv.2 = 1} :=
    Finset.sum_le_sum fun y _ => hy_cost y.1 y.2
  rw [← Finset.mul_sum] at hsum
  have hrhs_le : (∑ y : GoodV,
      Nat.card {xv : Hab p G r × (Fin mW → V) //
        xv.2 ⟨0, by omega⟩ = y.1 ∧ sliceValueHabE h3 eD hr hq W hpr1_n f xv.1 xv.2 = 1}) ≤
      Nat.card {xv : Hab p G r × (Fin mW → V) //
        sliceValueHabE h3 eD hr hq W hpr1_n f xv.1 xv.2 = 1} := by
    rw [← Nat.card_sigma]
    refine Nat.card_le_card_of_injective
      (fun p' : (y : GoodV) × {xv : Hab p G r × (Fin mW → V) //
          xv.2 ⟨0, by omega⟩ = y.1 ∧ sliceValueHabE h3 eD hr hq W hpr1_n f xv.1 xv.2 = 1} =>
        ⟨p'.2.1, p'.2.2.2⟩)
      fun ⟨y₁, ⟨xv₁, h₁⟩⟩ ⟨y₂, ⟨xv₂, h₂⟩⟩ h => by
        have hxv : xv₁ = xv₂ := congrArg Subtype.val h
        have hy_eq : y₁ = y₂ := Subtype.ext (by rw [← h₁.1, ← h₂.1, hxv])
        subst hy_eq; subst hxv; rfl
  have hlhs_mul : Nat.card V * ∑ y : GoodV,
      Nat.card {xv : Hab p G r × (Fin mW → V) // xv.2 ⟨0, by omega⟩ = y.1} =
      Nat.card GoodV * Nat.card (Hab p G r × (Fin mW → V)) := by
    rw [Finset.mul_sum]
    simp_rw [hslice_eq]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  have hmain : Nat.card (Hab p G r × (Fin mW → V)) * p ^ 3 ≤
      (p ^ 4 * (Nat.card (ESub p h3 r) * p ^ C)) *
        Nat.card {xv : Hab p G r × (Fin mW → V) //
          sliceValueHabE h3 eD hr hq W hpr1_n f xv.1 xv.2 = 1} := by
    have hVpos : 0 < Nat.card V := Nat.card_pos
    refine Nat.le_of_mul_le_mul_left ?_ hVpos
    calc Nat.card V * (Nat.card (Hab p G r × (Fin mW → V)) * p ^ 3)
        = (Nat.card V * p ^ 3) * Nat.card (Hab p G r × (Fin mW → V)) := by ring
      _ ≤ (p ^ 4 * Nat.card GoodV) * Nat.card (Hab p G r × (Fin mW → V)) :=
          Nat.mul_le_mul_right _ hV_good
      _ = p ^ 4 * (Nat.card GoodV * Nat.card (Hab p G r × (Fin mW → V))) := by ring
      _ = p ^ 4 * (Nat.card V * ∑ y : GoodV,
            Nat.card {xv : Hab p G r × (Fin mW → V) // xv.2 ⟨0, by omega⟩ = y.1}) := by
          rw [hlhs_mul]
      _ ≤ p ^ 4 * (Nat.card V * ((Nat.card (ESub p h3 r) * p ^ C) *
            Nat.card {xv : Hab p G r × (Fin mW → V) //
              sliceValueHabE h3 eD hr hq W hpr1_n f xv.1 xv.2 = 1})) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (hsum.trans (Nat.mul_le_mul_left _ hrhs_le)))
      _ = _ := by ring
  have hH := (card_HSub_mul_of_sliceValueHabE h3 eD hr hsmith hpr1_n hf (p ^ 3)
    (p ^ 4 * (Nat.card (ESub p h3 r) * p ^ C))).mpr hmain
  rw [card_HSub_eq_mul_ESub hP h3 eD r, hs4] at hH
  have hpow : p ^ 4 * p ^ C ≤ p ^ (mI p h3 r + 4) * p ^ 3 := by
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right hp.pos (by omega)
  have hpos : 0 < Nat.card (ESub p h3 r) * (p ^ 4 * p ^ C) :=
    Nat.mul_pos Nat.card_pos (Nat.mul_pos (pow_pos hp.pos 4) (pow_pos hp.pos C))
  have h1 : Nat.card G ^ mW ≤
      Nat.card {z : HSub p G r × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1} := by
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc Nat.card (ESub p h3 r) * (p ^ 4 * p ^ C) * Nat.card G ^ mW
        ≤ Nat.card (ESub p h3 r) * (p ^ (mI p h3 r + 4) * p ^ 3) * Nat.card G ^ mW :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
      _ = Nat.card G ^ mW * (Nat.card (ESub p h3 r) * p ^ (mI p h3 r + 4)) * p ^ 3 := by ring
      _ ≤ p ^ 4 * (Nat.card (ESub p h3 r) * p ^ C) *
            Nat.card {z : HSub p G r × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1} := hH
      _ = _ := by ring
  unfold FibreBoundWF
  exact h1.trans (Nat.card_le_card_of_injective (fun z => ⟨((z.1.1 : G), z.1.2), z.2⟩)
    fun a b h => by
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
      exact Subtype.ext (Prod.ext (Subtype.ext h.1) h.2))

/-- Helper: given `y : V` with `sI = 4` and `rhoI (lspaceMk y) = 3`, and a complement triple
`b₀ : Fin 3 → V` whose `lspaceMk` images complement `lspaceMk y`, the opposite wedges of `b₀`
generate `QQuot y`. -/
theorem gen_QQuot_of_compl_triple {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n)
    (y : G ⧸ commutator G) (b₀ : Fin 3 → G ⧸ commutator G)
    (hspan : Submodule.span (ZMod p)
      ({lspaceMk p r y, lspaceMk p r (b₀ 0), lspaceMk p r (b₀ 1), lspaceMk p r (b₀ 2)} :
        Set (Lspace p G r)) = ⊤) :
    letI := ESubCommGroup p h3 r
    let πQ : ESub p h3 r →* QQuot h3 eD hr hn y :=
      QuotientGroup.mk' (Jtilde p h3 eD hr y ⊔ DInE p h3 r ⊔ nAInE h3 hn)
    let BQ := (MonoidHom.compHom πQ).comp (pairPowE p h3 eD hr)
    Subgroup.closure
      ({BQ (b₀ 1) (b₀ 2), BQ (b₀ 2) (b₀ 0), BQ (b₀ 0) (b₀ 1)} : Set (QQuot h3 eD hr hn y)) = ⊤ := by
  let := commutatorQuotientCommGroup G
  let := derivedThirdQuotCommGroup h3
  let := ESubCommGroup p h3 r
  have hE_pg : IsPGroup p (ESub p h3 r) := (hP.to_subgroup (commutator G)).to_subgroup _
  have hQ_pg : IsPGroup p (QQuot h3 eD hr hn y) := hE_pg.to_quotient _
  let πQ : ESub p h3 r →* QQuot h3 eD hr hn y :=
    QuotientGroup.mk' (Jtilde p h3 eD hr y ⊔ DInE p h3 r ⊔ nAInE h3 hn)
  let BQ := (MonoidHom.compHom πQ).comp (pairPowE p h3 eD hr)
  let S := Subgroup.closure
    ({BQ (b₀ 1) (b₀ 2), BQ (b₀ 2) (b₀ 0), BQ (b₀ 0) (b₀ 1)} : Set (QQuot h3 eD hr hn y))
  refine pgroup_eq_top_of_mod_p hQ_pg S fun q => ?_
  obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective _ q
  let g4 : Fin 4 → Lspace p G r :=
    ![lspaceMk p r y, lspaceMk p r (b₀ 0), lspaceMk p r (b₀ 1), lspaceMk p r (b₀ 2)]
  -- `betaPlus` on `L × L` is spanned by `range (betaPlus y)` + the 3 wedges on `b₀`.
  let P_gen : Submodule (ZMod p) (Pspace p h3 r) :=
    LinearMap.range (betaPlus p h3 r (lspaceMk p r y)) ⊔
    Submodule.span (ZMod p) ({betaPlus p h3 r (lspaceMk p r (b₀ 1)) (lspaceMk p r (b₀ 2)),
      betaPlus p h3 r (lspaceMk p r (b₀ 2)) (lspaceMk p r (b₀ 0)),
      betaPlus p h3 r (lspaceMk p r (b₀ 0)) (lspaceMk p r (b₀ 1))} : Set (Pspace p h3 r))
  have hanti : ∀ u₁ u₂, betaPlus p h3 r u₂ u₁ = -betaPlus p h3 r u₁ u₂ := fun u₁ u₂ => by
    have h := betaPlus_self p h3 r (u₁ + u₂)
    rw [LinearMap.map_add₂, map_add, map_add, betaPlus_self, betaPlus_self,
      zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  have hP_top : P_gen = ⊤ := by
    rw [eq_top_iff, ← betaPlus_span_eq_top p h3 r, Submodule.span_le]
    rintro _ ⟨u, v, rfl⟩
    have hu : u ∈ Submodule.span (ZMod p) (Set.range g4) := by
      have hr' : Set.range g4 =
          {lspaceMk p r y, lspaceMk p r (b₀ 0), lspaceMk p r (b₀ 1), lspaceMk p r (b₀ 2)} := by
        ext z; constructor
        · rintro ⟨i, rfl⟩; fin_cases i <;> simp [g4]
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
      rw [hr', hspan]; trivial
    have hv : v ∈ Submodule.span (ZMod p) (Set.range g4) := by
      have hr' : Set.range g4 =
          {lspaceMk p r y, lspaceMk p r (b₀ 0), lspaceMk p r (b₀ 1), lspaceMk p r (b₀ 2)} := by
        ext z; constructor
        · rintro ⟨i, rfl⟩; fin_cases i <;> simp [g4]
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
      rw [hr', hspan]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨i, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨j, rfl⟩
        fin_cases i <;> fin_cases j <;> dsimp only [g4]
        · rw [betaPlus_self]; exact P_gen.zero_mem
        · exact Submodule.mem_sup_left ⟨_, rfl⟩
        · exact Submodule.mem_sup_left ⟨_, rfl⟩
        · exact Submodule.mem_sup_left ⟨_, rfl⟩
        · rw [hanti]; exact P_gen.neg_mem (Submodule.mem_sup_left ⟨_, rfl⟩)
        · rw [betaPlus_self]; exact P_gen.zero_mem
        · exact Submodule.mem_sup_right (Submodule.subset_span (Or.inr (Or.inr rfl)))
        · rw [hanti]
          exact P_gen.neg_mem (Submodule.mem_sup_right
            (Submodule.subset_span (Or.inr (Or.inl rfl))))
        · rw [hanti]; exact P_gen.neg_mem (Submodule.mem_sup_left ⟨_, rfl⟩)
        · rw [hanti]
          exact P_gen.neg_mem (Submodule.mem_sup_right
            (Submodule.subset_span (Or.inr (Or.inr rfl))))
        · rw [betaPlus_self]; exact P_gen.zero_mem
        · exact Submodule.mem_sup_right (Submodule.subset_span (Or.inl rfl))
        · rw [hanti]; exact P_gen.neg_mem (Submodule.mem_sup_left ⟨_, rfl⟩)
        · exact Submodule.mem_sup_right (Submodule.subset_span (Or.inr (Or.inl rfl)))
        · rw [hanti]
          exact P_gen.neg_mem (Submodule.mem_sup_right (Submodule.subset_span (Or.inl rfl)))
        · rw [betaPlus_self]; exact P_gen.zero_mem
      · rw [map_zero]; exact P_gen.zero_mem
      · intro _ _ _ _ h1 h2; rw [map_add]; exact P_gen.add_mem h1 h2
      · intro a _ _ h1; rw [map_smul]; exact P_gen.smul_mem a h1
    · rw [map_zero, LinearMap.zero_apply]; exact P_gen.zero_mem
    · intro _ _ _ _ h1 h2; rw [map_add, LinearMap.add_apply]; exact P_gen.add_mem h1 h2
    · intro a _ _ h1; rw [map_smul, LinearMap.smul_apply]; exact P_gen.smul_mem a h1
  have hmem : ModPVec.mk p (ESubToPRW p h3 r e) ∈ P_gen := by rw [hP_top]; trivial
  obtain ⟨wJ, hwJ, wS, hwS, hw_add⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨l, rfl⟩ := hwJ
  obtain ⟨vJ, rfl⟩ := lspaceMk_surjective p (G := G) r l
  have hexS : ∀ x ∈ Submodule.span (ZMod p)
      ({betaPlus p h3 r (lspaceMk p r (b₀ 1)) (lspaceMk p r (b₀ 2)),
        betaPlus p h3 r (lspaceMk p r (b₀ 2)) (lspaceMk p r (b₀ 0)),
        betaPlus p h3 r (lspaceMk p r (b₀ 0)) (lspaceMk p r (b₀ 1))} : Set (Pspace p h3 r)),
      ∃ s : ESub p h3 r, πQ s ∈ S ∧ ModPVec.mk p (ESubToPRW p h3 r s) = x := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ (rfl | rfl | rfl)
      · exact ⟨pairPowE p h3 eD hr (b₀ 1) (b₀ 2), Subgroup.subset_closure (Or.inl rfl),
          EspaceToPspace_pairPowE h3 eD hr (b₀ 1) (b₀ 2)⟩
      · exact ⟨pairPowE p h3 eD hr (b₀ 2) (b₀ 0), Subgroup.subset_closure (Or.inr (Or.inl rfl)),
          EspaceToPspace_pairPowE h3 eD hr (b₀ 2) (b₀ 0)⟩
      · exact ⟨pairPowE p h3 eD hr (b₀ 0) (b₀ 1), Subgroup.subset_closure (Or.inr (Or.inr rfl)),
          EspaceToPspace_pairPowE h3 eD hr (b₀ 0) (b₀ 1)⟩
    · exact ⟨1, S.one_mem, by rw [map_one, ModPVec.mk_one]⟩
    · rintro _ _ _ _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, rfl⟩
      exact ⟨s₁ * s₂, by rw [map_mul]; exact S.mul_mem hs₁ hs₂, by rw [map_mul, ModPVec.mk_mul]⟩
    · rintro a _ _ ⟨s, hs, rfl⟩
      refine ⟨s ^ a.val, by rw [map_pow]; exact S.pow_mem hs a.val, ?_⟩
      rw [map_pow, ModPVec.mk_pow, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  obtain ⟨s, hsS, hsP⟩ := hexS wS hwS
  let jE := pairPowE p h3 eD hr y vJ
  have hdiff : ModPVec.mk p (ESubToPRW p h3 r (e * (jE * s)⁻¹)) = 0 := by
    have hjP : ModPVec.mk p (ESubToPRW p h3 r jE) =
        betaPlus p h3 r (lspaceMk p r y) (lspaceMk p r vJ) :=
      EspaceToPspace_pairPowE h3 eD hr y vJ
    rw [map_mul, map_inv, map_mul, ModPVec.mk_mul, ModPVec.mk_inv, ModPVec.mk_mul, hsP,
      hjP, hw_add, add_neg_cancel]
  obtain ⟨w', hw'⟩ := (ModPVec.mk_eq_zero_iff p _).mp hdiff
  obtain ⟨e', he'⟩ := ESubToPRW_surjective p h3 r w'
  have hd : e * (jE * s)⁻¹ * (e' ^ p)⁻¹ ∈ DInE p h3 r := by
    rw [← ker_ESubToPRW p h3 r, MonoidHom.mem_ker, map_mul, map_inv, map_pow, he', hw',
      mul_inv_cancel]
  refine ⟨πQ e', πQ s, hsS, ?_⟩
  rw [← map_pow πQ, ← map_mul πQ]
  have h1 : πQ (e * (jE * s)⁻¹ * (e' ^ p)⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_left (Subgroup.mem_sup_right hd))
  have hj1 : πQ jE = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_left (Subgroup.mem_sup_left ⟨vJ, rfl⟩))
  have h2 : e' ^ p * s * (e * (jE * s)⁻¹ * (e' ^ p)⁻¹) * jE = e := by
    calc e' ^ p * s * (e * (jE * s)⁻¹ * (e' ^ p)⁻¹) * jE
        = e * (jE * s * (jE * s)⁻¹) * (e' ^ p * (e' ^ p)⁻¹) := by ac_rfl
      _ = e := by rw [mul_inv_cancel, mul_inv_cancel, mul_one, mul_one]
  change πQ (e' ^ p * s) = πQ e
  conv_rhs => rw [← h2, map_mul πQ, map_mul πQ, h1, hj1, mul_one, mul_one]

/-- **§27.3 (`s = 4, t = 5, 5 ≤ m`, divisible `x`-row):** COMPLETE CLOSURE! -/
theorem fibreBoundWF_interm_s4_t5 {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    {r : ℕ} (hr : 1 ≤ r) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u)
    (he : diag ⟨0, hq_pos⟩ = ((p ^ r : ℕ) : ℤ) * u)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i)
    (hm5 : 5 ≤ mI p h3 r) (hs4 : sI p G r = 4) (ht5 : tI p h3 r = 5) :
    FibreBoundWF G h3 W := by
  let := commutatorQuotientCommGroup G
  let := ESubCommGroup p h3 r
  have hp : p.Prime := Fact.out
  have hgood := card_rho3_of_dim4_t5 (betaPlus p h3 r) (betaPlus_self p h3 r)
    (betaPlus_span_eq_top p h3 r) hs4 ht5
  refine fibreBoundWF_of_good_y_cost_s4 hP h3 eD hsmith hq_pos hr hu he hpr1_n hs4
    (fun l => l ≠ 0 ∧ rhoI p h3 r l = 3) hgood 8 (by omega) fun y ⟨hy_ne, hρ⟩ => ?_
  -- Complement `lspaceMk y` by a 3-space `S`, lift basis to `b₀ : Fin 3 → V`.
  obtain ⟨S, hScompl⟩ := Submodule.exists_isCompl (ZMod p ∙ lspaceMk p r y)
  have hdimS : Module.finrank (ZMod p) S = 3 := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hScompl
    rw [finrank_span_singleton hy_ne] at hadd
    change 1 + Module.finrank (ZMod p) S = sI p G r at hadd; omega
  let bS : Module.Basis (Fin 3) (ZMod p) S :=
    (Module.finBasis (ZMod p) S).reindex (finCongr hdimS)
  choose b₀ hb₀ using fun i : Fin 3 => lspaceMk_surjective p (G := G) r (bS i).1
  have hspan_b0 : Submodule.span (ZMod p)
      ({lspaceMk p r y, lspaceMk p r (b₀ 0), lspaceMk p r (b₀ 1), lspaceMk p r (b₀ 2)} :
        Set (Lspace p G r)) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx_mem : x ∈ (ZMod p ∙ lspaceMk p r y) ⊔ S := by
      rw [hScompl.codisjoint.eq_top]; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx_mem
    rw [← hab]
    refine Submodule.add_mem _ ?_ ?_
    · rw [Submodule.mem_span_singleton] at ha
      obtain ⟨c, rfl⟩ := ha
      exact Submodule.smul_mem _ c (Submodule.subset_span (Or.inl rfl))
    · have hb' := bS.sum_repr ⟨b, hb⟩
      have hb_eq : b = ∑ i : Fin 3, bS.repr ⟨b, hb⟩ i • lspaceMk p r (b₀ i) := by
        have h1 := congrArg Subtype.val hb'
        rw [AddSubmonoidClass.coe_finsetSum] at h1
        simpa [hb₀] using h1.symm
      rw [hb_eq]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      fin_cases i
      · exact Submodule.subset_span (Or.inr (Or.inl rfl))
      · exact Submodule.subset_span (Or.inr (Or.inr (Or.inl rfl)))
      · exact Submodule.subset_span (Or.inr (Or.inr (Or.inr rfl)))
  -- `QQuot y` has `p`-torsion `p ^ (5 - 3) = p^2`, so `exists_zero_wedge_of_rank2_quot` applies!
  have hE_pg : IsPGroup p (ESub p h3 r) := (hP.to_subgroup (commutator G)).to_subgroup _
  have hQ_pg : IsPGroup p (QQuot h3 eD hr hpr1_n y) := hE_pg.to_quotient _
  have hQ2 : Nat.card (powMonoidHom p : QQuot h3 eD hr hpr1_n y →* _).ker = p ^ 2 := by
    rw [card_QQuot_pTors h3 eD hr hpr1_n y, ht5, hρ]
  let πQ : ESub p h3 r →* QQuot h3 eD hr hpr1_n y :=
    QuotientGroup.mk' (Jtilde p h3 eD hr y ⊔ DInE p h3 r ⊔ nAInE h3 hpr1_n)
  let BQ := (MonoidHom.compHom πQ).comp (pairPowE p h3 eD hr)
  have hBQ_self : ∀ v, BQ v v = 1 := fun v => by
    change πQ (pairPowE p h3 eD hr v v) = 1; rw [pairPowE_self, map_one]
  have hgenQ := gen_QQuot_of_compl_triple hP h3 eD hr hpr1_n y b₀ hspan_b0
  obtain ⟨M, hMdet, hkill⟩ := exists_zero_wedge_of_rank2_quot hQ_pg hQ2 BQ hBQ_self b₀ hgenQ
  let g : Fin 3 → G ⧸ commutator G := fun i => ∏ k : Fin 3, b₀ k ^ M k i
  have hbc_Q : pairPowE p h3 eD hr (g 1) (g 2) ∈
      Jtilde p h3 eD hr y ⊔ DInE p h3 r ⊔ nAInE h3 hpr1_n :=
    (QuotientGroup.eq_one_iff _).mp hkill
  have hspan4 : Submodule.span (ZMod p)
      ({lspaceMk p r y, lspaceMk p r (g 0), lspaceMk p r (g 1), lspaceMk p r (g 2)} :
        Set (Lspace p G r)) = ⊤ := by
    have hsp := span_lspaceMk_intMatrix r b₀ M hMdet
    have heq_set : ∀ (f' : Fin 3 → G ⧸ commutator G),
        Submodule.span (ZMod p)
          ({lspaceMk p r y, lspaceMk p r (f' 0), lspaceMk p r (f' 1), lspaceMk p r (f' 2)} :
            Set (Lspace p G r)) =
        (ZMod p ∙ lspaceMk p r y) ⊔
          Submodule.span (ZMod p) (Set.range fun i => lspaceMk p r (f' i)) := fun f' => by
      rw [← Submodule.span_union]
      congr 1; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union,
        Set.mem_range]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr ⟨0, rfl⟩
        · exact Or.inr ⟨1, rfl⟩
        · exact Or.inr ⟨2, rfl⟩
      · rintro (rfl | ⟨i, rfl⟩)
        · exact Or.inl rfl
        · fin_cases i
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
    rw [heq_set g, hsp, ← heq_set b₀, hspan_b0]
  have hcost := cost_four_row_s4_y hP h3 eD hsmith hq_pos hr hu he hpr1_n hdiv hs4 y (g 0) (g 1)
    (g 2) hρ hspan4 hbc_Q
  refine hcost.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hp.pos ?_)))
  split_ifs <;> omega

/-- **§27.3 (`s = 4, t = 4, 4 ≤ m`, decomposable branch, divisible `x`-row):** COMPLETE CLOSURE! -/
theorem fibreBoundWF_interm_s4_t4_decomp {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    {r : ℕ} (hr : 1 ≤ r) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u)
    (he : diag ⟨0, hq_pos⟩ = ((p ^ r : ℕ) : ℤ) * u)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i)
    (hm4 : 4 ≤ mI p h3 r) (hs4 : sI p G r = 4) (ht4 : tI p h3 r = 4)
    (b₀ c₀ : Lspace p G r) (hli : LinearIndependent (ZMod p) ![b₀, c₀])
    (hβ0 : betaPlus p h3 r b₀ c₀ = 0)
    (hgood : p ^ 3 ≤ Nat.card {l : Lspace p G r //
      l ∉ Submodule.span (ZMod p) ({b₀, c₀} : Set (Lspace p G r)) ∧ rhoI p h3 r l = 3}) :
    FibreBoundWF G h3 W := by
  let := commutatorQuotientCommGroup G
  let := ESubCommGroup p h3 r
  have hp : p.Prime := Fact.out
  obtain ⟨b_init, hb_init⟩ := lspaceMk_surjective p (G := G) r b₀
  obtain ⟨c_init, hc_init⟩ := lspaceMk_surjective p (G := G) r c₀
  refine fibreBoundWF_of_good_y_cost_s4 hP h3 eD hsmith hq_pos hr hu he hpr1_n hs4
    (fun l => l ∉ Submodule.span (ZMod p) ({b₀, c₀} : Set (Lspace p G r)) ∧ rhoI p h3 r l = 3)
    hgood 7 (by omega) fun y ⟨hy_not, hρ⟩ => ?_
  -- Complement `span {lspaceMk y, b₀, c₀}` (dim 3) by a 1-space `span {α₀}` in `Lspace` (dim 4).
  let U3 : Submodule (ZMod p) (Lspace p G r) :=
    Submodule.span (ZMod p) ({lspaceMk p r y, b₀, c₀} : Set (Lspace p G r))
  have hdim_U3 : Module.finrank (ZMod p) U3 = 3 := by
    have hli3 : LinearIndependent (ZMod p) ![lspaceMk p r y, b₀, c₀] := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have h0 : g 0 • lspaceMk p r y + (g 1 • b₀ + g 2 • c₀) = 0 := by
        simpa [Fin.sum_univ_three, add_assoc] using hg
      have hg0 : g 0 = 0 := by
        by_contra hne
        apply hy_not
        have hy_eq : lspaceMk p r y = (-(g 0)⁻¹ * g 1) • b₀ + (-(g 0)⁻¹ * g 2) • c₀ := by
          have h1 : g 0 • lspaceMk p r y = -(g 1 • b₀ + g 2 • c₀) := eq_neg_of_add_eq_zero_left h0
          calc lspaceMk p r y = (g 0)⁻¹ • (g 0 • lspaceMk p r y) := (inv_smul_smul₀ hne _).symm
            _ = (g 0)⁻¹ • (-(g 1 • b₀ + g 2 • c₀)) := by rw [h1]
            _ = (-(g 0)⁻¹ * g 1) • b₀ + (-(g 0)⁻¹ * g 2) • c₀ := by
                rw [smul_neg, smul_add, neg_add, smul_smul, smul_smul, ← neg_smul, ← neg_smul]
                simp [neg_mul]
        rw [hy_eq]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))
      rw [hg0, zero_smul, zero_add] at h0
      have hg12 := Fintype.linearIndependent_iff.mp hli ![g 1, g 2]
        (by simpa [Fin.sum_univ_two] using h0)
      intro i; fin_cases i
      · exact hg0
      · exact hg12 0
      · exact hg12 1
    have hset : ({lspaceMk p r y, b₀, c₀} : Set (Lspace p G r)) =
        Set.range ![lspaceMk p r y, b₀, c₀] := by
      ext z; constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    have hU3_eq : U3 = Submodule.span (ZMod p) (Set.range ![lspaceMk p r y, b₀, c₀]) :=
      congrArg (Submodule.span (ZMod p)) hset
    rw [hU3_eq, finrank_span_eq_card hli3, Fintype.card_fin]
  obtain ⟨L1, hL1compl⟩ := Submodule.exists_isCompl U3
  have hdim_L1 : Module.finrank (ZMod p) L1 = 1 := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hL1compl
    change Module.finrank (ZMod p) U3 + Module.finrank (ZMod p) L1 = sI p G r at hadd
    omega
  obtain ⟨α₀, hα₀_mem, hα₀_ne⟩ : ∃ α₀ ∈ L1, α₀ ≠ 0 := by
    have hne : L1 ≠ ⊥ := fun h0 => by rw [h0, finrank_bot] at hdim_L1; omega
    exact Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hL1_span : L1 = ZMod p ∙ α₀ :=
    (Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem α₀ L1).mpr hα₀_mem)
      (by rw [finrank_span_singleton hα₀_ne, hdim_L1])).symm
  obtain ⟨α_init, hα_init⟩ := lspaceMk_surjective p (G := G) r α₀
  have hspan_init : Submodule.span (ZMod p)
      ({lspaceMk p r y, lspaceMk p r α_init, lspaceMk p r b_init, lspaceMk p r c_init} :
        Set (Lspace p G r)) = ⊤ := by
    rw [hα_init, hb_init, hc_init, eq_top_iff]; intro x _
    have hx_mem : x ∈ Submodule.span (ZMod p)
        ({lspaceMk p r y, b₀, c₀} : Set (Lspace p G r)) ⊔ L1 := by
      rw [hL1compl.codisjoint.eq_top]; trivial
    obtain ⟨u3, hu3, l1, hl1, hx⟩ := Submodule.mem_sup.mp hx_mem
    rw [← hx]
    refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.span_mono ?_ hu3
      rintro z (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rw [hL1_span, Submodule.mem_span_singleton] at hl1
      obtain ⟨a, rfl⟩ := hl1
      exact Submodule.smul_mem _ a (Submodule.subset_span (Or.inr (Or.inl rfl)))
  -- `QQuot y` has `|(QQuot y)[p]| = p^(4 - 3) = p`, hence is cyclic!
  have hE_pg : IsPGroup p (ESub p h3 r) := (hP.to_subgroup (commutator G)).to_subgroup _
  have hQ_pg : IsPGroup p (QQuot h3 eD hr hpr1_n y) := hE_pg.to_quotient _
  have hQ1 : Nat.card (powMonoidHom p : QQuot h3 eD hr hpr1_n y →* _).ker = p ^ 1 := by
    rw [card_QQuot_pTors h3 eD hr hpr1_n y, ht4, hρ]
  let πQ : ESub p h3 r →* QQuot h3 eD hr hpr1_n y :=
    QuotientGroup.mk' (Jtilde p h3 eD hr y ⊔ DInE p h3 r ⊔ nAInE h3 hpr1_n)
  let BQ := (MonoidHom.compHom πQ).comp (pairPowE p h3 eD hr)
  have hBQ_self : ∀ v, BQ v v = 1 := fun v => by
    change πQ (pairPowE p h3 eD hr v v) = 1; rw [pairPowE_self, map_one]
  -- `BQ b_init c_init ∈ p (QQuot y)` because `betaPlus b₀ c₀ = 0`!
  have hbc_in_pQ : ∃ q₀ : QQuot h3 eD hr hpr1_n y, BQ b_init c_init = q₀ ^ p := by
    let := derivedThirdQuotCommGroup h3
    have hP0 : ModPVec.mk p (ESubToPRW p h3 r (pairPowE p h3 eD hr b_init c_init)) = 0 := by
      change pspaceMk p h3 r (ESubToPRW p h3 r (pairPowE p h3 eD hr b_init c_init)) = 0
      rw [← EspaceToPspace_mk, EspaceToPspace_pairPowE, hb_init, hc_init, hβ0]
    obtain ⟨w', hw'⟩ := (ModPVec.mk_eq_zero_iff p _).mp hP0
    obtain ⟨e', he'⟩ := ESubToPRW_surjective p h3 r w'
    have hd : pairPowE p h3 eD hr b_init c_init * (e' ^ p)⁻¹ ∈ DInE p h3 r := by
      rw [← ker_ESubToPRW p h3 r, MonoidHom.mem_ker, map_mul, map_inv, map_pow, he', ← hw',
        mul_inv_cancel]
    refine ⟨πQ e', ?_⟩
    rw [← map_pow]
    have h1 : πQ (pairPowE p h3 eD hr b_init c_init * (e' ^ p)⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_left (Subgroup.mem_sup_right hd))
    rw [map_mul, map_inv] at h1
    exact (eq_of_mul_inv_eq_one h1)
  -- Since `BQ b_init c_init, BQ c_init α_init, BQ α_init b_init` generate cyclic `QQuot y`,
  -- at least one of `BQ α_init b_init` or `BQ α_init c_init` generates `QQuot y`!
  have hgenQ := gen_QQuot_of_compl_triple hP h3 eD hr hpr1_n y ![α_init, b_init, c_init]
    (by simpa using hspan_init)
  have hQ_cyc_gen : ∀ q : QQuot h3 eD hr hpr1_n y,
      (¬ ∃ q₀, q = q₀ ^ p) → Subgroup.zpowers q = ⊤ := fun q hnot => by
    obtain ⟨gQ, hgQ_dvd, hgQ_split⟩ := exists_cyclic_direct_summands 1 hQ_pg hQ1
    have hord_g : orderOf (gQ 0) = Nat.card (QQuot h3 eD hr hpr1_n y) := by
      have : NeZero (orderOf (gQ 0)) := ⟨(orderOf_pos _).ne'⟩
      let eQ : ZMod (orderOf (gQ 0)) ≃ QQuot h3 eD hr hpr1_n y :=
        Equiv.ofBijective (fun a => gQ 0 ^ a.val)
          ⟨fun a b h => by
            have hu := (hgQ_split (gQ 0 ^ a.val)).choose_spec.2
            have heq := (hu (fun i => Subsingleton.elim i 0 ▸ a) (by simp)).trans
              (hu (fun i => Subsingleton.elim i 0 ▸ b) (by simpa using h.symm)).symm
            exact congrFun heq 0,
           fun x => ⟨(hgQ_split x).choose 0, by simpa using (hgQ_split x).choose_spec.1⟩⟩
      rw [← Nat.card_congr eQ, Nat.card_zmod]
    let c0 := (hgQ_split q).choose 0
    have hq_eq : gQ 0 ^ c0.val = q := by simpa [c0] using (hgQ_split q).choose_spec.1
    have hndvd : ¬ p ∣ c0.val := fun ⟨t, ht⟩ =>
      hnot ⟨gQ 0 ^ t, by rw [← pow_mul, mul_comm t p, ← ht, hq_eq]⟩
    have hcop : Nat.Coprime c0.val (orderOf (gQ 0)) := by
      obtain ⟨e, he⟩ := hQ_pg (gQ 0)
      obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one he)
      have hcop_fn : ∀ m : ℕ, ¬ p ∣ m → Nat.Coprime m (orderOf (gQ 0)) := fun m hm => by
        rw [ha]; exact (hp.coprime_iff_not_dvd.mpr hm).symm.pow_right a
      exact hcop_fn c0.val hndvd
    have hord_q : orderOf q = orderOf (gQ 0) := by
      rw [← hq_eq, orderOf_pow, hcop.symm.gcd_eq_one, Nat.div_one]
    rw [eq_top_iff]; intro x _
    have hcard_zp : Nat.card (Subgroup.zpowers q) = Nat.card (QQuot h3 eD hr hpr1_n y) := by
      rw [Nat.card_zpowers, hord_q, hord_g]
    have := Fintype.ofFinite (Subgroup.zpowers q)
    have := Fintype.ofFinite (QQuot h3 eD hr hpr1_n y)
    have hfin : Fintype.card (Subgroup.zpowers q) = Fintype.card (QQuot h3 eD hr hpr1_n y) := by
      simpa [Nat.card_eq_fintype_card] using hcard_zp
    have hsurj := (Finite.injective_iff_surjective_of_equiv
      (Fintype.equivOfCardEq hfin)).mp Subtype.val_injective
    obtain ⟨⟨z, hz⟩, rfl⟩ := hsurj x
    exact hz
  have hor_gen : Subgroup.zpowers (BQ α_init b_init) = ⊤ ∨
      Subgroup.zpowers (BQ α_init c_init) = ⊤ := by
    by_contra hboth; push Not at hboth
    have hab_p : ∃ q₀, BQ α_init b_init = q₀ ^ p := by
      by_contra hnot; exact hboth.1 (hQ_cyc_gen _ hnot)
    have hac_p : ∃ q₀, BQ α_init c_init = q₀ ^ p := by
      by_contra hnot; exact hboth.2 (hQ_cyc_gen _ hnot)
    have hca_p : ∃ q₀, BQ c_init α_init = q₀ ^ p := by
      obtain ⟨q₀, hq₀⟩ := hac_p
      have hskew : BQ c_init α_init = (BQ α_init c_init)⁻¹ := by
        have h := hBQ_self (α_init * c_init)
        rw [map_mul BQ, MonoidHom.mul_apply, map_mul, map_mul, hBQ_self, hBQ_self,
          one_mul, mul_one] at h
        exact eq_inv_of_mul_eq_one_right h
      exact ⟨q₀⁻¹, by rw [hskew, hq₀, inv_pow]⟩
    -- All 3 generators lie in `p QQuot`, so `QQuot = p QQuot` → `QQuot = 1`, vs `|Q[p]| = p`!
    have hle_p : Subgroup.closure ({BQ b_init c_init, BQ c_init α_init, BQ α_init b_init} :
        Set (QQuot h3 eD hr hpr1_n y)) ≤ (powMonoidHom p).range := by
      rw [Subgroup.closure_le]
      rintro _ (rfl | rfl | rfl)
      · exact ⟨hbc_in_pQ.choose, hbc_in_pQ.choose_spec.symm⟩
      · exact ⟨hca_p.choose, hca_p.choose_spec.symm⟩
      · exact ⟨hab_p.choose, hab_p.choose_spec.symm⟩
    have hgenQ' : Subgroup.closure ({BQ b_init c_init, BQ c_init α_init, BQ α_init b_init} :
        Set (QQuot h3 eD hr hpr1_n y)) = ⊤ := by
      simpa [BQ, πQ, Matrix.cons_val_zero, Matrix.cons_val_one] using hgenQ
    rw [hgenQ'] at hle_p
    have hbot : (⊥ : Subgroup (QQuot h3 eD hr hpr1_n y)) = ⊤ :=
      pgroup_eq_top_of_mod_p hQ_pg ⊥ fun q => by
        obtain ⟨w, hw⟩ := hle_p (Subgroup.mem_top q)
        exact ⟨w, 1, Subgroup.one_mem _, by rw [mul_one]; exact hw⟩
    have hsub : Subsingleton (QQuot h3 eD hr hpr1_n y) :=
      ⟨fun a b => by
        have ha : a ∈ (⊥ : Subgroup _) := hbot.symm ▸ Subgroup.mem_top a
        have hb : b ∈ (⊥ : Subgroup _) := hbot.symm ▸ Subgroup.mem_top b
        rw [Subgroup.mem_bot] at ha hb; exact ha.trans hb.symm⟩
    have h1 : Nat.card (powMonoidHom p : QQuot h3 eD hr hpr1_n y →* _).ker = 1 := Nat.card_unique
    rw [hQ1, pow_one] at h1
    exact hp.ne_one h1
  -- Helper closing once `(b₁, c₁)` has `Subgroup.zpowers (BQ α_init b₁) = ⊤` and `BQ b₁ c₁ ∈ pQ`
  -- and `betaPlus (lspaceMk b₁) (lspaceMk c₁) = 0`!
  have close_pair : ∀ (b₁ c₁ : G ⧸ commutator G),
      Subgroup.zpowers (BQ α_init b₁) = ⊤ →
      (∃ q₀, BQ b₁ c₁ = q₀ ^ p) →
      betaPlus p h3 r (lspaceMk p r b₁) (lspaceMk p r c₁) = 0 →
      Submodule.span (ZMod p)
        ({lspaceMk p r y, lspaceMk p r α_init, lspaceMk p r b₁, lspaceMk p r c₁} :
          Set (Lspace p G r)) = ⊤ →
      Nat.card {xv : Hab p G r × (Fin mW → G ⧸ commutator G) // xv.2 ⟨0, by omega⟩ = y} ≤
        (Nat.card (ESub p h3 r) * p ^ 7) *
          Nat.card {xv : Hab p G r × (Fin mW → G ⧸ commutator G) //
            xv.2 ⟨0, by omega⟩ = y ∧
            sliceValueHabE h3 eD hr hq W hpr1_n (fun k => diag k / ((p ^ r : ℕ) : ℤ))
              xv.1 xv.2 = 1} := by
    intro b₁ c₁ hgen_ab hbc_p hβ10 hsp1
    obtain ⟨lam, mu, _, hmu_p, hkill_bc, _⟩ :=
      exists_zero_wedge_of_cyclic_quot (p := p) BQ hBQ_self α_init b₁ c₁ hgen_ab
    have hp_mu : (p : ℤ) ∣ mu := hmu_p hbc_p
    let c' := c₁ * b₁ ^ (-lam) * α_init ^ mu
    have hmk_c' : lspaceMk p r c' =
        lspaceMk p r c₁ - (lam : ZMod p) • lspaceMk p r b₁ := by
      have hmu0 : (mu : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd mu p).mpr hp_mu
      change ModPVec.mk p (QuotientGroup.mk' (torsV p G r) (c₁ * b₁ ^ (-lam) * α_init ^ mu)) = _
      rw [map_mul, map_mul, map_zpow, map_zpow, ModPVec.mk_mul, ModPVec.mk_mul, ModPVec.mk_zpow,
        ModPVec.mk_zpow, ← Int.cast_smul_eq_zsmul (ZMod p), ← Int.cast_smul_eq_zsmul (ZMod p),
        Int.cast_neg, hmu0, zero_smul, add_zero, neg_smul, ← sub_eq_add_neg]
      rfl
    have hβ_new : betaPlus p h3 r (lspaceMk p r b₁) (lspaceMk p r c') = 0 := by
      rw [hmk_c', map_sub, map_smul, hβ10, betaPlus_self, smul_zero, sub_zero]
    have hspan_new : Submodule.span (ZMod p)
        ({lspaceMk p r y, lspaceMk p r α_init, lspaceMk p r b₁, lspaceMk p r c'} :
          Set (Lspace p G r)) = ⊤ := by
      rw [eq_top_iff, ← hsp1, Submodule.span_le]
      rintro _ (rfl | rfl | rfl | rfl)
      · exact Submodule.subset_span (Or.inl rfl)
      · exact Submodule.subset_span (Or.inr (Or.inl rfl))
      · exact Submodule.subset_span (Or.inr (Or.inr (Or.inl rfl)))
      · have hc1_eq : lspaceMk p r c₁ = lspaceMk p r c' + (lam : ZMod p) • lspaceMk p r b₁ := by
          rw [hmk_c', sub_add_cancel]
        rw [hc1_eq]
        exact Submodule.add_mem _
          (Submodule.subset_span (Or.inr (Or.inr (Or.inr rfl))))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inr (Or.inl rfl)))))
    have hbc_Q : pairPowE p h3 eD hr b₁ c' ∈
        Jtilde p h3 eD hr y ⊔ DInE p h3 r ⊔ nAInE h3 hpr1_n :=
      (QuotientGroup.eq_one_iff _).mp hkill_bc
    have hcost := cost_four_row_s4_y hP h3 eD hsmith hq_pos hr hu he hpr1_n hdiv hs4
      y α_init b₁ c' hρ hspan_new hbc_Q
    simpa [hβ_new] using hcost
  rcases hor_gen with hgen_ab | hgen_ac
  · exact close_pair b_init c_init hgen_ab hbc_in_pQ (by rw [hb_init, hc_init]; exact hβ0)
      hspan_init
  · have hcb_p : ∃ q₀, BQ c_init b_init = q₀ ^ p := by
      obtain ⟨q₀, hq₀⟩ := hbc_in_pQ
      have hskew : BQ c_init b_init = (BQ b_init c_init)⁻¹ := by
        have h := hBQ_self (b_init * c_init)
        rw [map_mul BQ, MonoidHom.mul_apply, map_mul, map_mul, hBQ_self, hBQ_self,
          one_mul, mul_one] at h
        exact eq_inv_of_mul_eq_one_right h
      exact ⟨q₀⁻¹, by rw [hskew, hq₀, inv_pow]⟩
    have hβ_cb : betaPlus p h3 r (lspaceMk p r c_init) (lspaceMk p r b_init) = 0 := by
      rw [hb_init, hc_init]
      have h := betaPlus_self p h3 r (b₀ + c₀)
      rw [LinearMap.map_add₂, map_add, map_add, betaPlus_self, betaPlus_self, hβ0,
        zero_add, zero_add, add_zero] at h
      exact h
    have hsp_swap : Submodule.span (ZMod p)
        ({lspaceMk p r y, lspaceMk p r α_init, lspaceMk p r c_init, lspaceMk p r b_init} :
          Set (Lspace p G r)) = ⊤ := by
      rw [← hspan_init]; congr 1; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    exact close_pair c_init b_init hgen_ac hcb_p hβ_cb hsp_swap

end AmitClass3Rank2
