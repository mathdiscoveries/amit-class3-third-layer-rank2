/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.OneDigitTarget

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 19 at `h = 1`: tail shift on the enlarged subgroup `H`

When a finite `p`-group `G` of nilpotency class at most three has cyclic third layer `D`, a
divisible `x`-row (`∀ i, p ∣ W.b i`), `2 ≤ t` central digits modulo `D ^ e`, and the `p`-th power
image `(actionMod h3 e).range ^ p` is cyclic (`h = 1`), Sections 19.2 and 19.4 on the enlarged
subgroup `H = π_V⁻¹((p ^ r V)[p])` establish `FibreBoundWF G h3 W` whenever
`p ^ 6 ≤ |W[p ^ r]| * |Ω|`.

1. `bezout_sl2`: integral `SL_2(ℤ)` matrix killing `α * p_k + γ * r_k = 0`.
2. `tailShiftOne_slice_abstract`: opaque-group two-cubic count (`p ^ 6 * N₁.index`) via Shear 1
   (absorbing linear pair shifts into `w₁`), Shear 2 (`SL_2(ℤ)` rotation killing the `g`-linear
   part on all first tails `z_k`, `k ≥ 1`), and `OneDigitCount.card_two_cubic_ge`.
3. `exists_tail_kernel_of_cyclic_pow_p`: extracts `w₀ ∈ [G, G]` with `U = ker(actionMod · w₀)`
   having `(actionMod u) ^ p = 1` and good `y` density `≥ 1 / p`.
4. `fibreBoundWF_of_tail_shift_h1`: full `h = 1` closure theorem on `H`.
-/

public section

namespace AmitClass3Rank2

open scoped commutatorElement
open Multiplicative

/-! ### 1. Integral `SL_2(ℤ)` Bézout rotation and bilinear/trilinear helpers -/

section TailShiftAlg

/-- For any `(α, γ) ∈ ℤ × ℤ`, there is a determinant-one matrix `(p, q; r, t)` killing
`α * p + γ * r = 0`. -/
theorem bezout_sl2 (α γ : ℤ) :
    ∃ p q r t : ℤ, p * t - q * r = 1 ∧ α * p + γ * r = 0 := by
  by_cases h0 : α = 0 ∧ γ = 0
  · exact ⟨1, 0, 0, 1, by ring, by rw [h0.1, h0.2]; ring⟩
  · let d : ℤ := (Int.gcd α γ : ℤ)
    have hd_pos : 0 < Int.gcd α γ :=
      Nat.pos_of_ne_zero fun h => h0 (Int.gcd_eq_zero_iff.mp h)
    have hd_ne : d ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
    have hdα : d ∣ α := Int.gcd_dvd_left α γ
    have hdγ : d ∣ γ := Int.gcd_dvd_right α γ
    obtain ⟨a', ha'⟩ := hdα
    obtain ⟨c', hc'⟩ := hdγ
    have hbez : d = α * Int.gcdA α γ + γ * Int.gcdB α γ := Int.gcd_eq_gcd_ab α γ
    have h1 : a' * Int.gcdA α γ + c' * Int.gcdB α γ = 1 := by
      have hm : d * (a' * Int.gcdA α γ + c' * Int.gcdB α γ) = d * 1 := by
        calc d * (a' * Int.gcdA α γ + c' * Int.gcdB α γ)
            = (d * a') * Int.gcdA α γ + (d * c') * Int.gcdB α γ := by ring
          _ = α * Int.gcdA α γ + γ * Int.gcdB α γ := by rw [← ha', ← hc']
          _ = d := hbez.symm
          _ = d * 1 := (mul_one d).symm
      exact mul_left_cancel₀ hd_ne hm
    refine ⟨c', Int.gcdA α γ, -a', Int.gcdB α γ, ?_, ?_⟩
    · linarith
    · rw [ha', hc']; ring

private theorem bilin_zpow_mul {U E : Type*} [CommGroup U] [CommGroup E]
    (B : U →* U →* E) (hself : ∀ u, B u u = 1) (u v : U) (a b c d : ℤ) :
    B (u ^ a * v ^ b) (u ^ c * v ^ d) = B u v ^ (a * d - b * c) := by
  have hswap : B v u = (B u v)⁻¹ := by
    have h1 := hself (u * v)
    simp only [map_mul, MonoidHom.mul_apply, hself, one_mul, mul_one] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have h1 : B (u ^ a) (u ^ c) = 1 := by
    rw [map_zpow B, MonoidHom.zpow_apply, map_zpow, hself, one_zpow, one_zpow]
  have h2 : B (v ^ b) (v ^ d) = 1 := by
    rw [map_zpow B, MonoidHom.zpow_apply, map_zpow, hself, one_zpow, one_zpow]
  have h3 : B (u ^ a) (v ^ d) = B u v ^ (a * d) := by
    rw [map_zpow B, MonoidHom.zpow_apply, map_zpow, ← zpow_mul, mul_comm d a]
  have h4 : B (v ^ b) (u ^ c) = (B u v ^ (b * c))⁻¹ := by
    rw [map_zpow B, MonoidHom.zpow_apply, map_zpow, hswap, inv_zpow, inv_zpow, ← zpow_mul,
      mul_comm c b]
  calc B (u ^ a * v ^ b) (u ^ c * v ^ d)
      = B (u ^ a) (u ^ c) * B (u ^ a) (v ^ d) * (B (v ^ b) (u ^ c) * B (v ^ b) (v ^ d)) := by
        rw [map_mul B, MonoidHom.mul_apply, map_mul, map_mul]
    _ = B u v ^ (a * d) * (B u v ^ (b * c))⁻¹ := by rw [h1, h2, h3, h4, one_mul, mul_one]
    _ = B u v ^ (a * d - b * c) := by rw [← zpow_neg, ← zpow_add, sub_eq_add_neg]

private theorem sl2_cancel_fst {U : Type*} [CommGroup U] (u v : U)
    {p q r t : ℤ} (hdet : p * t - q * r = 1) :
    (u ^ p * v ^ q) ^ t * (u ^ r * v ^ t) ^ (-q) = u := by
  rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
  calc u ^ (p * t) * v ^ (q * t) * (u ^ (r * -q) * v ^ (t * -q))
      = (u ^ (p * t) * u ^ (r * -q)) * (v ^ (q * t) * v ^ (t * -q)) := by ac_rfl
    _ = u ^ (p * t + r * -q) * v ^ (q * t + t * -q) := by rw [← zpow_add, ← zpow_add]
    _ = u ^ (1 : ℤ) * v ^ (0 : ℤ) := by
        congr 2
        · linarith
        · ring
    _ = u := by rw [zpow_one, zpow_zero, mul_one]

private theorem sl2_cancel_snd {U : Type*} [CommGroup U] (u v : U)
    {p q r t : ℤ} (hdet : p * t - q * r = 1) :
    (u ^ p * v ^ q) ^ (-r) * (u ^ r * v ^ t) ^ p = v := by
  rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
  calc u ^ (p * -r) * v ^ (q * -r) * (u ^ (r * p) * v ^ (t * p))
      = (u ^ (p * -r) * u ^ (r * p)) * (v ^ (q * -r) * v ^ (t * p)) := by ac_rfl
    _ = u ^ (p * -r + r * p) * v ^ (q * -r + t * p) := by rw [← zpow_add, ← zpow_add]
    _ = u ^ (0 : ℤ) * v ^ (1 : ℤ) := by
        congr 2
        · ring
        · linarith
    _ = v := by rw [zpow_zero, zpow_one, one_mul]

private theorem isPGroup_pi {p : ℕ} {ι A : Type*} [Finite ι] [Group A]
    (hA : IsPGroup p A) : IsPGroup p (ι → A) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  intro f
  choose k hk using fun i : ι => hA (f i)
  refine ⟨Finset.univ.sup k, funext fun i => ?_⟩
  change f i ^ p ^ (Finset.univ.sup k) = 1
  have hle : k i ≤ Finset.univ.sup k := Finset.le_sup (Finset.mem_univ i)
  rw [← Nat.add_sub_of_le hle, pow_add, pow_mul, hk i, one_pow]

/-! ### 2. Opaque-group slice count via Shear 1, Shear 2, and `card_two_cubic_ge` -/

private theorem tailShiftOne_slice_abstract {p m q : ℕ} [Fact p.Prime]
    (hq : 2 * q ≤ m) (hq_pos : 0 < q)
    {X U E : Type*} [CommGroup X] [CommGroup U] [CommGroup E]
    [Finite X] [Finite U] [Finite E] (hX : IsPGroup p X) (hU : IsPGroup p U)
    (N₁ : Subgroup E) (hN₁ : Nat.card N₁ = p)
    (f : Fin q → ℤ)
    (a_s : {i : Fin m // i.val ≠ 0} → ℕ)
    (lam : {i : Fin m // i.val ≠ 0} → ℤ)
    (pwX : X →* E) (cY : U →* E) (gU : U →* E)
    (cU : U →* U →* E) (hcU_self : ∀ u, cU u u = 1)
    (linU : X →* ({i : Fin m // i.val ≠ 0} → U) →* N₁)
    (B_T : ({i : Fin m // i.val ≠ 0} → U) →* ({i : Fin m // i.val ≠ 0} → U) →* N₁)
    (T_T : ({i : Fin m // i.val ≠ 0} → U) →* ({i : Fin m // i.val ≠ 0} → U) →*
      ({i : Fin m // i.val ≠ 0} → U) →* N₁) :
    let Rest := {i : Fin m // i.val ≠ 0}
    Nat.card (X × (Rest → U)) ≤ p ^ 6 * N₁.index * Nat.card
      {z : X × (Rest → U) //
        pwX z.1 *
        cY (z.2 ⟨⟨1, by omega⟩, Nat.one_ne_zero⟩) *
        (∏ k : Fin q, if hk : 0 < k.val then
          cY (z.2 ⟨⟨2 * k.val + 1, by omega⟩, show 2 * k.val + 1 ≠ 0 by omega⟩) ^
            (f k * (a_s ⟨⟨2 * k.val, by omega⟩, show 2 * k.val ≠ 0 by omega⟩ : ℤ)) *
          cY (z.2 ⟨⟨2 * k.val, by omega⟩, show 2 * k.val ≠ 0 by omega⟩) ^
            (-(f k * (a_s ⟨⟨2 * k.val + 1, by omega⟩, show 2 * k.val + 1 ≠ 0 by omega⟩ : ℤ))) *
          cU (z.2 ⟨⟨2 * k.val, by omega⟩, show 2 * k.val ≠ 0 by omega⟩)
            (z.2 ⟨⟨2 * k.val + 1, by omega⟩, show 2 * k.val + 1 ≠ 0 by omega⟩) ^ f k
          else 1) *
        (∏ i : Rest, gU (z.2 i) ^ lam i) *
        ((linU z.1 z.2 * B_T z.2 z.2 * T_T z.2 z.2 z.2 : N₁) : E) = 1} := by
  classical
  let Rest := {i : Fin m // i.val ≠ 0}
  let i1 : Rest := ⟨⟨1, by omega⟩, Nat.one_ne_zero⟩
  let iE : (k : Fin q) → 0 < k.val → Rest :=
    fun k hk => ⟨⟨2 * k.val, by omega⟩, show 2 * k.val ≠ 0 by omega⟩
  let iO : (k : Fin q) → 0 < k.val → Rest :=
    fun k hk => ⟨⟨2 * k.val + 1, by omega⟩, show 2 * k.val + 1 ≠ 0 by omega⟩
  have hiE_ne1 : ∀ (k : Fin q) (hk : 0 < k.val), iE k hk ≠ i1 := fun k hk h => by
    have hval := congrArg (fun r : Rest => r.1.val) h; dsimp [iE, i1] at hval; omega
  have hiO_ne1 : ∀ (k : Fin q) (hk : 0 < k.val), iO k hk ≠ i1 := fun k hk h => by
    have hval := congrArg (fun r : Rest => r.1.val) h; dsimp [iO, i1] at hval; omega
  -- Shear 1: `u = Φ₁ u'` absorbs the linear `cY` terms from pairs `k ≥ 1` into `w₁`.
  let shift1 : (Rest → U) →* U :=
    { toFun := fun u => ∏ k : Fin q, if hk : 0 < k.val then
        u (iO k hk) ^ (f k * (a_s (iE k hk) : ℤ)) *
          u (iE k hk) ^ (-(f k * (a_s (iO k hk) : ℤ)))
        else 1
      map_one' := Finset.prod_eq_one fun k _ => by
        split_ifs with hk
        · simp
        · rfl
      map_mul' := fun u v => by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        split_ifs with hk
        · change (u (iO k hk) * v (iO k hk)) ^ _ * (u (iE k hk) * v (iE k hk)) ^ _ = _
          rw [mul_zpow, mul_zpow]; ac_rfl
        · rw [mul_one] }
  let Φ₁_fun : (Rest → U) → (Rest → U) := fun u i =>
    if i = i1 then u i1 * (shift1 u)⁻¹ else u i
  let Φ₁_inv : (Rest → U) → (Rest → U) := fun u i =>
    if i = i1 then u i1 * shift1 u else u i
  have hshift1_eq : ∀ u i_cond : Rest → U, (∀ j, j ≠ i1 → i_cond j = u j) →
      shift1 i_cond = shift1 u := fun u v huv => by
    change (∏ k : Fin q, _) = (∏ k : Fin q, _)
    refine Finset.prod_congr rfl fun k _ => ?_
    split_ifs with hk
    · rw [huv (iO k hk) (hiO_ne1 k hk), huv (iE k hk) (hiE_ne1 k hk)]
    · rfl
  let Φ₁ : (Rest → U) ≃* (Rest → U) :=
    { toFun := Φ₁_fun
      invFun := Φ₁_inv
      left_inv := fun u => funext fun i => by
        dsimp only [Φ₁_fun, Φ₁_inv]
        have hs : shift1 (Φ₁_fun u) = shift1 u := hshift1_eq u (Φ₁_fun u) fun j hj => by
          dsimp only [Φ₁_fun]; exact ite_eq_right hj
        by_cases hi : i = i1
        · rw [ite_eq_left hi, ite_eq_left rfl, hs, hi, inv_mul_cancel_right]
        · rw [ite_eq_right hi, ite_eq_right hi]
      right_inv := fun u => funext fun i => by
        dsimp only [Φ₁_fun, Φ₁_inv]
        have hs : shift1 (Φ₁_inv u) = shift1 u := hshift1_eq u (Φ₁_inv u) fun j hj => by
          dsimp only [Φ₁_inv]; exact ite_eq_right hj
        by_cases hi : i = i1
        · rw [ite_eq_left hi, ite_eq_left rfl, hs, hi, mul_inv_cancel_right]
        · rw [ite_eq_right hi, ite_eq_right hi]
      map_mul' := fun u v => funext fun i => by
        dsimp only [Φ₁_fun, Pi.mul_apply]
        split_ifs with hi
        · rw [map_mul, mul_inv]; ac_rfl
        · rfl }
  -- Updated `g`-exponents after Shear 1.
  let lam1 : Rest → ℤ := fun i =>
    if h2 : 2 ≤ i.1.val ∧ i.1.val < 2 * q then
      let k : Fin q := ⟨i.1.val / 2, by omega⟩
      have hk : 0 < k.val := by dsimp [k]; omega
      if Even i.1.val then lam i + lam i1 * (f k * (a_s (iO k hk) : ℤ))
      else lam i - lam i1 * (f k * (a_s (iE k hk) : ℤ))
    else lam i
  have hlam1_1 : lam1 i1 = lam i1 := by
    dsimp only [lam1]; exact dite_eq_right (by dsimp [i1]; omega)
  have hlam1_E : ∀ (k : Fin q) (hk : 0 < k.val),
      lam1 (iE k hk) = lam (iE k hk) + lam i1 * (f k * (a_s (iO k hk) : ℤ)) := fun k hk => by
    have h2 : 2 ≤ (iE k hk).1.val ∧ (iE k hk).1.val < 2 * q := by dsimp [iE]; omega
    have hev : Even (iE k hk).1.val := ⟨k.val, by dsimp [iE]; omega⟩
    have hk_eq : (⟨(iE k hk).1.val / 2, by omega⟩ : Fin q) = k :=
      Fin.ext (by dsimp [iE]; omega)
    dsimp only [lam1]
    rw [dite_eq_left h2, ite_eq_left hev]
    simp only [hk_eq]
  have hlam1_O : ∀ (k : Fin q) (hk : 0 < k.val),
      lam1 (iO k hk) = lam (iO k hk) - lam i1 * (f k * (a_s (iE k hk) : ℤ)) := fun k hk => by
    have h2 : 2 ≤ (iO k hk).1.val ∧ (iO k hk).1.val < 2 * q := by dsimp [iO]; omega
    have hodd : ¬ Even (iO k hk).1.val := by
      rintro ⟨c, hc⟩; dsimp [iO] at hc; omega
    have hk_eq : (⟨(iO k hk).1.val / 2, by omega⟩ : Fin q) = k :=
      Fin.ext (by dsimp [iO]; omega)
    dsimp only [lam1]
    rw [dite_eq_left h2, ite_eq_right hodd]
    simp only [hk_eq]
  -- Helper: split any product over `Rest` into pairs `k ≥ 1` and non-pair indices.
  have hprod_split : ∀ (φ : Rest → E),
      (∏ i : Rest, φ i) =
        (∏ i : Rest, if 2 ≤ i.1.val ∧ i.1.val < 2 * q then 1 else φ i) *
        (∏ k : Fin q, if hk : 0 < k.val then φ (iE k hk) * φ (iO k hk) else 1) := fun φ => by
    let S : Finset Rest := Finset.univ.filter fun i : Rest => 2 ≤ i.1.val ∧ i.1.val < 2 * q
    have hcomp : (∏ i : Rest, φ i) = (∏ i ∈ Sᶜ, φ i) * (∏ i ∈ S, φ i) := by
      rw [mul_comm]; exact (Finset.prod_mul_prod_compl S φ).symm
    have h1 : (∏ i ∈ Sᶜ, φ i) =
        ∏ i : Rest, if 2 ≤ i.1.val ∧ i.1.val < 2 * q then 1 else φ i := by
      have hite : (∏ i : Rest, if 2 ≤ i.1.val ∧ i.1.val < 2 * q then 1 else φ i) =
          ∏ i : Rest, if ¬ (2 ≤ i.1.val ∧ i.1.val < 2 * q) then φ i else 1 :=
        Finset.prod_congr rfl fun i _ => by split_ifs <;> rfl
      rw [hite, ← Finset.prod_filter]
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext i; simp [S]
    have h2 : (∏ i ∈ S, φ i) =
        ∏ k : Fin q, if hk : 0 < k.val then φ (iE k hk) * φ (iO k hk) else 1 := by
      let SE := S.filter fun i : Rest => Even i.1.val
      let SO := S.filter fun i : Rest => ¬ Even i.1.val
      have hdisj : Disjoint SE SO := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : SE ∪ SO = S := by
        ext i; simp only [SE, SO, Finset.mem_union, Finset.mem_filter]; tauto
      have hE : (∏ i ∈ SE, φ i) =
          ∏ k : Fin q, if hk : 0 < k.val then φ (iE k hk) else 1 := by
        rw [show (∏ k : Fin q, if hk : 0 < k.val then φ (iE k hk) else 1) =
            ∏ k ∈ Finset.univ.filter (fun k : Fin q => 0 < k.val),
              if hk : 0 < k.val then φ (iE k hk) else 1 from
          (Finset.prod_subset (Finset.filter_subset _ _) fun k _ hk =>
            dite_eq_right (by simpa [Finset.mem_filter] using hk)).symm]
        refine Finset.prod_bij
          (fun i hi => ⟨i.1.val / 2, by
            have hmem := (Finset.mem_filter.mp hi).1
            have hS := (Finset.mem_filter.mp hmem).2
            omega⟩) ?_ ?_ ?_ ?_
        · intro i hi
          have hmem := (Finset.mem_filter.mp hi).1
          have hS := (Finset.mem_filter.mp hmem).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
        · intro i₁ hi₁ i₂ hi₂ h
          have hev₁ := (Finset.mem_filter.mp hi₁).2
          have hev₂ := (Finset.mem_filter.mp hi₂).2
          have hval : i₁.1.val / 2 = i₂.1.val / 2 := congrArg Fin.val h
          obtain ⟨c₁, hc₁⟩ := hev₁
          obtain ⟨c₂, hc₂⟩ := hev₂
          exact Subtype.ext (Fin.ext (by omega))
        · intro k hk
          have hk' : 0 < k.val := (Finset.mem_filter.mp hk).2
          refine ⟨iE k hk', ?_, Fin.ext (by dsimp [iE]; omega)⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨by dsimp [iE]; omega, by dsimp [iE]; omega⟩⟩, ⟨k.val, by dsimp [iE]; omega⟩⟩
        · intro i hi
          have hmem := (Finset.mem_filter.mp hi).1
          have hS := (Finset.mem_filter.mp hmem).2
          have hev := (Finset.mem_filter.mp hi).2
          obtain ⟨c, hc⟩ := hev
          have hk : 0 < i.1.val / 2 := by omega
          rw [dite_eq_left hk]
          congr 1
          exact Subtype.ext (Fin.ext (by dsimp [iE]; omega))
      have hO : (∏ i ∈ SO, φ i) =
          ∏ k : Fin q, if hk : 0 < k.val then φ (iO k hk) else 1 := by
        rw [show (∏ k : Fin q, if hk : 0 < k.val then φ (iO k hk) else 1) =
            ∏ k ∈ Finset.univ.filter (fun k : Fin q => 0 < k.val),
              if hk : 0 < k.val then φ (iO k hk) else 1 from
          (Finset.prod_subset (Finset.filter_subset _ _) fun k _ hk =>
            dite_eq_right (by simpa [Finset.mem_filter] using hk)).symm]
        refine Finset.prod_bij
          (fun i hi => ⟨i.1.val / 2, by
            have hmem := (Finset.mem_filter.mp hi).1
            have hS := (Finset.mem_filter.mp hmem).2
            omega⟩) ?_ ?_ ?_ ?_
        · intro i hi
          have hmem := (Finset.mem_filter.mp hi).1
          have hS := (Finset.mem_filter.mp hmem).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
        · intro i₁ hi₁ i₂ hi₂ h
          have hodd₁ := (Finset.mem_filter.mp hi₁).2
          have hodd₂ := (Finset.mem_filter.mp hi₂).2
          have hval : i₁.1.val / 2 = i₂.1.val / 2 := congrArg Fin.val h
          have hmod1 : i₁.1.val % 2 = 1 := by
            rcases Nat.mod_two_eq_zero_or_one i₁.1.val with h0 | h1
            · exact False.elim (hodd₁ ⟨i₁.1.val / 2, by omega⟩)
            · exact h1
          have hmod2 : i₂.1.val % 2 = 1 := by
            rcases Nat.mod_two_eq_zero_or_one i₂.1.val with h0 | h1
            · exact False.elim (hodd₂ ⟨i₂.1.val / 2, by omega⟩)
            · exact h1
          exact Subtype.ext (Fin.ext (by omega))
        · intro k hk
          have hk' : 0 < k.val := (Finset.mem_filter.mp hk).2
          refine ⟨iO k hk', ?_, Fin.ext (by dsimp [iO]; omega)⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨by dsimp [iO]; omega, by dsimp [iO]; omega⟩⟩, ?_⟩
          rintro ⟨c, hc⟩; dsimp [iO] at hc; omega
        · intro i hi
          have hmem := (Finset.mem_filter.mp hi).1
          have hS := (Finset.mem_filter.mp hmem).2
          have hodd := (Finset.mem_filter.mp hi).2
          have hmod : i.1.val % 2 = 1 := by
            rcases Nat.mod_two_eq_zero_or_one i.1.val with h0 | h1
            · exact False.elim (hodd ⟨i.1.val / 2, by omega⟩)
            · exact h1
          have hk : 0 < i.1.val / 2 := by omega
          rw [dite_eq_left hk]
          congr 1
          exact Subtype.ext (Fin.ext (by dsimp [iO]; omega))
      rw [← hunion, Finset.prod_union hdisj, hE, hO, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      split_ifs with hk
      · rfl
      · rw [mul_one]
    rw [hcomp, h1, h2]
  -- Shear 1 identity for the `cY + cU` product and the `gU` product.
  have hS1_pair : ∀ u' : Rest → U,
      cY (Φ₁ u' i1) *
        (∏ k : Fin q, if hk : 0 < k.val then
          cY (Φ₁ u' (iO k hk)) ^ (f k * (a_s (iE k hk) : ℤ)) *
          cY (Φ₁ u' (iE k hk)) ^ (-(f k * (a_s (iO k hk) : ℤ))) *
          cU (Φ₁ u' (iE k hk)) (Φ₁ u' (iO k hk)) ^ f k else 1) =
        cY (u' i1) * (∏ k : Fin q, if hk : 0 < k.val then
          cU (u' (iE k hk)) (u' (iO k hk)) ^ f k else 1) := fun u' => by
    have h1 : cY (Φ₁ u' i1) = cY (u' i1) * (cY (shift1 u'))⁻¹ := by
      change cY (if i1 = i1 then u' i1 * (shift1 u')⁻¹ else u' i1) = _
      rw [ite_eq_left rfl, map_mul, map_inv]
    have h2 : (∏ k : Fin q, if hk : 0 < k.val then
        cY (Φ₁ u' (iO k hk)) ^ (f k * (a_s (iE k hk) : ℤ)) *
        cY (Φ₁ u' (iE k hk)) ^ (-(f k * (a_s (iO k hk) : ℤ))) *
        cU (Φ₁ u' (iE k hk)) (Φ₁ u' (iO k hk)) ^ f k else 1) =
        cY (shift1 u') * (∏ k : Fin q, if hk : 0 < k.val then
          cU (u' (iE k hk)) (u' (iO k hk)) ^ f k else 1) := by
      have hc : cY (shift1 u') = ∏ k : Fin q, if hk : 0 < k.val then
          cY (u' (iO k hk)) ^ (f k * (a_s (iE k hk) : ℤ)) *
          cY (u' (iE k hk)) ^ (-(f k * (a_s (iO k hk) : ℤ))) else 1 := by
        change cY (∏ k : Fin q, _) = _
        rw [map_prod]
        refine Finset.prod_congr rfl fun k _ => ?_
        split_ifs with hk
        · rw [map_mul, map_zpow, map_zpow]
        · exact map_one cY
      rw [hc, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      split_ifs with hk
      · have hE' : Φ₁ u' (iE k hk) = u' (iE k hk) := ite_eq_right (hiE_ne1 k hk)
        have hO' : Φ₁ u' (iO k hk) = u' (iO k hk) := ite_eq_right (hiO_ne1 k hk)
        rw [hE', hO']
      · rw [mul_one]
    rw [h1, h2, mul_assoc (cY (u' i1)), ← mul_assoc (cY (shift1 u'))⁻¹, inv_mul_cancel, one_mul]
  have hS1_g : ∀ u' : Rest → U,
      (∏ i : Rest, gU (Φ₁ u' i) ^ lam i) = ∏ i : Rest, gU (u' i) ^ lam1 i := fun u' => by
    rw [hprod_split (fun i => gU (Φ₁ u' i) ^ lam i), hprod_split (fun i => gU (u' i) ^ lam1 i)]
    have hnon : (∏ i : Rest, if 2 ≤ i.1.val ∧ i.1.val < 2 * q then 1 else
          gU (Φ₁ u' i) ^ lam i) =
        (∏ i : Rest, if 2 ≤ i.1.val ∧ i.1.val < 2 * q then 1 else gU (u' i) ^ lam1 i) *
          (gU (shift1 u') ^ lam i1)⁻¹ := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i1),
        ← Finset.mul_prod_erase Finset.univ
          (fun i : Rest => if 2 ≤ i.1.val ∧ i.1.val < 2 * q then 1 else gU (u' i) ^ lam1 i)
          (Finset.mem_univ i1)]
      have h1_not : ¬ (2 ≤ i1.1.val ∧ i1.1.val < 2 * q) := by dsimp [i1]; omega
      rw [ite_eq_right h1_not, ite_eq_right h1_not, hlam1_1]
      have h1val : gU (Φ₁ u' i1) ^ lam i1 = gU (u' i1) ^ lam i1 * (gU (shift1 u') ^ lam i1)⁻¹ := by
        change gU (if i1 = i1 then u' i1 * (shift1 u')⁻¹ else u' i1) ^ lam i1 = _
        rw [ite_eq_left rfl, map_mul, map_inv, mul_zpow, inv_zpow]
      have hrest : (∏ i ∈ Finset.univ.erase i1,
            if 2 ≤ i.1.val ∧ i.1.val < 2 * q then 1 else gU (Φ₁ u' i) ^ lam i) =
          ∏ i ∈ Finset.univ.erase i1,
            if 2 ≤ i.1.val ∧ i.1.val < 2 * q then 1 else gU (u' i) ^ lam1 i := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ i1 := Finset.ne_of_mem_erase hi
        split_ifs with h2
        · rfl
        · have hΦ : Φ₁ u' i = u' i := ite_eq_right hne
          have hlam : lam1 i = lam i := dite_eq_right h2
          rw [hΦ, hlam]
      rw [h1val, hrest]; ac_rfl
    have hshift_g : (gU (shift1 u') ^ lam i1)⁻¹ =
        ∏ k : Fin q, if hk : 0 < k.val then
          gU (u' (iE k hk)) ^ (lam i1 * (f k * (a_s (iO k hk) : ℤ))) *
          gU (u' (iO k hk)) ^ (-(lam i1 * (f k * (a_s (iE k hk) : ℤ)))) else 1 := by
      change (gU (∏ k : Fin q, _) ^ lam i1)⁻¹ = _
      rw [map_prod, ← Finset.prod_zpow, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      split_ifs with hk
      · rw [map_mul, map_zpow, map_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, mul_inv,
          ← zpow_neg, ← zpow_neg]
        rw [mul_comm (f k * (a_s (iE k hk) : ℤ)) (lam i1),
          mul_comm (-(f k * (a_s (iO k hk) : ℤ))) (lam i1), mul_neg, neg_neg, mul_comm]
      · rw [map_one, one_zpow, inv_one]
    have hpair_g : (gU (shift1 u') ^ lam i1)⁻¹ *
        (∏ k : Fin q, if hk : 0 < k.val then
          gU (Φ₁ u' (iE k hk)) ^ lam (iE k hk) * gU (Φ₁ u' (iO k hk)) ^ lam (iO k hk) else 1) =
        ∏ k : Fin q, if hk : 0 < k.val then
          gU (u' (iE k hk)) ^ lam1 (iE k hk) * gU (u' (iO k hk)) ^ lam1 (iO k hk) else 1 := by
      rw [hshift_g, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      split_ifs with hk
      · have hE' : Φ₁ u' (iE k hk) = u' (iE k hk) := ite_eq_right (hiE_ne1 k hk)
        have hO' : Φ₁ u' (iO k hk) = u' (iO k hk) := ite_eq_right (hiO_ne1 k hk)
        rw [hE', hO', hlam1_E k hk, hlam1_O k hk, zpow_add, sub_eq_add_neg, zpow_add]
        ac_rfl
      · rw [mul_one]
    rw [hnon, mul_assoc, hpair_g]
  -- Shear 2: `SL_2(ℤ)` Bézout rotation on each pair `(iE k, iO k)` (`k ≥ 1`) killing `lam1 (iE k)`.
  have hbez : ∀ k : Fin q, ∃ M : ℤ × ℤ × ℤ × ℤ,
      M.1 * M.2.2.2 - M.2.1 * M.2.2.1 = 1 ∧
      ∀ hk : 0 < k.val, lam1 (iE k hk) * M.1 + lam1 (iO k hk) * M.2.2.1 = 0 := fun k => by
    by_cases hk : 0 < k.val
    · obtain ⟨pk, qk, rk, tk, hdet, hkill⟩ := bezout_sl2 (lam1 (iE k hk)) (lam1 (iO k hk))
      exact ⟨(pk, qk, rk, tk), hdet, fun _ => hkill⟩
    · exact ⟨(1, 0, 0, 1), by ring, fun hk' => False.elim (hk hk')⟩
  choose M hM_det hM_kill using hbez
  let pk : Fin q → ℤ := fun k => (M k).1
  let qk : Fin q → ℤ := fun k => (M k).2.1
  let rk : Fin q → ℤ := fun k => (M k).2.2.1
  let tk : Fin q → ℤ := fun k => (M k).2.2.2
  let Φ₂_fun : (Rest → U) → (Rest → U) := fun u i =>
    if h2 : 2 ≤ i.1.val ∧ i.1.val < 2 * q then
      let k : Fin q := ⟨i.1.val / 2, by omega⟩
      have hk : 0 < k.val := by dsimp [k]; omega
      if Even i.1.val then u (iE k hk) ^ pk k * u (iO k hk) ^ qk k
      else u (iE k hk) ^ rk k * u (iO k hk) ^ tk k
    else u i
  let Φ₂_inv : (Rest → U) → (Rest → U) := fun u i =>
    if h2 : 2 ≤ i.1.val ∧ i.1.val < 2 * q then
      let k : Fin q := ⟨i.1.val / 2, by omega⟩
      have hk : 0 < k.val := by dsimp [k]; omega
      if Even i.1.val then u (iE k hk) ^ tk k * u (iO k hk) ^ (-qk k)
      else u (iE k hk) ^ (-rk k) * u (iO k hk) ^ pk k
    else u i
  have hΦ₂_E : ∀ (u : Rest → U) (k : Fin q) (hk : 0 < k.val),
      Φ₂_fun u (iE k hk) = u (iE k hk) ^ pk k * u (iO k hk) ^ qk k := fun u k hk => by
    have h2 : 2 ≤ (iE k hk).1.val ∧ (iE k hk).1.val < 2 * q := by dsimp [iE]; omega
    have hev : Even (iE k hk).1.val := ⟨k.val, by dsimp [iE]; omega⟩
    have hk_eq : (⟨(iE k hk).1.val / 2, by omega⟩ : Fin q) = k :=
      Fin.ext (by dsimp [iE]; omega)
    dsimp only [Φ₂_fun]
    rw [dite_eq_left h2, ite_eq_left hev]
    simp only [hk_eq]
  have hΦ₂_O : ∀ (u : Rest → U) (k : Fin q) (hk : 0 < k.val),
      Φ₂_fun u (iO k hk) = u (iE k hk) ^ rk k * u (iO k hk) ^ tk k := fun u k hk => by
    have h2 : 2 ≤ (iO k hk).1.val ∧ (iO k hk).1.val < 2 * q := by dsimp [iO]; omega
    have hodd : ¬ Even (iO k hk).1.val := by rintro ⟨c, hc⟩; dsimp [iO] at hc; omega
    have hk_eq : (⟨(iO k hk).1.val / 2, by omega⟩ : Fin q) = k :=
      Fin.ext (by dsimp [iO]; omega)
    dsimp only [Φ₂_fun]
    rw [dite_eq_left h2, ite_eq_right hodd]
    simp only [hk_eq]
  have hΦ₂_inv_E : ∀ (u : Rest → U) (k : Fin q) (hk : 0 < k.val),
      Φ₂_inv u (iE k hk) = u (iE k hk) ^ tk k * u (iO k hk) ^ (-qk k) := fun u k hk => by
    have h2 : 2 ≤ (iE k hk).1.val ∧ (iE k hk).1.val < 2 * q := by dsimp [iE]; omega
    have hev : Even (iE k hk).1.val := ⟨k.val, by dsimp [iE]; omega⟩
    have hk_eq : (⟨(iE k hk).1.val / 2, by omega⟩ : Fin q) = k :=
      Fin.ext (by dsimp [iE]; omega)
    dsimp only [Φ₂_inv]
    rw [dite_eq_left h2, ite_eq_left hev]
    simp only [hk_eq]
  have hΦ₂_inv_O : ∀ (u : Rest → U) (k : Fin q) (hk : 0 < k.val),
      Φ₂_inv u (iO k hk) = u (iE k hk) ^ (-rk k) * u (iO k hk) ^ pk k := fun u k hk => by
    have h2 : 2 ≤ (iO k hk).1.val ∧ (iO k hk).1.val < 2 * q := by dsimp [iO]; omega
    have hodd : ¬ Even (iO k hk).1.val := by rintro ⟨c, hc⟩; dsimp [iO] at hc; omega
    have hk_eq : (⟨(iO k hk).1.val / 2, by omega⟩ : Fin q) = k :=
      Fin.ext (by dsimp [iO]; omega)
    dsimp only [Φ₂_inv]
    rw [dite_eq_left h2, ite_eq_right hodd]
    simp only [hk_eq]
  let Φ₂ : (Rest → U) ≃* (Rest → U) :=
    { toFun := Φ₂_fun
      invFun := Φ₂_inv
      left_inv := fun u => funext fun i => by
        by_cases h2 : 2 ≤ i.1.val ∧ i.1.val < 2 * q
        · let k : Fin q := ⟨i.1.val / 2, by omega⟩
          have hk : 0 < k.val := by dsimp [k]; omega
          by_cases hev : Even i.1.val
          · have hi_eq : i = iE k hk := by
              obtain ⟨c, hc⟩ := hev; exact Subtype.ext (Fin.ext (by dsimp [iE, k]; omega))
            rw [hi_eq, hΦ₂_inv_E _ k hk, hΦ₂_E _ k hk, hΦ₂_O _ k hk]
            exact sl2_cancel_fst (u (iE k hk)) (u (iO k hk)) (hM_det k)
          · have hi_eq : i = iO k hk := by
              have hmod : i.1.val % 2 = 1 := by
                rcases Nat.mod_two_eq_zero_or_one i.1.val with h0 | h1
                · exact False.elim (hev ⟨i.1.val / 2, by omega⟩)
                · exact h1
              exact Subtype.ext (Fin.ext (by dsimp [iO, k]; omega))
            rw [hi_eq, hΦ₂_inv_O _ k hk, hΦ₂_E _ k hk, hΦ₂_O _ k hk]
            exact sl2_cancel_snd (u (iE k hk)) (u (iO k hk)) (hM_det k)
        · dsimp only [Φ₂_inv, Φ₂_fun]
          rw [dite_eq_right h2, dite_eq_right h2]
      right_inv := fun u => funext fun i => by
        by_cases h2 : 2 ≤ i.1.val ∧ i.1.val < 2 * q
        · let k : Fin q := ⟨i.1.val / 2, by omega⟩
          have hk : 0 < k.val := by dsimp [k]; omega
          have hdet_inv : tk k * pk k - (-qk k) * (-rk k) = 1 := by
            have := hM_det k; linarith
          by_cases hev : Even i.1.val
          · have hi_eq : i = iE k hk := by
              obtain ⟨c, hc⟩ := hev; exact Subtype.ext (Fin.ext (by dsimp [iE, k]; omega))
            rw [hi_eq, hΦ₂_E _ k hk, hΦ₂_inv_E _ k hk, hΦ₂_inv_O _ k hk]
            have h := sl2_cancel_fst (u (iE k hk)) (u (iO k hk)) hdet_inv
            simpa only [neg_neg] using h
          · have hi_eq : i = iO k hk := by
              have hmod : i.1.val % 2 = 1 := by
                rcases Nat.mod_two_eq_zero_or_one i.1.val with h0 | h1
                · exact False.elim (hev ⟨i.1.val / 2, by omega⟩)
                · exact h1
              exact Subtype.ext (Fin.ext (by dsimp [iO, k]; omega))
            rw [hi_eq, hΦ₂_O _ k hk, hΦ₂_inv_E _ k hk, hΦ₂_inv_O _ k hk]
            have h := sl2_cancel_snd (u (iE k hk)) (u (iO k hk)) hdet_inv
            simpa only [neg_neg] using h
        · dsimp only [Φ₂_inv, Φ₂_fun]
          rw [dite_eq_right h2, dite_eq_right h2]
      map_mul' := fun u v => funext fun i => by
        dsimp only [Φ₂_fun, Pi.mul_apply]
        split_ifs with h2 hev
        · rw [mul_zpow, mul_zpow]; ac_rfl
        · rw [mul_zpow, mul_zpow]; ac_rfl
        · rfl }
  -- Shear 2 preserves `cU` on every pair `k ≥ 1`, preserves `i1`, and kills `gU` on `iE k`.
  have hS2_pair : ∀ u'' : Rest → U,
      cY (Φ₂ u'' i1) * (∏ k : Fin q, if hk : 0 < k.val then
          cU (Φ₂ u'' (iE k hk)) (Φ₂ u'' (iO k hk)) ^ f k else 1) =
        cY (u'' i1) * (∏ k : Fin q, if hk : 0 < k.val then
          cU (u'' (iE k hk)) (u'' (iO k hk)) ^ f k else 1) := fun u'' => by
    have h1 : Φ₂ u'' i1 = u'' i1 := by
      dsimp only [Φ₂, MulEquiv.coe_mk, Equiv.coe_fn_mk, Φ₂_fun]
      exact dite_eq_right (by dsimp [i1]; omega)
    rw [h1]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    split_ifs with hk
    · change cU (Φ₂_fun u'' (iE k hk)) (Φ₂_fun u'' (iO k hk)) ^ f k = _
      rw [hΦ₂_E _ k hk, hΦ₂_O _ k hk, bilin_zpow_mul cU hcU_self, hM_det k, zpow_one]
    · rfl
  have hS2_g : ∀ u'' : Rest → U,
      (∏ i : Rest, gU (Φ₂ u'' i) ^ lam1 i) =
        (∏ i : Rest, if 2 ≤ i.1.val ∧ i.1.val < 2 * q then 1 else gU (u'' i) ^ lam1 i) *
        (∏ k : Fin q, if hk : 0 < k.val then
          gU (u'' (iO k hk)) ^ (lam1 (iE k hk) * qk k + lam1 (iO k hk) * tk k) else 1) :=
    fun u'' => by
      rw [hprod_split (fun i => gU (Φ₂ u'' i) ^ lam1 i)]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        split_ifs with h2
        · rfl
        · have hΦ : Φ₂ u'' i = u'' i := by
            dsimp only [Φ₂, MulEquiv.coe_mk, Equiv.coe_fn_mk, Φ₂_fun]
            exact dite_eq_right h2
          rw [hΦ]
      · refine Finset.prod_congr rfl fun k _ => ?_
        split_ifs with hk
        · change gU (Φ₂_fun u'' (iE k hk)) ^ lam1 (iE k hk) *
            gU (Φ₂_fun u'' (iO k hk)) ^ lam1 (iO k hk) = _
          rw [hΦ₂_E _ k hk, hΦ₂_O _ k hk, map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_zpow,
            mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
          calc gU (u'' (iE k hk)) ^ (pk k * lam1 (iE k hk)) *
                gU (u'' (iO k hk)) ^ (qk k * lam1 (iE k hk)) *
                (gU (u'' (iE k hk)) ^ (rk k * lam1 (iO k hk)) *
                gU (u'' (iO k hk)) ^ (tk k * lam1 (iO k hk)))
              = gU (u'' (iE k hk)) ^ (lam1 (iE k hk) * pk k + lam1 (iO k hk) * rk k) *
                gU (u'' (iO k hk)) ^ (lam1 (iE k hk) * qk k + lam1 (iO k hk) * tk k) := by
                  rw [zpow_add, zpow_add, mul_comm (lam1 (iE k hk)) (pk k),
                    mul_comm (lam1 (iO k hk)) (rk k), mul_comm (lam1 (iE k hk)) (qk k),
                    mul_comm (lam1 (iO k hk)) (tk k)]
                  ac_rfl
            _ = _ := by rw [hM_kill k hk, zpow_zero, one_mul]
        · rfl
  -- Combine `Φ = Φ₂.trans Φ₁` (so `Φ u'' = Φ₁ (Φ₂ u'')`) and split `Rest` into `FirstT` / `OtherT`.
  let Φ : (Rest → U) ≃* (Rest → U) := Φ₂.trans Φ₁
  let IsFT : Rest → Prop := fun i => 2 ≤ i.1.val ∧ i.1.val < 2 * q ∧ Even i.1.val
  let FirstT := {i : Rest // IsFT i}
  let OtherT := {i : Rest // ¬ IsFT i}
  let eSplit : (FirstT → U) × (OtherT → U) ≃* (Rest → U) :=
    { toFun := fun p i => if h : IsFT i then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
      invFun := fun u => (fun i => u i.1, fun i => u i.1)
      left_inv := fun ⟨u₁, u₂⟩ => Prod.ext
        (funext fun ⟨i, hi⟩ => dite_eq_left hi)
        (funext fun ⟨i, hi⟩ => dite_eq_right hi)
      right_inv := fun u => funext fun i => by
        change (if h : IsFT i then u i else u i) = u i
        split_ifs <;> rfl
      map_mul' := fun p₁ p₂ => funext fun i => by
        change (if h : IsFT i then p₁.1 ⟨i, h⟩ * p₂.1 ⟨i, h⟩ else p₁.2 ⟨i, h⟩ * p₂.2 ⟨i, h⟩) =
          (if h : IsFT i then p₁.1 ⟨i, h⟩ else p₁.2 ⟨i, h⟩) *
            (if h : IsFT i then p₂.1 ⟨i, h⟩ else p₂.2 ⟨i, h⟩)
        split_ifs <;> rfl }
  have hi1_other : ¬ IsFT i1 := by dsimp [IsFT, i1]; omega
  have hiE_first : ∀ (k : Fin q) (hk : 0 < k.val), IsFT (iE k hk) := fun k hk =>
    ⟨by dsimp [iE]; omega, by dsimp [iE]; omega, ⟨k.val, by dsimp [iE]; omega⟩⟩
  have hiO_other : ∀ (k : Fin q) (hk : 0 < k.val), ¬ IsFT (iO k hk) := fun k hk h => by
    obtain ⟨c, hc⟩ := h.2.2; dsimp [iO] at hc; omega
  -- Construct `h_hom` and `t_cub` for `OneDigitCount.card_two_cubic_ge`.
  let U_grp := FirstT → U
  let N_grp := X × (OtherT → U)
  let h_hom : U_grp → N_grp →* E := fun z =>
    { toFun := fun n =>
        pwX n.1 * cY (n.2 ⟨i1, hi1_other⟩) *
        (∏ k : Fin q, if hk : 0 < k.val then
          cU (z ⟨iE k hk, hiE_first k hk⟩) (n.2 ⟨iO k hk, hiO_other k hk⟩) ^ f k else 1) *
        ((∏ i : Rest, if h2 : 2 ≤ i.1.val ∧ i.1.val < 2 * q then 1 else
            gU (n.2 ⟨i, fun hf => h2 ⟨hf.1, hf.2.1⟩⟩) ^ lam1 i) *
         (∏ k : Fin q, if hk : 0 < k.val then
            gU (n.2 ⟨iO k hk, hiO_other k hk⟩) ^
              (lam1 (iE k hk) * qk k + lam1 (iO k hk) * tk k) else 1))
      map_one' := by
        have h1 : (∏ k : Fin q, if hk : 0 < k.val then
            cU (z ⟨iE k hk, hiE_first k hk⟩) (1 : U) ^ f k else 1) = 1 :=
          Finset.prod_eq_one fun k _ => by split_ifs <;> simp
        have h2 : (∏ i : Rest, if h2 : 2 ≤ i.1.val ∧ i.1.val < 2 * q then 1 else
            gU (1 : U) ^ lam1 i) = 1 :=
          Finset.prod_eq_one fun i _ => by split_ifs <;> simp
        have h3 : (∏ k : Fin q, if hk : 0 < k.val then
            gU (1 : U) ^ (lam1 (iE k hk) * qk k + lam1 (iO k hk) * tk k) else 1) = 1 :=
          Finset.prod_eq_one fun k _ => by split_ifs <;> simp
        change pwX 1 * cY 1 *
            (∏ k : Fin q, if hk : 0 < k.val then
              cU (z ⟨iE k hk, hiE_first k hk⟩) (1 : U) ^ f k else 1) *
            ((∏ i : Rest, if h2 : 2 ≤ i.1.val ∧ i.1.val < 2 * q then 1 else
              gU (1 : U) ^ lam1 i) *
             (∏ k : Fin q, if hk : 0 < k.val then
              gU (1 : U) ^ (lam1 (iE k hk) * qk k + lam1 (iO k hk) * tk k) else 1)) = 1
        rw [map_one, map_one, h1, h2, h3, mul_one, mul_one, mul_one]
      map_mul' := fun n₁ n₂ => by
        have h1 : (∏ k : Fin q, if hk : 0 < k.val then
            cU (z ⟨iE k hk, hiE_first k hk⟩)
              (n₁.2 ⟨iO k hk, hiO_other k hk⟩ * n₂.2 ⟨iO k hk, hiO_other k hk⟩) ^ f k else 1) =
            (∏ k : Fin q, if hk : 0 < k.val then
              cU (z ⟨iE k hk, hiE_first k hk⟩) (n₁.2 ⟨iO k hk, hiO_other k hk⟩) ^ f k else 1) *
            (∏ k : Fin q, if hk : 0 < k.val then
              cU (z ⟨iE k hk, hiE_first k hk⟩) (n₂.2 ⟨iO k hk, hiO_other k hk⟩) ^ f k else 1) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun k _ => ?_
          split_ifs with hk
          · rw [map_mul, mul_zpow]
          · rw [mul_one]
        have h2 : (∏ i : Rest, if h2 : 2 ≤ i.1.val ∧ i.1.val < 2 * q then 1 else
            gU (n₁.2 ⟨i, fun hf => h2 ⟨hf.1, hf.2.1⟩⟩ *
              n₂.2 ⟨i, fun hf => h2 ⟨hf.1, hf.2.1⟩⟩) ^ lam1 i) =
            (∏ i : Rest, if h2 : 2 ≤ i.1.val ∧ i.1.val < 2 * q then 1 else
              gU (n₁.2 ⟨i, fun hf => h2 ⟨hf.1, hf.2.1⟩⟩) ^ lam1 i) *
            (∏ i : Rest, if h2 : 2 ≤ i.1.val ∧ i.1.val < 2 * q then 1 else
              gU (n₂.2 ⟨i, fun hf => h2 ⟨hf.1, hf.2.1⟩⟩) ^ lam1 i) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          split_ifs with h2
          · rw [mul_one]
          · rw [map_mul, mul_zpow]
        have h3 : (∏ k : Fin q, if hk : 0 < k.val then
            gU (n₁.2 ⟨iO k hk, hiO_other k hk⟩ * n₂.2 ⟨iO k hk, hiO_other k hk⟩) ^
              (lam1 (iE k hk) * qk k + lam1 (iO k hk) * tk k) else 1) =
            (∏ k : Fin q, if hk : 0 < k.val then
              gU (n₁.2 ⟨iO k hk, hiO_other k hk⟩) ^
                (lam1 (iE k hk) * qk k + lam1 (iO k hk) * tk k) else 1) *
            (∏ k : Fin q, if hk : 0 < k.val then
              gU (n₂.2 ⟨iO k hk, hiO_other k hk⟩) ^
                (lam1 (iE k hk) * qk k + lam1 (iO k hk) * tk k) else 1) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun k _ => ?_
          split_ifs with hk
          · rw [map_mul, mul_zpow]
          · rw [mul_one]
        change pwX (n₁.1 * n₂.1) * cY (n₁.2 ⟨i1, hi1_other⟩ * n₂.2 ⟨i1, hi1_other⟩) *
            (∏ k : Fin q, if hk : 0 < k.val then
              cU (z ⟨iE k hk, hiE_first k hk⟩)
                (n₁.2 ⟨iO k hk, hiO_other k hk⟩ * n₂.2 ⟨iO k hk, hiO_other k hk⟩) ^ f k else 1) *
            ((∏ i : Rest, if h2 : 2 ≤ i.1.val ∧ i.1.val < 2 * q then 1 else
              gU (n₁.2 ⟨i, fun hf => h2 ⟨hf.1, hf.2.1⟩⟩ *
                n₂.2 ⟨i, fun hf => h2 ⟨hf.1, hf.2.1⟩⟩) ^ lam1 i) *
             (∏ k : Fin q, if hk : 0 < k.val then
              gU (n₁.2 ⟨iO k hk, hiO_other k hk⟩ * n₂.2 ⟨iO k hk, hiO_other k hk⟩) ^
                (lam1 (iE k hk) * qk k + lam1 (iO k hk) * tk k) else 1)) = _
        rw [map_mul pwX, map_mul cY, h1, h2, h3]; ac_rfl }
  let uOf : U_grp × N_grp → (Rest → U) := fun p => Φ (eSplit (p.1, p.2.2))
  let t_cub : U_grp × N_grp → N₁ := fun p =>
    linU p.2.1 (uOf p) * B_T (uOf p) (uOf p) * T_T (uOf p) (uOf p) (uOf p)
  obtain ⟨κ, hκ⟩ := exists_injective_hom_zmod (p := p) hN₁
  let linUκ : X →* (Rest → U) →* Multiplicative (ZMod p) :=
    (MonoidHom.compHom κ).comp linU
  let BTκ : (Rest → U) →* (Rest → U) →* Multiplicative (ZMod p) :=
    (MonoidHom.compHom κ).comp B_T
  let TTκ : (Rest → U) →* (Rest → U) →* (Rest → U) →* Multiplicative (ZMod p) :=
    (MonoidHom.compHom (MonoidHom.compHom κ)).comp T_T
  let inF : U_grp →* (Rest → U) :=
    Φ.toMonoidHom.comp (eSplit.toMonoidHom.comp (MonoidHom.inl U_grp (OtherT → U)))
  let inO : N_grp →* (Rest → U) :=
    Φ.toMonoidHom.comp (eSplit.toMonoidHom.comp
      ((MonoidHom.inr U_grp (OtherT → U)).comp (MonoidHom.snd X (OtherT → U))))
  have huOf_eq : ∀ (z : U_grp) (n : N_grp), uOf (z, n) = inF z * inO n := fun z n => by
    dsimp only [uOf, inF, inO, MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply,
      MonoidHom.coe_snd, MulEquiv.coe_toMonoidHom]
    rw [← map_mul Φ, ← map_mul eSplit, Prod.mk_mul_mk, mul_one, one_mul]
    rfl
  have hU3 : IsPolyMap p 3 fun z : U_grp => toAdd (κ (t_cub (z, 1))) := by
    have hfun : (fun z : U_grp => toAdd (κ (t_cub (z, 1)))) =
        fun z => toAdd (BTκ (inF z) (inF z)) + toAdd (TTκ (1 * inF z) (1 * inF z) (1 * inF z)) :=
      funext fun z => by
        have hu1 : uOf (z, 1) = inF z := by rw [huOf_eq, map_one, mul_one]
        change toAdd (κ (linU 1 (uOf (z, 1)) * B_T (uOf (z, 1)) (uOf (z, 1)) *
          T_T (uOf (z, 1)) (uOf (z, 1)) (uOf (z, 1)))) = _
        rw [hu1, map_one linU, MonoidHom.one_apply, one_mul, map_mul κ, toAdd_mul, one_mul]
        rfl
    rw [hfun]
    exact ((IsPolyMap.bilin BTκ inF inF).mono (by norm_num)).add
      (IsPolyMap.trilin_affine TTκ 1 1 1 inF inF inF)
  have hN3 : ∀ z : U_grp, IsPolyMap p 3 fun n : N_grp => toAdd (κ (t_cub (z, n))) := fun z => by
    have hfun : (fun n : N_grp => toAdd (κ (t_cub (z, n)))) =
        fun n =>
          (toAdd (linUκ (1 * MonoidHom.fst X (OtherT → U) n) (inF z * inO n)) +
           toAdd (BTκ (inF z * inO n) (inF z * inO n))) +
          toAdd (TTκ (inF z * inO n) (inF z * inO n) (inF z * inO n)) := funext fun n => by
      change toAdd (κ (linU n.1 (uOf (z, n)) * B_T (uOf (z, n)) (uOf (z, n)) *
        T_T (uOf (z, n)) (uOf (z, n)) (uOf (z, n)))) = _
      rw [huOf_eq z n, map_mul κ, map_mul κ, toAdd_mul, toAdd_mul, one_mul]
      rfl
    rw [hfun]
    exact (((IsPolyMap.bilin_affine linUκ 1 (inF z) (MonoidHom.fst X (OtherT → U)) inO).mono
      (by norm_num)).add
      ((IsPolyMap.bilin_affine BTκ (inF z) (inF z) inO inO).mono (by norm_num))).add
      (IsPolyMap.trilin_affine TTκ (inF z) (inF z) (inF z) inO inO inO)
  have ht1 : t_cub (1, 1) = 1 := by
    have hu1 : uOf (1, 1) = 1 := by
      dsimp only [uOf]
      change Φ (eSplit (1, 1)) = 1
      rw [show ((1 : U_grp), (1 : OtherT → U)) = 1 from rfl, map_one, map_one]
    change linU 1 (uOf (1, 1)) * B_T (uOf (1, 1)) (uOf (1, 1)) *
      T_T (uOf (1, 1)) (uOf (1, 1)) (uOf (1, 1)) = 1
    rw [hu1, map_one linU, map_one B_T, map_one T_T]
    simp
  have h2c := card_two_cubic_ge (p := p) (isPGroup_pi hU)
    (isPGroup_prod hX (isPGroup_pi hU)) N₁ κ hκ h_hom t_cub hU3 hN3 ht1
  -- Match `U_grp × N_grp` with `X × (Rest → U)` via `(z, (x, w)) ↦ (x, Φ (eSplit (z, w)))`.
  let eDom : U_grp × N_grp ≃ X × (Rest → U) :=
    { toFun := fun p => (p.2.1, uOf p)
      invFun := fun q => ((eSplit.symm (Φ.symm q.2)).1, (q.1, (eSplit.symm (Φ.symm q.2)).2))
      left_inv := fun ⟨z, ⟨x, w⟩⟩ => by
        dsimp only [uOf]
        simp only [MulEquiv.symm_apply_apply]
      right_inv := fun ⟨x, u⟩ => by
        dsimp only [uOf]
        simp only [Prod.mk.eta, MulEquiv.apply_symm_apply] }
  have hval_eq : ∀ p : U_grp × N_grp,
      h_hom p.1 p.2 * (t_cub p : E) =
        pwX (eDom p).1 *
        cY ((eDom p).2 i1) *
        (∏ k : Fin q, if hk : 0 < k.val then
          cY ((eDom p).2 (iO k hk)) ^ (f k * (a_s (iE k hk) : ℤ)) *
          cY ((eDom p).2 (iE k hk)) ^ (-(f k * (a_s (iO k hk) : ℤ))) *
          cU ((eDom p).2 (iE k hk)) ((eDom p).2 (iO k hk)) ^ f k else 1) *
        (∏ i : Rest, gU ((eDom p).2 i) ^ lam i) *
        ((linU (eDom p).1 (eDom p).2 * B_T (eDom p).2 (eDom p).2 *
          T_T (eDom p).2 (eDom p).2 (eDom p).2 : N₁) : E) := by
    rintro ⟨z, ⟨x, w⟩⟩
    let u'' : Rest → U := eSplit (z, w)
    have he2 : (eDom (z, (x, w))).2 = Φ₁ (Φ₂ u'') := rfl
    have he1 : (eDom (z, (x, w))).1 = x := rfl
    have hu''_1 : u'' i1 = w ⟨i1, hi1_other⟩ := by
      dsimp only [u'', eSplit, MulEquiv.coe_mk, Equiv.coe_fn_mk]
      exact dite_eq_right hi1_other
    have hu''_E : ∀ (k : Fin q) (hk : 0 < k.val), u'' (iE k hk) = z ⟨iE k hk, hiE_first k hk⟩ :=
      fun k hk => by
        dsimp only [u'', eSplit, MulEquiv.coe_mk, Equiv.coe_fn_mk]
        exact dite_eq_left (hiE_first k hk)
    have hu''_O : ∀ (k : Fin q) (hk : 0 < k.val), u'' (iO k hk) = w ⟨iO k hk, hiO_other k hk⟩ :=
      fun k hk => by
        dsimp only [u'', eSplit, MulEquiv.coe_mk, Equiv.coe_fn_mk]
        exact dite_eq_right (hiO_other k hk)
    have hnon_eq : (∏ i : Rest, if h2 : 2 ≤ i.1.val ∧ i.1.val < 2 * q then 1 else
          gU (w ⟨i, fun hf => h2 ⟨hf.1, hf.2.1⟩⟩) ^ lam1 i) =
        ∏ i : Rest, if 2 ≤ i.1.val ∧ i.1.val < 2 * q then 1 else gU (u'' i) ^ lam1 i := by
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs with h2
      · rfl
      · have hnot : ¬ IsFT i := fun hf => h2 ⟨hf.1, hf.2.1⟩
        have hu''_i : u'' i = w ⟨i, hnot⟩ := by
          dsimp only [u'', eSplit, MulEquiv.coe_mk, Equiv.coe_fn_mk]
          exact dite_eq_right hnot
        rw [hu''_i]
    have hpair_eq : (∏ k : Fin q, if hk : 0 < k.val then
          cU (z ⟨iE k hk, hiE_first k hk⟩) (w ⟨iO k hk, hiO_other k hk⟩) ^ f k else 1) =
        ∏ k : Fin q, if hk : 0 < k.val then
          cU (u'' (iE k hk)) (u'' (iO k hk)) ^ f k else 1 := by
      refine Finset.prod_congr rfl fun k _ => ?_
      split_ifs with hk
      · rw [hu''_E k hk, hu''_O k hk]
      · rfl
    have hg_O_eq : (∏ k : Fin q, if hk : 0 < k.val then
          gU (w ⟨iO k hk, hiO_other k hk⟩) ^
            (lam1 (iE k hk) * qk k + lam1 (iO k hk) * tk k) else 1) =
        ∏ k : Fin q, if hk : 0 < k.val then
          gU (u'' (iO k hk)) ^ (lam1 (iE k hk) * qk k + lam1 (iO k hk) * tk k) else 1 := by
      refine Finset.prod_congr rfl fun k _ => ?_
      split_ifs with hk
      · rw [hu''_O k hk]
      · rfl
    have hRHS_pair := (hS1_pair (Φ₂ u'')).trans (hS2_pair u'')
    have hRHS_g := (hS1_g (Φ₂ u'')).trans (hS2_g u'')
    have ht_eq : t_cub (z, (x, w)) =
        linU x (Φ₁ (Φ₂ u'')) * B_T (Φ₁ (Φ₂ u'')) (Φ₁ (Φ₂ u'')) *
          T_T (Φ₁ (Φ₂ u'')) (Φ₁ (Φ₂ u'')) (Φ₁ (Φ₂ u'')) := rfl
    rw [he1, he2, mul_assoc (pwX x) (cY (Φ₁ (Φ₂ u'') i1)), hRHS_pair, hRHS_g]
    change (pwX x * cY (w ⟨i1, hi1_other⟩) * _ * (_ * _)) * (t_cub (z, (x, w)) : E) = _
    rw [ht_eq, ← hu''_1, hpair_eq, hnon_eq, hg_O_eq]
    ac_rfl
  dsimp only
  change Nat.card (X × (Rest → U)) ≤ _
  rw [← Nat.card_congr eDom]
  refine h2c.trans (Nat.mul_le_mul_left _ (le_of_eq ?_))
  exact Nat.card_congr (eDom.subtypeEquiv fun p => by rw [hval_eq p])

end TailShiftAlg

/-! ### 3. Extracting the `h = 1` tail kernel `U` from cyclic `(actionMod h3 e).range ^ p` -/

section ActionKernelH1

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
  (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
include h3

omit [Fact p.Prime] h3 in
private theorem card_p_torsion_le_of_isCyclic {C : Type*} [CommGroup C] [Finite C]
    [Fact p.Prime] (hCP : IsPGroup p C) (hCcyc : IsCyclic C) :
    Nat.card {x : C // x ^ p = 1} ≤ p := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, hk, ⟨eC⟩⟩ := exists_mulEquiv_zmod_pow_of_isCyclic hCP hCcyc
  by_cases hk0 : k = 0
  · have h1 : Nat.card C = 1 := by rw [hk, hk0, pow_zero]
    calc Nat.card {x : C // x ^ p = 1} ≤ Nat.card C :=
          Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = 1 := h1
      _ ≤ p := hp.one_le
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    let φ : {x : C // x ^ p = 1} → Fin p := fun x =>
      ⟨(toAdd (eC x.1)).val / p ^ (k - 1), by
        have hlt : (toAdd (eC x.1)).val < p ^ k := ZMod.val_lt _
        have hpow : p ^ k = p ^ (k - 1) * p := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        have hlt' : (toAdd (eC x.1)).val < p ^ (k - 1) * p := by
          rw [← hpow]; exact hlt
        exact Nat.div_lt_of_lt_mul hlt'⟩
    have hφ_inj : Function.Injective φ := fun x y hxy => by
      have hdvd : ∀ z : {x : C // x ^ p = 1}, p ^ (k - 1) ∣ (toAdd (eC z.1)).val := fun z => by
        have h0 : p • toAdd (eC z.1) = 0 := by
          have hz := congrArg (fun u => toAdd (eC u)) z.2
          rw [map_pow, map_one, toAdd_pow, toAdd_one] at hz
          exact hz
        have hz0 : ((p * (toAdd (eC z.1)).val : ℕ) : ZMod (p ^ k)) = 0 := by
          rw [Nat.cast_mul, ← nsmul_eq_mul, ZMod.natCast_zmod_val]; exact h0
        have hd : p ^ k ∣ p * (toAdd (eC z.1)).val := (ZMod.natCast_eq_zero_iff _ _).mp hz0
        have hpow : p ^ k = p * p ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        have hd' : p * p ^ (k - 1) ∣ p * (toAdd (eC z.1)).val := hpow ▸ hd
        exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hd'
      have hq : (toAdd (eC x.1)).val / p ^ (k - 1) = (toAdd (eC y.1)).val / p ^ (k - 1) :=
        congrArg Fin.val hxy
      have hv : (toAdd (eC x.1)).val = (toAdd (eC y.1)).val := by
        rw [← Nat.mul_div_cancel' (hdvd x), ← Nat.mul_div_cancel' (hdvd y), hq]
      exact Subtype.ext (eC.injective (toAdd.injective (ZMod.val_injective (p ^ k) hv)))
    calc Nat.card {x : C // x ^ p = 1} ≤ Nat.card (Fin p) := Nat.card_le_card_of_injective φ hφ_inj
      _ = p := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]

omit [Fact p.Prime] h3 in
private theorem orderOf_eq_pow_of_not_mem_pow_p {D : Type*} [CommGroup D] [Finite D]
    [Fact p.Prime] (hDP : IsPGroup p D) (hDcyc : IsCyclic D) {t : ℕ} (ht : 1 ≤ t)
    (hcard : Nat.card D = p ^ t) {d : D}
    (hd : d ∉ (powMonoidHom p : D →* D).range) :
    orderOf d = p ^ t ∧ ∀ x : D, ∃ k : ℕ, d ^ k = x := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, hk, ⟨eD⟩⟩ := exists_mulEquiv_zmod_pow_of_isCyclic hDP hDcyc
  have hkt : k = t := Nat.pow_right_injective hp.two_le (hk.symm.trans hcard)
  subst hkt
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let c : ZMod (p ^ k) := toAdd (eD d)
  have hndvd : ¬ p ∣ c.val := fun ⟨q, hq⟩ => by
    apply hd
    refine ⟨eD.symm (ofAdd (q : ZMod (p ^ k))), ?_⟩
    apply eD.injective
    apply toAdd.injective
    rw [powMonoidHom_apply, map_pow, MulEquiv.apply_symm_apply, toAdd_pow, toAdd_ofAdd,
      nsmul_eq_mul, ← Nat.cast_mul, ← hq, ZMod.natCast_zmod_val]
  have hcop : Nat.Coprime c.val (p ^ k) := (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right k
  have hunit : IsUnit c := by
    rw [← ZMod.natCast_zmod_val c]
    exact (ZMod.isUnit_iff_coprime c.val (p ^ k)).mpr hcop
  obtain ⟨u, hu⟩ := hunit
  have hgen : ∀ x : D, ∃ n : ℕ, d ^ n = x := fun x => by
    let n : ℕ := ((u⁻¹ : (ZMod (p ^ k))ˣ).val * toAdd (eD x)).val
    refine ⟨n, eD.injective (toAdd.injective ?_)⟩
    rw [map_pow, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
    calc (u⁻¹ : (ZMod (p ^ k))ˣ).val * toAdd (eD x) * c
        = ((u⁻¹ : (ZMod (p ^ k))ˣ).val * (u : ZMod (p ^ k))) * toAdd (eD x) := by
          rw [← hu]; ring
      _ = toAdd (eD x) := by rw [Units.inv_mul, one_mul]
  refine ⟨?_, hgen⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (pow_pos hp.pos k)
    (by rw [← hcard, pow_card_eq_one']) fun q hq hdvd => ?_
  have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd)
  rw [hqp]
  intro hpow
  have hz := congrArg (fun x => toAdd (eD x)) hpow
  rw [map_pow, map_one, toAdd_pow, toAdd_one, nsmul_eq_mul] at hz
  change ((p ^ k / p : ℕ) : ZMod (p ^ k)) * c = 0 at hz
  rw [← hu] at hz
  have h0 : ((p ^ k / p : ℕ) : ZMod (p ^ k)) = 0 := by
    have hmul := congrArg (· * (u⁻¹ : (ZMod (p ^ k))ˣ).val) hz
    rw [zero_mul, mul_assoc, Units.mul_inv, mul_one] at hmul
    exact hmul
  have hdvd' : p ^ k ∣ p ^ k / p := (ZMod.natCast_eq_zero_iff _ _).mp h0
  have hlt : p ^ k / p < p ^ k := Nat.div_lt_self (pow_pos hp.pos k) hp.one_lt
  have hpos : 0 < p ^ k / p := by
    rw [show k = (k - 1) + 1 by omega, pow_succ, Nat.mul_div_cancel _ hp.pos]
    exact pow_pos hp.pos _
  exact absurd (Nat.le_of_dvd hpos hdvd') (not_le_of_gt hlt)

/-- If `(actionMod h3 e).range ^ p` is cyclic and `|D_t| = p ^ t` with `2 ≤ t`, then there exists
`w₀ ∈ [G, G]` such that `U = ker (v ↦ actionMod h3 e v w₀)` has `(actionMod h3 e u) ^ p = 1` for
all `u ∈ U`, and at least `1 / p` of classes `y ∈ V` satisfy `actionMod h3 e y w₀ ∉ D_t ^ p`
(each such `y` pairs `[G, G]` onto `D` and gives `V ≃ ZMod (p ^ t) × U`). -/
theorem exists_tail_kernel_of_cyclic_pow_p [Finite G] (hP : IsPGroup p G)
    (hcyc : IsCyclic (thirdLayer (⊤ : Subgroup G))) {e : ℤ} {t : ℕ} (ht2 : 2 ≤ t)
    (ht_card : Nat.card (thirdLayerMod h3 e).range = p ^ t)
    (hh1 : letI := endpointQuotCommGroup h3 e
      IsCyclic (powMonoidHom p : (actionMod h3 e).range →* (actionMod h3 e).range).range) :
    letI := commutatorQuotientCommGroup G
    letI := endpointQuotCommGroup h3 e
    ∃ w₀ : commutator G,
      let evV : (G ⧸ commutator G) →* (thirdLayerMod h3 e).range :=
        ((actionMod h3 e).flip w₀).codRestrict (thirdLayerMod h3 e).range fun v =>
          ⟨bracketAV h3 w₀ v, rfl⟩
      Function.Surjective evV ∧
      (∀ u ∈ evV.ker, ∀ a : commutator G, thirdLayerMod h3 e (bracketAV h3 a u) ^ p = 1) ∧
      (∀ y : G ⧸ commutator G,
        evV y ∉ (powMonoidHom p : (thirdLayerMod h3 e).range →* (thirdLayerMod h3 e).range).range →
          Function.Surjective (fun a => bracketAV h3 a y) ∧ orderOf (evV y) = p ^ t) ∧
      Nat.card (G ⧸ commutator G) ≤ p * Nat.card {y : G ⧸ commutator G //
        evV y ∉ (powMonoidHom p : (thirdLayerMod h3 e).range →*
          (thirdLayerMod h3 e).range).range} := by
  classical
  have hp : p.Prime := Fact.out
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
  let D_t := (thirdLayerMod h3 e).range
  have hDt_P : IsPGroup p D_t :=
    ((hP.to_subgroup (commutator G)).to_quotient (endpointPower h3 e)).to_subgroup D_t
  have hDt_cyc : IsCyclic D_t := by
    have : IsCyclic (thirdLayer (⊤ : Subgroup G)) := hcyc
    exact isCyclic_of_surjective (thirdLayerMod h3 e).rangeRestrict
      (thirdLayerMod h3 e).rangeRestrict_surjective
  let D_t_p : Subgroup D_t := (powMonoidHom p : D_t →* D_t).range
  -- Step 1: find `w₀ : commutator G` and `y₀ : V` with `thirdLayerMod (bracketAV w₀ y₀) ∉ D_t ^ p`.
  have hex : ∃ w₀ : commutator G, ∃ y₀ : G ⧸ commutator G,
      (thirdLayerMod h3 e).rangeRestrict (bracketAV h3 w₀ y₀) ∉ D_t_p := by
    by_contra hall
    push Not at hall
    let K_D : Subgroup (thirdLayer (⊤ : Subgroup G)) :=
      D_t_p.comap (thirdLayerMod h3 e).rangeRestrict
    have hK_top : K_D = ⊤ := by
      rw [eq_top_iff]
      intro d _
      have hd_mem : (d : G) ∈ K_D.map (thirdLayer (⊤ : Subgroup G)).subtype := by
        have hle : thirdLayer (⊤ : Subgroup G) ≤ K_D.map (thirdLayer (⊤ : Subgroup G)).subtype := by
          unfold thirdLayer
          refine Subgroup.commutator_le.mpr fun a ha g _ => ?_
          refine ⟨bracketAV h3 ⟨a, ha⟩ (QuotientGroup.mk' (commutator G) g),
            hall ⟨a, ha⟩ (QuotientGroup.mk' (commutator G) g), ?_⟩
          exact coe_bracketAV h3 ⟨a, ha⟩ g
        exact hle d.2
      obtain ⟨d', hd', heq⟩ := hd_mem
      rwa [Subtype.ext heq] at hd'
    have hDtp_top : D_t_p = ⊤ := by
      rw [eq_top_iff]
      intro x _
      obtain ⟨d, rfl⟩ := (thirdLayerMod h3 e).rangeRestrict_surjective x
      have hdK : d ∈ K_D := hK_top.symm ▸ Subgroup.mem_top d
      exact hdK
    -- Contradiction: `D_t` is cyclic of order `p ^ t` (`t ≥ 2`), so `D_t ^ p ≠ ⊤`.
    obtain ⟨g, hg⟩ := hDt_cyc
    have hord_g : orderOf g = p ^ t := by
      rw [← ht_card, orderOf_eq_card_of_forall_mem_zpowers hg]
    have hg_mem : g ∈ D_t_p := hDtp_top.symm ▸ Subgroup.mem_top g
    obtain ⟨x, hx⟩ := hg_mem
    have hg_pow : g ^ (p ^ (t - 1)) = 1 := by
      rw [← hx, powMonoidHom_apply, ← pow_mul, ← pow_succ', show t - 1 + 1 = t by omega,
        ← ht_card, pow_card_eq_one']
    have hdvd : p ^ t ∣ p ^ (t - 1) := hord_g ▸ orderOf_dvd_of_pow_eq_one hg_pow
    have hle := Nat.le_of_dvd (pow_pos hp.pos _) hdvd
    have hlt : p ^ (t - 1) < p ^ t := Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega
  obtain ⟨w₀, y₀, hy₀⟩ := hex
  let evV : (G ⧸ commutator G) →* D_t :=
    ((actionMod h3 e).flip w₀).codRestrict D_t fun v => ⟨bracketAV h3 w₀ v, rfl⟩
  have hord_y₀ : orderOf (evV y₀) = p ^ t ∧ ∀ x : D_t, ∃ k : ℕ, evV y₀ ^ k = x :=
    orderOf_eq_pow_of_not_mem_pow_p hDt_P hDt_cyc (by omega) ht_card hy₀
  have hevV_surj : Function.Surjective evV := fun x => by
    obtain ⟨k, hk⟩ := hord_y₀.2 x
    exact ⟨y₀ ^ k, by rw [map_pow, hk]⟩
  -- Step 2: every `u ∈ evV.ker` satisfies `(actionMod h3 e u) ^ p = 1`.
  have hker_p : ∀ u ∈ evV.ker, ∀ a : commutator G,
      thirdLayerMod h3 e (bracketAV h3 a u) ^ p = 1 := by
    intro u hu
    let Γ_t := (actionMod h3 e).range
    have : Finite Γ_t :=
      Finite.of_surjective (actionMod h3 e).rangeRestrict (actionMod h3 e).rangeRestrict_surjective
    have hΓP : IsPGroup p Γ_t := fun φ => by
      obtain ⟨v, hv⟩ := φ.2
      obtain ⟨n, hn⟩ := hP.to_quotient (commutator G) v
      exact ⟨n, Subtype.ext (by
        change φ.1 ^ p ^ n = 1
        rw [← hv, ← map_pow, hn, map_one])⟩
    let evΓ : Γ_t →* D_t :=
      { toFun := fun φ => ⟨φ.1 w₀, by
          obtain ⟨v, hv⟩ := φ.2
          exact ⟨bracketAV h3 w₀ v, by rw [← hv]; rfl⟩⟩
        map_one' := Subtype.ext rfl
        map_mul' := fun φ₁ φ₂ => Subtype.ext rfl }
    have hexp_Γ : ∀ φ : Γ_t, φ ^ (p ^ t) = 1 := fun φ => by
      obtain ⟨v, hv⟩ := φ.2
      refine Subtype.ext (MonoidHom.ext fun a => ?_)
      change (φ.1 a) ^ (p ^ t) = 1
      have hmem : φ.1 a ∈ D_t := ⟨bracketAV h3 a v, by rw [← hv]; rfl⟩
      have h1 := congrArg Subtype.val
        (show (⟨φ.1 a, hmem⟩ : D_t) ^ (p ^ t) = 1 by rw [← ht_card, pow_card_eq_one'])
      exact h1
    let φ₀ : Γ_t := ⟨actionMod h3 e y₀, ⟨y₀, rfl⟩⟩
    let ψ : Γ_t := ⟨actionMod h3 e u, ⟨u, rfl⟩⟩
    have hev_φ₀ : evΓ φ₀ = evV y₀ := Subtype.ext rfl
    have hev_ψ : evΓ ψ = 1 := Subtype.ext (congrArg Subtype.val hu)
    have hψp : ψ ^ p = 1 := by
      by_contra hne
      let C : Subgroup Γ_t := (powMonoidHom p : Γ_t →* Γ_t).range
      have hCP : IsPGroup p C := hΓP.to_subgroup C
      let a_elt : C := ⟨φ₀ ^ (p ^ (t - 1)), ⟨φ₀ ^ (p ^ (t - 2)), by
        rw [powMonoidHom_apply, ← pow_mul, ← pow_succ, show t - 2 + 1 = t - 1 by omega]⟩⟩
      have ha_p : a_elt ^ p = 1 := Subtype.ext (by
        change (φ₀ ^ (p ^ (t - 1))) ^ p = 1
        rw [← pow_mul, ← pow_succ, show t - 1 + 1 = t by omega, hexp_Γ])
      let ψ' : Γ_t := ψ ^ p
      have hord_ψ' : orderOf ψ' ∣ p ^ t := orderOf_dvd_of_pow_eq_one (by
        change (ψ ^ p) ^ (p ^ t) = 1
        rw [← pow_mul, mul_comm, pow_mul, hexp_Γ, one_pow])
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hord_ψ'
      have hj_pos : 0 < j := by
        by_contra hj0
        have hj0' : j = 0 := by omega
        rw [hj0', pow_zero] at hj
        exact hne (orderOf_eq_one_iff.mp hj)
      let b_elt : C := ⟨ψ' ^ (p ^ (j - 1)), ⟨ψ ^ (p ^ (j - 1)), by
        change (ψ ^ (p ^ (j - 1))) ^ p = (ψ ^ p) ^ (p ^ (j - 1))
        rw [← pow_mul, ← pow_mul, mul_comm]⟩⟩
      have hb_p : b_elt ^ p = 1 := Subtype.ext (by
        change (ψ' ^ (p ^ (j - 1))) ^ p = 1
        rw [← pow_mul, ← pow_succ, show j - 1 + 1 = j by omega, ← hj, pow_orderOf_eq_one])
      have hb_ne : b_elt ≠ 1 := fun h => by
        have h1 : ψ' ^ (p ^ (j - 1)) = 1 := congrArg Subtype.val h
        have hdvd := hj ▸ orderOf_dvd_of_pow_eq_one h1
        have hle := Nat.le_of_dvd (pow_pos hp.pos _) hdvd
        have hlt : p ^ (j - 1) < p ^ j := Nat.pow_lt_pow_right hp.one_lt (by omega)
        omega
      have hord_b : orderOf b_elt = p :=
        orderOf_eq_prime hb_p hb_ne
      let emb : Fin p × Fin p → {x : C // x ^ p = 1} := fun q =>
        ⟨a_elt ^ q.1.val * b_elt ^ q.2.val, by rw [mul_pow, ← pow_mul, mul_comm q.1.val p,
          pow_mul, ha_p, one_pow, ← pow_mul, mul_comm q.2.val p, pow_mul, hb_p, one_pow, mul_one]⟩
      have hemb_inj : Function.Injective emb := by
        rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
        have hval : (a_elt.1 ^ i₁.val) * (b_elt.1 ^ j₁.val) =
            (a_elt.1 ^ i₂.val) * (b_elt.1 ^ j₂.val) := by
          have h' := congrArg (fun z : {x : C // x ^ p = 1} => z.1.1) h
          exact h'
        have hev_b : evΓ b_elt.1 = 1 := by
          change evΓ ((ψ ^ p) ^ (p ^ (j - 1))) = 1
          rw [map_pow, map_pow, hev_ψ, one_pow, one_pow]
        have hev_eq : evΓ (a_elt.1 ^ i₁.val) * evΓ (b_elt.1 ^ j₁.val) =
            evΓ (a_elt.1 ^ i₂.val) * evΓ (b_elt.1 ^ j₂.val) := by
          rw [← map_mul, ← map_mul, hval]
        rw [map_pow evΓ a_elt.1, map_pow evΓ b_elt.1, map_pow evΓ a_elt.1, map_pow evΓ b_elt.1,
          hev_b, one_pow, one_pow, mul_one, mul_one] at hev_eq
        have hev_a : evΓ a_elt.1 = evV y₀ ^ (p ^ (t - 1)) := by
          change evΓ (φ₀ ^ (p ^ (t - 1))) = _
          rw [map_pow, hev_φ₀]
        rw [hev_a, ← pow_mul, ← pow_mul] at hev_eq
        have hi_eq : i₁ = i₂ := by
          clear h hval
          wlog hle : i₁.val ≤ i₂.val generalizing i₁ i₂
          · exact (this i₂ i₁ hev_eq.symm (le_of_not_ge hle)).symm
          have hpow1 : evV y₀ ^ (p ^ (t - 1) * (i₂.val - i₁.val)) = 1 := by
            have hmul : evV y₀ ^ (p ^ (t - 1) * i₁.val) *
                evV y₀ ^ (p ^ (t - 1) * (i₂.val - i₁.val)) =
                evV y₀ ^ (p ^ (t - 1) * i₁.val) * 1 := by
              rw [← pow_add, ← Nat.mul_add, Nat.add_sub_of_le hle, mul_one, ← hev_eq]
            exact mul_left_cancel hmul
          have hdvd : p ^ t ∣ p ^ (t - 1) * (i₂.val - i₁.val) := by
            have h1 := orderOf_dvd_of_pow_eq_one hpow1
            rw [hord_y₀.1] at h1
            exact h1
          rw [show t = (t - 1) + 1 by omega, pow_succ] at hdvd
          have hdvd' : p ∣ i₂.val - i₁.val :=
            (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos (t - 1))).mp hdvd
          have hlt : i₂.val - i₁.val < p := by omega
          have hsub0 : i₂.val - i₁.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' hlt
          exact Fin.ext (by omega)
        subst hi_eq
        have hb_eq : b_elt ^ j₁.val = b_elt ^ j₂.val :=
          Subtype.ext (mul_left_cancel hval)
        have hj_eq : j₁ = j₂ := by
          clear h hval hev_eq
          wlog hle : j₁.val ≤ j₂.val generalizing j₁ j₂
          · exact (this j₂ j₁ hb_eq.symm (le_of_not_ge hle)).symm
          have hpow1 : b_elt ^ (j₂.val - j₁.val) = 1 := by
            have hmul : b_elt ^ j₁.val * b_elt ^ (j₂.val - j₁.val) = b_elt ^ j₁.val * 1 := by
              rw [← pow_add, Nat.add_sub_of_le hle, mul_one, ← hb_eq]
            exact mul_left_cancel hmul
          have hdvd : p ∣ j₂.val - j₁.val := by
            have h1 := orderOf_dvd_of_pow_eq_one hpow1
            rw [hord_b] at h1
            exact h1
          have hlt : j₂.val - j₁.val < p := by omega
          exact Fin.ext (by have := Nat.eq_zero_of_dvd_of_lt hdvd hlt; omega)
        exact Prod.ext rfl hj_eq
      have hcard_ge : p * p ≤ Nat.card {x : C // x ^ p = 1} := by
        calc p * p = Nat.card (Fin p × Fin p) := by
              rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin]
          _ ≤ Nat.card {x : C // x ^ p = 1} := Nat.card_le_card_of_injective emb hemb_inj
      have hcard_le : Nat.card {x : C // x ^ p = 1} ≤ p :=
        card_p_torsion_le_of_isCyclic hCP hh1
      have h2 := hp.two_le
      nlinarith
    intro a
    exact DFunLike.congr_fun (congrArg Subtype.val hψp) a
  -- Step 3: every good `y` pairs `[G, G]` onto `D` and has `orderOf (evV y) = p ^ t`.
  have hgood_prop : ∀ y : G ⧸ commutator G, evV y ∉ D_t_p →
      Function.Surjective (fun a => bracketAV h3 a y) ∧ orderOf (evV y) = p ^ t := fun y hy => by
    have hord := orderOf_eq_pow_of_not_mem_pow_p hDt_P hDt_cyc (by omega) ht_card hy
    refine ⟨?_, hord.1⟩
    have hnotp : bracketAV h3 w₀ y ∉ (powMonoidHom p :
        thirdLayer (⊤ : Subgroup G) →* thirdLayer (⊤ : Subgroup G)).range := by
      rintro ⟨d, hd⟩
      apply hy
      refine ⟨(thirdLayerMod h3 e).rangeRestrict d, ?_⟩
      change (thirdLayerMod h3 e).rangeRestrict d ^ p = evV y
      rw [← map_pow, powMonoidHom_apply] at *
      rw [hd]
      rfl
    have hDP : IsPGroup p (thirdLayer (⊤ : Subgroup G)) := hP.to_subgroup _
    obtain ⟨d_exp, hd_card⟩ := IsPGroup.iff_card.mp hDP
    have hd_pos : 1 ≤ d_exp := by
      by_contra h0
      have h0' : d_exp = 0 := by omega
      rw [h0', pow_zero] at hd_card
      have hsub : Subsingleton (thirdLayer (⊤ : Subgroup G)) :=
        (Nat.card_eq_one_iff_unique.mp hd_card).1
      apply hnotp
      exact ⟨1, Subsingleton.elim _ _⟩
    have hgenD := (orderOf_eq_pow_of_not_mem_pow_p hDP hcyc hd_pos hd_card hnotp).2
    intro d
    obtain ⟨k, hk⟩ := hgenD d
    exact ⟨w₀ ^ k, by dsimp only; rw [map_pow, MonoidHom.pow_apply, hk]⟩
  -- Step 4: good `y` density is at least `1 / p` since `|D_t / D_t ^ p| = p`.
  have hdens_y : Nat.card (G ⧸ commutator G) ≤
      p * Nat.card {y : G ⧸ commutator G // evV y ∉ D_t_p} := by
    let φ : (G ⧸ commutator G) →* D_t ⧸ D_t_p := (QuotientGroup.mk' D_t_p).comp evV
    have hφ_surj : Function.Surjective φ :=
      (QuotientGroup.mk'_surjective D_t_p).comp hevV_surj
    have hidx : Nat.card (D_t ⧸ D_t_p) = p := by
      obtain ⟨k, hk, ⟨eD⟩⟩ := exists_mulEquiv_zmod_pow_of_isCyclic hDt_P hDt_cyc
      have hkt : k = t := Nat.pow_right_injective hp.two_le (hk.symm.trans ht_card)
      subst hkt
      have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
      have hdvd_pk : p ∣ p ^ k := dvd_pow_self p (show k ≠ 0 by omega)
      let ψ : D_t →* Multiplicative (ZMod p) :=
        { toFun := fun x => ofAdd (ZMod.castHom hdvd_pk (ZMod p) (toAdd (eD x)))
          map_one' := by rw [map_one, toAdd_one, map_zero, ofAdd_zero]
          map_mul' := fun x y => by rw [map_mul, toAdd_mul, map_add, ofAdd_add] }
      have hψ_surj : Function.Surjective ψ := fun z => by
        refine ⟨eD.symm (ofAdd (toAdd z).val), ?_⟩
        change ofAdd (ZMod.castHom hdvd_pk (ZMod p)
          (toAdd (eD (eD.symm (ofAdd (toAdd z).val))))) = z
        rw [MulEquiv.apply_symm_apply, toAdd_ofAdd, map_natCast, ZMod.natCast_zmod_val,
          ofAdd_toAdd]
      have hψ_ker : ψ.ker = D_t_p := by
        ext x
        constructor
        · intro hx
          have h0 : ZMod.castHom hdvd_pk (ZMod p) (toAdd (eD x)) = 0 :=
            ofAdd.injective hx
          have hp_dvd : p ∣ (toAdd (eD x)).val := by
            have h1 : ((toAdd (eD x)).val : ZMod p) = 0 := by
              rw [← map_natCast (ZMod.castHom hdvd_pk (ZMod p)),
                ZMod.natCast_zmod_val]
              exact h0
            exact (ZMod.natCast_eq_zero_iff _ _).mp h1
          obtain ⟨q, hq⟩ := hp_dvd
          refine ⟨eD.symm (ofAdd (q : ZMod (p ^ k))), eD.injective (toAdd.injective ?_)⟩
          rw [powMonoidHom_apply, map_pow, MulEquiv.apply_symm_apply, toAdd_pow, toAdd_ofAdd,
            nsmul_eq_mul, ← Nat.cast_mul, ← hq, ZMod.natCast_zmod_val]
        · rintro ⟨y, rfl⟩
          change ofAdd (ZMod.castHom hdvd_pk (ZMod p)
            (toAdd (eD (y ^ p)))) = 1
          rw [map_pow, toAdd_pow, nsmul_eq_mul, map_mul, map_natCast, ZMod.natCast_self,
            zero_mul, ofAdd_zero]
      rw [← hψ_ker, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv,
        Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    have hV_eq : Nat.card (G ⧸ commutator G) = p * Nat.card φ.ker := by
      have hq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv
      rw [hidx] at hq
      rw [Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker, hq]
    have hcompl : Nat.card {y : G ⧸ commutator G // evV y ∈ D_t_p} +
        Nat.card {y : G ⧸ commutator G // evV y ∉ D_t_p} = Nat.card (G ⧸ commutator G) := by
      have : Fintype (G ⧸ commutator G) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_subtype, Fintype.card_subtype]
      exact Finset.card_filter_add_card_filter_not _
    have hker_eq : Nat.card {y : G ⧸ commutator G // evV y ∈ D_t_p} = Nat.card φ.ker :=
      Nat.card_congr (Equiv.subtypeEquivRight fun y => (QuotientGroup.eq_one_iff (evV y)).symm)
    rw [hker_eq] at hcompl
    have hp2 := hp.two_le
    nlinarith
  exact ⟨w₀, hevV_surj, hker_p, hgood_prop, hdens_y⟩

end ActionKernelH1

/-! ### 4. Main `h = 1` tail-shift theorem on `H` -/

section TailShiftMain

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
  (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
include h3

omit [Fact p.Prime] in
private theorem bracketAb_pow_p_eq_thirdLayerMod {e : ℤ} {N : ℕ} (H : Subgroup G)
    (hHA : ∀ x ∈ H, ∀ a ∈ commutator G, ⁅x, a⁆ ∈ endpointPowerAmbient h3 e)
    (htrip : ∀ x ∈ H, ∀ g₁ g₂ : G, ⁅⁅x, g₁⁆, g₂⁆ ∈ endpointPowerAmbient h3 e)
    (hHp : ∀ x ∈ H, x ^ p ∈ commutator G)
    (hHN : letI := commutatorQuotientCommGroup G
      ∀ x ∈ H, QuotientGroup.mk' (commutator G) x ∈
        (powMonoidHom N : G ⧸ commutator G →* G ⧸ commutator G).range)
    (x : H ⧸ commutator H) (v : G ⧸ commutator G) :
    ∃ a : commutator G,
      (bracketAb h3 e H hHA htrip hHN x v ^ p : oneDigitSubgroup h3 e N).1 =
        thirdLayerMod h3 e (bracketAV h3 a v) := by
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
  obtain ⟨xh, rfl⟩ := QuotientGroup.mk'_surjective (commutator H) x
  obtain ⟨vg, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
  let a : commutator G := ⟨(xh : G) ^ p, hHp xh xh.2⟩
  refine ⟨a, ?_⟩
  change (bracketAb h3 e H hHA htrip hHN (QuotientGroup.mk' (commutator H) xh)
    (QuotientGroup.mk' (commutator G) vg) : commutator G ⧸ endpointPower h3 e) ^ p = _
  rw [coe_bracketAb_mk, bracketHV_mk, ← map_pow]
  have hpow := pairOf_zpow_left h3 (xh : G) vg (p : ℤ)
  have htr : tripleOf (xh : G) vg (xh : G) ∈ endpointPower h3 e :=
    mem_endpointPower_of_coe h3 e (by rw [coe_tripleOf]; exact htrip xh xh.2 vg (xh : G))
  have hpa : Subgroup.inclusion thirdLayer_le_commutator
      (bracketAV h3 a (QuotientGroup.mk' (commutator G) vg)) =
      pairOf ((xh : G) ^ (p : ℤ)) vg := Subtype.ext (by
    rw [Subgroup.coe_inclusion, coe_bracketAV, coe_pairOf, zpow_natCast])
  change QuotientGroup.mk' (endpointPower h3 e) (pairOf (xh : G) vg ^ p) =
    QuotientGroup.mk' (endpointPower h3 e)
      (Subgroup.inclusion thirdLayer_le_commutator
        (bracketAV h3 a (QuotientGroup.mk' (commutator G) vg)))
  rw [hpa, ← zpow_natCast (pairOf (xh : G) vg) p]
  have htr1 : QuotientGroup.mk' (endpointPower h3 e) (tripleOf (xh : G) vg (xh : G)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr htr
  rw [hpow, map_mul, map_zpow, map_zpow, map_inv, htr1, inv_one, one_zpow, mul_one]

omit [Fact p.Prime] in
private theorem pairPowSub_self {e : ℤ} {N : ℕ} (hNe : (N : ℤ) ∣ e) (v : G ⧸ commutator G) :
    pairPowSub h3 e hNe v v = 1 := by
  let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
  refine Subtype.ext ?_
  rw [coe_pairPowSub, Subgroup.coe_one]
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
  rw [pairPow_mk, pairOf_self, one_zpow, map_one]

omit [Fact p.Prime] in
private theorem thirdLayerMod_tripleV_pow_p_eq_one {e : ℤ} (U : Subgroup (G ⧸ commutator G))
    (hUp : ∀ u ∈ U, ∀ a : commutator G, thirdLayerMod h3 e (bracketAV h3 a u) ^ p = 1)
    (a b c : G ⧸ commutator G) (h : (a ∈ U ∧ b ∈ U) ∨ c ∈ U) :
    thirdLayerMod h3 e (tripleV h3 a b c) ^ p = 1 := by
  let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  have hright : ∀ u v w : G ⧸ commutator G, w ∈ U →
      thirdLayerMod h3 e (tripleV h3 u v w) ^ p = 1 := fun u v w hw => by
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) u
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
    have htr : tripleV h3 (QuotientGroup.mk' (commutator G) g₁)
        (QuotientGroup.mk' (commutator G) g₂) w = bracketAV h3 (pairOf g₁ g₂) w :=
      tripleV_eq_bracketAV h3 g₁ g₂ w
    rw [htr]
    exact hUp w hw (pairOf g₁ g₂)
  rcases h with ⟨ha, hb⟩ | hc
  · have hjac := tripleV_jacobi h3 a b c
    have heq : tripleV h3 a b c = (tripleV h3 b c a * tripleV h3 c a b)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← mul_assoc]; exact hjac)
    rw [heq, map_inv, map_mul, inv_pow, mul_pow, hright b c a ha, hright c a b hb,
      mul_one, inv_one]
  · exact hright a b c hc

omit [Fact p.Prime] h3 in
private theorem trilin_expand_y_u {V E : Type*} [CommGroup V] [CommGroup E]
    (tm : V →* V →* V →* E) (hself : ∀ u w, tm u u w = 1)
    (y : V) (a b c : ℕ) (u₁ u₂ u₃ : V) :
    tm (y ^ a * u₁) (y ^ b * u₂) (y ^ c * u₃) =
      (tm u₁ y y ^ ((b : ℤ) * (c : ℤ)) * tm u₂ y y ^ (-((a : ℤ) * (c : ℤ)))) *
      (tm u₁ u₂ y ^ (c : ℤ) * tm u₁ y u₃ ^ (b : ℤ) * tm y u₂ u₃ ^ (a : ℤ)) *
      tm u₁ u₂ u₃ := by
  have hswap : ∀ u w, tm y u w = (tm u y w)⁻¹ := fun u w => by
    have h1 := hself (u * y) w
    simp only [map_mul, MonoidHom.mul_apply, hself, one_mul, mul_one] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have hyy : ∀ w, tm (y ^ a) (y ^ b) w = 1 := fun w => by
    rw [map_pow tm, MonoidHom.pow_apply, MonoidHom.pow_apply, map_pow, MonoidHom.pow_apply,
      hself, one_pow, one_pow]
  have hyuy : tm (y ^ a) u₂ (y ^ c) = tm u₂ y y ^ (-((a : ℤ) * (c : ℤ))) := by
    rw [map_pow tm, MonoidHom.pow_apply, MonoidHom.pow_apply, map_pow, hswap u₂ y, inv_pow,
      inv_pow, ← pow_mul, ← zpow_natCast, ← zpow_neg]
    exact congrArg (tm u₂ y y ^ ·) (by push_cast; ring)
  have huyy : tm u₁ (y ^ b) (y ^ c) = tm u₁ y y ^ ((b : ℤ) * (c : ℤ)) := by
    rw [map_pow (tm u₁), MonoidHom.pow_apply, map_pow, ← pow_mul, ← zpow_natCast]
    exact congrArg (tm u₁ y y ^ ·) (by push_cast; ring)
  have huuy : tm u₁ u₂ (y ^ c) = tm u₁ u₂ y ^ (c : ℤ) := by rw [map_pow, zpow_natCast]
  have huyu : tm u₁ (y ^ b) u₃ = tm u₁ y u₃ ^ (b : ℤ) := by
    rw [map_pow (tm u₁), MonoidHom.pow_apply, zpow_natCast]
  have hyuu : tm (y ^ a) u₂ u₃ = tm y u₂ u₃ ^ (a : ℤ) := by
    rw [map_pow tm, MonoidHom.pow_apply, MonoidHom.pow_apply, zpow_natCast]
  calc tm (y ^ a * u₁) (y ^ b * u₂) (y ^ c * u₃)
      = (tm (y ^ a) (y ^ b) (y ^ c) * tm (y ^ a) (y ^ b) u₃) *
        (tm (y ^ a) u₂ (y ^ c) * tm (y ^ a) u₂ u₃) *
        ((tm u₁ (y ^ b) (y ^ c) * tm u₁ (y ^ b) u₃) *
         (tm u₁ u₂ (y ^ c) * tm u₁ u₂ u₃)) := by
        rw [map_mul tm, MonoidHom.mul_apply, MonoidHom.mul_apply, map_mul (tm (y ^ a)),
          MonoidHom.mul_apply, map_mul (tm u₁), MonoidHom.mul_apply, map_mul, map_mul, map_mul,
          map_mul]
    _ = _ := by
        rw [hyy, hyy, hyuy, huyy, huuy, huyu, hyuu, one_mul, one_mul]
        ac_rfl

omit [Fact p.Prime] h3 in
private def mkTmUUY {V E : Type*} [CommGroup V] [CommGroup E]
    (U : Subgroup V) (N₁ : Subgroup E) (tm : V →* V →* V →* E) (y : V)
    (h : ∀ u₁ u₂ : U, tm (u₁ : V) (u₂ : V) y ∈ N₁) : U →* U →* N₁ :=
  { toFun := fun u₁ =>
      { toFun := fun u₂ => ⟨tm (u₁ : V) (u₂ : V) y, h u₁ u₂⟩
        map_one' := Subtype.ext (by
          change tm (u₁ : V) 1 y = 1; rw [map_one (tm (u₁ : V)), MonoidHom.one_apply])
        map_mul' := fun v₁ v₂ => Subtype.ext (by
          change tm (u₁ : V) ((v₁ : V) * v₂) y = tm (u₁ : V) (v₁ : V) y * tm (u₁ : V) (v₂ : V) y
          rw [map_mul (tm (u₁ : V)), MonoidHom.mul_apply]) }
    map_one' := MonoidHom.ext fun u₂ => Subtype.ext (by
      change tm 1 (u₂ : V) y = 1; rw [map_one tm, MonoidHom.one_apply, MonoidHom.one_apply])
    map_mul' := fun v₁ v₂ => MonoidHom.ext fun u₂ => Subtype.ext (by
      change tm ((v₁ : V) * v₂) (u₂ : V) y = tm (v₁ : V) (u₂ : V) y * tm (v₂ : V) (u₂ : V) y
      rw [map_mul tm, MonoidHom.mul_apply, MonoidHom.mul_apply]) }

omit [Fact p.Prime] h3 in
private def mkTmUYU {V E : Type*} [CommGroup V] [CommGroup E]
    (U : Subgroup V) (N₁ : Subgroup E) (tm : V →* V →* V →* E) (y : V)
    (h : ∀ u₁ u₂ : U, tm (u₁ : V) y (u₂ : V) ∈ N₁) : U →* U →* N₁ :=
  { toFun := fun u₁ =>
      { toFun := fun u₂ => ⟨tm (u₁ : V) y (u₂ : V), h u₁ u₂⟩
        map_one' := Subtype.ext (by
          change tm (u₁ : V) y 1 = 1; exact map_one (tm (u₁ : V) y))
        map_mul' := fun v₁ v₂ => Subtype.ext (by
          change tm (u₁ : V) y ((v₁ : V) * v₂) = tm (u₁ : V) y (v₁ : V) * tm (u₁ : V) y (v₂ : V)
          exact map_mul (tm (u₁ : V) y) (v₁ : V) (v₂ : V)) }
    map_one' := MonoidHom.ext fun u₂ => Subtype.ext (by
      change tm 1 y (u₂ : V) = 1; rw [map_one tm, MonoidHom.one_apply, MonoidHom.one_apply])
    map_mul' := fun v₁ v₂ => MonoidHom.ext fun u₂ => Subtype.ext (by
      change tm ((v₁ : V) * v₂) y (u₂ : V) = tm (v₁ : V) y (u₂ : V) * tm (v₂ : V) y (u₂ : V)
      rw [map_mul tm, MonoidHom.mul_apply, MonoidHom.mul_apply]) }

omit [Fact p.Prime] h3 in
private def mkTmYUU {V E : Type*} [CommGroup V] [CommGroup E]
    (U : Subgroup V) (N₁ : Subgroup E) (tm : V →* V →* V →* E) (y : V)
    (h : ∀ u₁ u₂ : U, tm y (u₁ : V) (u₂ : V) ∈ N₁) : U →* U →* N₁ :=
  { toFun := fun u₁ =>
      { toFun := fun u₂ => ⟨tm y (u₁ : V) (u₂ : V), h u₁ u₂⟩
        map_one' := Subtype.ext (by
          change tm y (u₁ : V) 1 = 1; exact map_one (tm y (u₁ : V)))
        map_mul' := fun v₁ v₂ => Subtype.ext (by
          change tm y (u₁ : V) ((v₁ : V) * v₂) = tm y (u₁ : V) (v₁ : V) * tm y (u₁ : V) (v₂ : V)
          exact map_mul (tm y (u₁ : V)) (v₁ : V) (v₂ : V)) }
    map_one' := MonoidHom.ext fun u₂ => Subtype.ext (by
      change tm y 1 (u₂ : V) = 1; rw [map_one (tm y), MonoidHom.one_apply])
    map_mul' := fun v₁ v₂ => MonoidHom.ext fun u₂ => Subtype.ext (by
      change tm y ((v₁ : V) * v₂) (u₂ : V) = tm y (v₁ : V) (u₂ : V) * tm y (v₂ : V) (u₂ : V)
      rw [map_mul (tm y), MonoidHom.mul_apply]) }

omit [Fact p.Prime] h3 in
private def mkTmUUU {V E : Type*} [CommGroup V] [CommGroup E]
    (U : Subgroup V) (N₁ : Subgroup E) (tm : V →* V →* V →* E)
    (h : ∀ u₁ u₂ u₃ : U, tm (u₁ : V) (u₂ : V) (u₃ : V) ∈ N₁) : U →* U →* U →* N₁ :=
  { toFun := fun u₁ =>
      { toFun := fun u₂ =>
          { toFun := fun u₃ => ⟨tm (u₁ : V) (u₂ : V) (u₃ : V), h u₁ u₂ u₃⟩
            map_one' := Subtype.ext (by
              change tm (u₁ : V) (u₂ : V) 1 = 1; exact map_one (tm (u₁ : V) (u₂ : V)))
            map_mul' := fun v₁ v₂ => Subtype.ext (by
              change tm (u₁ : V) (u₂ : V) ((v₁ : V) * v₂) =
                tm (u₁ : V) (u₂ : V) (v₁ : V) * tm (u₁ : V) (u₂ : V) (v₂ : V)
              exact map_mul (tm (u₁ : V) (u₂ : V)) (v₁ : V) (v₂ : V)) }
        map_one' := MonoidHom.ext fun u₃ => Subtype.ext (by
          change tm (u₁ : V) 1 (u₃ : V) = 1; rw [map_one (tm (u₁ : V)), MonoidHom.one_apply])
        map_mul' := fun v₁ v₂ => MonoidHom.ext fun u₃ => Subtype.ext (by
          change tm (u₁ : V) ((v₁ : V) * v₂) (u₃ : V) =
            tm (u₁ : V) (v₁ : V) (u₃ : V) * tm (u₁ : V) (v₂ : V) (u₃ : V)
          rw [map_mul (tm (u₁ : V)), MonoidHom.mul_apply]) }
    map_one' := MonoidHom.ext fun u₂ => MonoidHom.ext fun u₃ => Subtype.ext (by
      change tm 1 (u₂ : V) (u₃ : V) = 1; rw [map_one tm, MonoidHom.one_apply, MonoidHom.one_apply])
    map_mul' := fun v₁ v₂ => MonoidHom.ext fun u₂ => MonoidHom.ext fun u₃ => Subtype.ext (by
      change tm ((v₁ : V) * v₂) (u₂ : V) (u₃ : V) =
        tm (v₁ : V) (u₂ : V) (u₃ : V) * tm (v₂ : V) (u₂ : V) (u₃ : V)
      rw [map_mul tm, MonoidHom.mul_apply, MonoidHom.mul_apply]) }

omit [Fact p.Prime] h3 in
private theorem prod_zpow_sum' {ι A : Type*} [CommGroup A] (s : Finset ι) (a : A) (w : ι → ℤ) :
    (∏ j ∈ s, a ^ w j) = a ^ (∑ j ∈ s, w j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add]

omit [Fact p.Prime] h3 in
private theorem comm_match_aux {A : Type*} [CommGroup A] (a b c d e f g h : A) :
    a * (b * c) * (d * e * f) * (g * h) = (a * b) * g * h * d * (c * e * f) := by
  ac_rfl

omit [Fact p.Prime] h3 in
private def mkBilinTriple {m : ℕ} {U N₁ : Type*} [CommGroup U] [CommGroup N₁]
    (extU : ({i : Fin m // i.val ≠ 0} → U) →* (Fin m → U))
    (extS : Fin m → ℕ) (c3 : Fin m → Fin m → Fin m → ℤ)
    (tm_uuy tm_uyu tm_yuu : U →* U →* N₁) :
    ({i : Fin m // i.val ≠ 0} → U) →* ({i : Fin m // i.val ≠ 0} → U) →* N₁ :=
  { toFun := fun u₁ =>
      { toFun := fun u₂ =>
          ∏ r : Fin m, ∏ l : Fin m, ∏ k : Fin m,
            (tm_uuy (extU u₁ r) (extU u₂ l) ^ (extS k : ℤ) *
             tm_uyu (extU u₁ r) (extU u₂ k) ^ (extS l : ℤ) *
             tm_yuu (extU u₁ l) (extU u₂ k) ^ (extS r : ℤ)) ^ c3 r l k
        map_one' := Finset.prod_eq_one fun r _ => Finset.prod_eq_one fun l _ =>
          Finset.prod_eq_one fun k _ => by
            simp only [map_one extU, Pi.one_apply, map_one, one_zpow, mul_one]
        map_mul' := fun v₁ v₂ => by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun r _ => ?_
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun l _ => ?_
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun k _ => ?_
          rw [← mul_zpow]
          congr 1
          simp only [map_mul extU, Pi.mul_apply, map_mul, mul_zpow]
          ac_rfl }
    map_one' := MonoidHom.ext fun u₂ => by
      change (∏ r : Fin m, ∏ l : Fin m, ∏ k : Fin m,
        (tm_uuy (extU 1 r) (extU u₂ l) ^ (extS k : ℤ) *
         tm_uyu (extU 1 r) (extU u₂ k) ^ (extS l : ℤ) *
         tm_yuu (extU 1 l) (extU u₂ k) ^ (extS r : ℤ)) ^ c3 r l k) = 1
      refine Finset.prod_eq_one fun r _ => Finset.prod_eq_one fun l _ =>
        Finset.prod_eq_one fun k _ => by
          simp only [map_one extU, Pi.one_apply, map_one, MonoidHom.one_apply, one_zpow, mul_one]
    map_mul' := fun v₁ v₂ => MonoidHom.ext fun u₂ => by
      change (∏ r : Fin m, ∏ l : Fin m, ∏ k : Fin m,
          (tm_uuy (extU (v₁ * v₂) r) (extU u₂ l) ^ (extS k : ℤ) *
           tm_uyu (extU (v₁ * v₂) r) (extU u₂ k) ^ (extS l : ℤ) *
           tm_yuu (extU (v₁ * v₂) l) (extU u₂ k) ^ (extS r : ℤ)) ^ c3 r l k) =
        (∏ r : Fin m, ∏ l : Fin m, ∏ k : Fin m,
          (tm_uuy (extU v₁ r) (extU u₂ l) ^ (extS k : ℤ) *
           tm_uyu (extU v₁ r) (extU u₂ k) ^ (extS l : ℤ) *
           tm_yuu (extU v₁ l) (extU u₂ k) ^ (extS r : ℤ)) ^ c3 r l k) *
        (∏ r : Fin m, ∏ l : Fin m, ∏ k : Fin m,
          (tm_uuy (extU v₂ r) (extU u₂ l) ^ (extS k : ℤ) *
           tm_uyu (extU v₂ r) (extU u₂ k) ^ (extS l : ℤ) *
           tm_yuu (extU v₂ l) (extU u₂ k) ^ (extS r : ℤ)) ^ c3 r l k)
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← mul_zpow]
      congr 1
      simp only [map_mul extU, Pi.mul_apply, map_mul, MonoidHom.mul_apply, mul_zpow]
      ac_rfl }

omit [Fact p.Prime] h3 in
private def mkTrilinTriple {m : ℕ} {U N₁ : Type*} [CommGroup U] [CommGroup N₁]
    (extU : ({i : Fin m // i.val ≠ 0} → U) →* (Fin m → U))
    (c3 : Fin m → Fin m → Fin m → ℤ) (tm_uuu : U →* U →* U →* N₁) :
    ({i : Fin m // i.val ≠ 0} → U) →* ({i : Fin m // i.val ≠ 0} → U) →*
      ({i : Fin m // i.val ≠ 0} → U) →* N₁ :=
  { toFun := fun u₁ =>
      { toFun := fun u₂ =>
          { toFun := fun u₃ =>
              ∏ r : Fin m, ∏ l : Fin m, ∏ k : Fin m,
                tm_uuu (extU u₁ r) (extU u₂ l) (extU u₃ k) ^ c3 r l k
            map_one' := Finset.prod_eq_one fun r _ => Finset.prod_eq_one fun l _ =>
              Finset.prod_eq_one fun k _ => by
                rw [map_one extU, Pi.one_apply, map_one, one_zpow]
            map_mul' := fun v₁ v₂ => by
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun r _ => ?_
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun l _ => ?_
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun k _ => ?_
              rw [map_mul extU, Pi.mul_apply, map_mul, mul_zpow] }
        map_one' := MonoidHom.ext fun u₃ => by
          change (∏ r : Fin m, ∏ l : Fin m, ∏ k : Fin m,
            tm_uuu (extU u₁ r) (extU 1 l) (extU u₃ k) ^ c3 r l k) = 1
          refine Finset.prod_eq_one fun r _ => Finset.prod_eq_one fun l _ =>
            Finset.prod_eq_one fun k _ => by
              rw [map_one extU, Pi.one_apply, map_one (tm_uuu _), MonoidHom.one_apply, one_zpow]
        map_mul' := fun v₁ v₂ => MonoidHom.ext fun u₃ => by
          change (∏ r : Fin m, ∏ l : Fin m, ∏ k : Fin m,
              tm_uuu (extU u₁ r) (extU (v₁ * v₂) l) (extU u₃ k) ^ c3 r l k) =
            (∏ r : Fin m, ∏ l : Fin m, ∏ k : Fin m,
              tm_uuu (extU u₁ r) (extU v₁ l) (extU u₃ k) ^ c3 r l k) *
            (∏ r : Fin m, ∏ l : Fin m, ∏ k : Fin m,
              tm_uuu (extU u₁ r) (extU v₂ l) (extU u₃ k) ^ c3 r l k)
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun r _ => ?_
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun l _ => ?_
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun k _ => ?_
          rw [map_mul extU, Pi.mul_apply, map_mul (tm_uuu _), MonoidHom.mul_apply, mul_zpow] }
    map_one' := MonoidHom.ext fun u₂ => MonoidHom.ext fun u₃ => by
      change (∏ r : Fin m, ∏ l : Fin m, ∏ k : Fin m,
        tm_uuu (extU 1 r) (extU u₂ l) (extU u₃ k) ^ c3 r l k) = 1
      refine Finset.prod_eq_one fun r _ => Finset.prod_eq_one fun l _ =>
        Finset.prod_eq_one fun k _ => by
          rw [map_one extU, Pi.one_apply, map_one tm_uuu, MonoidHom.one_apply,
            MonoidHom.one_apply, one_zpow]
    map_mul' := fun v₁ v₂ => MonoidHom.ext fun u₂ => MonoidHom.ext fun u₃ => by
      change (∏ r : Fin m, ∏ l : Fin m, ∏ k : Fin m,
          tm_uuu (extU (v₁ * v₂) r) (extU u₂ l) (extU u₃ k) ^ c3 r l k) =
        (∏ r : Fin m, ∏ l : Fin m, ∏ k : Fin m,
          tm_uuu (extU v₁ r) (extU u₂ l) (extU u₃ k) ^ c3 r l k) *
        (∏ r : Fin m, ∏ l : Fin m, ∏ k : Fin m,
          tm_uuu (extU v₂ r) (extU u₂ l) (extU u₃ k) ^ c3 r l k)
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [map_mul extU, Pi.mul_apply, map_mul tm_uuu, MonoidHom.mul_apply,
        MonoidHom.mul_apply, mul_zpow] }

omit [Fact p.Prime] h3 in
private theorem tailShiftOne_fixed_y_abstract {p m q t : ℕ} [Fact p.Prime]
    (hq : 2 * q ≤ m) (hq_pos : 0 < q) (f : Fin q → ℤ) (hf0 : f ⟨0, hq_pos⟩ = 1)
    (wb : Fin m → ℤ) (c3 : Fin m → Fin m → Fin m → ℤ)
    {X V E : Type*} [CommGroup X] [CommGroup V] [CommGroup E]
    [Finite X] [Finite V] [Finite E] (hX : IsPGroup p X) (hV : IsPGroup p V)
    (U : Subgroup V) (N₁ : Subgroup E) (hN₁ : Nat.card N₁ = p)
    (y : V) (eV : ZMod (p ^ t) × U ≃ V) (heV : ∀ s u, eV (s, u) = y ^ s.val * (u : V))
    (pw : X →* E) (β : X →* V →* E) (cP : V →* V →* E) (hcP_self : ∀ v, cP v v = 1)
    (tmE : V →* V →* V →* E) (htm_self : ∀ a b, tmE a a b = 1)
    (hβ_N₁ : ∀ x (u : U) i, β x (u : V) ^ wb i ∈ N₁)
    (htm_uuy : ∀ u₁ u₂ : U, tmE (u₁ : V) (u₂ : V) y ∈ N₁)
    (htm_uyu : ∀ u₁ u₂ : U, tmE (u₁ : V) y (u₂ : V) ∈ N₁)
    (htm_yuu : ∀ u₁ u₂ : U, tmE y (u₁ : V) (u₂ : V) ∈ N₁)
    (htm_uuu : ∀ u₁ u₂ u₃ : U, tmE (u₁ : V) (u₂ : V) (u₃ : V) ∈ N₁) :
    let Rest := {i : Fin m // i.val ≠ 0}
    Nat.card (X × (Rest → V)) ≤ p ^ 6 * N₁.index * Nat.card
      {p₀ : X × (Rest → V) //
        let v : Fin m → V := fun i => if hi : i.val = 0 then y else p₀.2 ⟨i, hi⟩
        pw p₀.1 * (∏ i : Fin m, β p₀.1 (v i) ^ wb i) *
          (∏ r : Fin m, ∏ l : Fin m, ∏ k : Fin m, tmE (v r) (v l) (v k) ^ c3 r l k) *
          (∏ k : Fin q, cP (v ⟨2 * k.val, by omega⟩) (v ⟨2 * k.val + 1, by omega⟩) ^ f k) = 1} := by
  classical
  let Rest := {i : Fin m // i.val ≠ 0}
  let gU : U →* E :=
    { toFun := fun u => tmE (u : V) y y
      map_one' := by
        change tmE 1 y y = 1; rw [map_one tmE, MonoidHom.one_apply, MonoidHom.one_apply]
      map_mul' := fun u₁ u₂ => by change tmE ((u₁ : V) * u₂) y y = _; rw [map_mul tmE]; rfl }
  let cY : U →* E := (cP y).comp U.subtype
  let cU : U →* U →* E :=
    { toFun := fun u => (cP (u : V)).comp U.subtype
      map_one' := MonoidHom.ext fun v => by
        change cP 1 (v : V) = 1; rw [map_one cP, MonoidHom.one_apply]
      map_mul' := fun u₁ u₂ => MonoidHom.ext fun v => by
        change cP ((u₁ : V) * u₂) (v : V) = cP (u₁ : V) (v : V) * cP (u₂ : V) (v : V)
        rw [map_mul cP]; rfl }
  have hcU_self : ∀ u : U, cU u u = 1 := fun u => hcP_self (u : V)
  let tm_uuy : U →* U →* N₁ := mkTmUUY U N₁ tmE y htm_uuy
  let tm_uyu : U →* U →* N₁ := mkTmUYU U N₁ tmE y htm_uyu
  let tm_yuu : U →* U →* N₁ := mkTmYUU U N₁ tmE y htm_yuu
  let tm_uuu : U →* U →* U →* N₁ := mkTmUUU U N₁ tmE htm_uuu
  let linU : X →* (Rest → U) →* N₁ :=
    { toFun := fun x =>
        { toFun := fun u => ⟨∏ i : Rest, β x (u i : V) ^ wb i.1,
            prod_mem fun i _ => hβ_N₁ x (u i) i.1⟩
          map_one' := Subtype.ext (by
            change (∏ i : Rest, β x (1 : V) ^ wb i.1) = 1
            exact Finset.prod_eq_one fun i _ => by rw [map_one, one_zpow])
          map_mul' := fun u₁ u₂ => Subtype.ext (by
            change (∏ i : Rest, β x ((u₁ i : V) * (u₂ i : V)) ^ wb i.1) =
              (∏ i : Rest, β x (u₁ i : V) ^ wb i.1) * (∏ i : Rest, β x (u₂ i : V) ^ wb i.1)
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun i _ => by rw [map_mul, mul_zpow]) }
      map_one' := MonoidHom.ext fun u => Subtype.ext (by
        change (∏ i : Rest, β 1 (u i : V) ^ wb i.1) = 1
        exact Finset.prod_eq_one fun i _ => by rw [map_one, MonoidHom.one_apply, one_zpow])
      map_mul' := fun x₁ x₂ => MonoidHom.ext fun u => Subtype.ext (by
        change (∏ i : Rest, β (x₁ * x₂) (u i : V) ^ wb i.1) =
          (∏ i : Rest, β x₁ (u i : V) ^ wb i.1) * (∏ i : Rest, β x₂ (u i : V) ^ wb i.1)
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by rw [map_mul β, MonoidHom.mul_apply, mul_zpow]) }
  let valFn : X → (Fin m → V) → E := fun x v =>
    pw x * (∏ i : Fin m, β x (v i) ^ wb i) *
      (∏ r : Fin m, ∏ l : Fin m, ∏ k : Fin m, tmE (v r) (v l) (v k) ^ c3 r l k) *
      (∏ k : Fin q, cP (v ⟨2 * k.val, by omega⟩) (v ⟨2 * k.val + 1, by omega⟩) ^ f k)
  let consY : (Rest → V) → Fin m → V := fun w i => if hi : i.val = 0 then y else w ⟨i, hi⟩
  have hfixed_s : ∀ s : Rest → ZMod (p ^ t),
      Nat.card (X × (Rest → U)) ≤ p ^ 6 * N₁.index *
        Nat.card {q : X × (Rest → U) //
          valFn q.1 (consY fun i => eV (s i, q.2 i)) = 1} := fun s => by
    let extS : Fin m → ℕ := fun i => if hi : i.val = 0 then 1 else (s ⟨i, hi⟩).val
    let extU : (Rest → U) →* (Fin m → U) :=
      { toFun := fun u i => if hi : i.val = 0 then 1 else u ⟨i, hi⟩
        map_one' := funext fun i => by split_ifs <;> rfl
        map_mul' := fun u₁ u₂ => funext fun i => by
          change (if hi : i.val = 0 then 1 else u₁ ⟨i, hi⟩ * u₂ ⟨i, hi⟩) =
            (if hi : i.val = 0 then 1 else u₁ ⟨i, hi⟩) *
              (if hi : i.val = 0 then 1 else u₂ ⟨i, hi⟩)
          split_ifs <;> simp }
    let pwX : X →* E :=
      { toFun := fun x => pw x * ∏ i : Fin m, β x (y ^ extS i) ^ wb i
        map_one' := by
          rw [map_one]
          have h1 : (∏ i : Fin m, β 1 (y ^ extS i) ^ wb i) = 1 :=
            Finset.prod_eq_one fun i _ => by rw [map_one β, MonoidHom.one_apply, one_zpow]
          rw [h1, mul_one]
        map_mul' := fun x₁ x₂ => by
          rw [map_mul pw]
          have h1 : (∏ i : Fin m, β (x₁ * x₂) (y ^ extS i) ^ wb i) =
              (∏ i : Fin m, β x₁ (y ^ extS i) ^ wb i) *
              (∏ i : Fin m, β x₂ (y ^ extS i) ^ wb i) := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun i _ => by
              rw [map_mul β, MonoidHom.mul_apply, mul_zpow]
          rw [h1]; ac_rfl }
    let lamFin : Fin m → ℤ := fun i =>
      (∑ l : Fin m, ∑ k : Fin m, c3 i l k * ((extS l : ℤ) * (extS k : ℤ))) -
      (∑ r : Fin m, ∑ k : Fin m, c3 r i k * ((extS r : ℤ) * (extS k : ℤ)))
    let lam : Rest → ℤ := fun i => lamFin i.1
    let B_T : (Rest → U) →* (Rest → U) →* N₁ :=
      mkBilinTriple extU extS c3 tm_uuy tm_uyu tm_yuu
    let T_T : (Rest → U) →* (Rest → U) →* (Rest → U) →* N₁ :=
      mkTrilinTriple extU c3 tm_uuu
    have habs := tailShiftOne_slice_abstract (p := p) hq hq_pos hX (hV.to_subgroup U) N₁ hN₁
      f (fun i => (s i).val) lam pwX cY gU cU hcU_self linU B_T T_T
    refine habs.trans (Nat.mul_le_mul_left _ (le_of_eq ?_))
    refine Nat.card_congr (Equiv.subtypeEquivRight fun ⟨x, u⟩ => ?_)
    let i1s : Rest := ⟨⟨1, by omega⟩, Nat.one_ne_zero⟩
    let iEs : (k : Fin q) → 0 < k.val → Rest :=
      fun k hk => ⟨⟨2 * k.val, by omega⟩, show 2 * k.val ≠ 0 by omega⟩
    let iOs : (k : Fin q) → 0 < k.val → Rest :=
      fun k hk => ⟨⟨2 * k.val + 1, by omega⟩, show 2 * k.val + 1 ≠ 0 by omega⟩
    have hmatch : valFn x (consY fun i => eV (s i, u i)) =
        pwX x *
        cY (u i1s) *
        (∏ k : Fin q, if hk : 0 < k.val then
          cY (u (iOs k hk)) ^ (f k * ((s (iEs k hk)).val : ℤ)) *
          cY (u (iEs k hk)) ^ (-(f k * ((s (iOs k hk)).val : ℤ))) *
          cU (u (iEs k hk)) (u (iOs k hk)) ^ f k else 1) *
        (∏ i : Rest, gU (u i) ^ lam i) *
        ((linU x u * B_T u u * T_T u u u : N₁) : E) := by
      let v : Fin m → V := consY fun i => eV (s i, u i)
      have hextU_0 : extU u ⟨0, by omega⟩ = 1 := by
        dsimp only [extU, MonoidHom.coe_mk, OneHom.coe_mk]; exact dite_eq_left rfl
      have hextU_ne : ∀ j : Rest, extU u j.1 = u j := fun j => by
        dsimp only [extU, MonoidHom.coe_mk, OneHom.coe_mk]; exact dite_eq_right j.2
      have hv_eq : ∀ i : Fin m, v i = y ^ extS i * (extU u i : V) := fun i => by
        dsimp only [v, consY, extS, extU, MonoidHom.coe_mk, OneHom.coe_mk]
        split_ifs with hi
        · rw [pow_one, Subgroup.coe_one, mul_one]
        · exact heV (s ⟨i, hi⟩) (u ⟨i, hi⟩)
      have hlin : (∏ i : Fin m, β x (v i) ^ wb i) =
          (∏ i : Fin m, β x (y ^ extS i) ^ wb i) * (linU x u : E) := by
        change (∏ i : Fin m, β x (v i) ^ wb i) =
          (∏ i : Fin m, β x (y ^ extS i) ^ wb i) * (∏ i : Rest, β x (u i : V) ^ wb i.1)
        have h1 : (∏ i : Fin m, β x (v i) ^ wb i) =
            (∏ i : Fin m, β x (y ^ extS i) ^ wb i) *
            (∏ i : Fin m, β x (extU u i : V) ^ wb i) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [hv_eq i, map_mul, mul_zpow]
        rw [h1]
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin m))]
        have h0 : β x (extU u ⟨0, by omega⟩ : V) ^ wb ⟨0, by omega⟩ = 1 := by
          rw [hextU_0, Subgroup.coe_one, map_one, one_zpow]
        rw [h0, one_mul]
        refine (Finset.prod_nbij (fun i : Rest => i.1)
          (fun i _ => Finset.mem_erase.mpr ⟨fun h => i.2 (congrArg Fin.val h), Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun i hi => ⟨⟨i, fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)⟩,
            Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩)
          fun i _ => by rw [hextU_ne i]).symm
      have hpair : (∏ k : Fin q, cP (v ⟨2 * k.val, by omega⟩)
            (v ⟨2 * k.val + 1, by omega⟩) ^ f k) =
          cY (u i1s) *
          (∏ k : Fin q, if hk : 0 < k.val then
            cY (u (iOs k hk)) ^ (f k * ((s (iEs k hk)).val : ℤ)) *
            cY (u (iEs k hk)) ^ (-(f k * ((s (iOs k hk)).val : ℤ))) *
            cU (u (iEs k hk)) (u (iOs k hk)) ^ f k else 1) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hq_pos⟩)]
        have hk0 : cP (v ⟨2 * 0, by omega⟩) (v ⟨2 * 0 + 1, by omega⟩) ^ f ⟨0, hq_pos⟩ =
            cY (u i1s) := by
          rw [hf0, zpow_one, hv_eq, hv_eq]
          have h0s : extS ⟨0, by omega⟩ = 1 := dite_eq_left rfl
          have h1u : extU u ⟨1, by omega⟩ = u i1s := hextU_ne i1s
          rw [h0s, hextU_0, h1u, pow_one, Subgroup.coe_one, mul_one, map_mul, map_pow,
            hcP_self y, one_pow, one_mul]
          rfl
        rw [hk0]
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ
          (fun k : Fin q => if hk : 0 < k.val then _ else 1) (Finset.mem_univ ⟨0, hq_pos⟩),
          dite_eq_right (by norm_num : ¬ (0 < (⟨0, hq_pos⟩ : Fin q).val)), one_mul]
        refine Finset.prod_congr rfl fun k hk_mem => ?_
        have hk : 0 < k.val := Nat.pos_of_ne_zero fun h =>
          (Finset.mem_erase.mp hk_mem).1 (Fin.ext h)
        rw [dite_eq_left hk, hv_eq, hv_eq]
        have hEs : extS ⟨2 * k.val, by omega⟩ = (s (iEs k hk)).val :=
          dite_eq_right (show 2 * k.val ≠ 0 by omega)
        have hEu : extU u ⟨2 * k.val, by omega⟩ = u (iEs k hk) := hextU_ne (iEs k hk)
        have hOs : extS ⟨2 * k.val + 1, by omega⟩ = (s (iOs k hk)).val :=
          dite_eq_right (show 2 * k.val + 1 ≠ 0 by omega)
        have hOu : extU u ⟨2 * k.val + 1, by omega⟩ = u (iOs k hk) := hextU_ne (iOs k hk)
        rw [hEs, hEu, hOs, hOu]
        have hswap : ∀ w : V, cP w y = (cP y w)⁻¹ := fun w => by
          have h1 := hcP_self (y * w)
          simp only [map_mul, MonoidHom.mul_apply, hcP_self, one_mul, mul_one] at h1
          exact eq_inv_of_mul_eq_one_left h1
        have hexp_c : cP (y ^ (s (iEs k hk)).val * (u (iEs k hk) : V))
            (y ^ (s (iOs k hk)).val * (u (iOs k hk) : V)) =
            cY (u (iOs k hk)) ^ ((s (iEs k hk)).val : ℤ) *
            cY (u (iEs k hk)) ^ (-((s (iOs k hk)).val : ℤ)) *
            cU (u (iEs k hk)) (u (iOs k hk)) := by
          rw [map_mul cP, MonoidHom.mul_apply, map_mul, map_mul, map_pow cP,
            MonoidHom.pow_apply, map_pow, map_pow, hcP_self y, one_pow, one_pow,
            one_mul, hswap, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, mul_assoc]
          rfl
        rw [hexp_c, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm _ (f k),
          mul_comm (-((s (iOs k hk)).val : ℤ)) (f k), mul_neg]
      have hcub : (∏ r : Fin m, ∏ l : Fin m, ∏ k : Fin m, tmE (v r) (v l) (v k) ^ c3 r l k) =
          (∏ i : Rest, gU (u i) ^ lam i) * ((B_T u u : N₁) : E) * ((T_T u u u : N₁) : E) := by
        have hBT_coe : ((B_T u u : N₁) : E) =
            ∏ r : Fin m, ∏ l : Fin m, ∏ k : Fin m,
              (tmE (extU u r : V) (extU u l : V) y ^ (extS k : ℤ) *
               tmE (extU u r : V) y (extU u k : V) ^ (extS l : ℤ) *
               tmE y (extU u l : V) (extU u k : V) ^ (extS r : ℤ)) ^ c3 r l k := by
          change N₁.subtype (∏ r : Fin m, ∏ l : Fin m, ∏ k : Fin m, _) = _
          simp only [map_prod, map_zpow, map_mul]
          rfl
        have hTT_coe : ((T_T u u u : N₁) : E) =
            ∏ r : Fin m, ∏ l : Fin m, ∏ k : Fin m,
              tmE (extU u r : V) (extU u l : V) (extU u k : V) ^ c3 r l k := by
          change N₁.subtype (∏ r : Fin m, ∏ l : Fin m, ∏ k : Fin m, _) = _
          simp only [map_prod, map_zpow]
          rfl
        have hg_prod : (∏ r : Fin m, ∏ l : Fin m, ∏ k : Fin m,
              (gU (extU u r) ^ ((extS l : ℤ) * (extS k : ℤ)) *
               gU (extU u l) ^ (-((extS r : ℤ) * (extS k : ℤ)))) ^ c3 r l k) =
            ∏ i : Rest, gU (u i) ^ lam i := by
          have hsplit : (∏ r : Fin m, ∏ l : Fin m, ∏ k : Fin m,
                (gU (extU u r) ^ ((extS l : ℤ) * (extS k : ℤ)) *
                 gU (extU u l) ^ (-((extS r : ℤ) * (extS k : ℤ)))) ^ c3 r l k) =
              (∏ r : Fin m, ∏ l : Fin m, ∏ k : Fin m,
                gU (extU u r) ^ (c3 r l k * ((extS l : ℤ) * (extS k : ℤ)))) *
              (∏ r : Fin m, ∏ l : Fin m, ∏ k : Fin m,
                gU (extU u l) ^ (-(c3 r l k * ((extS r : ℤ) * (extS k : ℤ))))) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun r _ => ?_
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun l _ => ?_
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun k _ => ?_
            rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm _ (c3 r l k),
              mul_comm (-((extS r : ℤ) * (extS k : ℤ))) (c3 r l k), mul_neg]
          have hpart1 : (∏ r : Fin m, ∏ l : Fin m, ∏ k : Fin m,
                gU (extU u r) ^ (c3 r l k * ((extS l : ℤ) * (extS k : ℤ)))) =
              ∏ i : Fin m, gU (extU u i) ^
                (∑ l : Fin m, ∑ k : Fin m, c3 i l k * ((extS l : ℤ) * (extS k : ℤ))) :=
            Finset.prod_congr rfl fun i _ => by simp_rw [prod_zpow_sum']
          have hpart2 : (∏ r : Fin m, ∏ l : Fin m, ∏ k : Fin m,
                gU (extU u l) ^ (-(c3 r l k * ((extS r : ℤ) * (extS k : ℤ))))) =
              ∏ i : Fin m, gU (extU u i) ^
                (-(∑ r : Fin m, ∑ k : Fin m, c3 r i k * ((extS r : ℤ) * (extS k : ℤ)))) := by
            rw [Finset.prod_comm]
            refine Finset.prod_congr rfl fun i _ => ?_
            simp_rw [prod_zpow_sum']
            congr 1
            simp only [Finset.sum_neg_distrib]
          have hcomb : (∏ i : Fin m, gU (extU u i) ^ lamFin i) =
              ∏ i : Rest, gU (u i) ^ lam i := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin m))]
            have h0 : gU (extU u ⟨0, by omega⟩) ^ lamFin ⟨0, by omega⟩ = 1 := by
              rw [hextU_0, map_one, one_zpow]
            rw [h0, one_mul]
            exact (Finset.prod_nbij (fun i : Rest => i.1)
              (fun i _ => Finset.mem_erase.mpr
                ⟨fun h => i.2 (congrArg Fin.val h), Finset.mem_univ _⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun i hi => ⟨⟨i, fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)⟩,
                Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩)
              fun i _ => by rw [hextU_ne i]).symm
          rw [hsplit, hpart1, hpart2, ← Finset.prod_mul_distrib, ← hcomb]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← zpow_add, ← sub_eq_add_neg]
        rw [hBT_coe, hTT_coe, ← hg_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun l _ => ?_
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [hv_eq r, hv_eq l, hv_eq k, trilin_expand_y_u tmE htm_self, mul_zpow, mul_zpow]
        rfl
      change pw x * (∏ i : Fin m, β x (v i) ^ wb i) *
        (∏ r : Fin m, ∏ l : Fin m, ∏ k : Fin m, tmE (v r) (v l) (v k) ^ c3 r l k) *
        (∏ k : Fin q, cP (v ⟨2 * k.val, by omega⟩) (v ⟨2 * k.val + 1, by omega⟩) ^ f k) = _
      rw [hlin, hpair, hcub, Subgroup.coe_mul, Subgroup.coe_mul]
      exact comm_match_aux _ _ _ _ _ _ _ _
    rw [hmatch]
  let eRest : (Rest → ZMod (p ^ t)) × (X × (Rest → U)) ≃ X × (Rest → V) :=
    { toFun := fun p => (p.2.1, fun i => eV (p.1 i, p.2.2 i))
      invFun := fun q => (fun i => (eV.symm (q.2 i)).1, (q.1, fun i => (eV.symm (q.2 i)).2))
      left_inv := fun ⟨s, ⟨x, u⟩⟩ => by
        refine Prod.ext (funext fun i => ?_) (Prod.ext rfl (funext fun i => ?_))
        · exact congrArg Prod.fst (eV.symm_apply_apply (s i, u i))
        · exact congrArg Prod.snd (eV.symm_apply_apply (s i, u i))
      right_inv := fun ⟨x, w⟩ => Prod.ext rfl (funext fun i => by
        change eV (eV.symm (w i)) = w i; exact eV.apply_symm_apply (w i)) }
  have hagg := card_le_mul_card_of_fiberwise
    (fun (s : Rest → ZMod (p ^ t)) (q : X × (Rest → U)) =>
      valFn q.1 (consY fun i => eV (s i, q.2 i)) = 1)
    (p ^ 6 * N₁.index) hfixed_s
  dsimp only
  change Nat.card (X × (Rest → V)) ≤ _
  rw [← Nat.card_congr eRest]
  exact hagg.trans (Nat.mul_le_mul_left _ (le_of_eq (Nat.card_congr
    (eRest.subtypeEquiv fun _ => Iff.rfl))))

/-- **Section 19 (`h = 1`) on `H`.** Under cyclic `(actionMod h3 e).range ^ p`, divisible `x`-row,
`2 ≤ t`, and budget `p ^ 6 ≤ |W[p ^ r]| * |Ω|`, every Smith-form word satisfies `FibreBoundWF`. -/
theorem fibreBoundWF_of_tail_shift_h1 [Finite G] (hP : IsPGroup p G)
    (hcyc : IsCyclic (thirdLayer (⊤ : Subgroup G)))
    {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {W : WordForm m}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    {e u_e : ℤ} {f : Fin q → ℤ} {r t : ℕ}
    (he_eq : e = diag ⟨0, hq_pos⟩) (hf : ∀ k, diag k = e * f k)
    (he : e = (p ^ r : ℕ) * u_e) (hu_e : ¬ (p : ℤ) ∣ u_e)
    (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (hr : 1 ≤ r) (ht2 : 2 ≤ t)
    (ht_card : Nat.card (thirdLayerMod h3 e).range = p ^ t)
    (hdiv : ∀ i : Fin m, (p : ℤ) ∣ W.b i)
    (hh1 : letI := endpointQuotCommGroup h3 e
      IsCyclic (powMonoidHom p : (actionMod h3 e).range →* (actionMod h3 e).range).range)
    (hbudget : letI := derivedThirdQuotCommGroup h3
      p ^ 6 ≤ Nat.card (powMonoidHom (p ^ r) : (commutator G ⧸ derivedThirdLayer G) →*
        commutator G ⧸ derivedThirdLayer G).ker * Nat.card (oneDigitOmega G p (p ^ r))) :
    FibreBoundWF G h3 W := by
  classical
  have hp : p.Prime := Fact.out
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
  let : CommGroup (commutator G ⧸ derivedThirdLayer G) := derivedThirdQuotCommGroup h3
  let N : ℕ := p ^ r
  let H : Subgroup G := oneDigitH G p N
  let : CommGroup (H ⧸ commutator H) := commutatorQuotientCommGroup H
  let V := G ⧸ commutator G
  let E := oneDigitSubgroup h3 e N
  let D_t := oneDigitThirdLayer h3 e N
  let X := H ⧸ commutator H
  let Rest := {i : Fin m // i.val ≠ 0}
  -- Standard descent hypotheses on `H = oneDigitH G p (p ^ r)`.
  have hHe : ∀ x ∈ H, ∃ w : V, w ^ e = QuotientGroup.mk' (commutator G) x :=
    oneDigitH_class_zpow G hP he hu_e
  have hHA : ∀ x ∈ H, ∀ a ∈ commutator G, ⁅x, a⁆ ∈ endpointPowerAmbient h3 e :=
    commutator_mem_of_class_zpow h3 e H hHe
  have htrip : ∀ x ∈ H, ∀ g₁ g₂ : G, ⁅⁅x, g₁⁆, g₂⁆ ∈ endpointPowerAmbient h3 e :=
    triple_mem_of_class_zpow h3 e H hHe
  have hHp : ∀ x ∈ H, x ^ p ∈ commutator G := fun x hx =>
    (QuotientGroup.eq_one_iff _).mp (by
      change QuotientGroup.mk' (commutator G) (x ^ p) = 1
      rw [map_pow]; exact hx.2)
  have hpn : ((p * N : ℕ) : ℤ) ∣ W.n := by
    rw [show p * N = p ^ (r + 1) by dsimp [N]; rw [pow_succ']]; exact hn
  have hsq : ((p * p : ℕ) : ℤ) ∣ W.n := by
    have hdvd : ((p * p : ℕ) : ℤ) ∣ ((p ^ (r + 1) : ℕ) : ℤ) := by
      exact_mod_cast show p * p ∣ p ^ (r + 1) by
        rw [show r + 1 = (r - 1) + 2 by omega, pow_add, pow_two]; exact dvd_mul_left _ _
    exact hdvd.trans hn
  have hpow : ∀ x ∈ H, x ^ W.n ∈ commutator G :=
    zpow_mem_of_pow_mem H hHp ((dvd_mul_right (p : ℤ) (N : ℤ)).trans (by exact_mod_cast hpn))
  have hcorr : ∀ x ∈ H, ∀ y ∈ H, ⁅y, x⁆ ^ choose2 W.n ∈ endpointPowerAmbient h3 e :=
    corr_mem_of_pow_mem h3 e H hHA htrip hHp (dvd_choose2_of_sq_dvd hsq)
  have hHN : ∀ x ∈ H, QuotientGroup.mk' (commutator G) x ∈
      (powMonoidHom N : V →* V).range := fun x hx => hx.1
  have hNe : (N : ℤ) ∣ e := ⟨u_e, he⟩
  have he0 : e ≠ 0 := by
    intro h0; rw [h0] at he
    have hp0 : ((p ^ r : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero r hp.ne_zero)
    have hu0 : u_e = 0 := (mul_eq_zero.mp he.symm).resolve_left hp0
    exact hu_e (hu0 ▸ dvd_zero _)
  have hf0 : f ⟨0, hq_pos⟩ = 1 := by
    have h0 := hf ⟨0, hq_pos⟩
    rw [← he_eq] at h0
    exact mul_left_cancel₀ he0 (by linarith)
  -- Order-`p` central subgroup `N₁ ≤ E` inside `D_t`.
  let N₁ : Subgroup E := ((powMonoidHom p : D_t →* D_t).ker).map D_t.subtype
  have hDt_card : Nat.card D_t = p ^ t := (card_oneDigitThirdLayer h3 e N).trans ht_card
  have hDt_P : IsPGroup p D_t :=
    (((hP.to_subgroup (commutator G)).to_quotient (endpointPower h3 e)).to_subgroup _).to_subgroup _
  have hDt_cyc : IsCyclic D_t := by
    have : IsCyclic (thirdLayer (⊤ : Subgroup G)) := hcyc
    have h1 : IsCyclic (thirdLayerMod h3 e).range :=
      isCyclic_of_surjective (thirdLayerMod h3 e).rangeRestrict
        (thirdLayerMod h3 e).rangeRestrict_surjective
    exact isCyclic_of_surjective
      (Subgroup.subgroupOfEquivOfLe
        (le_sup_right : (thirdLayerMod h3 e).range ≤ E)).symm.toMonoidHom
      (Subgroup.subgroupOfEquivOfLe
        (le_sup_right : (thirdLayerMod h3 e).range ≤ E)).symm.surjective
  have hN₁_card : Nat.card N₁ = p := by
    obtain ⟨k, hk, ⟨eD⟩⟩ := exists_mulEquiv_zmod_pow_of_isCyclic hDt_P hDt_cyc
    have hkt : k = t := Nat.pow_right_injective hp.two_le (hk.symm.trans hDt_card)
    subst hkt
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    have hmap : Nat.card N₁ = Nat.card (powMonoidHom p : D_t →* D_t).ker :=
      Nat.card_congr (Equiv.ofBijective
        (fun x : (powMonoidHom p : D_t →* D_t).ker =>
          (⟨(x.1 : E), ⟨x.1, x.2, rfl⟩⟩ : N₁))
        ⟨fun x y h => Subtype.ext (Subtype.ext (by
          have h' := congrArg Subtype.val h; exact h')),
         by rintro ⟨_, d, hd, rfl⟩; exact ⟨⟨d, hd⟩, rfl⟩⟩).symm
    rw [hmap]
    refine le_antisymm ?_ ?_
    · exact card_p_torsion_le_of_isCyclic hDt_P hDt_cyc
    · let emb : Fin p → (powMonoidHom p : D_t →* D_t).ker := fun j =>
        ⟨eD.symm (ofAdd ((p ^ (k - 1) * j.val : ℕ) : ZMod (p ^ k))), by
          apply eD.injective; apply toAdd.injective
          rw [powMonoidHom_apply, map_pow, MulEquiv.apply_symm_apply, map_one, toAdd_pow,
            toAdd_ofAdd, toAdd_one, nsmul_eq_mul, ← Nat.cast_mul, ← mul_assoc,
            mul_comm p (p ^ (k - 1)), ← pow_succ, show k - 1 + 1 = k by omega,
            Nat.cast_mul, ZMod.natCast_self, zero_mul]⟩
      have hemb_inj : Function.Injective emb := fun j₁ j₂ h => by
        have h1 : ((p ^ (k - 1) * j₁.val : ℕ) : ZMod (p ^ k)) =
            ((p ^ (k - 1) * j₂.val : ℕ) : ZMod (p ^ k)) :=
          ofAdd.injective (eD.symm.injective (congrArg Subtype.val h))
        have hlt₁ : p ^ (k - 1) * j₁.val < p ^ k := by
          rw [show k = (k - 1) + 1 by omega, pow_succ]
          exact Nat.mul_lt_mul_of_pos_left j₁.isLt (pow_pos hp.pos _)
        have hlt₂ : p ^ (k - 1) * j₂.val < p ^ k := by
          rw [show k = (k - 1) + 1 by omega, pow_succ]
          exact Nat.mul_lt_mul_of_pos_left j₂.isLt (pow_pos hp.pos _)
        have hv₁ := congrArg ZMod.val h1
        rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv₁
        exact Fin.ext (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hv₁)
      calc p = Nat.card (Fin p) := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
        _ ≤ Nat.card (powMonoidHom p : D_t →* D_t).ker :=
          Nat.card_le_card_of_injective emb hemb_inj
  have hN₁_mem : ∀ d : thirdLayer (⊤ : Subgroup G), thirdLayerMod h3 e d ^ p = 1 →
      (⟨thirdLayerMod h3 e d, Subgroup.mem_sup_right ⟨d, rfl⟩⟩ : E) ∈ N₁ := fun d hd =>
    ⟨⟨⟨thirdLayerMod h3 e d, Subgroup.mem_sup_right ⟨d, rfl⟩⟩, ⟨d, rfl⟩⟩,
      Subtype.ext (Subtype.ext hd), rfl⟩
  -- Extract `w₀`, `evV`, `U = evV.ker`, and `good y`.
  obtain ⟨w₀, hevV_surj, hU_p, hgood_prop, hdens_y⟩ :=
    exists_tail_kernel_of_cyclic_pow_p h3 hP hcyc ht2 ht_card hh1
  let evV : V →* (thirdLayerMod h3 e).range :=
    ((actionMod h3 e).flip w₀).codRestrict (thirdLayerMod h3 e).range fun v =>
      ⟨bracketAV h3 w₀ v, rfl⟩
  let U : Subgroup V := evV.ker
  let good : V → Prop := fun y =>
    evV y ∉ (powMonoidHom p : (thirdLayerMod h3 e).range →* (thirdLayerMod h3 e).range).range
  -- Slice components.
  let pw : X →* E := powSliceAb h3 e H hHp hpn htrip hpow hcorr
  let β : X →* V →* E := bracketAb h3 e H hHA htrip hHN
  let cP : V →* V →* E := pairPowSub h3 e hNe
  let c3 : Fin m → Fin m → Fin m → ℤ := fun r l k => W.c (r.succ, l.succ, k.succ)
  let T : (Fin m → V) →* (Fin m → V) →* (Fin m → V) →* D_t := cubicSub h3 e N c3
  let slice : X → (Fin m → V) → E := slicePoly D_t pw (linPart β W.b) (pairPart hq cP f) T
  let consY : V → (Rest → V) → Fin m → V := fun y w i =>
    if hi : i.val = 0 then y else w ⟨i, hi⟩
  -- Fixed good `y` density bound: `Nat.card (X × (Rest → V)) ≤ p ^ 6 * N₁.index * #{slice = 1}`.
  have hfixed_y : ∀ y : V, good y →
      Nat.card (X × (Rest → V)) ≤ p ^ 6 * N₁.index *
        Nat.card {q : X × (Rest → V) // slice q.1 (consY y q.2) = 1} := fun y hy => by
    have hord_y : orderOf (evV y) = p ^ t := (hgood_prop y hy).2
    have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
    -- Bijection `eV : ZMod (p ^ t) × U ≃ V`, `(s, u) ↦ y ^ s.val * u`.
    have heV_inj : Function.Injective (fun p : ZMod (p ^ t) × U => y ^ p.1.val * (p.2 : V)) := by
      rintro ⟨s₁, u₁⟩ ⟨s₂, u₂⟩ h
      have hev : evV y ^ s₁.val = evV y ^ s₂.val := by
        have h1 := congrArg evV h
        rw [map_mul, map_mul, map_pow, map_pow, u₁.2, u₂.2, mul_one, mul_one] at h1
        exact h1
      have hs : s₁ = s₂ := by
        clear h
        wlog hle : s₁.val ≤ s₂.val generalizing s₁ s₂
        · exact (this s₂ s₁ hev.symm (le_of_not_ge hle)).symm
        have hpow1 : evV y ^ (s₂.val - s₁.val) = 1 := by
          have hmul : evV y ^ s₁.val * evV y ^ (s₂.val - s₁.val) = evV y ^ s₁.val * 1 := by
            rw [← pow_add, Nat.add_sub_of_le hle, mul_one, ← hev]
          exact mul_left_cancel hmul
        have hdvd : p ^ t ∣ s₂.val - s₁.val := by
          have h1 := orderOf_dvd_of_pow_eq_one hpow1
          rw [hord_y] at h1
          exact h1
        have hlt : s₂.val - s₁.val < p ^ t := by have := s₂.val_lt; omega
        exact ZMod.val_injective (p ^ t) (by have := Nat.eq_zero_of_dvd_of_lt hdvd hlt; omega)
      subst hs
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
    have hV_card : Nat.card (ZMod (p ^ t) × U) = Nat.card V := by
      have hq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective evV hevV_surj).toEquiv
      rw [ht_card] at hq
      rw [Nat.card_prod, Nat.card_zmod, Subgroup.card_eq_card_quotient_mul_card_subgroup U, hq]
    have : Fintype (ZMod (p ^ t) × U) := Fintype.ofFinite _
    have : Fintype V := Fintype.ofFinite _
    let eV : ZMod (p ^ t) × U ≃ V :=
      Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨heV_inj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact hV_card⟩)
    let liftD : thirdLayer (⊤ : Subgroup G) →* E :=
      (thirdLayerMod h3 e).codRestrict E fun d => Subgroup.mem_sup_right ⟨d, rfl⟩
    let tmE : V →* V →* V →* E := (MonoidHom.compHom (MonoidHom.compHom liftD)).comp (tripleV h3)
    have hβ_N₁ : ∀ (x : X) (u : U) (i : Fin m), β x (u : V) ^ W.b i ∈ N₁ := fun x u i => by
      obtain ⟨bi, hbi⟩ := hdiv i
      obtain ⟨a, ha⟩ := bracketAb_pow_p_eq_thirdLayerMod h3 H hHA htrip hHp hHN x (u : V)
      have hpow_eq : β x (u : V) ^ p =
          (⟨thirdLayerMod h3 e (bracketAV h3 a (u : V)), Subgroup.mem_sup_right ⟨_, rfl⟩⟩ : E) :=
        Subtype.ext ha
      rw [hbi, zpow_mul, zpow_natCast, hpow_eq]
      exact zpow_mem (hN₁_mem (bracketAV h3 a (u : V)) (hU_p u.1 u.2 a)) bi
    have habs := tailShiftOne_fixed_y_abstract (p := p) hq hq_pos f hf0 W.b c3
      ((hP.to_subgroup H).to_quotient (commutator H)) (hP.to_quotient (commutator G))
      U N₁ hN₁_card y eV (fun _ _ => rfl) pw β cP (pairPowSub_self h3 hNe) tmE
      (fun a b => by change liftD (tripleV h3 a a b) = 1; rw [tripleV_self h3, map_one])
      hβ_N₁
      (fun u₁ u₂ => hN₁_mem (tripleV h3 u₁ u₂ y)
        (thirdLayerMod_tripleV_pow_p_eq_one h3 U hU_p u₁ u₂ y (Or.inl ⟨u₁.2, u₂.2⟩)))
      (fun u₁ u₂ => hN₁_mem (tripleV h3 u₁ y u₂)
        (thirdLayerMod_tripleV_pow_p_eq_one h3 U hU_p u₁ y u₂ (Or.inr u₂.2)))
      (fun u₁ u₂ => hN₁_mem (tripleV h3 y u₁ u₂)
        (thirdLayerMod_tripleV_pow_p_eq_one h3 U hU_p y u₁ u₂ (Or.inr u₂.2)))
      (fun u₁ u₂ u₃ => hN₁_mem (tripleV h3 u₁ u₂ u₃)
        (thirdLayerMod_tripleV_pow_p_eq_one h3 U hU_p u₁ u₂ u₃ (Or.inr u₃.2)))
    refine habs.trans (Nat.mul_le_mul_left _ (le_of_eq (Nat.card_congr
      (Equiv.subtypeEquivRight fun ⟨x, w⟩ => ?_))))
    have hT_eq : (T (consY y w) (consY y w) (consY y w) : E) =
        ∏ r : Fin m, ∏ l : Fin m, ∏ k : Fin m,
          tmE (consY y w r) (consY y w l) (consY y w k) ^ c3 r l k := by
      refine Subtype.ext ?_
      rw [coe_cubicSub]
      change thirdLayerMod h3 e (∏ r : Fin m, ∏ l : Fin m, ∏ k : Fin m,
          tripleV h3 (consY y w r) (consY y w l) (consY y w k) ^ c3 r l k) = _
      rw [map_prod]
      change (∏ r : Fin m, _) = E.subtype (∏ r : Fin m, _)
      rw [map_prod E.subtype]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [map_prod, map_prod E.subtype]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [map_prod, map_prod E.subtype]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [map_zpow, map_zpow]
      rfl
    change _ = 1 ↔ pw x * linPart β W.b x (consY y w) *
      (T (consY y w) (consY y w) (consY y w) : E) *
      pairPart hq cP f (consY y w) (consY y w) = 1
    rw [hT_eq]
    rfl
  -- Combine `good y` density (`p`) with `hfixed_y` (`p ^ 6 * N₁.index`).
  let eAll : V × (X × (Rest → V)) ≃ X × (Fin m → V) :=
    { toFun := fun p => (p.2.1, consY p.1 p.2.2)
      invFun := fun q => (q.2 ⟨0, by omega⟩, (q.1, fun i => q.2 i.1))
      left_inv := fun ⟨y, ⟨x, w⟩⟩ => Prod.ext
        (by change consY y w ⟨0, by omega⟩ = y; exact dite_eq_left rfl)
        (Prod.ext rfl (funext fun i => dite_eq_right i.2))
      right_inv := fun ⟨x, v⟩ => Prod.ext rfl (funext fun i => by
        change (if hi : i.val = 0 then v ⟨0, by omega⟩ else v i) = v i
        split_ifs with hi
        · exact congrArg v (Fin.ext hi.symm)
        · rfl) }
  have hfib_y := card_le_mul_card_of_fiberwise
    (fun (y : {y : V // good y}) (q : X × (Rest → V)) => slice q.1 (consY y.1 q.2) = 1)
    (p ^ 6 * N₁.index) fun y => hfixed_y y.1 y.2
  have hdens : Nat.card (X × (Fin m → V)) ≤
      p ^ 6 * Nat.card E * Nat.card {t : X × (Fin m → V) //
        good (t.2 ⟨0, by omega⟩) ∧ slice t.1 t.2 = 1} := by
    have hN₁_mul : p * (p ^ 6 * N₁.index) = p ^ 6 * Nat.card E := by
      have hidx : N₁.index * p = Nat.card E := by
        rw [← hN₁_card, Subgroup.index_mul_card]
      calc p * (p ^ 6 * N₁.index) = p ^ 6 * (N₁.index * p) := by ring
        _ = p ^ 6 * Nat.card E := by rw [hidx]
    have hinj : Nat.card {z : {y : V // good y} × (X × (Rest → V)) //
          slice z.2.1 (consY z.1.1 z.2.2) = 1} ≤
        Nat.card {t : X × (Fin m → V) // good (t.2 ⟨0, by omega⟩) ∧ slice t.1 t.2 = 1} := by
      refine Nat.card_le_card_of_injective
        (fun z => ⟨eAll (z.1.1.1, z.1.2), ?_, z.2⟩) ?_
      · change good (consY z.1.1.1 z.1.2.2 ⟨0, by omega⟩)
        rw [show consY z.1.1.1 z.1.2.2 ⟨0, by omega⟩ = z.1.1.1 from dite_eq_left rfl]
        exact z.1.1.2
      · intro z₁ z₂ h
        have h' : (z₁.1.1.1, z₁.1.2) = (z₂.1.1.1, z₂.1.2) := eAll.injective (congrArg Subtype.val h)
        obtain ⟨h1, h2⟩ := Prod.mk.inj h'
        exact Subtype.ext (Prod.ext (Subtype.ext h1) h2)
    calc Nat.card (X × (Fin m → V))
        = Nat.card (V × (X × (Rest → V))) := (Nat.card_congr eAll).symm
      _ = Nat.card V * Nat.card (X × (Rest → V)) := Nat.card_prod _ _
      _ ≤ (p * Nat.card {y : V // good y}) * Nat.card (X × (Rest → V)) :=
          Nat.mul_le_mul_right _ hdens_y
      _ = p * Nat.card ({y : V // good y} × (X × (Rest → V))) := by
          rw [mul_assoc, ← Nat.card_prod]
      _ ≤ p * (p ^ 6 * N₁.index * Nat.card {z : {y : V // good y} × (X × (Rest → V)) //
            slice z.2.1 (consY z.1.1 z.2.2) = 1}) :=
          Nat.mul_le_mul_left _ hfib_y
      _ ≤ p * (p ^ 6 * N₁.index * Nat.card {t : X × (Fin m → V) //
            good (t.2 ⟨0, by omega⟩) ∧ slice t.1 t.2 = 1}) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hinj)
      _ = p ^ 6 * Nat.card E * Nat.card {t : X × (Fin m → V) //
            good (t.2 ⟨0, by omega⟩) ∧ slice t.1 t.2 = 1} := by
          rw [← mul_assoc, hN₁_mul]
  -- Check budget: `p ^ 6 * |E| * |D ^ e| ≤ |H|`.
  have hCH : p ^ 6 * Nat.card E * Nat.card (endpointPower h3 e) ≤ Nat.card H := by
    have hE_eq : Nat.card E = Nat.card (thirdLayerMod h3 e).range * D_t.index := by
      rw [← Subgroup.index_mul_card D_t, card_oneDigitThirdLayer, mul_comm]
    rw [card_oneDigitH, card_commutator_eq_oneDigit h3 e N]
    calc p ^ 6 * Nat.card E * Nat.card (endpointPower h3 e)
        = (Nat.card (endpointPower h3 e) * Nat.card E) * p ^ 6 := by ring
      _ ≤ (Nat.card (endpointPower h3 e) * Nat.card E) *
            (Nat.card (powMonoidHom N : (commutator G ⧸ derivedThirdLayer G) →*
              commutator G ⧸ derivedThirdLayer G).ker * Nat.card (oneDigitOmega G p N)) :=
          Nat.mul_le_mul_left _ hbudget
      _ = Nat.card (endpointPower h3 e) * Nat.card (thirdLayerMod h3 e).range * D_t.index *
            Nat.card (powMonoidHom N : (commutator G ⧸ derivedThirdLayer G) →*
              commutator G ⧸ derivedThirdLayer G).ker * Nat.card (oneDigitOmega G p N) := by
          rw [hE_eq]; ring
  exact fibreBoundWF_of_oneDigit_poly h3 e H hsmith hq_pos he_eq hf hHA htrip hHp hpn hpow
    hcorr hHN hNe good (Or.inr fun v hv => (hgood_prop v hv).1) (p ^ 6 * Nat.card E)
    (Nat.mul_pos (pow_pos hp.pos 6) Nat.card_pos) hCH hdens

end TailShiftMain

end AmitClass3Rank2
