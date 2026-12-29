/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.IntermBilinear
public import AmitClass3Rank2.IntermJoint
public import AmitClass3Rank2.IntermThreeFourCore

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
# Branch 3, §27.3 (Part 1): shared `E ⧸ nA` tools and `(s = 3, t = 3, m = 3)` closure

Shared infrastructure for §27.3 (`IntermThreeFourS3`, `IntermThreeFourS4`, `IntermThreeFour`):
* Uniform-shift double counting (`card_pred_mul_shift`) for `nA` and `nA + pJ̃`;
* `nAHomE`, `nAInE`, `YQuot = E ⧸ (D + nA)`, `DPrime = (D + nA) ⧸ nA`;
* Burnside free cover surjection `burnsideCoverHom` and integer-matrix basis preservation;
* Elementary-abelian polynomial system density helpers (`card_zeros_elem_poly_one_distinguished`,
  `card_zeros_elem_poly_uniform`).
* Complete proof of `fibreBoundWF_interm_s3_t3_m3` (`s = 3, t = 3, m = 3`, divisible `x`-row).
-/

public section

namespace AmitClass3Rank2

open Multiplicative

/-- `ModPVec.mk p` converts finite products into finite sums. -/
theorem ModPVec.mk_prod (p : ℕ) {M : Type*} [CommGroup M] {ι : Type*}
    (s : Finset ι) (f : ι → M) :
    ModPVec.mk p (∏ i ∈ s, f i) = ∑ i ∈ s, ModPVec.mk p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, ModPVec.mk_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ModPVec.mk_mul, ih]

private theorem card_pTors_zmod_le {p : ℕ} [Fact p.Prime] (n : ℕ) (hn : 0 < n) :
    Nat.card (powMonoidHom p : Multiplicative (ZMod n) →* Multiplicative (ZMod n)).ker ≤ p := by
  have hp : p.Prime := Fact.out
  have : NeZero n := ⟨hn.ne'⟩
  by_cases hd : p ∣ n
  · obtain ⟨q, hq⟩ := hd
    have hq_pos : 0 < q := by
      by_contra h0; push Not at h0
      have : q = 0 := by omega
      rw [this, mul_zero] at hq; omega
    refine (Nat.card_le_card_of_injective (fun x : (powMonoidHom p :
        Multiplicative (ZMod n) →* Multiplicative (ZMod n)).ker =>
        (⟨(toAdd x.1).val / q, Nat.div_lt_of_lt_mul
          (lt_of_lt_of_eq (toAdd x.1).val_lt (by rw [hq, mul_comm]))⟩ : Fin p)) ?_).trans
      (by rw [Nat.card_fin])
    intro a b hab
    have hdiv_eq : (toAdd a.1).val / q = (toAdd b.1).val / q := congrArg Fin.val hab
    have hdvd : ∀ x : (powMonoidHom p :
        Multiplicative (ZMod n) →* Multiplicative (ZMod n)).ker, q ∣ (toAdd x.1).val := by
      intro x
      have hx0 : ((p * (toAdd x.1).val : ℕ) : ZMod n) = 0 := by
        have h1 := congrArg toAdd (MonoidHom.mem_ker.mp x.2)
        simpa [nsmul_eq_mul, ZMod.natCast_zmod_val] using h1
      have h2 : p * q ∣ p * (toAdd x.1).val := hq ▸ (ZMod.natCast_eq_zero_iff _ _).mp hx0
      exact (Nat.mul_dvd_mul_iff_left hp.pos).mp h2
    have hva : q * ((toAdd a.1).val / q) = (toAdd a.1).val := Nat.mul_div_cancel' (hdvd a)
    have hvb : q * ((toAdd b.1).val / q) = (toAdd b.1).val := Nat.mul_div_cancel' (hdvd b)
    exact Subtype.ext (toAdd.injective (ZMod.val_injective n (by rw [← hva, ← hvb, hdiv_eq])))
  · have htriv' : ∀ x : (powMonoidHom p :
        Multiplicative (ZMod n) →* Multiplicative (ZMod n)).ker, x = 1 := fun x => by
      apply Subtype.ext; apply toAdd.injective
      have hx0 : ((p * (toAdd x.1).val : ℕ) : ZMod n) = 0 := by
        have h1 := congrArg toAdd (MonoidHom.mem_ker.mp x.2)
        simpa [nsmul_eq_mul, ZMod.natCast_zmod_val] using h1
      have h2 : n ∣ p * (toAdd x.1).val := (ZMod.natCast_eq_zero_iff _ _).mp hx0
      have hcop : Nat.Coprime n p := (hp.coprime_iff_not_dvd.mpr hd).symm
      have h3 : n ∣ (toAdd x.1).val := hcop.dvd_of_dvd_mul_left h2
      apply ZMod.val_injective n
      change (toAdd x.1).val = (toAdd (1 : Multiplicative (ZMod n))).val
      rw [toAdd_one, ZMod.val_zero]
      exact Nat.eq_zero_of_dvd_of_lt h3 (toAdd x.1).val_lt
    have : Subsingleton (powMonoidHom p :
        Multiplicative (ZMod n) →* Multiplicative (ZMod n)).ker :=
      ⟨fun a b => (htriv' a).trans (htriv' b).symm⟩
    rw [Nat.card_unique]; exact hp.one_lt.le

theorem exponent_pos_of_finite' {M : Type*} [Group M] [Finite M] :
    0 < Monoid.exponent M :=
  Nat.pos_of_dvd_of_pos
    (Monoid.exponent_dvd_of_forall_pow_eq_one fun _ => pow_card_eq_one') Nat.card_pos

/-! ### 1. Abstract shift double-counting and `nA`-filling inside `ESub` -/

/-- If a finite abelian group `S` acts on a finite set `Ω` so that `val (act s ω) = ψ s * val ω`
for a homomorphism `ψ : S →* E` with `ψ.range = K`, then `|{val ∈ K}| = |K| · |{val = 1}|`. -/
theorem card_pred_mul_shift {Ω E S : Type*} [Finite Ω] [CommGroup E] [Finite E]
    [CommGroup S] [Finite S] (K : Subgroup E) (val : Ω → E)
    (act : S → Ω → Ω) (h1 : ∀ ω, act 1 ω = ω)
    (hmul : ∀ s₁ s₂ ω, act (s₁ * s₂) ω = act s₁ (act s₂ ω))
    (ψ : S →* E) (hrange : ψ.range = K)
    (hval : ∀ s ω, val (act s ω) = ψ s * val ω) :
    Nat.card {ω : Ω // val ω ∈ K} = Nat.card K * Nat.card {ω : Ω // val ω = 1} := by
  classical
  have := Fintype.ofFinite Ω
  have := Fintype.ofFinite S
  -- Count `T = {(ω, s) | val (act s ω) = 1}` in two ways.
  let T := {p : Ω × S // val (act p.2 p.1) = 1}
  have hT1 : Nat.card T = Nat.card {ω : Ω // val ω = 1} * Nat.card S := by
    rw [← Nat.card_prod]
    refine Nat.card_congr
      { toFun := fun ⟨⟨ω, s⟩, h⟩ => (⟨act s ω, h⟩, s)
        invFun := fun ⟨⟨ω', h'⟩, s⟩ => ⟨(act s⁻¹ ω', s), by
          rw [← hmul, mul_inv_cancel, h1]; exact h'⟩
        left_inv := fun ⟨⟨ω, s⟩, _⟩ => Subtype.ext (Prod.ext (by
          dsimp only; rw [← hmul, inv_mul_cancel, h1]) rfl)
        right_inv := fun ⟨⟨ω', h'⟩, s⟩ => Prod.ext (Subtype.ext (by
          dsimp only; rw [← hmul, mul_inv_cancel, h1])) rfl }
  have hT2 : Nat.card T = Nat.card {ω : Ω // val ω ∈ K} * Nat.card ψ.ker := by
    let e : T ≃ Σ ω : {ω : Ω // val ω ∈ K}, {s : S // ψ s * val ω.1 = 1} :=
      { toFun := fun ⟨⟨ω, s⟩, h⟩ =>
          ⟨⟨ω, by
            rw [hval] at h
            have hinv : val ω = ψ s⁻¹ := by
              rw [map_inv]; exact eq_inv_of_mul_eq_one_right h
            rw [hinv, ← hrange]; exact ⟨s⁻¹, rfl⟩⟩,
           ⟨s, by rwa [← hval]⟩⟩
        invFun := fun ⟨⟨ω, _⟩, ⟨s, hs⟩⟩ => ⟨(ω, s), by rwa [hval]⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_sigma]
    have hfib : ∀ ω : {ω : Ω // val ω ∈ K},
        Nat.card {s : S // ψ s * val ω.1 = 1} = Nat.card ψ.ker := fun ⟨ω, hω⟩ => by
      rw [← hrange] at hω
      obtain ⟨s₀, hs₀⟩ := hω
      refine Nat.card_congr
        { toFun := fun ⟨s, hs⟩ => ⟨s * s₀, MonoidHom.mem_ker.mpr (by
            rw [map_mul, hs₀]; exact hs)⟩
          invFun := fun ⟨k, hk⟩ => ⟨k * s₀⁻¹, by
            rw [map_mul, MonoidHom.mem_ker.mp hk, one_mul, map_inv, hs₀, inv_mul_cancel]⟩
          left_inv := fun ⟨s, _⟩ => Subtype.ext (mul_inv_cancel_right s s₀)
          right_inv := fun ⟨k, _⟩ => Subtype.ext (inv_mul_cancel_right k s₀) }
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card]
  have hS : Nat.card S = Nat.card ψ.ker * Nat.card K := by
    rw [← hrange]; exact (Subgroup.card_ker_mul_card_range ψ).symm
  have hker_pos : 0 < Nat.card ψ.ker := Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_right hker_pos
  calc Nat.card {ω : Ω // val ω ∈ K} * Nat.card ψ.ker = Nat.card T := hT2.symm
    _ = Nat.card {ω : Ω // val ω = 1} * Nat.card S := hT1
    _ = Nat.card K * Nat.card {ω : Ω // val ω = 1} * Nat.card ψ.ker := by rw [hS]; ring

/-- `commutator G ≤ HSub p G r` (every commutator is trivial mod `A`, hence lies in `Ω`). -/
theorem commutator_le_HSub' (p : ℕ) {G : Type*} [Group G] (r : ℕ) :
    commutator G ≤ HSub p G r := by
  intro a ha
  rw [mem_HSub_iff]
  have h1 : QuotientGroup.mk' (commutator G) a = 1 := (QuotientGroup.eq_one_iff a).mpr ha
  exact ⟨⟨1, by rw [one_pow, h1]⟩, by rw [h1, one_pow]⟩

/-- Homomorphism `A = [G, G] →* Hab p G r` induced by inclusion in `H` followed by
abelianization. -/
@[expose] def aToHab (p : ℕ) {G : Type*} [Group G] (r : ℕ) :
    commutator G →* Hab p G r :=
  (habMk p r).comp (Subgroup.inclusion (commutator_le_HSub' p r))

/-- The homomorphism `a ↦ a^n : A →* ESub p h3 r` when `p^(r+1) ∣ n`. -/
@[expose] def nAHomE {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    {r : ℕ} {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n) :
    letI := derivedCommGroup h3
    letI := ESubCommGroup p h3 r
    commutator G →* ESub p h3 r :=
  letI := derivedCommGroup h3
  letI := ESubCommGroup p h3 r
  MonoidHom.mk'
    (fun a : commutator G => (⟨a ^ n, by
      obtain ⟨k, hk⟩ := hn
      have heq : a ^ n = (a ^ ((p : ℤ) * k)) ^ (p ^ r) := by
        rw [← zpow_natCast, ← zpow_mul, hk]
        congr 1; push_cast; rw [pow_succ]; ring
      rw [heq]; exact Subgroup.mem_sup_left ⟨a ^ ((p : ℤ) * k), rfl⟩⟩ : ESub p h3 r))
    fun a b => Subtype.ext (mul_zpow a b n)

/-- The subgroup `nA ≤ ESub p h3 r`. -/
@[expose] def nAInE {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    {r : ℕ} {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n) :
    letI := ESubCommGroup p h3 r
    Subgroup (ESub p h3 r) :=
  letI := derivedCommGroup h3
  letI := ESubCommGroup p h3 r
  (nAHomE h3 hn).range

theorem powNHomHab_aToHab {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n) (a : commutator G) :
    powNHomHab h3 eD hr hn (aToHab p r a) = nAHomE h3 hn a :=
  Subtype.ext (Subtype.ext (by
    change (a : G) ^ n = ((a ^ n : commutator G) : G)
    exact (Subgroup.coe_zpow (commutator G) a n).symm))

theorem bracketHabE_aToHab_zpow_eq_one {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) (a : commutator G) (v : G ⧸ commutator G)
    {b : ℤ} (hb : (p : ℤ) ∣ b) :
    bracketHabE h3 eD hr (aToHab p r a) v ^ b = 1 := by
  let := ESubCommGroup p h3 r
  have hmem : bracketHabE h3 eD hr (aToHab p r a) v ∈ DInE p h3 r := by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
    show pairOf (a : G) y ∈ derivedThirdLayer G
    refine Subgroup.mem_subgroupOf.mpr ?_
    rw [coe_pairOf]
    exact Subgroup.commutator_mem_commutator (commutator_def G ▸ a.2) (Subgroup.mem_top y)
  obtain ⟨t, rfl⟩ := hb
  have hd : (⟨bracketHabE h3 eD hr (aToHab p r a) v, hmem⟩ : DInE p h3 r) ^ p = 1 :=
    DInE_pow_p h3 eD r _
  have hp1 : bracketHabE h3 eD hr (aToHab p r a) v ^ p = 1 := congrArg Subtype.val hd
  rw [zpow_mul, zpow_natCast, hp1, one_zpow]

/-- In the divisible `x`-row case, shifting `x` by `aToHab a` multiplies `sliceValueHabE` by
`nAHomE a` with zero commutator side effects. -/
theorem sliceValueHabE_mul_aToHab {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} (hq : 2 * q ≤ mW) (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i)
    (x : Hab p G r) (a : commutator G) (v : Fin mW → G ⧸ commutator G) :
    sliceValueHabE h3 eD hr hq W hpr1_n f (x * aToHab p r a) v =
      nAHomE h3 hpr1_n a * sliceValueHabE h3 eD hr hq W hpr1_n f x v := by
  let := ESubCommGroup p h3 r
  let := commutatorQuotientCommGroup G
  let := commutatorQuotientCommGroup (HSub p G r)
  unfold sliceValueHabE slicePoly
  rw [map_mul (powNHomHab h3 eD hr hpr1_n), powNHomHab_aToHab,
    map_mul (linPart (bracketHabE h3 eD hr) W.b), MonoidHom.mul_apply]
  have hlin1 : linPart (bracketHabE h3 eD hr) W.b (aToHab p r a) v = 1 := by
    change ∏ i : Fin mW, bracketHabE h3 eD hr (aToHab p r a) (v i) ^ W.b i = 1
    exact Finset.prod_eq_one fun i _ => bracketHabE_aToHab_zpow_eq_one h3 eD hr a (v i) (hdiv i)
  rw [hlin1, mul_one, mul_comm (powNHomHab h3 eD hr hpr1_n x) (nAHomE h3 hpr1_n a),
    mul_assoc (nAHomE h3 hpr1_n a), mul_assoc (nAHomE h3 hpr1_n a),
    mul_assoc (nAHomE h3 hpr1_n a)]

/-- Evaluating `sliceValueHabE` at `x = 1` drops the power and `x`-row terms cleanly. -/
theorem sliceValueHabE_one_left {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} (hq : 2 * q ≤ mW) (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ)
    (v : Fin mW → G ⧸ commutator G) :
    letI := commutatorQuotientCommGroup G
    letI := ESubCommGroup p h3 r
    sliceValueHabE h3 eD hr hq W hpr1_n f 1 v =
      pairPart hq (pairPowE p h3 eD hr) f v v *
        (cubicTailDInE p h3 r (fun a b c => W.c (a.succ, b.succ, c.succ)) v v v : ESub p h3 r) := by
  let := ESubCommGroup p h3 r
  let := commutatorQuotientCommGroup G
  let := commutatorQuotientCommGroup (HSub p G r)
  unfold sliceValueHabE slicePoly
  rw [map_one (powNHomHab h3 eD hr hpr1_n), map_one (linPart (bracketHabE h3 eD hr) W.b),
    MonoidHom.one_apply, one_mul, one_mul]
  exact mul_comm _ _

/-- Exact `nA`-filling count on `Hab × V^mW` (divisible `x`-row). -/
theorem card_sliceValueHabE_mem_nAInE {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} (hq : 2 * q ≤ mW) (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i) :
    Nat.card {xv : Hab p G r × (Fin mW → G ⧸ commutator G) //
      sliceValueHabE h3 eD hr hq W hpr1_n f xv.1 xv.2 ∈ nAInE h3 hpr1_n} =
      Nat.card (nAInE h3 hpr1_n) *
        Nat.card {xv : Hab p G r × (Fin mW → G ⧸ commutator G) //
          sliceValueHabE h3 eD hr hq W hpr1_n f xv.1 xv.2 = 1} := by
  let := ESubCommGroup p h3 r
  let := derivedCommGroup h3
  let := commutatorQuotientCommGroup (HSub p G r)
  exact card_pred_mul_shift (nAInE h3 hpr1_n)
    (fun xv : Hab p G r × (Fin mW → G ⧸ commutator G) =>
      sliceValueHabE h3 eD hr hq W hpr1_n f xv.1 xv.2)
    (fun a xv => (xv.1 * aToHab p r a, xv.2))
    (fun xv => by simp)
    (fun a₁ a₂ xv => by simp [map_mul]; ac_rfl)
    (nAHomE h3 hpr1_n) rfl
    (fun a xv => sliceValueHabE_mul_aToHab h3 eD hr hq W hpr1_n f hdiv xv.1 a xv.2)

/-- `|H| = |E| · p^(mI + sI)`. -/
theorem card_HSub_eq_mul_ESub {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    (r : ℕ) :
    Nat.card (HSub p G r) = Nat.card (ESub p h3 r) * p ^ (mI p h3 r + sI p G r) := by
  rw [card_HSub hP h3 eD r, card_ESub h3 eD r, pow_add]; ring

/-- For `x ∈ Hab`, `(powNHomHab x) ^ p ∈ nAInE` (since `x^p ∈ A`). -/
theorem powNHomHab_pow_p_mem_nAInE {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n) (x : Hab p G r) :
    powNHomHab h3 eD hr hn x ^ p ∈ nAInE h3 hn := by
  obtain ⟨x₀, rfl⟩ := QuotientGroup.mk'_surjective (commutator (HSub p G r)) x
  have hxp : (x₀ : G) ^ p ∈ commutator G :=
    (QuotientGroup.eq_one_iff ((x₀ : G) ^ p)).mp (by
      rw [QuotientGroup.mk_pow]; exact (mem_HSub_iff.mp x₀.2).2)
  refine ⟨⟨(x₀ : G) ^ p, hxp⟩, Subtype.ext (Subtype.ext ?_)⟩
  change (((⟨(x₀ : G) ^ p, hxp⟩ : commutator G) ^ n : commutator G) : G) =
    (((powNHomH h3 eD hr hn x₀ ^ p : ESub p h3 r) : commutator G) : G)
  rw [Subgroup.coe_zpow]
  change ((x₀ : G) ^ p) ^ n = ((x₀ : G) ^ n) ^ p
  rw [← zpow_natCast (x₀ : G) p, ← zpow_natCast ((x₀ : G) ^ n) p, ← zpow_mul, ← zpow_mul,
    mul_comm]

/-- If `u ∈ torsV p G r`, then `pairPowE u v ∈ DInE` and `pairPowE v u ∈ DInE`. -/
theorem pairPowE_mem_DInE_of_torsV {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {u : G ⧸ commutator G} (hu : u ∈ torsV p G r)
    (v : G ⧸ commutator G) :
    pairPowE p h3 eD hr u v ∈ DInE p h3 r ∧ pairPowE p h3 eD hr v u ∈ DInE p h3 r := by
  let := commutatorQuotientCommGroup G
  let := derivedThirdQuotCommGroup h3
  have hu' : u ^ (p ^ r) = 1 := MonoidHom.mem_ker.mp hu
  constructor
  · rw [← ker_ESubToPRW p h3 r, MonoidHom.mem_ker]
    refine Subtype.ext ?_
    rw [ESubToPRW_pairPowE, ← pairW_pow_left h3, hu', map_one (pairW h3), MonoidHom.one_apply]
    rfl
  · rw [← ker_ESubToPRW p h3 r, MonoidHom.mem_ker]
    refine Subtype.ext ?_
    rw [ESubToPRW_pairPowE, ← map_pow (pairW h3 v), hu', map_one]
    rfl

/-! ### 2. `Y = E ⧸ (D + nA)`, `D' = (D + nA) ⧸ nA`, and mod-`p` quotients -/

/-- `Y = E ⧸ (D + nA) ≅ pʳW ⧸ nW`. -/
abbrev YQuot {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    {r : ℕ} {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n) : Type _ :=
  letI := ESubCommGroup p h3 r
  ESub p h3 r ⧸ (DInE p h3 r ⊔ nAInE h3 hn)

/-- `E ⧸ nA`. -/
abbrev EModNA {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    {r : ℕ} {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n) : Type _ :=
  letI := ESubCommGroup p h3 r
  ESub p h3 r ⧸ nAInE h3 hn

/-- `D' = image of D in E ⧸ nA`, elementary abelian of rank `δ' ≤ 2`. -/
@[expose] def DPrime {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    {r : ℕ} {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n) :
    letI := ESubCommGroup p h3 r
    Subgroup (EModNA h3 hn) :=
  letI := ESubCommGroup p h3 r
  (DInE p h3 r).map (QuotientGroup.mk' (nAInE h3 hn))

theorem DPrime_pow_p {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n) (d : DPrime h3 hn) :
    d ^ p = 1 := by
  let := ESubCommGroup p h3 r
  obtain ⟨e, he, hde⟩ := d.2
  apply Subtype.ext
  change d.1 ^ p = 1
  rw [← hde, ← map_pow]
  have hp1 : e ^ p = 1 := congrArg Subtype.val (DInE_pow_p h3 eD r ⟨e, he⟩)
  rw [hp1, map_one]

/-- `δ' = finrank (ModPVec p D') ≤ 2`, with `|D'| = p ^ δ'`. -/
theorem card_DPrime {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n) :
    ∃ δ' : ℕ, δ' ≤ 2 ∧ Nat.card (DPrime h3 hn) = p ^ δ' := by
  let := ESubCommGroup p h3 r
  have hp : p.Prime := Fact.out
  have hker : (powMonoidHom p : DPrime h3 hn →* DPrime h3 hn).ker = ⊤ :=
    eq_top_iff.mpr fun d _ => MonoidHom.mem_ker.mpr (DPrime_pow_p h3 eD hn d)
  have hcard : Nat.card (DPrime h3 hn) =
      p ^ Module.finrank (ZMod p) (ModPVec p (DPrime h3 hn)) := by
    calc Nat.card (DPrime h3 hn)
        = Nat.card (⊤ : Subgroup (DPrime h3 hn)) :=
            (Nat.card_congr Subgroup.topEquiv.toEquiv).symm
      _ = Nat.card (powMonoidHom p : DPrime h3 hn →* DPrime h3 hn).ker := by rw [hker]
      _ = Nat.card (ModPVec p (DPrime h3 hn)) := (ModPVec.card_eq_card_ker p _).symm
      _ = p ^ Module.finrank (ZMod p) (ModPVec p (DPrime h3 hn)) :=
            ModPVec.card_eq_pow_finrank _
  have hle : Nat.card (DPrime h3 hn) ≤ p ^ 2 := by
    rw [← card_DInE h3 eD r]
    refine Nat.card_le_card_of_surjective
      (fun d : DInE p h3 r => (⟨QuotientGroup.mk' (nAInE h3 hn) d.1, ⟨d.1, d.2, rfl⟩⟩ :
        DPrime h3 hn)) ?_
    rintro ⟨_, e, he, rfl⟩
    exact ⟨⟨e, he⟩, rfl⟩
  rw [hcard] at hle
  exact ⟨Module.finrank (ZMod p) (ModPVec p (DPrime h3 hn)),
    (Nat.pow_le_pow_iff_right hp.one_lt).mp hle, hcard⟩

/-- Projection `E ⧸ nA →* Y = E ⧸ (D + nA)` with kernel `D'`. -/
@[expose] def eModNAToY {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    {r : ℕ} {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n) :
    letI := ESubCommGroup p h3 r
    EModNA h3 hn →* YQuot h3 hn :=
  letI := ESubCommGroup p h3 r
  QuotientGroup.lift (nAInE h3 hn) (QuotientGroup.mk' (DInE p h3 r ⊔ nAInE h3 hn)) fun e he =>
    (QuotientGroup.eq_one_iff e).mpr (Subgroup.mem_sup_right he)

theorem ker_eModNAToY {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    {r : ℕ} {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n) :
    letI := ESubCommGroup p h3 r
    (eModNAToY h3 hn).ker = DPrime h3 hn := by
  let := ESubCommGroup p h3 r
  ext x
  obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective (nAInE h3 hn) x
  constructor
  · intro hx
    have hmem : e ∈ DInE p h3 r ⊔ nAInE h3 hn := (QuotientGroup.eq_one_iff e).mp hx
    obtain ⟨d, hd, a, ha, hda⟩ := Subgroup.mem_sup.mp hmem
    refine ⟨d, hd, ?_⟩
    rw [← hda, map_mul]
    simp only [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff a).mpr ha, mul_one]
  · rintro ⟨d, hd, hde⟩
    rw [MonoidHom.mem_ker, ← hde]
    exact (QuotientGroup.eq_one_iff d).mpr (Subgroup.mem_sup_left hd)

theorem card_ESub_eq_card_nAInE_mul_YQuot_DPrime {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    {r : ℕ} {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n) :
    Nat.card (ESub p h3 r) =
      Nat.card (nAInE h3 hn) * Nat.card (YQuot h3 hn) * Nat.card (DPrime h3 hn) := by
  let := ESubCommGroup p h3 r
  have hsurj : Function.Surjective (eModNAToY h3 hn) := fun y => by
    obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective _ y
    exact ⟨QuotientGroup.mk' _ e, rfl⟩
  have h1 : Nat.card (EModNA h3 hn) = Nat.card (YQuot h3 hn) * Nat.card (DPrime h3 hn) := by
    rw [← ker_eModNAToY h3 hn,
      ← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective (eModNAToY h3 hn) hsurj).toEquiv]
    exact Subgroup.card_eq_card_quotient_mul_card_subgroup (eModNAToY h3 hn).ker
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (nAInE h3 hn), h1]
  ring

/-- `YQuot` modulo `p` is isomorphic to `Pspace`: for ANY subgroup `K ≤ ESub` with
`DInE ⊔ nAInE ≤ K`, `|(ESub ⧸ K)[p]| = |Pspace ⧸ image(K)|`. In particular `|YQuot[p]| = p^tI`. -/
theorem card_quot_pTors_eq_card_Pspace_quot {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    {r : ℕ} {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n)
    (K : Subgroup (ESub p h3 r)) (hK : DInE p h3 r ⊔ nAInE h3 hn ≤ K) :
    letI := ESubCommGroup p h3 r
    letI := derivedThirdQuotCommGroup h3
    let PK : Submodule (ZMod p) (Pspace p h3 r) :=
      Submodule.span (ZMod p) {w : Pspace p h3 r | ∃ k ∈ K,
        ModPVec.mk p (ESubToPRW p h3 r k) = w}
    Nat.card (powMonoidHom p : (ESub p h3 r ⧸ K) →* (ESub p h3 r ⧸ K)).ker =
      Nat.card (Pspace p h3 r ⧸ PK) := by
  let := ESubCommGroup p h3 r
  let := derivedThirdQuotCommGroup h3
  let PK : Submodule (ZMod p) (Pspace p h3 r) :=
    Submodule.span (ZMod p) {w : Pspace p h3 r | ∃ k ∈ K,
      ModPVec.mk p (ESubToPRW p h3 r k) = w}
  have hmem_PK : ∀ k ∈ K, ModPVec.mk p (ESubToPRW p h3 r k) ∈ PK := fun k hk =>
    Submodule.subset_span ⟨k, hk, rfl⟩
  let φP : ESub p h3 r →* Multiplicative (Pspace p h3 r ⧸ PK) :=
    (AddMonoidHom.toMultiplicative PK.mkQ.toAddMonoidHom).comp
      ((ModPVec.mkHom p (pRW p h3 r)).comp (ESubToPRW p h3 r))
  have hφP_K : ∀ k ∈ K, φP k = 1 := fun k hk => by
    apply toAdd.injective
    change PK.mkQ (ModPVec.mk p (ESubToPRW p h3 r k)) = 0
    exact (Submodule.Quotient.mk_eq_zero PK).mpr (hmem_PK k hk)
  let φQ : (ESub p h3 r ⧸ K) →* Multiplicative (Pspace p h3 r ⧸ PK) :=
    QuotientGroup.lift K φP hφP_K
  let ψ : ModPVec p (ESub p h3 r ⧸ K) →ₗ[ZMod p] (Pspace p h3 r ⧸ PK) :=
    ModPVec.liftLinear φQ
  have hsurj : Function.Surjective ψ := fun q => by
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective PK q
    obtain ⟨x, rfl⟩ := ModPVec.mk_surjective p (M := pRW p h3 r) w
    obtain ⟨e, rfl⟩ := ESubToPRW_surjective p h3 r x
    exact ⟨ModPVec.mk p (QuotientGroup.mk' K e), rfl⟩
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨q, rfl⟩ := ModPVec.mk_surjective p (M := ESub p h3 r ⧸ K) z
    obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective K q
    have hmem : ModPVec.mk p (ESubToPRW p h3 r e) ∈ PK :=
      (Submodule.Quotient.mk_eq_zero PK).mp hz
    have hPK_eq : ∀ w ∈ PK, ∃ k ∈ K, ModPVec.mk p (ESubToPRW p h3 r k) = w := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
      · exact ⟨1, K.one_mem, by rw [map_one, ModPVec.mk_one]⟩
      · rintro _ _ _ _ ⟨k₁, hk₁, rfl⟩ ⟨k₂, hk₂, rfl⟩
        exact ⟨k₁ * k₂, K.mul_mem hk₁ hk₂, by rw [map_mul, ModPVec.mk_mul]⟩
      · rintro c _ _ ⟨k, hk, rfl⟩
        refine ⟨k ^ c.val, K.pow_mem hk c.val, ?_⟩
        rw [map_pow, ModPVec.mk_pow, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
    obtain ⟨k, hk, hke⟩ := hPK_eq _ hmem
    have hdiff : ModPVec.mk p (ESubToPRW p h3 r (e * k⁻¹)) = 0 := by
      rw [map_mul, map_inv, ModPVec.mk_mul, ModPVec.mk_inv, hke, add_neg_cancel]
    obtain ⟨w', hw'⟩ := (ModPVec.mk_eq_zero_iff p _).mp hdiff
    obtain ⟨e', he'⟩ := ESubToPRW_surjective p h3 r w'
    have hd : e * k⁻¹ * (e' ^ p)⁻¹ ∈ DInE p h3 r := by
      rw [← ker_ESubToPRW p h3 r, MonoidHom.mem_ker, map_mul, map_inv, map_pow, he', hw',
        mul_inv_cancel]
    have hdK : e * k⁻¹ * (e' ^ p)⁻¹ ∈ K := hK (Subgroup.mem_sup_left hd)
    refine (ModPVec.mk_eq_zero_iff p (QuotientGroup.mk' K e)).mpr ⟨QuotientGroup.mk' K e', ?_⟩
    rw [← map_pow]
    have heq : e' ^ p * (e * k⁻¹ * (e' ^ p)⁻¹ * k) = e := by
      calc e' ^ p * (e * k⁻¹ * (e' ^ p)⁻¹ * k)
          = e * (k⁻¹ * k) * (e' ^ p * (e' ^ p)⁻¹) := by ac_rfl
        _ = e := by rw [inv_mul_cancel, mul_inv_cancel, mul_one, mul_one]
    have hmulK : e * k⁻¹ * (e' ^ p)⁻¹ * k ∈ K := K.mul_mem hdK hk
    rw [← heq, map_mul]
    simp only [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).mpr hmulK, mul_one]
  rw [← ModPVec.card_eq_card_ker p (ESub p h3 r ⧸ K)]
  exact Nat.card_congr (Equiv.ofBijective ψ ⟨hinj, hsurj⟩)

theorem card_YQuot_pTors {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    {r : ℕ} {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n) :
    letI := ESubCommGroup p h3 r
    Nat.card (powMonoidHom p : YQuot h3 hn →* YQuot h3 hn).ker = p ^ tI p h3 r := by
  let := ESubCommGroup p h3 r
  let := derivedCommGroup h3
  let := derivedThirdQuotCommGroup h3
  have h1 := card_quot_pTors_eq_card_Pspace_quot h3 hn (DInE p h3 r ⊔ nAInE h3 hn) le_rfl
  dsimp only at h1
  have hPK_bot : Submodule.span (ZMod p) {w : Pspace p h3 r |
      ∃ k ∈ DInE p h3 r ⊔ nAInE h3 hn, ModPVec.mk p (ESubToPRW p h3 r k) = w} = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro w ⟨k, hk, rfl⟩
    obtain ⟨d, hd, a, ha, rfl⟩ := Subgroup.mem_sup.mp hk
    rw [map_mul, ModPVec.mk_mul]
    have hd0 : ESubToPRW p h3 r d = 1 :=
      MonoidHom.mem_ker.mp ((ker_ESubToPRW p h3 r).symm ▸ hd)
    have ha0 : ModPVec.mk p (ESubToPRW p h3 r a) = 0 := by
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨q, hq⟩ := hn
      refine (ModPVec.mk_eq_zero_iff p _).mpr ⟨⟨QuotientGroup.mk' (derivedThirdLayer G)
        (x ^ ((p ^ r : ℕ) : ℤ) ^ 1 * 1) ^ q, by
          refine ⟨QuotientGroup.mk' (derivedThirdLayer G) (x ^ q), ?_⟩
          rw [powMonoidHom_apply]
          simp only [pow_one, mul_one, ← map_zpow, ← map_pow]
          congr 1; rw [← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]⟩, ?_⟩
      apply Subtype.ext
      change (QuotientGroup.mk' (derivedThirdLayer G) (x ^ ((p ^ r : ℕ) : ℤ) ^ 1 * 1) ^ q) ^ p =
        QuotientGroup.mk' (derivedThirdLayer G) (x ^ n)
      simp only [pow_one, mul_one, ← map_zpow, ← zpow_natCast, ← zpow_mul, hq]
      congr 2; push_cast; rw [pow_succ]; ring
    rw [hd0, ModPVec.mk_one, zero_add, ha0]
  rw [hPK_bot] at h1
  rw [h1, ← card_Pspace p h3 r]
  exact Nat.card_congr (Submodule.quotEquivOfEqBot ⊥ rfl).toEquiv

/-! ### 3. Burnside free cover surjection and integer-matrix basis preservation -/

/-- If `g : Fin s → V` spans `Lspace p G r` under `lspaceMk`, then
`(c, sh) ↦ (∏ i, g i ^ (c i).val) * sh` is a surjective homomorphism from
`Multiplicative (Fin s → ZMod (exp V)) × torsV` onto `V`. -/
@[expose] noncomputable def burnsideCoverHom {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (r : ℕ) {s : ℕ} (g : Fin s → G ⧸ commutator G) :
    letI := commutatorQuotientCommGroup G
    Multiplicative (Fin s → ZMod (Monoid.exponent (G ⧸ commutator G))) × torsV p G r →*
      G ⧸ commutator G :=
  letI := commutatorQuotientCommGroup G
  let M := Monoid.exponent (G ⧸ commutator G)
  MonoidHom.mk'
    (fun q => (∏ i : Fin s, g i ^ (toAdd q.1 i).val) * q.2.1)
    fun a b => by
      have hpow : ∀ i : Fin s,
          g i ^ (toAdd a.1 i + toAdd b.1 i).val =
            g i ^ (toAdd a.1 i).val * g i ^ (toAdd b.1 i).val := fun i => by
        rw [← pow_add]
        have hM : 0 < M := exponent_pos_of_finite'
        have : NeZero M := ⟨hM.ne'⟩
        rw [ZMod.val_add]
        have hdiv : ((toAdd a.1 i).val + (toAdd b.1 i).val) % M +
            M * (((toAdd a.1 i).val + (toAdd b.1 i).val) / M) =
            (toAdd a.1 i).val + (toAdd b.1 i).val := Nat.mod_add_div _ M
        conv_rhs => rw [← hdiv]
        rw [pow_add, pow_mul, Monoid.pow_exponent_eq_one (g i), one_pow, mul_one]
      have hprod : ∏ i : Fin s, g i ^ (toAdd (a.1 * b.1) i).val =
          (∏ i : Fin s, g i ^ (toAdd a.1 i).val) * ∏ i : Fin s, g i ^ (toAdd b.1 i).val := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => hpow i
      change (∏ i : Fin s, g i ^ (toAdd (a.1 * b.1) i).val) * (a.2.1 * b.2.1) = _
      rw [hprod]; ac_rfl

theorem burnsideCoverHom_surjective {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (r : ℕ) {s : ℕ} (g : Fin s → G ⧸ commutator G)
    (hspan : Submodule.span (ZMod p) (Set.range (fun i => lspaceMk p r (g i))) = ⊤) :
    Function.Surjective (burnsideCoverHom (p := p) r g) := by
  let := commutatorQuotientCommGroup G
  have hp : p.Prime := Fact.out
  have hV : IsPGroup p (G ⧸ commutator G) := hP.to_quotient _
  let M := Monoid.exponent (G ⧸ commutator G)
  have hM_pos : 0 < M := exponent_pos_of_finite'
  have : NeZero M := ⟨hM_pos.ne'⟩
  -- Show `(burnsideCoverHom r g).range = ⊤` via `pgroup_eq_top_of_mod_p`.
  have hrange : (burnsideCoverHom (p := p) r g).range = ⊤ := by
    refine pgroup_eq_top_of_mod_p hV _ fun v => ?_
    have hv_mem : lspaceMk p r v ∈
        Submodule.span (ZMod p) (Set.range (fun i => lspaceMk p r (g i))) := by
      rw [hspan]; trivial
    -- Express `lspaceMk v = ∑ c_i • lspaceMk (g i)`.
    have hex_comb : ∀ x ∈ Submodule.span (ZMod p) (Set.range (fun i => lspaceMk p r (g i))),
        ∃ c : Fin s → ℕ, ∑ i : Fin s, (c i : ZMod p) • lspaceMk p r (g i) = x := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, rfl⟩
        exact ⟨fun j => if j = i then 1 else 0, by simp⟩
      · exact ⟨0, by simp⟩
      · rintro _ _ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        exact ⟨fun i => c₁ i + c₂ i, by simp [add_smul, Finset.sum_add_distrib]⟩
      · rintro a _ _ ⟨c, rfl⟩
        exact ⟨fun i => a.val * c i, by
          rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul, Nat.cast_mul, ZMod.natCast_zmod_val]⟩
    obtain ⟨c, hc⟩ := hex_comb _ hv_mem
    let u : G ⧸ commutator G := ∏ i : Fin s, g i ^ c i
    have hu_mem : u ∈ (burnsideCoverHom (p := p) r g).range := by
      refine ⟨(ofAdd fun i => (c i : ZMod M), 1), ?_⟩
      change (∏ i : Fin s, g i ^ ((c i : ZMod M)).val) * 1 = ∏ i : Fin s, g i ^ c i
      rw [mul_one]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [ZMod.val_natCast]
      have hdiv : c i % M + M * (c i / M) = c i := Nat.mod_add_div _ M
      conv_rhs => rw [← hdiv]
      rw [pow_add, pow_mul, Monoid.pow_exponent_eq_one (g i), one_pow, mul_one]
    have hmk_u : lspaceMk p r u = lspaceMk p r v := by
      rw [← hc]
      change ModPVec.mk p (QuotientGroup.mk' (torsV p G r) (∏ i : Fin s, g i ^ c i)) = _
      rw [map_prod, ModPVec.mk_prod]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_pow, ModPVec.mk_pow, ← Nat.cast_smul_eq_nsmul (ZMod p)]
      rfl
    have hdiff : lspaceMk p r (v * u⁻¹) = 0 := by
      change ModPVec.mk p (QuotientGroup.mk' (torsV p G r) (v * u⁻¹)) = 0
      rw [map_mul, map_inv, ModPVec.mk_mul, ModPVec.mk_inv]
      change lspaceMk p r v + -lspaceMk p r u = 0
      rw [hmk_u, add_neg_cancel]
    obtain ⟨q, hq⟩ := (ModPVec.mk_eq_zero_iff p _).mp hdiff
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (torsV p G r) q
    have htors : v * u⁻¹ * (w ^ p)⁻¹ ∈ torsV p G r :=
      (QuotientGroup.eq_one_iff _).mp (by
        change QuotientGroup.mk' (torsV p G r) (v * u⁻¹ * (w ^ p)⁻¹) = 1
        rw [map_mul, map_inv, map_pow, hq, mul_inv_cancel])
    have htors_mem : v * u⁻¹ * (w ^ p)⁻¹ ∈ (burnsideCoverHom (p := p) r g).range :=
      ⟨(1, ⟨_, htors⟩), by simp [burnsideCoverHom]⟩
    refine ⟨w, (v * u⁻¹ * (w ^ p)⁻¹) * u,
      (burnsideCoverHom (p := p) r g).range.mul_mem htors_mem hu_mem, ?_⟩
    calc w ^ p * (v * u⁻¹ * (w ^ p)⁻¹ * u)
        = v * (u⁻¹ * u) * (w ^ p * (w ^ p)⁻¹) := by ac_rfl
      _ = v := by rw [inv_mul_cancel, mul_inv_cancel, mul_one, mul_one]
  intro v
  have hv : v ∈ (burnsideCoverHom (p := p) r g).range := by rw [hrange]; trivial
  exact hv

/-- Changing a triple `b : Fin 3 → V` by an integer matrix `M` with `¬ p ∣ M.det` preserves the
span of `lspaceMk ∘ b` in `Lspace p G r`. -/
theorem span_lspaceMk_intMatrix {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] (r : ℕ)
    (b : Fin 3 → G ⧸ commutator G) (M : Matrix (Fin 3) (Fin 3) ℤ) (hdet : ¬ (p : ℤ) ∣ M.det) :
    letI := commutatorQuotientCommGroup G
    let g : Fin 3 → G ⧸ commutator G := fun i => ∏ k : Fin 3, b k ^ M k i
    Submodule.span (ZMod p) (Set.range (fun i => lspaceMk p r (g i))) =
      Submodule.span (ZMod p) (Set.range (fun i => lspaceMk p r (b i))) := by
  let := commutatorQuotientCommGroup G
  let g : Fin 3 → G ⧸ commutator G := fun i => ∏ k : Fin 3, b k ^ M k i
  have hmk_g : ∀ i : Fin 3,
      lspaceMk p r (g i) = ∑ k : Fin 3, (M k i : ZMod p) • lspaceMk p r (b k) := fun i => by
    change ModPVec.mk p (QuotientGroup.mk' (torsV p G r) (∏ k : Fin 3, b k ^ M k i)) = _
    rw [map_prod, ModPVec.mk_prod]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zpow, ModPVec.mk_zpow, ← Int.cast_smul_eq_zsmul (ZMod p)]
    rfl
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change lspaceMk p r (g i) ∈ _
    rw [hmk_g i]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hdet_ne : (M.det : ZMod p) ≠ 0 := fun h0 =>
      hdet ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
    have hlin : ∑ i : Fin 3, ((M.det : ZMod p)⁻¹ * (M.adjugate i j : ZMod p)) •
        lspaceMk p r (g i) = lspaceMk p r (b j) := by
      simp_rw [hmk_g, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have hcoeff : ∀ k : Fin 3,
          (∑ i : Fin 3, (M.det : ZMod p)⁻¹ * (M.adjugate i j : ZMod p) * (M k i : ZMod p)) =
            if k = j then 1 else 0 := fun k => by
        have hmul := congrFun (congrFun (Matrix.mul_adjugate M) k) j
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hmul
        have hcast := congrArg (Int.cast : ℤ → ZMod p) hmul
        simp only [Int.cast_sum, Int.cast_mul] at hcast
        have h1 : ∑ i : Fin 3, (M.det : ZMod p)⁻¹ * (M.adjugate i j : ZMod p) * (M k i : ZMod p) =
            (M.det : ZMod p)⁻¹ * ∑ i : Fin 3, (M k i : ZMod p) * (M.adjugate i j : ZMod p) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [h1, hcast]
        split_ifs with hkj
        · simp [mul_one, inv_mul_cancel₀ hdet_ne]
        · simp
      calc ∑ k : Fin 3, ∑ i : Fin 3,
              ((M.det : ZMod p)⁻¹ * (M.adjugate i j : ZMod p) * (M k i : ZMod p)) •
                lspaceMk p r (b k)
          = ∑ k : Fin 3, (∑ i : Fin 3,
              (M.det : ZMod p)⁻¹ * (M.adjugate i j : ZMod p) * (M k i : ZMod p)) •
                lspaceMk p r (b k) :=
              Finset.sum_congr rfl fun k _ => Finset.sum_smul.symm
        _ = ∑ k : Fin 3, (if k = j then (1 : ZMod p) else 0) • lspaceMk p r (b k) :=
              Finset.sum_congr rfl fun k _ => by rw [hcoeff k]
        _ = lspaceMk p r (b j) := by simp
    change lspaceMk p r (b j) ∈ _
    rw [← hlin]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-! ### 4. Elementary-abelian polynomial system density helpers -/

/-- On an elementary abelian `p`-group `U` of cardinality `p^δ`, `ModPVec.mk p` is injective. -/
theorem modPVec_mk_eq_zero_of_pow_p {p : ℕ} [Fact p.Prime] {U : Type*} [CommGroup U]
    (hU : ∀ u : U, u ^ p = 1) (u : U) : ModPVec.mk p u = 0 ↔ u = 1 := by
  rw [ModPVec.mk_eq_zero_iff]
  constructor
  · rintro ⟨v, hv⟩; rw [← hv, hU v]
  · rintro rfl; exact ⟨1, one_pow p⟩

/-- If `val : K → U` (into an elementary abelian `p`-group of size `p^δ`) vanishes at `1` and
every `𝔽_p`-linear functional on `ModPVec p U` has `IsPolyMap p d`, then
`|K| ≤ p ^ (d * δ) * |{k | val k = 1}|`. -/
theorem card_zeros_elem_poly_uniform {p d : ℕ} [Fact p.Prime] {K U : Type*}
    [CommGroup K] [Finite K] [CommGroup U] [Finite U]
    (hK : IsPGroup p K) (hU : ∀ u : U, u ^ p = 1) (δ : ℕ) (hcard : Nat.card U = p ^ δ)
    (val : K → U) (h1 : val 1 = 1)
    (hpoly : ∀ χ : ModPVec p U →ₗ[ZMod p] ZMod p,
      IsPolyMap p d fun k => χ (ModPVec.mk p (val k))) :
    Nat.card K ≤ p ^ (d * δ) * Nat.card {k : K // val k = 1} := by
  have hp : p.Prime := Fact.out
  have hfin : Module.finrank (ZMod p) (ModPVec p U) = δ := by
    have hker : (powMonoidHom p : U →* U).ker = ⊤ :=
      eq_top_iff.mpr fun u _ => MonoidHom.mem_ker.mpr (hU u)
    have hEq : p ^ Module.finrank (ZMod p) (ModPVec p U) = p ^ δ := by
      rw [← ModPVec.card_eq_pow_finrank, ModPVec.card_eq_card_ker, hker,
        Nat.card_congr Subgroup.topEquiv.toEquiv, hcard]
    exact Nat.pow_right_injective hp.two_le hEq
  let b : Module.Basis (Fin δ) (ZMod p) (ModPVec p U) :=
    (Module.finBasis (ZMod p) (ModPVec p U)).reindex (finCongr hfin)
  have hsys := card_zeros_system_ge hK (ι := Fin δ)
    (f := fun j k => b.coord j (ModPVec.mk p (val k))) (k := fun _ => d)
    (fun j => hpoly (b.coord j)) 1 (fun j => by rw [h1, ModPVec.mk_one, map_zero])
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm δ d] at hsys
  refine hsys.trans (Nat.mul_le_mul_left _ (le_of_eq (Nat.card_congr
    (Equiv.subtypeEquivRight fun k => ?_))))
  rw [← modPVec_mk_eq_zero_of_pow_p hU (val k)]
  constructor
  · intro hj
    apply b.repr.injective
    ext j; rw [map_zero, Finsupp.zero_apply]; exact hj j
  · intro h0 j; rw [h0, map_zero]

/-- If `val : K → U` (into an elementary abelian `p`-group of size `p^δ`) vanishes at `1`,
has `IsPolyMap p d_hi` along all functionals, and has `IsPolyMap p d_lo` along every functional
killing a single distinguished element `u₀ : U`, then
`|K| ≤ p ^ (d_hi + d_lo * (δ - 1)) * |{k | val k = 1}|` (and `p ^ (d_lo * δ)` if `u₀ = 1` or
`δ = 0`; uniformly `p ^ (d_lo * δ + (d_hi - d_lo))` when `d_lo ≤ d_hi`). -/
theorem card_zeros_elem_poly_one_distinguished {p d_lo d_hi : ℕ} [Fact p.Prime] {K U : Type*}
    [CommGroup K] [Finite K] [CommGroup U] [Finite U]
    (hK : IsPGroup p K) (hU : ∀ u : U, u ^ p = 1) (δ : ℕ) (hcard : Nat.card U = p ^ δ)
    (hle : d_lo ≤ d_hi) (u₀ : U) (val : K → U) (h1 : val 1 = 1)
    (hhi : ∀ χ : ModPVec p U →ₗ[ZMod p] ZMod p,
      IsPolyMap p d_hi fun k => χ (ModPVec.mk p (val k)))
    (hlo : ∀ χ : ModPVec p U →ₗ[ZMod p] ZMod p, χ (ModPVec.mk p u₀) = 0 →
      IsPolyMap p d_lo fun k => χ (ModPVec.mk p (val k))) :
    Nat.card K ≤ p ^ (d_lo * δ + (d_hi - d_lo)) * Nat.card {k : K // val k = 1} := by
  have hp : p.Prime := Fact.out
  by_cases hu₀ : ModPVec.mk p u₀ = 0
  · refine (card_zeros_elem_poly_uniform hK hU δ hcard val h1 fun χ =>
      hlo χ (by rw [hu₀, map_zero])).trans ?_
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos (by omega))
  · have hfin : Module.finrank (ZMod p) (ModPVec p U) = δ := by
      have hker : (powMonoidHom p : U →* U).ker = ⊤ :=
        eq_top_iff.mpr fun u _ => MonoidHom.mem_ker.mpr (hU u)
      have hEq : p ^ Module.finrank (ZMod p) (ModPVec p U) = p ^ δ := by
        rw [← ModPVec.card_eq_pow_finrank, ModPVec.card_eq_card_ker, hker,
          Nat.card_congr Subgroup.topEquiv.toEquiv, hcard]
      exact Nat.pow_right_injective hp.two_le hEq
    let L₀ : Submodule (ZMod p) (ModPVec p U) := ZMod p ∙ ModPVec.mk p u₀
    obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl L₀
    have hdimL : Module.finrank (ZMod p) L₀ = 1 := finrank_span_singleton hu₀
    have hdimW : Module.finrank (ZMod p) W = δ - 1 := by
      have hadd := Submodule.finrank_add_eq_of_isCompl hcompl
      omega
    have hδ_pos : 1 ≤ δ := by
      have hadd := Submodule.finrank_add_eq_of_isCompl hcompl
      omega
    let πL : ModPVec p U →ₗ[ZMod p] L₀ := Submodule.projectionOnto L₀ W hcompl
    let πW : ModPVec p U →ₗ[ZMod p] W := Submodule.projectionOnto W L₀ hcompl.symm
    let bL : Module.Basis (Fin 1) (ZMod p) L₀ :=
      (Module.finBasis (ZMod p) L₀).reindex (finCongr hdimL)
    let bW : Module.Basis (Fin (δ - 1)) (ZMod p) W :=
      (Module.finBasis (ZMod p) W).reindex (finCongr hdimW)
    let χ₀ : ModPVec p U →ₗ[ZMod p] ZMod p := (bL.coord 0).comp πL
    let χW : Fin (δ - 1) → (ModPVec p U →ₗ[ZMod p] ZMod p) := fun j => (bW.coord j).comp πW
    have hχW_kill : ∀ j, χW j (ModPVec.mk p u₀) = 0 := fun j => by
      change bW.coord j (πW (ModPVec.mk p u₀)) = 0
      have hmem : ModPVec.mk p u₀ ∈ L₀ := Submodule.mem_span_singleton_self _
      have h0 : πW (ModPVec.mk p u₀) = 0 :=
        Submodule.projectionOnto_apply_right hcompl.symm ⟨ModPVec.mk p u₀, hmem⟩
      rw [h0, map_zero]
    let f : Option (Fin (δ - 1)) → K → ZMod p := fun o k =>
      o.elim (χ₀ (ModPVec.mk p (val k))) (fun j => χW j (ModPVec.mk p (val k)))
    let deg : Option (Fin (δ - 1)) → ℕ := fun o => o.elim d_hi (fun _ => d_lo)
    have hsys := card_zeros_system_ge hK (f := f) (k := deg)
      (fun o => by
        cases o with
        | none => exact hhi χ₀
        | some j => exact hlo (χW j) (hχW_kill j))
      1 (fun o => by cases o <;> simp [f, h1, ModPVec.mk_one])
    have hsum : ∑ o : Option (Fin (δ - 1)), deg o = d_lo * δ + (d_hi - d_lo) := by
      rw [Fintype.sum_option]
      simp only [deg, Option.elim_none, Option.elim_some, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      have hsub : (δ - 1) * d_lo + d_lo = d_lo * δ := by
        calc (δ - 1) * d_lo + d_lo = ((δ - 1) + 1) * d_lo := by ring
          _ = δ * d_lo := by rw [Nat.sub_add_cancel hδ_pos]
          _ = d_lo * δ := mul_comm _ _
      omega
    rw [hsum] at hsys
    refine hsys.trans (Nat.mul_le_mul_left _ (le_of_eq (Nat.card_congr
      (Equiv.subtypeEquivRight fun k => ?_))))
    rw [← modPVec_mk_eq_zero_of_pow_p hU (val k)]
    constructor
    · intro hall
      have hL0 : πL (ModPVec.mk p (val k)) = 0 := by
        apply bL.repr.injective; apply Finsupp.ext; intro i; fin_cases i
        rw [map_zero, Finsupp.zero_apply]; exact hall none
      have hW0 : πW (ModPVec.mk p (val k)) = 0 := by
        apply bW.repr.injective; apply Finsupp.ext; intro j
        rw [map_zero, Finsupp.zero_apply]; exact hall (some j)
      have hm : ModPVec.mk p (val k) ∈ L₀ ⊔ W := by rw [hcompl.codisjoint.eq_top]; trivial
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hm
      have ha0 : a = 0 := by
        have h1 : πL (a + b) = ⟨a, ha⟩ := by
          rw [map_add, Submodule.projectionOnto_apply_left hcompl ⟨a, ha⟩,
            Submodule.projectionOnto_apply_right hcompl ⟨b, hb⟩, add_zero]
        rw [hab, hL0] at h1
        exact congrArg Subtype.val h1.symm
      have hb0 : b = 0 := by
        have h1 : πW (a + b) = ⟨b, hb⟩ := by
          rw [map_add, Submodule.projectionOnto_apply_right hcompl.symm ⟨a, ha⟩,
            Submodule.projectionOnto_apply_left hcompl.symm ⟨b, hb⟩, zero_add]
        rw [hab, hW0] at h1
        exact congrArg Subtype.val h1.symm
      rw [← hab, ha0, hb0, add_zero]
    · intro h0 o; cases o <;> simp [f, h0]

/-! ### 5. `s = 3, t = 3, m = 3` closure (§27.3) -/

/-- When `mI = 3` and `tI = 3` (`1 ≤ r`), `W₁ → P` is an isomorphism, so every short element
`u ∈ torsV p G r` is in the radical of `β₁` and hence killed in all three slots of `tripleV`. -/
theorem short_kills_tripleV_of_m3_t3 {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) (hm3 : mI p h3 r = 3) (ht3 : tI p h3 r = 3)
    {u : G ⧸ commutator G} (hu : u ∈ torsV p G r) (v w : G ⧸ commutator G) :
    tripleV h3 u v w = 1 ∧ tripleV h3 v u w = 1 ∧ tripleV h3 v w u = 1 := by
  let := commutatorQuotientCommGroup G
  let := derivedThirdQuotCommGroup h3
  let := thirdLayerCommGroup h3
  let w1ToP : W1Space p h3 →ₗ[ZMod p] Pspace p h3 r :=
    ModPVec.liftLinear (pspaceMkHom p h3 r)
  have hsurj : Function.Surjective w1ToP := fun y => by
    obtain ⟨x, rfl⟩ := ModPVec.mk_surjective p (M := pRW p h3 r) y
    obtain ⟨a, ha⟩ := (powMonoidHom (p ^ r) :
      (commutator G ⧸ derivedThirdLayer G) →* _).rangeRestrict_surjective x
    refine ⟨ModPVec.mk p a, ?_⟩
    change ModPVec.mk p ((powMonoidHom (p ^ r)).rangeRestrict a) = ModPVec.mk p x
    exact congrArg (ModPVec.mk p) ha
  have hw1_ge : 3 ≤ Module.finrank (ZMod p) (W1Space p h3) := by
    have h := LinearMap.finrank_le_finrank_of_surjective hsurj
    change tI p h3 r ≤ Module.finrank (ZMod p) (W1Space p h3) at h
    omega
  have hw1_le : Module.finrank (ZMod p) (W1Space p h3) ≤ 3 :=
    hm3 ▸ finrank_W1Space_le_mI hP h3 hr
  have hw1_eq : Module.finrank (ZMod p) (W1Space p h3) = 3 := le_antisymm hw1_le hw1_ge
  have hinj : Function.Injective w1ToP := by
    have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker w1ToP)
    rw [LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange w1ToP),
      LinearMap.range_eq_top.mpr hsurj, finrank_top] at h1
    have hker0 : Module.finrank (ZMod p) (LinearMap.ker w1ToP) = 0 := by
      change tI p h3 r + _ = _ at h1; omega
    have hbot : LinearMap.ker w1ToP = ⊥ :=
      Submodule.finrank_eq_zero.mp hker0
    exact LinearMap.ker_eq_bot.mp hbot
  have hrad : ∀ x : G ⧸ commutator G,
      beta1Lin (p := p) h3 (ModPVec.mk p u) (ModPVec.mk p x) = 0 := fun x => by
    apply hinj
    rw [map_zero]
    have h1 : w1ToP (beta1Lin (p := p) h3 (ModPVec.mk p u) (ModPVec.mk p x)) =
        betaPlus p h3 r (lspaceMk p r u) (lspaceMk p r x) := rfl
    rw [h1]
    have hu0 : lspaceMk p r u = 0 := by
      change ModPVec.mk p (QuotientGroup.mk' (torsV p G r) u) = 0
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff u).mpr hu, ModPVec.mk_one]
    rw [hu0, map_zero, LinearMap.zero_apply]
  have h1 : tripleV h3 u v w = 1 :=
    tripleV_eq_one_of_beta1Lin_eq_zero h3 eD u v w (hrad v)
  have h2 : tripleV h3 v u w = 1 := by
    refine tripleV_eq_one_of_beta1Lin_eq_zero h3 eD v u w ?_
    have hanti : beta1Lin (p := p) h3 (ModPVec.mk p v) (ModPVec.mk p u) =
        -beta1Lin (p := p) h3 (ModPVec.mk p u) (ModPVec.mk p v) := by
      have h := beta1Lin_self (p := p) h3 (ModPVec.mk p u + ModPVec.mk p v)
      rw [LinearMap.map_add₂, map_add, map_add, beta1Lin_self, beta1Lin_self,
        zero_add, add_zero] at h
      exact eq_neg_of_add_eq_zero_right h
    rw [hanti, hrad v, neg_zero]
  have h3' : tripleV h3 v w u = 1 := by
    have hjac := tripleV_jacobi h3 v w u
    have hwu : tripleV h3 w u v = 1 :=
      tripleV_eq_one_of_beta1Lin_eq_zero h3 eD w u v (by
        have hanti : beta1Lin (p := p) h3 (ModPVec.mk p w) (ModPVec.mk p u) =
            -beta1Lin (p := p) h3 (ModPVec.mk p u) (ModPVec.mk p w) := by
          have h := beta1Lin_self (p := p) h3 (ModPVec.mk p u + ModPVec.mk p w)
          rw [LinearMap.map_add₂, map_add, map_add, beta1Lin_self, beta1Lin_self,
            zero_add, add_zero] at h
          exact eq_neg_of_add_eq_zero_right h
        rw [hanti, hrad w, neg_zero])
    have huv : tripleV h3 u v w = 1 := h1
    rw [hwu, huv, mul_one, mul_one] at hjac
    exact hjac
  exact ⟨h1, h2, h3'⟩

/-- Opposite-wedge cyclic splitting of `YQuot` when `sI = 3, tI = 3`. -/
private theorem s3_t3_m3_splitting {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n)
    (hs3 : sI p G r = 3) (ht3 : tI p h3 r = 3) :
    letI := commutatorQuotientCommGroup G
    letI := ESubCommGroup p h3 r
    let πY : ESub p h3 r →* YQuot h3 hn := QuotientGroup.mk' (DInE p h3 r ⊔ nAInE h3 hn)
    ∃ (e : Fin 3 → G ⧸ commutator G),
      let z0 := πY (pairPowE p h3 eD hr (e 0) (e 1))
      let z1 := πY (pairPowE p h3 eD hr (e 1) (e 2))
      let z2 := πY (pairPowE p h3 eD hr (e 2) (e 0))
      Submodule.span (ZMod p) (Set.range (fun i => lspaceMk p r (e i))) = ⊤ ∧
      Nat.card (YQuot h3 hn) = orderOf z0 * (orderOf z1 * orderOf z2) ∧
      ∃ proj0 : YQuot h3 hn →* Multiplicative (ZMod (orderOf z0)),
        proj0 z1 = 1 ∧ proj0 z2 = 1 ∧ Nat.card proj0.ker = orderOf z1 * orderOf z2 := by
  classical
  have hp : p.Prime := Fact.out
  let := commutatorQuotientCommGroup G
  let := derivedCommGroup h3
  let := thirdLayerCommGroup h3
  let := ESubCommGroup p h3 r
  let V := G ⧸ commutator G
  have hE_pg : IsPGroup p (ESub p h3 r) := (hP.to_subgroup (commutator G)).to_subgroup _
  have hY_pg : IsPGroup p (YQuot h3 hn) := hE_pg.to_quotient _
  let bL : Module.Basis (Fin 3) (ZMod p) (Lspace p G r) :=
    (Module.finBasis (ZMod p) (Lspace p G r)).reindex (finCongr hs3)
  choose b₀ hb₀ using fun i : Fin 3 => lspaceMk_surjective p (G := G) r (bL i)
  let πY : ESub p h3 r →* YQuot h3 hn := QuotientGroup.mk' (DInE p h3 r ⊔ nAInE h3 hn)
  let BY : V →* V →* YQuot h3 hn :=
    (MonoidHom.compHom πY).comp (pairPowE p h3 eD hr)
  have hBY_self : ∀ v : V, BY v v = 1 := fun v => by
    change πY (pairPowE p h3 eD hr v v) = 1; rw [pairPowE_self, map_one]
  have hgenY : Subgroup.closure
      ({BY (b₀ 1) (b₀ 2), BY (b₀ 2) (b₀ 0), BY (b₀ 0) (b₀ 1)} : Set (YQuot h3 hn)) = ⊤ := by
    let S := Subgroup.closure
      ({BY (b₀ 1) (b₀ 2), BY (b₀ 2) (b₀ 0), BY (b₀ 0) (b₀ 1)} : Set (YQuot h3 hn))
    refine pgroup_eq_top_of_mod_p hY_pg S fun y => ?_
    obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective _ y
    have hsp := betaPlus_span_eq_top p h3 r
    let P0 : Submodule (ZMod p) (Pspace p h3 r) :=
      Submodule.span (ZMod p) ({betaPlus p h3 r (bL 1) (bL 2),
        betaPlus p h3 r (bL 2) (bL 0), betaPlus p h3 r (bL 0) (bL 1)} : Set (Pspace p h3 r))
    have hmemP : ModPVec.mk p (ESubToPRW p h3 r e) ∈ P0 := by
      have htop : P0 = ⊤ := by
        rw [eq_top_iff, ← hsp, Submodule.span_le]
        rintro _ ⟨x, z, rfl⟩
        change betaPlus p h3 r x z ∈ P0
        rw [← bL.sum_repr x, map_sum, LinearMap.sum_apply]
        refine P0.sum_mem fun i _ => ?_
        rw [map_smul, LinearMap.smul_apply, ← bL.sum_repr z, map_sum]
        refine P0.smul_mem _ (P0.sum_mem fun j _ => ?_)
        rw [map_smul]
        refine P0.smul_mem _ ?_
        have hanti : ∀ u₁ u₂, betaPlus p h3 r u₂ u₁ = -betaPlus p h3 r u₁ u₂ := fun u₁ u₂ => by
          have h := betaPlus_self p h3 r (u₁ + u₂)
          rw [LinearMap.map_add₂, map_add, map_add, betaPlus_self, betaPlus_self,
            zero_add, add_zero] at h
          exact eq_neg_of_add_eq_zero_right h
        fin_cases i <;> fin_cases j
        · rw [betaPlus_self]; exact P0.zero_mem
        · exact Submodule.subset_span (Or.inr (Or.inr rfl))
        · rw [hanti]; exact P0.neg_mem (Submodule.subset_span (Or.inr (Or.inl rfl)))
        · rw [hanti]; exact P0.neg_mem (Submodule.subset_span (Or.inr (Or.inr rfl)))
        · rw [betaPlus_self]; exact P0.zero_mem
        · exact Submodule.subset_span (Or.inl rfl)
        · exact Submodule.subset_span (Or.inr (Or.inl rfl))
        · rw [hanti]; exact P0.neg_mem (Submodule.subset_span (Or.inl rfl))
        · rw [betaPlus_self]; exact P0.zero_mem
      rw [htop]; trivial
    have hex : ∀ x ∈ P0,
        ∃ s : ESub p h3 r, πY s ∈ S ∧ ModPVec.mk p (ESubToPRW p h3 r s) = x := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ (rfl | rfl | rfl)
        · refine ⟨pairPowE p h3 eD hr (b₀ 1) (b₀ 2),
            Subgroup.subset_closure (Or.inl rfl), ?_⟩
          change EspaceToPspace p h3 r (espaceMk p h3 r (pairPowE p h3 eD hr (b₀ 1) (b₀ 2))) = _
          rw [EspaceToPspace_pairPowE, hb₀ 1, hb₀ 2]
        · refine ⟨pairPowE p h3 eD hr (b₀ 2) (b₀ 0),
            Subgroup.subset_closure (Or.inr (Or.inl rfl)), ?_⟩
          change EspaceToPspace p h3 r (espaceMk p h3 r (pairPowE p h3 eD hr (b₀ 2) (b₀ 0))) = _
          rw [EspaceToPspace_pairPowE, hb₀ 2, hb₀ 0]
        · refine ⟨pairPowE p h3 eD hr (b₀ 0) (b₀ 1),
            Subgroup.subset_closure (Or.inr (Or.inr rfl)), ?_⟩
          change EspaceToPspace p h3 r (espaceMk p h3 r (pairPowE p h3 eD hr (b₀ 0) (b₀ 1))) = _
          rw [EspaceToPspace_pairPowE, hb₀ 0, hb₀ 1]
      · exact ⟨1, S.one_mem, by rw [map_one, ModPVec.mk_one]⟩
      · rintro _ _ _ _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, rfl⟩
        exact ⟨s₁ * s₂, by rw [map_mul]; exact S.mul_mem hs₁ hs₂, by rw [map_mul, ModPVec.mk_mul]⟩
      · rintro c _ _ ⟨s, hs, rfl⟩
        refine ⟨s ^ c.val, by rw [map_pow]; exact S.pow_mem hs c.val, ?_⟩
        rw [map_pow, ModPVec.mk_pow, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
    obtain ⟨s, hsS, hsP⟩ := hex _ hmemP
    have hdiff : ModPVec.mk p (ESubToPRW p h3 r (e * s⁻¹)) = 0 := by
      rw [map_mul, map_inv, ModPVec.mk_mul, ModPVec.mk_inv, hsP, add_neg_cancel]
    obtain ⟨w', hw'⟩ := (ModPVec.mk_eq_zero_iff p _).mp hdiff
    obtain ⟨e', he'⟩ := ESubToPRW_surjective p h3 r w'
    have hd : e * s⁻¹ * (e' ^ p)⁻¹ ∈ DInE p h3 r := by
      rw [← ker_ESubToPRW p h3 r, MonoidHom.mem_ker, map_mul, map_inv, map_pow, he', hw',
        mul_inv_cancel]
    refine ⟨πY e', πY s, hsS, ?_⟩
    rw [← map_pow πY, ← map_mul πY]
    have h1 : πY (e * s⁻¹ * (e' ^ p)⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_left hd)
    have h2 : e' ^ p * s * (e * s⁻¹ * (e' ^ p)⁻¹) = e := by
      calc e' ^ p * s * (e * s⁻¹ * (e' ^ p)⁻¹)
          = e * (s * s⁻¹) * (e' ^ p * (e' ^ p)⁻¹) := by ac_rfl
        _ = e := by rw [mul_inv_cancel, mul_inv_cancel, mul_one, mul_one]
    change πY (e' ^ p * s) = πY e
    conv_rhs => rw [← h2, map_mul πY, h1, mul_one]
  have hY3 : Nat.card (powMonoidHom p : YQuot h3 hn →* YQuot h3 hn).ker = p ^ 3 :=
    ht3 ▸ card_YQuot_pTors h3 hn
  obtain ⟨M, hMdet, hsplitY⟩ :=
    exists_opposite_wedge_splitting_dim3 hY_pg hY3 BY hBY_self b₀ hgenY
  let graw : Fin 3 → V := fun i => ∏ k : Fin 3, b₀ k ^ M k i
  let e : Fin 3 → V := ![graw 1, graw 2, graw 0]
  let z : Fin 3 → YQuot h3 hn := ![BY (e 0) (e 1), BY (e 1) (e 2), BY (e 2) (e 0)]
  have hsplitZ : ∀ y : YQuot h3 hn,
      ∃! c : (i : Fin 3) → ZMod (orderOf (z i)), ∏ i : Fin 3, z i ^ (c i).val = y := hsplitY
  have he_span : Submodule.span (ZMod p) (Set.range (fun i => lspaceMk p r (e i))) = ⊤ := by
    have h1 : Set.range (fun i : Fin 3 => lspaceMk p r (e i)) =
        Set.range (fun i : Fin 3 => lspaceMk p r (graw i)) := by
      ext x; constructor
      · rintro ⟨i, rfl⟩; fin_cases i
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨0, rfl⟩
      · rintro ⟨i, rfl⟩; fin_cases i
        · exact ⟨2, rfl⟩
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rw [h1, span_lspaceMk_intMatrix r b₀ M hMdet]
    have h2 : Set.range (fun i : Fin 3 => lspaceMk p r (b₀ i)) = Set.range bL := by
      ext x; simp [hb₀]
    rw [h2, bL.span_eq]
  have hcardY_prod : Nat.card (YQuot h3 hn) =
      orderOf (z 0) * (orderOf (z 1) * orderOf (z 2)) := by
    have hnz : ∀ i : Fin 3, NeZero (orderOf (z i)) := fun i => ⟨(orderOf_pos _).ne'⟩
    let equiv : ((i : Fin 3) → ZMod (orderOf (z i))) ≃ YQuot h3 hn :=
      Equiv.ofBijective (fun c => ∏ i : Fin 3, z i ^ (c i).val)
        ⟨fun c₁ c₂ h => by
          have hu := (hsplitZ (∏ i, z i ^ (c₁ i).val)).choose_spec.2
          exact (hu c₁ rfl).trans (hu c₂ h.symm).symm,
         fun y => ⟨(hsplitZ y).choose, (hsplitZ y).choose_spec.1⟩⟩
    rw [← Nat.card_congr equiv, Nat.card_pi, Fin.prod_univ_three]
    simp only [Nat.card_zmod, mul_assoc]
  have hnz0 : NeZero (orderOf (z 0)) := ⟨(orderOf_pos _).ne'⟩
  have hnz1 : NeZero (orderOf (z 1)) := ⟨(orderOf_pos _).ne'⟩
  have hnz2 : NeZero (orderOf (z 2)) := ⟨(orderOf_pos _).ne'⟩
  let proj0 : YQuot h3 hn →* Multiplicative (ZMod (orderOf (z 0))) :=
    MonoidHom.mk' (fun y => ofAdd ((hsplitZ y).choose 0)) fun y₁ y₂ => by
      let c₁ := (hsplitZ y₁).choose
      let c₂ := (hsplitZ y₂).choose
      let csum : (i : Fin 3) → ZMod (orderOf (z i)) := fun i => c₁ i + c₂ i
      have hprod : ∏ i : Fin 3, z i ^ (csum i).val = y₁ * y₂ := by
        rw [← (hsplitZ y₁).choose_spec.1, ← (hsplitZ y₂).choose_spec.1,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        have : NeZero (orderOf (z i)) := ⟨(orderOf_pos _).ne'⟩
        rw [← pow_add, ZMod.val_add]
        exact pow_mod_orderOf (z i) _
      have heq := (hsplitZ (y₁ * y₂)).choose_spec.2 csum hprod
      have h0 := congrFun heq 0
      change ofAdd ((hsplitZ (y₁ * y₂)).choose 0) = ofAdd (c₁ 0) * ofAdd (c₂ 0)
      rw [← h0, ← ofAdd_add]
  have hproj0_z1 : proj0 (z 1) = 1 := by
    let c : (i : Fin 3) → ZMod (orderOf (z i)) := fun i =>
      match i with | 0 => 0 | 1 => 1 | 2 => 0
    have h1lt : 1 < orderOf (z 1) := by
      by_contra hle; push Not at hle
      have h1 : orderOf (z 1) = 1 := le_antisymm hle (orderOf_pos _)
      have htriv : z 1 = 1 := orderOf_eq_one_iff.mp h1
      have hcard_lt : Nat.card (powMonoidHom p : YQuot h3 hn →* YQuot h3 hn).ker ≤
          p ^ 2 := by
        let P0 := Multiplicative (ZMod (orderOf (z 0)))
        let P2 := Multiplicative (ZMod (orderOf (z 2)))
        have hsurj2 : Function.Surjective (fun p' : P0 × P2 =>
              z 0 ^ (toAdd p'.1).val * z 2 ^ (toAdd p'.2).val) := fun y => by
          refine ⟨(ofAdd ((hsplitZ y).choose 0), ofAdd ((hsplitZ y).choose 2)), ?_⟩
          have hy : ∏ i : Fin 3, z i ^ ((hsplitZ y).choose i).val = y := (hsplitZ y).choose_spec.1
          have h1p : z 1 ^ ((hsplitZ y).choose 1).val = 1 := by
            generalize ((hsplitZ y).choose 1).val = k; rw [htriv, one_pow]
          rw [Fin.prod_univ_three, h1p, mul_one] at hy
          exact hy
        let e2 : P0 × P2 ≃* YQuot h3 hn :=
          MulEquiv.ofBijective
            (MonoidHom.mk' (fun q : P0 × P2 =>
                  z 0 ^ (toAdd q.1).val * z 2 ^ (toAdd q.2).val) fun a b => by
              have h0 : z 0 ^ (toAdd a.1 + toAdd b.1).val =
                  z 0 ^ (toAdd a.1).val * z 0 ^ (toAdd b.1).val := by
                rw [← pow_add, ZMod.val_add]; exact pow_mod_orderOf _ _
              have h2 : z 2 ^ (toAdd a.2 + toAdd b.2).val =
                  z 2 ^ (toAdd a.2).val * z 2 ^ (toAdd b.2).val := by
                rw [← pow_add, ZMod.val_add]; exact pow_mod_orderOf _ _
              change z 0 ^ (toAdd a.1 + toAdd b.1).val * z 2 ^ (toAdd a.2 + toAdd b.2).val = _
              rw [h0, h2]; ac_rfl)
            ⟨fun a b hab => by
              change z 0 ^ (toAdd a.1).val * z 2 ^ (toAdd a.2).val =
                z 0 ^ (toAdd b.1).val * z 2 ^ (toAdd b.2).val at hab
              let ca : (i : Fin 3) → ZMod (orderOf (z i)) := fun i =>
                match i with | 0 => toAdd a.1 | 1 => 0 | 2 => toAdd a.2
              let cb : (i : Fin 3) → ZMod (orderOf (z i)) := fun i =>
                match i with | 0 => toAdd b.1 | 1 => 0 | 2 => toAdd b.2
              have hpa : ∏ i : Fin 3, z i ^ (ca i).val =
                  z 0 ^ (toAdd a.1).val * z 2 ^ (toAdd a.2).val := by
                rw [Fin.prod_univ_three]; simp [ca, ZMod.val_zero, pow_zero, mul_one]
              have hpb : ∏ i : Fin 3, z i ^ (cb i).val =
                  z 0 ^ (toAdd a.1).val * z 2 ^ (toAdd a.2).val := by
                rw [hab, Fin.prod_univ_three]; simp [cb, ZMod.val_zero, pow_zero, mul_one]
              have hu := (hsplitZ (z 0 ^ (toAdd a.1).val * z 2 ^ (toAdd a.2).val)).choose_spec.2
              have heq : ca = cb := (hu ca hpa).trans (hu cb hpb).symm
              exact Prod.ext (toAdd.injective (congrFun heq 0))
                (toAdd.injective (congrFun heq 2)), hsurj2⟩
        have heq_k : Nat.card (powMonoidHom p : YQuot h3 hn →* YQuot h3 hn).ker =
            Nat.card (powMonoidHom p : P0 →* P0).ker *
            Nat.card (powMonoidHom p : P2 →* P2).ker := by
          rw [← Nat.card_prod]
          refine (Nat.card_congr
            ({ toFun := fun x => ⟨e2.symm x.1, MonoidHom.mem_ker.mpr (by
                have hx : x.1 ^ p = 1 := MonoidHom.mem_ker.mp x.2
                change e2.symm x.1 ^ p = 1; rw [← map_pow, hx, map_one])⟩
               invFun := fun y => ⟨e2 y.1, MonoidHom.mem_ker.mpr (by
                have hy : y.1 ^ p = 1 := MonoidHom.mem_ker.mp y.2
                change e2 y.1 ^ p = 1; rw [← map_pow, hy, map_one])⟩
               left_inv := fun x => Subtype.ext (e2.apply_symm_apply x.1)
               right_inv := fun y => Subtype.ext (e2.symm_apply_apply y.1) } :
              (powMonoidHom p : YQuot h3 hn →* YQuot h3 hn).ker ≃
                (powMonoidHom p : P0 × P2 →* P0 × P2).ker)).trans ?_
          exact Nat.card_congr
            { toFun := fun x =>
                (⟨x.1.1, MonoidHom.mem_ker.mpr (congrArg Prod.fst (MonoidHom.mem_ker.mp x.2))⟩,
                 ⟨x.1.2, MonoidHom.mem_ker.mpr (congrArg Prod.snd (MonoidHom.mem_ker.mp x.2))⟩)
              invFun := fun y => ⟨(y.1.1, y.2.1), MonoidHom.mem_ker.mpr
                (Prod.ext (MonoidHom.mem_ker.mp y.1.2) (MonoidHom.mem_ker.mp y.2.2))⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [heq_k, sq]
        exact Nat.mul_le_mul (card_pTors_zmod_le _ (orderOf_pos _))
          (card_pTors_zmod_le _ (orderOf_pos _))
      rw [hY3] at hcard_lt
      have := (Nat.pow_le_pow_iff_right hp.one_lt).mp hcard_lt
      omega
    have : Fact (1 < orderOf (z 1)) := ⟨h1lt⟩
    have hc : ∏ i : Fin 3, z i ^ (c i).val = z 1 := by
      simp [c, Fin.prod_univ_three, ZMod.val_one]
    have heq := (hsplitZ (z 1)).choose_spec.2 c hc
    have h0 := congrFun heq 0
    change ofAdd ((hsplitZ (z 1)).choose 0) = 1
    rw [← h0]; rfl
  have hproj0_z2 : proj0 (z 2) = 1 := by
    let c : (i : Fin 3) → ZMod (orderOf (z i)) := fun i =>
      match i with | 0 => 0 | 1 => 0 | 2 => 1
    have h1lt : 1 < orderOf (z 2) := by
      by_contra hle; push Not at hle
      have h1 : orderOf (z 2) = 1 := le_antisymm hle (orderOf_pos _)
      have htriv : z 2 = 1 := orderOf_eq_one_iff.mp h1
      have hcard_lt : Nat.card (powMonoidHom p : YQuot h3 hn →* YQuot h3 hn).ker ≤
          p ^ 2 := by
        let P0 := Multiplicative (ZMod (orderOf (z 0)))
        let P1 := Multiplicative (ZMod (orderOf (z 1)))
        let e2 : P0 × P1 ≃* YQuot h3 hn :=
          MulEquiv.ofBijective
            (MonoidHom.mk' (fun q : P0 × P1 =>
                  z 0 ^ (toAdd q.1).val * z 1 ^ (toAdd q.2).val) fun a b => by
              have h0 : z 0 ^ (toAdd a.1 + toAdd b.1).val =
                  z 0 ^ (toAdd a.1).val * z 0 ^ (toAdd b.1).val := by
                rw [← pow_add, ZMod.val_add]; exact pow_mod_orderOf _ _
              have h2 : z 1 ^ (toAdd a.2 + toAdd b.2).val =
                  z 1 ^ (toAdd a.2).val * z 1 ^ (toAdd b.2).val := by
                rw [← pow_add, ZMod.val_add]; exact pow_mod_orderOf _ _
              change z 0 ^ (toAdd a.1 + toAdd b.1).val * z 1 ^ (toAdd a.2 + toAdd b.2).val = _
              rw [h0, h2]; ac_rfl)
            ⟨fun a b hab => by
              change z 0 ^ (toAdd a.1).val * z 1 ^ (toAdd a.2).val =
                z 0 ^ (toAdd b.1).val * z 1 ^ (toAdd b.2).val at hab
              let ca : (i : Fin 3) → ZMod (orderOf (z i)) := fun i =>
                match i with | 0 => toAdd a.1 | 1 => toAdd a.2 | 2 => 0
              let cb : (i : Fin 3) → ZMod (orderOf (z i)) := fun i =>
                match i with | 0 => toAdd b.1 | 1 => toAdd b.2 | 2 => 0
              have hpa : ∏ i : Fin 3, z i ^ (ca i).val =
                  z 0 ^ (toAdd a.1).val * z 1 ^ (toAdd a.2).val := by
                rw [Fin.prod_univ_three]; simp [ca, ZMod.val_zero, pow_zero, mul_one]
              have hpb : ∏ i : Fin 3, z i ^ (cb i).val =
                  z 0 ^ (toAdd a.1).val * z 1 ^ (toAdd a.2).val := by
                rw [hab, Fin.prod_univ_three]; simp [cb, ZMod.val_zero, pow_zero, mul_one]
              have hu := (hsplitZ (z 0 ^ (toAdd a.1).val * z 1 ^ (toAdd a.2).val)).choose_spec.2
              have heq : ca = cb := (hu ca hpa).trans (hu cb hpb).symm
              exact Prod.ext (toAdd.injective (congrFun heq 0))
                (toAdd.injective (congrFun heq 1)),
             fun y => ⟨(ofAdd ((hsplitZ y).choose 0), ofAdd ((hsplitZ y).choose 1)), by
              have hy : ∏ i : Fin 3, z i ^ ((hsplitZ y).choose i).val = y :=
                (hsplitZ y).choose_spec.1
              have h2p : z 2 ^ ((hsplitZ y).choose 2).val = 1 := by
                generalize ((hsplitZ y).choose 2).val = k; rw [htriv, one_pow]
              rw [Fin.prod_univ_three, h2p, mul_one] at hy
              exact hy⟩⟩
        have heq_k : Nat.card (powMonoidHom p : YQuot h3 hn →* YQuot h3 hn).ker =
            Nat.card (powMonoidHom p : P0 →* P0).ker *
            Nat.card (powMonoidHom p : P1 →* P1).ker := by
          rw [← Nat.card_prod]
          refine (Nat.card_congr
            ({ toFun := fun x => ⟨e2.symm x.1, MonoidHom.mem_ker.mpr (by
                have hx : x.1 ^ p = 1 := MonoidHom.mem_ker.mp x.2
                change e2.symm x.1 ^ p = 1; rw [← map_pow, hx, map_one])⟩
               invFun := fun y => ⟨e2 y.1, MonoidHom.mem_ker.mpr (by
                have hy : y.1 ^ p = 1 := MonoidHom.mem_ker.mp y.2
                change e2 y.1 ^ p = 1; rw [← map_pow, hy, map_one])⟩
               left_inv := fun x => Subtype.ext (e2.apply_symm_apply x.1)
               right_inv := fun y => Subtype.ext (e2.symm_apply_apply y.1) } :
              (powMonoidHom p : YQuot h3 hn →* YQuot h3 hn).ker ≃
                (powMonoidHom p : P0 × P1 →* P0 × P1).ker)).trans ?_
          exact Nat.card_congr
            { toFun := fun x =>
                (⟨x.1.1, MonoidHom.mem_ker.mpr (congrArg Prod.fst (MonoidHom.mem_ker.mp x.2))⟩,
                 ⟨x.1.2, MonoidHom.mem_ker.mpr (congrArg Prod.snd (MonoidHom.mem_ker.mp x.2))⟩)
              invFun := fun y => ⟨(y.1.1, y.2.1), MonoidHom.mem_ker.mpr
                (Prod.ext (MonoidHom.mem_ker.mp y.1.2) (MonoidHom.mem_ker.mp y.2.2))⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [heq_k, sq]
        exact Nat.mul_le_mul (card_pTors_zmod_le _ (orderOf_pos _))
          (card_pTors_zmod_le _ (orderOf_pos _))
      rw [hY3] at hcard_lt
      have := (Nat.pow_le_pow_iff_right hp.one_lt).mp hcard_lt
      omega
    have : Fact (1 < orderOf (z 2)) := ⟨h1lt⟩
    have hc : ∏ i : Fin 3, z i ^ (c i).val = z 2 := by
      simp [c, Fin.prod_univ_three, ZMod.val_one]
    have heq := (hsplitZ (z 2)).choose_spec.2 c hc
    have h0 := congrFun heq 0
    change ofAdd ((hsplitZ (z 2)).choose 0) = 1
    rw [← h0]; rfl
  have hcard_ker_proj0 : Nat.card proj0.ker = orderOf (z 1) * orderOf (z 2) := by
    have hsurj0 : Function.Surjective proj0 := fun a => by
      refine ⟨z 0 ^ (toAdd a).val, ?_⟩
      let c : (i : Fin 3) → ZMod (orderOf (z i)) := fun i =>
        match i with | 0 => toAdd a | 1 => 0 | 2 => 0
      have hc : ∏ i : Fin 3, z i ^ (c i).val = z 0 ^ (toAdd a).val := by
        simp [c, Fin.prod_univ_three]
      have heq := (hsplitZ (z 0 ^ (toAdd a).val)).choose_spec.2 c hc
      have h0 := congrFun heq 0
      change ofAdd ((hsplitZ _).choose 0) = a
      rw [← h0]; exact ofAdd_toAdd a
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup proj0.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective proj0 hsurj0).toEquiv,
      Nat.card_congr toAdd, Nat.card_zmod, hcardY_prod] at h1
    exact Nat.eq_of_mul_eq_mul_left (orderOf_pos _) h1.symm
  exact ⟨e, he_span, hcardY_prod, proj0, hproj0_z1, hproj0_z2, hcard_ker_proj0⟩

private noncomputable def rowVecHom {G : Type*} [Group G] [Finite G] (mW : ℕ)
    (g : G ⧸ commutator G) :
    letI := commutatorQuotientCommGroup G
    Multiplicative (Fin mW → ZMod (Monoid.exponent (G ⧸ commutator G))) →*
      (Fin mW → G ⧸ commutator G) :=
  letI := commutatorQuotientCommGroup G
  let MV := Monoid.exponent (G ⧸ commutator G)
  MonoidHom.mk' (fun c j => g ^ (toAdd c j).val) fun c₁ c₂ => funext fun j => by
    have hMV_pos : 0 < MV := exponent_pos_of_finite'
    have : NeZero MV := ⟨hMV_pos.ne'⟩
    change g ^ (toAdd c₁ j + toAdd c₂ j).val = g ^ (toAdd c₁ j).val * g ^ (toAdd c₂ j).val
    rw [← pow_add, ZMod.val_add]
    have hdiv : ((toAdd c₁ j).val + (toAdd c₂ j).val) % MV +
        MV * (((toAdd c₁ j).val + (toAdd c₂ j).val) / MV) =
        (toAdd c₁ j).val + (toAdd c₂ j).val := Nat.mod_add_div _ MV
    conv_rhs => rw [← hdiv]
    rw [pow_add, pow_mul, Monoid.pow_exponent_eq_one g, one_pow, mul_one]

private theorem rowVecHom_apply {G : Type*} [Group G] [Finite G] (mW : ℕ)
    (g : G ⧸ commutator G)
    (c : Multiplicative (Fin mW → ZMod (Monoid.exponent (G ⧸ commutator G)))) (j : Fin mW) :
    letI := commutatorQuotientCommGroup G
    rowVecHom mW g c j = g ^ (toAdd c j).val := rfl

private def shortVecHom (p : ℕ) {G : Type*} [Group G] (r mW : ℕ) :
    letI := commutatorQuotientCommGroup G
    (Fin mW → torsV p G r) →* (Fin mW → G ⧸ commutator G) :=
  letI := commutatorQuotientCommGroup G
  MonoidHom.mk' (fun sh j => (sh j).1) fun _ _ => rfl

/-- Polynomial-degree lemma for Step 2 of `s = 3, t = 3, m = 3`: every mod-`p` character of
`DPrime` composed with `val2` has degree at most `2` on `K2`. -/
private theorem s3_t3_m3_step2_poly {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} (hq : 2 * q ≤ mW) (W : WordForm mW)
    {r : ℕ} (hr : 1 ≤ r) (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (f : Fin q → ℤ) (e2 : G ⧸ commutator G)
    (v01 : Fin mW → G ⧸ commutator G)
    (Hx : Subgroup (Hab p G r))
    (K2 : Subgroup (Hx × Multiplicative (Fin mW → ZMod (Monoid.exponent (G ⧸ commutator G))) ×
      (Fin mW → torsV p G r)))
    (A2E : letI := ESubCommGroup p h3 r
      (Hx × Multiplicative (Fin mW → ZMod (Monoid.exponent (G ⧸ commutator G))) ×
        (Fin mW → torsV p G r)) →* ESub p h3 r)
    (hA2_mem : letI := ESubCommGroup p h3 r
      ∀ w : K2, QuotientGroup.mk' (nAInE h3 hpr1_n) (A2E w.1) ∈ DPrime h3 hpr1_n)
    (hpair_sh_L : letI := commutatorQuotientCommGroup G
      letI := ESubCommGroup p h3 r
      ∀ (sh : Fin mW → torsV p G r) (v : Fin mW → G ⧸ commutator G),
      pairPart hq (pairPowE p h3 eD hr) f (shortVecHom p r mW sh) v ∈ DInE p h3 r)
    (hpair_sh_R : letI := commutatorQuotientCommGroup G
      letI := ESubCommGroup p h3 r
      ∀ (v : Fin mW → G ⧸ commutator G) (sh : Fin mW → torsV p G r),
      pairPart hq (pairPowE p h3 eD hr) f v (shortVecHom p r mW sh) ∈ DInE p h3 r)
    (hlin_DInE : letI := commutatorQuotientCommGroup G
      letI := ESubCommGroup p h3 r
      letI := commutatorQuotientCommGroup (HSub p G r)
      ∀ (x : Hab p G r) (v : Fin mW → G ⧸ commutator G),
      linPart (bracketHabE h3 eD hr) W.b x v ∈ DInE p h3 r)
    (val2 : K2 → DPrime h3 hpr1_n)
    (hval2_eq : letI := commutatorQuotientCommGroup G
      letI := ESubCommGroup p h3 r
      letI := commutatorQuotientCommGroup (HSub p G r)
      let πNA : ESub p h3 r →* EModNA h3 hpr1_n := QuotientGroup.mk' (nAInE h3 hpr1_n)
      ∀ w : K2, (val2 w).1 =
        πNA (A2E w.1) *
        πNA (linPart (bracketHabE h3 eD hr) W.b w.1.1.1
          (v01 * rowVecHom mW e2 w.1.2.1 * shortVecHom p r mW w.1.2.2)) *
        πNA (pairPart hq (pairPowE p h3 eD hr) f (v01 * rowVecHom mW e2 w.1.2.1)
          (shortVecHom p r mW w.1.2.2)) *
        πNA (pairPart hq (pairPowE p h3 eD hr) f (shortVecHom p r mW w.1.2.2)
          (v01 * rowVecHom mW e2 w.1.2.1 * shortVecHom p r mW w.1.2.2)) *
        πNA ((cubicTailDInE p h3 r (fun a b c => W.c (a.succ, b.succ, c.succ))
          (v01 * rowVecHom mW e2 w.1.2.1) (v01 * rowVecHom mW e2 w.1.2.1)
          (v01 * rowVecHom mW e2 w.1.2.1) : DInE p h3 r) : ESub p h3 r) *
        (πNA ((cubicTailDInE p h3 r (fun a b c => W.c (a.succ, b.succ, c.succ))
          v01 v01 v01 : DInE p h3 r) : ESub p h3 r))⁻¹)
    (χ : letI := ESubCommGroup p h3 r
      ModPVec p (DPrime h3 hpr1_n) →ₗ[ZMod p] ZMod p) :
    letI := commutatorQuotientCommGroup G
    letI := ESubCommGroup p h3 r
    letI := commutatorQuotientCommGroup (HSub p G r)
    IsPolyMap p 2 fun w : K2 => χ (ModPVec.mk p (val2 w)) := by
  classical
  let := commutatorQuotientCommGroup G
  let := ESubCommGroup p h3 r
  let := thirdLayerCommGroup h3
  let := commutatorQuotientCommGroup (HSub p G r)
  let V := G ⧸ commutator G
  let Short := Fin mW → torsV p G r
  let shortVec : Short →* (Fin mW → V) := shortVecHom p r mW
  let πNA : ESub p h3 r →* EModNA h3 hpr1_n := QuotientGroup.mk' (nAInE h3 hpr1_n)
  let toD' : DInE p h3 r →* DPrime h3 hpr1_n :=
    MonoidHom.mk' (fun d => ⟨πNA d.1, ⟨d.1, d.2, rfl⟩⟩) fun a b =>
      Subtype.ext (map_mul πNA a.1 b.1)
  let χD' : DPrime h3 hpr1_n →* Multiplicative (ZMod p) :=
    MonoidHom.mk' (fun d => ofAdd (χ (ModPVec.mk p d))) fun a b => by
      rw [ModPVec.mk_mul, map_add, ofAdd_add]
  let χDInE : DInE p h3 r →* Multiplicative (ZMod p) := χD'.comp toD'
  let homA2 : K2 →* DPrime h3 hpr1_n :=
    MonoidHom.mk' (fun w => ⟨πNA (A2E w.1), hA2_mem w⟩) fun a b => Subtype.ext (by
      change πNA (A2E (a.1 * b.1)) = πNA (A2E a.1) * πNA (A2E b.1)
      rw [map_mul A2E, map_mul πNA])
  have hpA2 : IsPolyMap p 2 fun w : K2 => toAdd (χD' (homA2 w)) :=
    (IsPolyMap.hom (χD'.comp homA2)).mono (by norm_num)
  let linD : Hab p G r →* (Fin mW → V) →* Multiplicative (ZMod p) :=
    MonoidHom.mk' (fun x => MonoidHom.mk' (fun v =>
      χDInE ⟨linPart (bracketHabE h3 eD hr) W.b x v, hlin_DInE x v⟩)
      fun v₁ v₂ => by
        rw [← map_mul χDInE]; congr 1; apply Subtype.ext; exact map_mul _ v₁ v₂)
      fun x₁ x₂ => MonoidHom.ext fun v => by
        change χDInE _ = χDInE _ * χDInE _
        rw [← map_mul χDInE]; congr 1; apply Subtype.ext
        exact DFunLike.congr_fun (map_mul (linPart (bracketHabE h3 eD hr) W.b) x₁ x₂) v
  let projX : K2 →* Hab p G r := Hx.subtype.comp ((MonoidHom.fst _ _).comp K2.subtype)
  let projV2 : K2 →* (Fin mW → V) :=
    (rowVecHom mW e2).comp ((MonoidHom.fst _ _).comp ((MonoidHom.snd _ _).comp K2.subtype))
  let projSh : K2 →* Short :=
    (MonoidHom.snd _ _).comp ((MonoidHom.snd _ _).comp K2.subtype)
  let projShV : K2 →* (Fin mW → V) := shortVec.comp projSh
  have hpLin : IsPolyMap p 2 fun w : K2 =>
      toAdd (linD (projX w) (v01 * (projV2 * projShV) w)) := by
    simpa only [one_mul] using IsPolyMap.bilin_affine linD 1 v01 projX (projV2 * projShV)
  let pairRD : (Fin mW → V) →* Short →* Multiplicative (ZMod p) :=
    MonoidHom.mk' (fun v => MonoidHom.mk' (fun sh =>
      χDInE ⟨pairPart hq (pairPowE p h3 eD hr) f v (shortVec sh), hpair_sh_R v sh⟩)
      fun s₁ s₂ => by
        rw [← map_mul χDInE]; congr 1; apply Subtype.ext
        change pairPart hq (pairPowE p h3 eD hr) f v (shortVec (s₁ * s₂)) = _
        rw [map_mul shortVec, map_mul]; rfl)
      fun v₁ v₂ => MonoidHom.ext fun sh => by
        change χDInE _ = χDInE _ * χDInE _
        rw [← map_mul χDInE]; congr 1; apply Subtype.ext
        exact DFunLike.congr_fun
          (map_mul (pairPart hq (pairPowE p h3 eD hr) f) v₁ v₂) (shortVec sh)
  let pairLD : Short →* (Fin mW → V) →* Multiplicative (ZMod p) :=
    MonoidHom.mk' (fun sh => MonoidHom.mk' (fun v =>
      χDInE ⟨pairPart hq (pairPowE p h3 eD hr) f (shortVec sh) v, hpair_sh_L sh v⟩)
      fun v₁ v₂ => by
        rw [← map_mul χDInE]; congr 1; apply Subtype.ext; exact map_mul _ v₁ v₂)
      fun s₁ s₂ => MonoidHom.ext fun v => by
        change χDInE _ = χDInE _ * χDInE _
        rw [← map_mul χDInE]; congr 1; apply Subtype.ext
        change pairPart hq (pairPowE p h3 eD hr) f (shortVec (s₁ * s₂)) v = _
        rw [map_mul shortVec]
        exact DFunLike.congr_fun
          (map_mul (pairPart hq (pairPowE p h3 eD hr) f) (shortVec s₁) (shortVec s₂)) v
  have hpPairR : IsPolyMap p 2 fun w : K2 =>
      toAdd (pairRD (v01 * projV2 w) (projSh w)) := by
    simpa only [one_mul] using IsPolyMap.bilin_affine pairRD v01 1 projV2 projSh
  have hpPairL : IsPolyMap p 2 fun w : K2 =>
      toAdd (pairLD (projSh w) (v01 * (projV2 * projShV) w)) := by
    simpa only [one_mul] using IsPolyMap.bilin_affine pairLD 1 v01 projSh (projV2 * projShV)
  let T := cubicTailDInE p h3 r (fun a b c => W.c (a.succ, b.succ, c.succ))
  let Tχ := (MonoidHom.compHom (MonoidHom.compHom χDInE)).comp T
  have hT22 : ∀ w : K2, ∀ u : Fin mW → V, T (projV2 w) (projV2 w) u = 1 := fun w u => by
    apply (DInE_equiv_thirdLayer p h3 r).injective
    change ∏ i : Fin mW, ∏ j : Fin mW, ∏ k : Fin mW,
      tripleV h3 (projV2 w i) (projV2 w j) (u k) ^ W.c (i.succ, j.succ, k.succ) = 1
    refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ =>
      Finset.prod_eq_one fun k _ => ?_
    dsimp only [projV2, MonoidHom.comp_apply, MonoidHom.coe_fst, MonoidHom.coe_snd,
      Subgroup.coe_subtype]
    rw [rowVecHom_apply, rowVecHom_apply, map_pow (tripleV h3), MonoidHom.pow_apply,
      MonoidHom.pow_apply, map_pow, MonoidHom.pow_apply, tripleV_self, one_pow, one_pow,
      one_zpow]
  have hT_exp : ∀ w : K2,
      toAdd (χDInE (T (v01 * projV2 w) (v01 * projV2 w) (v01 * projV2 w) *
        (T v01 v01 v01)⁻¹)) =
        toAdd (Tχ v01 v01 (projV2 w)) + toAdd (Tχ v01 (projV2 w) v01) +
        toAdd (Tχ (projV2 w) v01 v01) + toAdd (Tχ v01 (projV2 w) (projV2 w)) +
        toAdd (Tχ (projV2 w) v01 (projV2 w)) := fun w => by
    have h22 : ∀ u, Tχ (projV2 w) (projV2 w) u = 1 := fun u => by
      change χDInE (T (projV2 w) (projV2 w) u) = 1
      rw [hT22, map_one]
    rw [map_mul χDInE, map_inv χDInE, toAdd_mul, toAdd_inv]
    change toAdd (Tχ (v01 * projV2 w) (v01 * projV2 w) (v01 * projV2 w)) +
      -toAdd (Tχ v01 v01 v01) = _
    simp only [map_mul, MonoidHom.mul_apply, h22, mul_one, toAdd_mul]
    ring
  have hpCub : IsPolyMap p 2 fun w : K2 =>
      toAdd (χDInE (T (v01 * projV2 w) (v01 * projV2 w) (v01 * projV2 w) *
        (T v01 v01 v01)⁻¹)) := by
    have hfun : (fun w : K2 => toAdd (χDInE (T (v01 * projV2 w) (v01 * projV2 w)
        (v01 * projV2 w) * (T v01 v01 v01)⁻¹))) = fun w =>
        toAdd (Tχ v01 v01 (projV2 w)) + toAdd (Tχ v01 (projV2 w) v01) +
        toAdd (Tχ (projV2 w) v01 v01) + toAdd (Tχ v01 (projV2 w) (projV2 w)) +
        toAdd (Tχ (projV2 w) v01 (projV2 w)) := funext hT_exp
    rw [hfun]
    have h1 : IsPolyMap p 2 fun w => toAdd (Tχ v01 v01 (projV2 w)) :=
      (IsPolyMap.hom ((Tχ v01 v01).comp projV2)).mono (by norm_num)
    have h2 : IsPolyMap p 2 fun w => toAdd (Tχ v01 (projV2 w) v01) :=
      (IsPolyMap.hom (MonoidHom.mk' (fun w => Tχ v01 (projV2 w) v01) fun a b => by
        simp only [map_mul, MonoidHom.mul_apply])).mono (by norm_num)
    have h3' : IsPolyMap p 2 fun w => toAdd (Tχ (projV2 w) v01 v01) :=
      (IsPolyMap.hom (MonoidHom.mk' (fun w => Tχ (projV2 w) v01 v01) fun a b => by
        simp only [map_mul, MonoidHom.mul_apply])).mono (by norm_num)
    have h4 : IsPolyMap p 2 fun w => toAdd (Tχ v01 (projV2 w) (projV2 w)) :=
      IsPolyMap.bilin (Tχ v01) projV2 projV2
    have h5 : IsPolyMap p 2 fun w => toAdd (Tχ (projV2 w) v01 (projV2 w)) :=
      IsPolyMap.bilin (MonoidHom.mk' (fun u => MonoidHom.mk' (fun v => Tχ u v01 v)
        fun v₁ v₂ => map_mul (Tχ u v01) v₁ v₂)
        fun u₁ u₂ => MonoidHom.ext fun v => by
          change Tχ (u₁ * u₂) v01 v = Tχ u₁ v01 v * Tχ u₂ v01 v
          simp only [map_mul, MonoidHom.mul_apply])
        projV2 projV2
    exact (((h1.add h2).add h3').add h4).add h5
  have htotal : (fun w : K2 => χ (ModPVec.mk p (val2 w))) = fun w =>
      toAdd (χD' (homA2 w)) +
      toAdd (linD (projX w) (v01 * (projV2 * projShV) w)) +
      toAdd (pairRD (v01 * projV2 w) (projSh w)) +
      toAdd (pairLD (projSh w) (v01 * (projV2 * projShV) w)) +
      toAdd (χDInE (T (v01 * projV2 w) (v01 * projV2 w) (v01 * projV2 w) *
        (T v01 v01 v01)⁻¹)) := funext fun w => by
    have heq : val2 w = homA2 w *
        toD' ⟨linPart (bracketHabE h3 eD hr) W.b (projX w)
          (v01 * (projV2 * projShV) w), hlin_DInE _ _⟩ *
        toD' ⟨pairPart hq (pairPowE p h3 eD hr) f (v01 * projV2 w) (shortVec (projSh w)),
          hpair_sh_R _ _⟩ *
        toD' ⟨pairPart hq (pairPowE p h3 eD hr) f (shortVec (projSh w))
          (v01 * (projV2 * projShV) w), hpair_sh_L _ _⟩ *
        toD' (T (v01 * projV2 w) (v01 * projV2 w) (v01 * projV2 w) *
          (T v01 v01 v01)⁻¹) := by
      apply Subtype.ext
      rw [hval2_eq w]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, homA2, toD', MonoidHom.mk'_apply, map_mul,
        map_inv, projX, projV2, projSh, projShV, MonoidHom.comp_apply, MonoidHom.coe_fst,
        MonoidHom.coe_snd, Subgroup.coe_subtype, MonoidHom.mul_apply, mul_assoc]
      rfl
    rw [heq]
    simp only [ModPVec.mk_mul, map_add]
    rfl
  rw [htotal]
  exact (((hpA2.add hpLin).add hpPairR).add hpPairL).add hpCub

/-- Step 2 of `s = 3, t = 3, m = 3`: for fixed `c₀, c₁` satisfying the Step-1 equation mod `nA`,
varying `(x, c₂, sh)` costs at most `p · |Y₁₃| · |Y₂₃| · p^(2 δ')`. -/
private theorem s3_t3_m3_step2 {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} (hq : 2 * q ≤ mW) (W : WordForm mW)
    {r : ℕ} (hr : 1 ≤ r) (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (f : Fin q → ℤ) (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i)
    (hm3 : mI p h3 r = 3) (ht3 : tI p h3 r = 3)
    (e : Fin 3 → G ⧸ commutator G)
    (proj0 : letI := ESubCommGroup p h3 r
      let πY : ESub p h3 r →* YQuot h3 hpr1_n := QuotientGroup.mk' (DInE p h3 r ⊔ nAInE h3 hpr1_n)
      YQuot h3 hpr1_n →* Multiplicative (ZMod (orderOf (πY (pairPowE p h3 eD hr (e 0) (e 1))))))
    (hproj0_z1 : letI := ESubCommGroup p h3 r
      let πY : ESub p h3 r →* YQuot h3 hpr1_n := QuotientGroup.mk' (DInE p h3 r ⊔ nAInE h3 hpr1_n)
      proj0 (πY (pairPowE p h3 eD hr (e 1) (e 2))) = 1)
    (hproj0_z2 : letI := ESubCommGroup p h3 r
      let πY : ESub p h3 r →* YQuot h3 hpr1_n := QuotientGroup.mk' (DInE p h3 r ⊔ nAInE h3 hpr1_n)
      proj0 (πY (pairPowE p h3 eD hr (e 2) (e 0))) = 1)
    (hcard_ker_proj0 : letI := ESubCommGroup p h3 r
      let πY : ESub p h3 r →* YQuot h3 hpr1_n := QuotientGroup.mk' (DInE p h3 r ⊔ nAInE h3 hpr1_n)
      Nat.card proj0.ker =
        orderOf (πY (pairPowE p h3 eD hr (e 1) (e 2))) *
          orderOf (πY (pairPowE p h3 eD hr (e 2) (e 0))))
    (δ' : ℕ) (hcardD' : Nat.card (DPrime h3 hpr1_n) = p ^ δ')
    (c₀ c₁ : Multiplicative (Fin mW → ZMod (Monoid.exponent (G ⧸ commutator G))))
    (hval1_eq1 : letI := commutatorQuotientCommGroup G
      letI := ESubCommGroup p h3 r
      QuotientGroup.mk' (nAInE h3 hpr1_n)
        (sliceValueHabE h3 eD hr hq W hpr1_n f 1 (rowVecHom mW (e 0) c₀ * rowVecHom mW (e 1) c₁)) =
        1) :
    letI := commutatorQuotientCommGroup G
    letI := ESubCommGroup p h3 r
    let Row := Multiplicative (Fin mW → ZMod (Monoid.exponent (G ⧸ commutator G)))
    let Short := Fin mW → torsV p G r
    let πY : ESub p h3 r →* YQuot h3 hpr1_n := QuotientGroup.mk' (DInE p h3 r ⊔ nAInE h3 hpr1_n)
    let πNA : ESub p h3 r →* EModNA h3 hpr1_n := QuotientGroup.mk' (nAInE h3 hpr1_n)
    Nat.card (Hab p G r × Row × Short) ≤
      (p * (orderOf (πY (pairPowE p h3 eD hr (e 1) (e 2))) *
          orderOf (πY (pairPowE p h3 eD hr (e 2) (e 0)))) * p ^ (2 * δ')) *
        Nat.card {w₂ : Hab p G r × Row × Short //
          πNA (sliceValueHabE h3 eD hr hq W hpr1_n f w₂.1
            (rowVecHom mW (e 0) c₀ * rowVecHom mW (e 1) c₁ *
              rowVecHom mW (e 2) w₂.2.1 * shortVecHom p r mW w₂.2.2)) = 1} := by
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
  let Row := Multiplicative (Fin mW → ZMod MV)
  let Short := Fin mW → torsV p G r
  have hRow_pg : IsPGroup p Row := by
    obtain ⟨_, eV, _, heV⟩ := exists_orderOf_eq_exponent_pgroup hV_pg
    refine IsPGroup.of_card (n := mW * eV) ?_
    rw [Nat.card_congr toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    rw [show MV = p ^ eV from heV, ← pow_mul, mul_comm]
  have hShort_pg : IsPGroup p Short := isPGroup_tuple (hV_pg.to_subgroup (torsV p G r))
  have hHab_pg : IsPGroup p (Hab p G r) := (hP.to_subgroup (HSub p G r)).to_quotient _
  let shortVec : Short →* (Fin mW → V) := shortVecHom p r mW
  let πY : ESub p h3 r →* YQuot h3 hpr1_n := QuotientGroup.mk' (DInE p h3 r ⊔ nAInE h3 hpr1_n)
  let πNA : ESub p h3 r →* EModNA h3 hpr1_n := QuotientGroup.mk' (nAInE h3 hpr1_n)
  let BY : V →* V →* YQuot h3 hpr1_n := (MonoidHom.compHom πY).comp (pairPowE p h3 eD hr)
  have hBY_self : ∀ v : V, BY v v = 1 := fun v => by
    change πY (pairPowE p h3 eD hr v v) = 1; rw [pairPowE_self, map_one]
  let z0 := BY (e 0) (e 1)
  let z1 := BY (e 1) (e 2)
  let z2 := BY (e 2) (e 0)
  have hnz0 : NeZero (orderOf z0) := ⟨(orderOf_pos _).ne'⟩
  let v01 : Fin mW → V := rowVecHom mW (e 0) c₀ * rowVecHom mW (e 1) c₁
  -- 2a. Restrict `x ∈ Hab` so `proj0 (πY (powNHomHab x)) = 1`: costs ≤ `p`.
  let φx : Hab p G r →* Multiplicative (ZMod (orderOf z0)) :=
    proj0.comp (πY.comp (powNHomHab h3 eD hr hpr1_n))
  have hφx_tors : ∀ x : Hab p G r,
      φx x ∈ (powMonoidHom p : Multiplicative (ZMod (orderOf z0)) →* _).ker := fun x => by
    rw [MonoidHom.mem_ker]
    change proj0 (πY (powNHomHab h3 eD hr hpr1_n x)) ^ p = 1
    rw [← map_pow proj0, ← map_pow πY]
    have hmem := powNHomHab_pow_p_mem_nAInE h3 eD hr hpr1_n x
    have h1 : πY (powNHomHab h3 eD hr hpr1_n x ^ p) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_right hmem)
    rw [h1, map_one]
  have hcard_z0p : Nat.card (powMonoidHom p : Multiplicative (ZMod (orderOf z0)) →*
      Multiplicative (ZMod (orderOf z0))).ker ≤ p :=
    card_pTors_zmod_le (orderOf z0) (orderOf_pos _)
  let Hx := φx.ker
  have hHx_cost : Nat.card (Hab p G r) ≤ p * Nat.card Hx := by
    have h1 := card_le_mul_card_ker _ φx hφx_tors
    refine h1.trans (Nat.mul_le_mul hcard_z0p (le_of_eq (Nat.card_congr
      (Equiv.subtypeEquivRight fun _ => MonoidHom.mem_ker.symm))))
  -- 2b. On `Z2 := Hx × Row × Short`, define `L2 : Z2 →* YQuot` landing in `proj0.ker`.
  let Z2 := Hx × Row × Short
  have hZ2_pg : IsPGroup p Z2 :=
    isPGroup_prod (hHab_pg.to_subgroup Hx) (isPGroup_prod hRow_pg hShort_pg)
  let A2E : Z2 →* ESub p h3 r :=
    MonoidHom.mk'
      (fun w => powNHomHab h3 eD hr hpr1_n w.1.1 *
        pairPart hq (pairPowE p h3 eD hr) f v01 (rowVecHom mW (e 2) w.2.1) *
        pairPart hq (pairPowE p h3 eD hr) f (rowVecHom mW (e 2) w.2.1) v01)
      fun a b => by
        change powNHomHab h3 eD hr hpr1_n (a.1.1 * b.1.1) *
            pairPart hq (pairPowE p h3 eD hr) f v01 (rowVecHom mW (e 2) (a.2.1 * b.2.1)) *
            pairPart hq (pairPowE p h3 eD hr) f (rowVecHom mW (e 2) (a.2.1 * b.2.1)) v01 = _
        simp only [map_mul, MonoidHom.mul_apply]; ac_rfl
  let L2 : Z2 →* YQuot h3 hpr1_n := πY.comp A2E
  have hL2_range : ∀ w : Z2, L2 w ∈ proj0.ker := fun w => by
    rw [MonoidHom.mem_ker]
    change proj0 (πY (powNHomHab h3 eD hr hpr1_n w.1.1 *
      pairPart hq (pairPowE p h3 eD hr) f v01 (rowVecHom mW (e 2) w.2.1) *
      pairPart hq (pairPowE p h3 eD hr) f (rowVecHom mW (e 2) w.2.1) v01)) = 1
    rw [map_mul πY, map_mul πY, map_mul proj0, map_mul proj0]
    have hx0 : proj0 (πY (powNHomHab h3 eD hr hpr1_n w.1.1)) = 1 := MonoidHom.mem_ker.mp w.1.2
    have hz1_0 : proj0 z1 = 1 := hproj0_z1
    have hz2_0 : proj0 z2 = 1 := hproj0_z2
    have hpair_e2 : ∀ u : V, (u = e 0 ∨ u = e 1) → proj0 (BY u (e 2)) = 1 := fun u hu => by
      rcases hu with rfl | rfl
      · have hinv : BY (e 0) (e 2) = z2⁻¹ := by
          have h := hBY_self (e 2 * e 0)
          rw [map_mul BY, MonoidHom.mul_apply, map_mul, map_mul, hBY_self, hBY_self,
            one_mul, mul_one] at h
          exact eq_inv_of_mul_eq_one_right h
        rw [hinv, map_inv, hz2_0, inv_one]
      · exact hz1_0
    have hpair_e2' : ∀ u : V, (u = e 0 ∨ u = e 1) → proj0 (BY (e 2) u) = 1 := fun u hu => by
      have hinv : BY (e 2) u = (BY u (e 2))⁻¹ := by
        have h := hBY_self (u * e 2)
        rw [map_mul BY, MonoidHom.mul_apply, map_mul, map_mul, hBY_self, hBY_self,
          one_mul, mul_one] at h
        exact eq_inv_of_mul_eq_one_right h
      rw [hinv, map_inv, hpair_e2 u hu, inv_one]
    let π0 : ESub p h3 r →* Multiplicative (ZMod (orderOf z0)) := proj0.comp πY
    have hpow_BY : ∀ (u w' : V) (a b : ℕ), proj0 (BY u w') = 1 →
        π0 (pairPowE p h3 eD hr (u ^ a) (w' ^ b)) = 1 := fun u w' a b h1 => by
      have h0 : pairPowE p h3 eD hr (u ^ a) (w' ^ b) = (pairPowE p h3 eD hr u w' ^ b) ^ a := by
        rw [map_pow (pairPowE p h3 eD hr) u a, MonoidHom.pow_apply,
          map_pow (pairPowE p h3 eD hr u) w' b]
      rw [h0, map_pow π0, map_pow π0]
      change (proj0 (BY u w') ^ b) ^ a = 1
      rw [h1, one_pow, one_pow]
    have hP2a : proj0 (πY (pairPart hq (pairPowE p h3 eD hr) f v01
        (rowVecHom mW (e 2) w.2.1))) = 1 := by
      change π0 (∏ k : Fin q, pairPowE p h3 eD hr
        (v01 ⟨2 * k.val, by omega⟩) (rowVecHom mW (e 2) w.2.1 ⟨2 * k.val + 1, by omega⟩) ^ f k) = 1
      rw [map_prod]
      refine Finset.prod_eq_one fun k _ => ?_
      dsimp only [v01]
      rw [Pi.mul_apply, rowVecHom_apply, rowVecHom_apply, rowVecHom_apply,
        map_zpow π0, map_mul (pairPowE p h3 eD hr), MonoidHom.mul_apply, map_mul π0,
        hpow_BY (e 0) (e 2) _ _ (hpair_e2 (e 0) (Or.inl rfl)),
        hpow_BY (e 1) (e 2) _ _ (hpair_e2 (e 1) (Or.inr rfl)), mul_one, one_zpow]
    have hP2b : proj0 (πY (pairPart hq (pairPowE p h3 eD hr) f
        (rowVecHom mW (e 2) w.2.1) v01)) = 1 := by
      change π0 (∏ k : Fin q, pairPowE p h3 eD hr
        (rowVecHom mW (e 2) w.2.1 ⟨2 * k.val, by omega⟩) (v01 ⟨2 * k.val + 1, by omega⟩) ^ f k) = 1
      rw [map_prod]
      refine Finset.prod_eq_one fun k _ => ?_
      dsimp only [v01]
      rw [Pi.mul_apply, rowVecHom_apply, rowVecHom_apply, rowVecHom_apply, map_zpow π0]
      have hmul_b : pairPowE p h3 eD hr (e 2 ^ (toAdd w.2.1 ⟨2 * k.val, by omega⟩).val)
          (e 0 ^ (toAdd c₀ ⟨2 * k.val + 1, by omega⟩).val *
            e 1 ^ (toAdd c₁ ⟨2 * k.val + 1, by omega⟩).val) =
          pairPowE p h3 eD hr (e 2 ^ (toAdd w.2.1 ⟨2 * k.val, by omega⟩).val)
            (e 0 ^ (toAdd c₀ ⟨2 * k.val + 1, by omega⟩).val) *
          pairPowE p h3 eD hr (e 2 ^ (toAdd w.2.1 ⟨2 * k.val, by omega⟩).val)
            (e 1 ^ (toAdd c₁ ⟨2 * k.val + 1, by omega⟩).val) :=
        map_mul (pairPowE p h3 eD hr (e 2 ^ (toAdd w.2.1 ⟨2 * k.val, by omega⟩).val)) _ _
      rw [hmul_b, map_mul π0,
        hpow_BY (e 2) (e 0) _ _ (hpair_e2' (e 0) (Or.inl rfl)),
        hpow_BY (e 2) (e 1) _ _ (hpair_e2' (e 1) (Or.inr rfl)), mul_one, one_zpow]
    rw [hx0, hP2a, hP2b, one_mul, one_mul]
  let K2 := L2.ker
  have hK2_pg : IsPGroup p K2 := hZ2_pg.to_subgroup K2
  have hstep2_lin : Nat.card Z2 ≤ (orderOf z1 * orderOf z2) * Nat.card K2 := by
    have h1 := card_le_mul_card_ker proj0.ker L2 hL2_range
    rw [hcard_ker_proj0] at h1
    exact h1.trans (Nat.mul_le_mul_left _ (le_of_eq (Nat.card_congr
      (Equiv.subtypeEquivRight fun _ => MonoidHom.mem_ker.symm))))
  -- 2c. On `K2`, word value mod `nA` lands in `DPrime`, vanishes at `1`, has `deg ≤ 2`.
  let toD' : DInE p h3 r →* DPrime h3 hpr1_n :=
    MonoidHom.mk' (fun d => ⟨πNA d.1, ⟨d.1, d.2, rfl⟩⟩) fun a b =>
      Subtype.ext (map_mul πNA a.1 b.1)
  have hpair_sh_L : ∀ (sh : Short) (v : Fin mW → V),
      pairPart hq (pairPowE p h3 eD hr) f (shortVec sh) v ∈ DInE p h3 r := fun sh v =>
    Subgroup.prod_mem _ fun k _ => zpow_mem (pairPowE_mem_DInE_of_torsV h3 eD hr (sh _).2 _).1 _
  have hpair_sh_R : ∀ (v : Fin mW → V) (sh : Short),
      pairPart hq (pairPowE p h3 eD hr) f v (shortVec sh) ∈ DInE p h3 r := fun v sh =>
    Subgroup.prod_mem _ fun k _ => zpow_mem (pairPowE_mem_DInE_of_torsV h3 eD hr (sh _).2 _).2 _
  have hlin_DInE : ∀ (x : Hab p G r) (v : Fin mW → V),
      linPart (bracketHabE h3 eD hr) W.b x v ∈ DInE p h3 r := fun x v => by
    obtain ⟨x₀, rfl⟩ := QuotientGroup.mk'_surjective (commutator (HSub p G r)) x
    exact Subgroup.prod_mem _ fun i _ => bracketHE_zpow_mem_DInE h3 eD hr x₀ (v i) (hdiv i)
  have hmk_factor : ∀ w : Z2,
      πNA (sliceValueHabE h3 eD hr hq W hpr1_n f w.1.1
        (v01 * rowVecHom mW (e 2) w.2.1 * shortVec w.2.2)) =
        πNA (A2E w) *
        πNA (linPart (bracketHabE h3 eD hr) W.b w.1.1
          (v01 * rowVecHom mW (e 2) w.2.1 * shortVec w.2.2)) *
        πNA (pairPart hq (pairPowE p h3 eD hr) f (v01 * rowVecHom mW (e 2) w.2.1)
          (shortVec w.2.2)) *
        πNA (pairPart hq (pairPowE p h3 eD hr) f (shortVec w.2.2)
          (v01 * rowVecHom mW (e 2) w.2.1 * shortVec w.2.2)) *
        πNA ((cubicTailDInE p h3 r (fun a b c => W.c (a.succ, b.succ, c.succ))
          (v01 * rowVecHom mW (e 2) w.2.1) (v01 * rowVecHom mW (e 2) w.2.1)
          (v01 * rowVecHom mW (e 2) w.2.1) : DInE p h3 r) : ESub p h3 r) *
        (πNA ((cubicTailDInE p h3 r (fun a b c => W.c (a.succ, b.succ, c.succ))
          v01 v01 v01 : DInE p h3 r) : ESub p h3 r))⁻¹ := by
    intro w
    let v2 := rowVecHom mW (e 2) w.2.1
    let sh := shortVec w.2.2
    have hT_short :
        cubicTailDInE p h3 r (fun a b c => W.c (a.succ, b.succ, c.succ))
          (v01 * v2 * sh) (v01 * v2 * sh) (v01 * v2 * sh) =
        cubicTailDInE p h3 r (fun a b c => W.c (a.succ, b.succ, c.succ))
          (v01 * v2) (v01 * v2) (v01 * v2) := by
      apply (DInE_equiv_thirdLayer p h3 r).injective
      change ∏ i : Fin mW, ∏ j : Fin mW, ∏ k : Fin mW,
          tripleV h3 ((v01 * v2 * sh) i) ((v01 * v2 * sh) j) ((v01 * v2 * sh) k) ^
            W.c (i.succ, j.succ, k.succ) =
        ∏ i : Fin mW, ∏ j : Fin mW, ∏ k : Fin mW,
          tripleV h3 ((v01 * v2) i) ((v01 * v2) j) ((v01 * v2) k) ^
            W.c (i.succ, j.succ, k.succ)
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ =>
        Finset.prod_congr rfl fun k _ =>
          congrArg (fun x : thirdLayer (⊤ : Subgroup G) => x ^ W.c (i.succ, j.succ, k.succ)) ?_
      have hki := short_kills_tripleV_of_m3_t3 hP h3 eD hr hm3 ht3 (w.2.2 i).2
      have hkj := short_kills_tripleV_of_m3_t3 hP h3 eD hr hm3 ht3 (w.2.2 j).2
      have hkk := short_kills_tripleV_of_m3_t3 hP h3 eD hr hm3 ht3 (w.2.2 k).2
      change tripleV h3 ((v01 * v2) i * (w.2.2 i).1) ((v01 * v2) j * (w.2.2 j).1)
        ((v01 * v2) k * (w.2.2 k).1) = tripleV h3 ((v01 * v2) i) ((v01 * v2) j) ((v01 * v2) k)
      simp only [map_mul (tripleV h3), MonoidHom.mul_apply, map_mul,
        (hki _ _).1, (hkj _ _).2.1, (hkk _ _).2.2, mul_one]
    have hv22 : pairPart hq (pairPowE p h3 eD hr) f v2 v2 = 1 := by
      change ∏ k : Fin q,
        pairPowE p h3 eD hr (v2 ⟨2 * k.val, by omega⟩) (v2 ⟨2 * k.val + 1, by omega⟩) ^ f k = 1
      exact Finset.prod_eq_one fun k _ => by
        change pairPowE p h3 eD hr (e 2 ^ _) (e 2 ^ _) ^ f k = 1
        rw [map_pow (pairPowE p h3 eD hr), MonoidHom.pow_apply, map_pow, pairPowE_self,
          one_pow, one_pow, one_zpow]
    have hpair_exp : pairPart hq (pairPowE p h3 eD hr) f (v01 * v2 * sh) (v01 * v2 * sh) =
        pairPart hq (pairPowE p h3 eD hr) f v01 v01 *
        pairPart hq (pairPowE p h3 eD hr) f v01 v2 *
        pairPart hq (pairPowE p h3 eD hr) f v2 v01 *
        pairPart hq (pairPowE p h3 eD hr) f (v01 * v2) sh *
        pairPart hq (pairPowE p h3 eD hr) f sh (v01 * v2 * sh) := by
      let P := pairPart hq (pairPowE p h3 eD hr) f
      change P (v01 * v2 * sh) (v01 * v2 * sh) =
        P v01 v01 * P v01 v2 * P v2 v01 * P (v01 * v2) sh * P sh (v01 * v2 * sh)
      rw [map_mul P (v01 * v2) sh, MonoidHom.mul_apply, map_mul (P (v01 * v2)) (v01 * v2) sh,
        map_mul P v01 v2, MonoidHom.mul_apply, map_mul (P v01) v01 v2,
        map_mul (P v2) v01 v2, hv22, mul_one, mul_assoc, mul_assoc, mul_assoc]
    have hcancel : πNA (pairPart hq (pairPowE p h3 eD hr) f v01 v01) =
        (πNA ((cubicTailDInE p h3 r (fun a b c => W.c (a.succ, b.succ, c.succ))
          v01 v01 v01 : DInE p h3 r) : ESub p h3 r))⁻¹ := by
      have h0 : πNA (pairPart hq (pairPowE p h3 eD hr) f v01 v01) *
          πNA ((cubicTailDInE p h3 r (fun a b c => W.c (a.succ, b.succ, c.succ))
            v01 v01 v01 : DInE p h3 r) : ESub p h3 r) = 1 := by
        rw [← map_mul πNA, ← sliceValueHabE_one_left]
        exact hval1_eq1
      exact eq_inv_of_mul_eq_one_left h0
    unfold sliceValueHabE slicePoly
    rw [hT_short, hpair_exp]
    simp only [map_mul πNA, A2E, MonoidHom.mk'_apply, hcancel]
    dsimp only [v2, sh]
    ac_rfl
  let val2 : K2 → DPrime h3 hpr1_n := fun w =>
    ⟨πNA (sliceValueHabE h3 eD hr hq W hpr1_n f w.1.1.1
        (v01 * rowVecHom mW (e 2) w.1.2.1 * shortVec w.1.2.2)), by
      rw [hmk_factor w.1]
      have hA2 : πNA (A2E w.1) ∈ DPrime h3 hpr1_n := by
        rw [← ker_eModNAToY h3 hpr1_n, MonoidHom.mem_ker]
        exact MonoidHom.mem_ker.mp w.2
      refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
        (Subgroup.mul_mem _ (Subgroup.mul_mem _ hA2 ?_) ?_) ?_) ?_) ?_
      · exact ⟨_, hlin_DInE _ _, rfl⟩
      · exact ⟨_, hpair_sh_R _ _, rfl⟩
      · exact ⟨_, hpair_sh_L _ _, rfl⟩
      · exact ⟨_, SetLike.coe_mem _, rfl⟩
      · exact Subgroup.inv_mem _ ⟨_, SetLike.coe_mem _, rfl⟩⟩
  have hval2_one : val2 1 = 1 := by
    apply Subtype.ext
    change πNA (sliceValueHabE h3 eD hr hq W hpr1_n f 1
      (v01 * rowVecHom mW (e 2) 1 * shortVec 1)) = 1
    rw [map_one (rowVecHom mW (e 2)), map_one shortVec, mul_one, mul_one]
    exact hval1_eq1
  have hval2_poly : ∀ χ : ModPVec p (DPrime h3 hpr1_n) →ₗ[ZMod p] ZMod p,
      IsPolyMap p 2 fun w : K2 => χ (ModPVec.mk p (val2 w)) := fun χ =>
    s3_t3_m3_step2_poly h3 eD hq W hr hpr1_n f (e 2) v01 Hx K2 A2E
      (fun w => by
        rw [← ker_eModNAToY h3 hpr1_n, MonoidHom.mem_ker]
        exact MonoidHom.mem_ker.mp w.2)
      hpair_sh_L hpair_sh_R hlin_DInE val2 (fun w => hmk_factor w.1) χ
  have hstep2_poly : Nat.card K2 ≤ p ^ (2 * δ') * Nat.card {w : K2 // val2 w = 1} :=
    card_zeros_elem_poly_uniform hK2_pg (DPrime_pow_p h3 eD hpr1_n) δ' hcardD' val2
      hval2_one hval2_poly
  have hinj2 : Nat.card {w : K2 // val2 w = 1} ≤
      Nat.card {w₂ : Hab p G r × Row × Short //
        πNA (sliceValueHabE h3 eD hr hq W hpr1_n f w₂.1
          (v01 * rowVecHom mW (e 2) w₂.2.1 * shortVec w₂.2.2)) = 1} :=
    Nat.card_le_card_of_injective
      (fun w => ⟨(w.1.1.1.1, w.1.1.2.1, w.1.1.2.2), congrArg Subtype.val w.2⟩)
      fun a b h => by
        simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
        exact Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext h.1) (Prod.ext h.2.1 h.2.2)))
  calc Nat.card (Hab p G r × Row × Short)
      = Nat.card (Hab p G r) * Nat.card (Row × Short) := Nat.card_prod _ _
    _ ≤ (p * Nat.card Hx) * Nat.card (Row × Short) := Nat.mul_le_mul_right _ hHx_cost
    _ = p * Nat.card Z2 := by
          change (p * Nat.card Hx) * Nat.card (Row × Short) = p * Nat.card (Hx × Row × Short)
          rw [Nat.card_prod (α := Hx) (β := Row × Short)]; ring
    _ ≤ p * ((orderOf z1 * orderOf z2) * Nat.card K2) :=
          Nat.mul_le_mul_left _ hstep2_lin
    _ ≤ p * ((orderOf z1 * orderOf z2) *
          (p ^ (2 * δ') * Nat.card {w : K2 // val2 w = 1})) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hstep2_poly)
    _ ≤ (p * (orderOf z1 * orderOf z2) * p ^ (2 * δ')) *
          Nat.card {w₂ : Hab p G r × Row × Short //
            πNA (sliceValueHabE h3 eD hr hq W hpr1_n f w₂.1
              (v01 * rowVecHom mW (e 2) w₂.2.1 * shortVec w₂.2.2)) = 1} := by
          have hle := Nat.mul_le_mul_left (p * (orderOf z1 * orderOf z2) * p ^ (2 * δ')) hinj2
          linarith

/-- **§27.3 (`s = 3, t = 3, m = 3`, divisible `x`-row):**
Full three-row 2-step count in `E ⧸ nA` using opposite-wedge cyclic splitting of `Y` and
vanishing of triples on short coordinates. -/
theorem fibreBoundWF_interm_s3_t3_m3 {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    {r : ℕ} (hr : 1 ≤ r) {u : ℤ} (_hu : ¬ (p : ℤ) ∣ u)
    (he : diag ⟨0, hq_pos⟩ = ((p ^ r : ℕ) : ℤ) * u)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i)
    (hm3 : mI p h3 r = 3) (hs3 : sI p G r = 3) (ht3 : tI p h3 r = 3) :
    FibreBoundWF G h3 W := by
  classical
  have hp : p.Prime := Fact.out
  let := commutatorQuotientCommGroup G
  let := derivedCommGroup h3
  let := thirdLayerCommGroup h3
  let := ESubCommGroup p h3 r
  let := commutatorQuotientCommGroup (HSub p G r)
  let V := G ⧸ commutator G
  have hV_pg : IsPGroup p V := hP.to_quotient _
  let f : Fin q → ℤ := fun k => diag k / ((p ^ r : ℕ) : ℤ)
  have hf : ∀ k, diag k = ((p ^ r : ℕ) : ℤ) * f k := fun k =>
    (Int.mul_ediv_cancel' (dvd_diag_of_smith hsmith hq_pos ⟨u, he⟩ k)).symm
  let πY : ESub p h3 r →* YQuot h3 hpr1_n := QuotientGroup.mk' (DInE p h3 r ⊔ nAInE h3 hpr1_n)
  let BY : V →* V →* YQuot h3 hpr1_n :=
    (MonoidHom.compHom πY).comp (pairPowE p h3 eD hr)
  have hBY_self : ∀ v : V, BY v v = 1 := fun v => by
    change πY (pairPowE p h3 eD hr v v) = 1; rw [pairPowE_self, map_one]
  obtain ⟨e, he_span, hcardY_prod, proj0, hproj0_z1, hproj0_z2, hcard_ker_proj0⟩ :=
    s3_t3_m3_splitting hP h3 eD hr hpr1_n hs3 ht3
  let z0 : YQuot h3 hpr1_n := πY (pairPowE p h3 eD hr (e 0) (e 1))
  let z1 : YQuot h3 hpr1_n := πY (pairPowE p h3 eD hr (e 1) (e 2))
  let z2 : YQuot h3 hpr1_n := πY (pairPowE p h3 eD hr (e 2) (e 0))
  have hnz0 : NeZero (orderOf z0) := ⟨(orderOf_pos _).ne'⟩
  -- Step 1 & Step 2 setup: parametrize `Hab × V^mW` via `burnsideCoverHom r e`.
  let MV := Monoid.exponent V
  have hMV_pos : 0 < MV := exponent_pos_of_finite'
  have : NeZero MV := ⟨hMV_pos.ne'⟩
  have hMV_pg : IsPGroup p (Multiplicative (Fin mW → ZMod MV)) := by
    obtain ⟨_, eV, _, heV⟩ := exists_orderOf_eq_exponent_pgroup hV_pg
    refine IsPGroup.of_card (n := mW * eV) ?_
    rw [Nat.card_congr toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    rw [show MV = p ^ eV from heV, ← pow_mul, mul_comm]
  let Row := Multiplicative (Fin mW → ZMod MV)
  let Short := Fin mW → torsV p G r
  have hRow_pg : IsPGroup p Row := hMV_pg
  have hShort_pg : IsPGroup p Short :=
    isPGroup_tuple (hV_pg.to_subgroup (torsV p G r))
  have hHab_pg : IsPGroup p (Hab p G r) :=
    (hP.to_subgroup (HSub p G r)).to_quotient _
  let rowVec : V → Row →* (Fin mW → V) := rowVecHom mW
  let shortVec : Short →* (Fin mW → V) := shortVecHom p r mW
  let Φ : (Row × Row) × (Hab p G r × Row × Short) →* Hab p G r × (Fin mW → V) :=
    MonoidHom.mk'
      (fun w => (w.2.1, rowVec (e 0) w.1.1 * rowVec (e 1) w.1.2 *
        rowVec (e 2) w.2.2.1 * shortVec w.2.2.2))
      fun a b => Prod.ext rfl (by
        change rowVec (e 0) (a.1.1 * b.1.1) * rowVec (e 1) (a.1.2 * b.1.2) *
            rowVec (e 2) (a.2.2.1 * b.2.2.1) * shortVec (a.2.2.2 * b.2.2.2) =
          (rowVec (e 0) a.1.1 * rowVec (e 1) a.1.2 *
            rowVec (e 2) a.2.2.1 * shortVec a.2.2.2) *
          (rowVec (e 0) b.1.1 * rowVec (e 1) b.1.2 *
            rowVec (e 2) b.2.2.1 * shortVec b.2.2.2)
        simp only [map_mul]; ac_rfl)
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨x, v⟩
    have hcov := burnsideCoverHom_surjective hP r e he_span
    choose q hq using fun j => hcov (v j)
    refine ⟨((ofAdd fun j => toAdd (q j).1 0, ofAdd fun j => toAdd (q j).1 1),
      (x, ofAdd fun j => toAdd (q j).1 2, fun j => (q j).2)), Prod.ext rfl (funext fun j => ?_)⟩
    have hj := hq j
    change (∏ i : Fin 3, e i ^ (toAdd (q j).1 i).val) * ((q j).2).1 = v j at hj
    rw [Fin.prod_univ_three] at hj
    change rowVec (e 0) (ofAdd fun j => toAdd (q j).1 0) j *
      rowVec (e 1) (ofAdd fun j => toAdd (q j).1 1) j *
      rowVec (e 2) (ofAdd fun j => toAdd (q j).1 2) j * ((q j).2).1 = v j
    simp only [rowVec]
    exact hj
  obtain ⟨δ', hδ'_le, hcardD'⟩ := card_DPrime h3 eD hpr1_n
  -- Target bound on `dom(Φ)` for `sliceValueHabE ... ∈ nAInE`:
  let πNA : ESub p h3 r →* EModNA h3 hpr1_n := QuotientGroup.mk' (nAInE h3 hpr1_n)
  let mkVal : (Row × Row) × (Hab p G r × Row × Short) → EModNA h3 hpr1_n := fun w =>
    πNA (sliceValueHabE h3 eD hr hq W hpr1_n f (Φ w).1 (Φ w).2)
  have hbound_dom :
      Nat.card ((Row × Row) × (Hab p G r × Row × Short)) ≤
        (Nat.card (YQuot h3 hpr1_n) * p ^ (2 + 3 * δ')) *
          Nat.card {w : (Row × Row) × (Hab p G r × Row × Short) // mkVal w = 1} := by
    -- Fiber over `c₀ : Row`: prove Step 1 + Step 2 bound for every fixed `c₀`.
    have hfix0 : ∀ c₀ : Row,
        Nat.card (Row × (Hab p G r × Row × Short)) ≤
          (Nat.card (YQuot h3 hpr1_n) * p ^ (2 + 3 * δ')) *
            Nat.card {w : Row × (Hab p G r × Row × Short) // mkVal ((c₀, w.1), w.2) = 1} := by
      intro c₀
      -- **Step 1:** fix `c₀`, vary `c₁ : Row`, set `(x, c₂, sh) = (1, 1, 1)`.
      let v0 : Fin mW → V := rowVec (e 0) c₀
      let P1 : Row →* ESub p h3 r :=
        MonoidHom.mk'
          (fun c₁ => pairPart hq (pairPowE p h3 eD hr) f v0 (rowVec (e 1) c₁) *
            pairPart hq (pairPowE p h3 eD hr) f (rowVec (e 1) c₁) v0)
          fun a b => by
            simp only [map_mul, MonoidHom.mul_apply]; ac_rfl
      have hpair_01 : ∀ c₁ : Row,
          pairPart hq (pairPowE p h3 eD hr) f (v0 * rowVec (e 1) c₁) (v0 * rowVec (e 1) c₁) =
            P1 c₁ := fun c₁ => by
        rw [map_mul (pairPart hq (pairPowE p h3 eD hr) f), MonoidHom.mul_apply, map_mul, map_mul]
        have h00 : pairPart hq (pairPowE p h3 eD hr) f v0 v0 = 1 := by
          change ∏ k : Fin q,
            pairPowE p h3 eD hr (v0 ⟨2 * k.val, by omega⟩) (v0 ⟨2 * k.val + 1, by omega⟩) ^ f k = 1
          exact Finset.prod_eq_one fun k _ => by
            change pairPowE p h3 eD hr (e 0 ^ _) (e 0 ^ _) ^ f k = 1
            rw [map_pow (pairPowE p h3 eD hr), MonoidHom.pow_apply, map_pow, pairPowE_self,
              one_pow, one_pow, one_zpow]
        have h11 : pairPart hq (pairPowE p h3 eD hr) f (rowVec (e 1) c₁) (rowVec (e 1) c₁) = 1 := by
          change ∏ k : Fin q,
            pairPowE p h3 eD hr (rowVec (e 1) c₁ ⟨2 * k.val, by omega⟩)
              (rowVec (e 1) c₁ ⟨2 * k.val + 1, by omega⟩) ^ f k = 1
          exact Finset.prod_eq_one fun k _ => by
            change pairPowE p h3 eD hr (e 1 ^ _) (e 1 ^ _) ^ f k = 1
            rw [map_pow (pairPowE p h3 eD hr), MonoidHom.pow_apply, map_pow, pairPowE_self,
              one_pow, one_pow, one_zpow]
        rw [h00, h11, one_mul, mul_one]
        rfl
      -- `πY ∘ P1` lands in `Subgroup.zpowers z0` of order `orderOf z0`.
      let L1 : Row →* YQuot h3 hpr1_n := πY.comp P1
      have hL1_range : ∀ c₁ : Row, L1 c₁ ∈ Subgroup.zpowers z0 := fun c₁ => by
        change πY (pairPart hq (pairPowE p h3 eD hr) f v0 (rowVec (e 1) c₁) *
          pairPart hq (pairPowE p h3 eD hr) f (rowVec (e 1) c₁) v0) ∈ Subgroup.zpowers z0
        rw [map_mul πY]
        refine Subgroup.mul_mem _ ?_ ?_
        · change πY (∏ k : Fin q, pairPowE p h3 eD hr
            (v0 ⟨2 * k.val, by omega⟩) (rowVec (e 1) c₁ ⟨2 * k.val + 1, by omega⟩) ^ f k) ∈ _
          rw [map_prod]
          refine Subgroup.prod_mem _ fun k _ => ?_
          dsimp only [v0, rowVec]
          rw [rowVecHom_apply, rowVecHom_apply, map_zpow, map_pow (pairPowE p h3 eD hr),
            MonoidHom.pow_apply, map_pow, map_pow, map_pow]
          exact zpow_mem (pow_mem (pow_mem (Subgroup.mem_zpowers z0) _) _) _
        · change πY (∏ k : Fin q, pairPowE p h3 eD hr
            (rowVec (e 1) c₁ ⟨2 * k.val, by omega⟩) (v0 ⟨2 * k.val + 1, by omega⟩) ^ f k) ∈ _
          rw [map_prod]
          refine Subgroup.prod_mem _ fun k _ => ?_
          dsimp only [v0, rowVec]
          rw [rowVecHom_apply, rowVecHom_apply, map_zpow, map_pow (pairPowE p h3 eD hr),
            MonoidHom.pow_apply, map_pow, map_pow, map_pow]
          have hinv : BY (e 1) (e 0) = z0⁻¹ := by
            have h := hBY_self (e 0 * e 1)
            rw [map_mul BY, MonoidHom.mul_apply, map_mul, map_mul, hBY_self, hBY_self,
              one_mul, mul_one] at h
            exact eq_inv_of_mul_eq_one_right h
          change ((BY (e 1) (e 0) ^ _) ^ _) ^ f k ∈ _
          rw [hinv]
          exact zpow_mem (pow_mem (pow_mem (inv_mem (Subgroup.mem_zpowers z0)) _) _) _
      have hstep1_lin : Nat.card Row ≤ orderOf z0 * Nat.card L1.ker := by
        have h1 := card_le_mul_card_ker (Subgroup.zpowers z0) L1 hL1_range
        rw [Nat.card_zpowers] at h1
        exact h1.trans (Nat.mul_le_mul_left _ (le_of_eq (Nat.card_congr
          (Equiv.subtypeEquivRight fun _ => MonoidHom.mem_ker.symm))))
      -- On `K1 := L1.ker`, `sliceValueHabE 1 (v0 * rowVec (e 1) c₁)` lands in `DPrime`!
      let K1 := L1.ker
      have hK1_pg : IsPGroup p K1 := hRow_pg.to_subgroup K1
      let val1 : K1 → DPrime h3 hpr1_n := fun c₁ =>
        ⟨πNA (sliceValueHabE h3 eD hr hq W hpr1_n f 1 (v0 * rowVec (e 1) c₁.1)), by
          rw [← ker_eModNAToY h3 hpr1_n, MonoidHom.mem_ker]
          change πY (sliceValueHabE h3 eD hr hq W hpr1_n f 1 (v0 * rowVec (e 1) c₁.1)) = 1
          rw [sliceValueHabE_one_left, map_mul πY, hpair_01 c₁.1]
          have hd1 : πY (cubicTailDInE p h3 r (fun a b c => W.c (a.succ, b.succ, c.succ))
              (v0 * rowVec (e 1) c₁.1) (v0 * rowVec (e 1) c₁.1) (v0 * rowVec (e 1) c₁.1) :
              ESub p h3 r) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_left (SetLike.coe_mem _))
          rw [hd1, mul_one]
          exact MonoidHom.mem_ker.mp c₁.2⟩
      have htr_pow : ∀ (u₁ u₂ u₃ : V) (a₁ a₂ a₃ : ℕ),
          tripleV h3 (u₁ ^ a₁) (u₂ ^ a₂) (u₃ ^ a₃) = ((tripleV h3 u₁ u₂ u₃ ^ a₃) ^ a₂) ^ a₁ :=
        fun u₁ u₂ u₃ a₁ a₂ a₃ => by
          rw [map_pow (tripleV h3) u₁ a₁, MonoidHom.pow_apply, MonoidHom.pow_apply,
            map_pow (tripleV h3 u₁) u₂ a₂, MonoidHom.pow_apply,
            map_pow (tripleV h3 u₁ u₂) u₃ a₃]
      have hval1_one : val1 1 = 1 := by
        apply Subtype.ext
        change πNA (sliceValueHabE h3 eD hr hq W hpr1_n f 1 (v0 * rowVec (e 1) 1)) = 1
        rw [sliceValueHabE_one_left, map_one (rowVec (e 1)), mul_one]
        have hp1 : pairPart hq (pairPowE p h3 eD hr) f v0 v0 = 1 := by
          rw [← mul_one v0, ← map_one (rowVec (e 1)), hpair_01 1, map_one]
        have hc1 : (cubicTailDInE p h3 r (fun a b c => W.c (a.succ, b.succ, c.succ)) v0 v0 v0 :
            ESub p h3 r) = 1 := by
          apply Subtype.ext; apply Subtype.ext
          change (cubicTail h3 (fun a b c => W.c (a.succ, b.succ, c.succ)) v0 v0 v0 : G) = 1
          have htr1 : cubicTail h3 (fun a b c => W.c (a.succ, b.succ, c.succ)) v0 v0 v0 = 1 := by
            change ∏ i : Fin mW, ∏ j : Fin mW, ∏ k : Fin mW,
              tripleV h3 (v0 i) (v0 j) (v0 k) ^ W.c (i.succ, j.succ, k.succ) = 1
            refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ =>
              Finset.prod_eq_one fun k _ => ?_
            dsimp only [v0, rowVec]
            rw [rowVecHom_apply, rowVecHom_apply, rowVecHom_apply, htr_pow, tripleV_self,
              one_pow, one_pow, one_pow, one_zpow]
          rw [htr1]; rfl
        rw [hp1, hc1, mul_one, map_one]
      -- Distinguished quadratic triple direction `d_* = tripleV (e 0) (e 1) (e 1)` in `DPrime`.
      let dStar : DPrime h3 hpr1_n :=
        ⟨πNA (((DInE_equiv_thirdLayer p h3 r).symm (tripleV h3 (e 0) (e 1) (e 1)) :
            DInE p h3 r) : ESub p h3 r),
         ⟨_, SetLike.coe_mem _, rfl⟩⟩
      -- Every `χ` on `ModPVec p DPrime` gives deg ≤ 2 on `val1`, and deg ≤ 1 if `χ dStar = 0`.
      have hval1_poly : ∀ (χ : ModPVec p (DPrime h3 hpr1_n) →ₗ[ZMod p] ZMod p),
          IsPolyMap p 2 (fun c₁ : K1 => χ (ModPVec.mk p (val1 c₁))) ∧
          (χ (ModPVec.mk p dStar) = 0 →
            IsPolyMap p 1 (fun c₁ : K1 => χ (ModPVec.mk p (val1 c₁)))) := by
        intro χ
        -- Split `val1 c₁ = homPart c₁ * cubPart c₁` inside `DPrime`.
        let homPart : K1 →* DPrime h3 hpr1_n :=
          MonoidHom.mk' (fun c₁ => ⟨πNA (P1 c₁.1), by
            rw [← ker_eModNAToY h3 hpr1_n, MonoidHom.mem_ker]
            exact MonoidHom.mem_ker.mp c₁.2⟩) fun a b => Subtype.ext (by
              change πNA (P1 (a.1 * b.1)) = πNA (P1 a.1) * πNA (P1 b.1)
              rw [map_mul P1, map_mul πNA])
        let cubToD' : thirdLayer (⊤ : Subgroup G) →* DPrime h3 hpr1_n :=
          MonoidHom.mk' (fun d => ⟨πNA (((DInE_equiv_thirdLayer p h3 r).symm d : DInE p h3 r) :
            ESub p h3 r), ⟨_, SetLike.coe_mem _, rfl⟩⟩) fun a b => by
            apply Subtype.ext; change πNA _ = πNA _ * πNA _
            rw [← map_mul πNA]; rfl
        let χD : thirdLayer (⊤ : Subgroup G) →* Multiplicative (ZMod p) :=
          MonoidHom.mk' (fun d => ofAdd (χ (ModPVec.mk p (cubToD' d)))) fun a b => by
            rw [map_mul, ModPVec.mk_mul, map_add, ofAdd_add]
        have hsplit_val : ∀ c₁ : K1,
            χ (ModPVec.mk p (val1 c₁)) =
              χ (ModPVec.mk p (homPart c₁)) +
              toAdd (χD (cubicTail h3 (fun a b c => W.c (a.succ, b.succ, c.succ))
                (v0 * rowVec (e 1) c₁.1) (v0 * rowVec (e 1) c₁.1) (v0 * rowVec (e 1) c₁.1))) := by
          intro c₁
          have heq : val1 c₁ = homPart c₁ * cubToD'
              (cubicTail h3 (fun a b c => W.c (a.succ, b.succ, c.succ))
                (v0 * rowVec (e 1) c₁.1) (v0 * rowVec (e 1) c₁.1) (v0 * rowVec (e 1) c₁.1)) := by
            apply Subtype.ext
            change πNA (sliceValueHabE h3 eD hr hq W hpr1_n f 1 (v0 * rowVec (e 1) c₁.1)) =
              πNA (P1 c₁.1) * _
            rw [sliceValueHabE_one_left, map_mul πNA, hpair_01 c₁.1]
            rfl
          rw [heq, ModPVec.mk_mul, map_add]; rfl
        have hhom1 : IsPolyMap p 1 (fun c₁ : K1 => χ (ModPVec.mk p (homPart c₁))) :=
          IsPolyMap.hom (MonoidHom.mk' (fun c₁ : K1 => ofAdd (χ (ModPVec.mk p (homPart c₁))))
            fun a b => by rw [map_mul, ModPVec.mk_mul, map_add, ofAdd_add])
        -- Expand `cubicTail (v0 * v1) (v0 * v1) (v0 * v1)` by trilinearity into 8 terms!
        -- `v0, v0, v0 = 1`; `v1, v1, v1 = 1`; `v0, v0, v1 = 1`; `v1, v1, v0 = 1`;
        -- `(v0, v1, v0)` and `(v1, v0, v0)` are LINEAR (`deg 1`);
        -- `(v0, v1, v1)` and `(v1, v0, v1)` are QUADRATIC (`deg 2`) AND land in `⟨dStar⟩`!
        let T := cubicTail h3 (fun a b c => W.c (a.succ, b.succ, c.succ))
        let Tχ := (MonoidHom.compHom (MonoidHom.compHom χD)).comp T
        let ι₁ : K1 →* (Fin mW → V) := (rowVec (e 1)).comp K1.subtype
        have hT00 : ∀ w : Fin mW → V, T v0 v0 w = 1 := fun w => by
          change ∏ i : Fin mW, ∏ j : Fin mW, ∏ k : Fin mW,
            tripleV h3 (v0 i) (v0 j) (w k) ^ W.c (i.succ, j.succ, k.succ) = 1
          refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ =>
            Finset.prod_eq_one fun k _ => ?_
          dsimp only [v0, rowVec]
          rw [rowVecHom_apply, rowVecHom_apply, map_pow (tripleV h3), MonoidHom.pow_apply,
            MonoidHom.pow_apply, map_pow, MonoidHom.pow_apply, tripleV_self, one_pow, one_pow,
            one_zpow]
        have hT11 : ∀ c₁ : K1, ∀ w : Fin mW → V, T (ι₁ c₁) (ι₁ c₁) w = 1 := fun c₁ w => by
          change ∏ i : Fin mW, ∏ j : Fin mW, ∏ k : Fin mW,
            tripleV h3 (ι₁ c₁ i) (ι₁ c₁ j) (w k) ^ W.c (i.succ, j.succ, k.succ) = 1
          refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ =>
            Finset.prod_eq_one fun k _ => ?_
          dsimp only [ι₁, rowVec, MonoidHom.comp_apply, Subgroup.coe_subtype]
          rw [rowVecHom_apply, rowVecHom_apply, map_pow (tripleV h3), MonoidHom.pow_apply,
            MonoidHom.pow_apply, map_pow, MonoidHom.pow_apply, tripleV_self, one_pow, one_pow,
            one_zpow]
        have hexpand : ∀ c₁ : K1,
            toAdd (χD (T (v0 * ι₁ c₁) (v0 * ι₁ c₁) (v0 * ι₁ c₁))) =
              toAdd (Tχ v0 (ι₁ c₁) v0) + toAdd (Tχ (ι₁ c₁) v0 v0) +
              toAdd (Tχ v0 (ι₁ c₁) (ι₁ c₁)) + toAdd (Tχ (ι₁ c₁) v0 (ι₁ c₁)) := fun c₁ => by
          have h1 : T (v0 * ι₁ c₁) (v0 * ι₁ c₁) (v0 * ι₁ c₁) =
              T v0 (ι₁ c₁) v0 * T (ι₁ c₁) v0 v0 *
              T v0 (ι₁ c₁) (ι₁ c₁) * T (ι₁ c₁) v0 (ι₁ c₁) := by
            simp only [map_mul, MonoidHom.mul_apply, hT00, hT11, one_mul, mul_one]
            ac_rfl
          rw [h1, map_mul χD, map_mul χD, map_mul χD, toAdd_mul, toAdd_mul, toAdd_mul]
          rfl
        have hlin_a : IsPolyMap p 1 (fun c₁ : K1 => toAdd (Tχ v0 (ι₁ c₁) v0)) :=
          IsPolyMap.hom (MonoidHom.mk' (fun c₁ => Tχ v0 (ι₁ c₁) v0) fun a b => by
            simp only [map_mul, MonoidHom.mul_apply])
        have hlin_b : IsPolyMap p 1 (fun c₁ : K1 => toAdd (Tχ (ι₁ c₁) v0 v0)) :=
          IsPolyMap.hom (MonoidHom.mk' (fun c₁ => Tχ (ι₁ c₁) v0 v0) fun a b => by
            simp only [map_mul, MonoidHom.mul_apply])
        have hquad_a : IsPolyMap p 2 (fun c₁ : K1 => toAdd (Tχ v0 (ι₁ c₁) (ι₁ c₁))) :=
          IsPolyMap.bilin (Tχ v0) ι₁ ι₁
        have hquad_b : IsPolyMap p 2 (fun c₁ : K1 => toAdd (Tχ (ι₁ c₁) v0 (ι₁ c₁))) :=
          IsPolyMap.bilin (MonoidHom.mk' (fun u => MonoidHom.mk' (fun w => Tχ u v0 w)
            fun w₁ w₂ => map_mul (Tχ u v0) w₁ w₂)
            fun u₁ u₂ => MonoidHom.ext fun w => by
              change Tχ (u₁ * u₂) v0 w = Tχ u₁ v0 w * Tχ u₂ v0 w
              simp only [map_mul, MonoidHom.mul_apply]) ι₁ ι₁
        constructor
        · have hfun : (fun c₁ : K1 => χ (ModPVec.mk p (val1 c₁))) =
              fun c₁ : K1 => χ (ModPVec.mk p (homPart c₁)) +
                (toAdd (Tχ v0 (ι₁ c₁) v0) + toAdd (Tχ (ι₁ c₁) v0 v0) +
                 toAdd (Tχ v0 (ι₁ c₁) (ι₁ c₁)) + toAdd (Tχ (ι₁ c₁) v0 (ι₁ c₁))) :=
            funext fun c₁ => (hsplit_val c₁).trans (by
              change χ (ModPVec.mk p (homPart c₁)) +
                toAdd (χD (T (v0 * ι₁ c₁) (v0 * ι₁ c₁) (v0 * ι₁ c₁))) = _
              rw [hexpand c₁])
          rw [hfun]
          exact (hhom1.mono (by norm_num)).add
            ((((hlin_a.mono (by norm_num)).add (hlin_b.mono (by norm_num))).add hquad_a).add
              hquad_b)
        · intro hkill
          have hkillD : χD (tripleV h3 (e 0) (e 1) (e 1)) = 1 := by
            apply toAdd.injective; rw [toAdd_one]; exact hkill
          have hkillD' : χD (tripleV h3 (e 1) (e 0) (e 1)) = 1 := by
            have hskew : tripleV h3 (e 1) (e 0) (e 1) = (tripleV h3 (e 0) (e 1) (e 1))⁻¹ := by
              have h := tripleV_self h3 (e 0 * e 1) (e 1)
              rw [map_mul (tripleV h3), MonoidHom.mul_apply, MonoidHom.mul_apply,
                map_mul, MonoidHom.mul_apply, map_mul, MonoidHom.mul_apply,
                tripleV_self, tripleV_self, one_mul, mul_one] at h
              exact eq_inv_of_mul_eq_one_right h
            rw [hskew, map_inv, hkillD, inv_one]
          have hq1_zero : ∀ c₁ : K1, toAdd (Tχ v0 (ι₁ c₁) (ι₁ c₁)) = 0 := fun c₁ => by
            have h1 : Tχ v0 (ι₁ c₁) (ι₁ c₁) = 1 := by
              change χD (∏ i : Fin mW, ∏ j : Fin mW, ∏ k : Fin mW,
                tripleV h3 (v0 i) (ι₁ c₁ j) (ι₁ c₁ k) ^ W.c (i.succ, j.succ, k.succ)) = 1
              rw [map_prod]; refine Finset.prod_eq_one fun i _ => ?_
              rw [map_prod]; refine Finset.prod_eq_one fun j _ => ?_
              rw [map_prod]; refine Finset.prod_eq_one fun k _ => ?_
              dsimp only [v0, ι₁, rowVec, MonoidHom.comp_apply, Subgroup.coe_subtype]
              rw [rowVecHom_apply, rowVecHom_apply, rowVecHom_apply, htr_pow, map_zpow χD,
                map_pow χD, map_pow χD, map_pow χD, hkillD, one_pow, one_pow, one_pow, one_zpow]
            rw [h1, toAdd_one]
          have hq2_zero : ∀ c₁ : K1, toAdd (Tχ (ι₁ c₁) v0 (ι₁ c₁)) = 0 := fun c₁ => by
            have h1 : Tχ (ι₁ c₁) v0 (ι₁ c₁) = 1 := by
              change χD (∏ i : Fin mW, ∏ j : Fin mW, ∏ k : Fin mW,
                tripleV h3 (ι₁ c₁ i) (v0 j) (ι₁ c₁ k) ^ W.c (i.succ, j.succ, k.succ)) = 1
              rw [map_prod]; refine Finset.prod_eq_one fun i _ => ?_
              rw [map_prod]; refine Finset.prod_eq_one fun j _ => ?_
              rw [map_prod]; refine Finset.prod_eq_one fun k _ => ?_
              dsimp only [v0, ι₁, rowVec, MonoidHom.comp_apply, Subgroup.coe_subtype]
              rw [rowVecHom_apply, rowVecHom_apply, rowVecHom_apply, htr_pow, map_zpow χD,
                map_pow χD, map_pow χD, map_pow χD, hkillD', one_pow, one_pow, one_pow, one_zpow]
            rw [h1, toAdd_one]
          have hfun : (fun c₁ : K1 => χ (ModPVec.mk p (val1 c₁))) =
              fun c₁ : K1 => χ (ModPVec.mk p (homPart c₁)) +
                (toAdd (Tχ v0 (ι₁ c₁) v0) + toAdd (Tχ (ι₁ c₁) v0 v0)) :=
            funext fun c₁ => by
              rw [hsplit_val c₁]
              change χ (ModPVec.mk p (homPart c₁)) +
                toAdd (χD (T (v0 * ι₁ c₁) (v0 * ι₁ c₁) (v0 * ι₁ c₁))) = _
              rw [hexpand c₁, hq1_zero, hq2_zero, add_zero, add_zero]
          rw [hfun]
          exact hhom1.add (hlin_a.add hlin_b)
      have hstep1_poly : Nat.card K1 ≤ p ^ (δ' + 1) * Nat.card {c₁ : K1 // val1 c₁ = 1} := by
        have h := card_zeros_elem_poly_one_distinguished hK1_pg (DPrime_pow_p h3 eD hpr1_n)
          δ' hcardD' (d_lo := 1) (d_hi := 2) (by norm_num) dStar val1 hval1_one
          (fun χ => (hval1_poly χ).1) (fun χ hk => (hval1_poly χ).2 hk)
        simpa [one_mul] using h
      have hstep1 : Nat.card Row ≤
          orderOf z0 * p ^ (δ' + 1) * Nat.card {c₁ : K1 // val1 c₁ = 1} :=
        hstep1_lin.trans (by
          calc orderOf z0 * Nat.card K1
              ≤ orderOf z0 * (p ^ (δ' + 1) * Nat.card {c₁ : K1 // val1 c₁ = 1}) :=
                Nat.mul_le_mul_left _ hstep1_poly
            _ = _ := by ring)
      -- **Step 2:** for EACH Step-1 zero `c₁ : {c₁ : K1 // val1 c₁ = 1}`, vary `(x, c₂, sh)`.
      have hstep2 : ∀ c₁ : {c₁ : K1 // val1 c₁ = 1},
          Nat.card (Hab p G r × Row × Short) ≤
            (p * (orderOf z1 * orderOf z2) * p ^ (2 * δ')) *
              Nat.card {w₂ : Hab p G r × Row × Short // mkVal ((c₀, c₁.1.1), w₂) = 1} :=
        fun c₁ => s3_t3_m3_step2 hP h3 eD hq W hr hpr1_n f hdiv hm3 ht3 e proj0
          hproj0_z1 hproj0_z2 hcard_ker_proj0 δ' hcardD' c₀ c₁.1.1 (congrArg Subtype.val c₁.2)
      -- Combine Step 1 and Step 2 for fixed `c₀`!
      have hsum_c1 :
          Nat.card {c₁ : K1 // val1 c₁ = 1} * Nat.card (Hab p G r × Row × Short) ≤
            (p * (orderOf z1 * orderOf z2) * p ^ (2 * δ')) *
              Nat.card {w : Row × (Hab p G r × Row × Short) // mkVal ((c₀, w.1), w.2) = 1} := by
        let S1 := {c₁ : K1 // val1 c₁ = 1}
        have hsum_le :
            ∑ c₁ : S1, Nat.card (Hab p G r × Row × Short) ≤
              ∑ c₁ : S1, (p * (orderOf z1 * orderOf z2) * p ^ (2 * δ')) *
                Nat.card {w₂ : Hab p G r × Row × Short // mkVal ((c₀, c₁.1.1), w₂) = 1} :=
          Finset.sum_le_sum fun c₁ _ => hstep2 c₁
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
          ← Finset.mul_sum] at hsum_le
        refine hsum_le.trans (Nat.mul_le_mul_left _ ?_)
        rw [← Nat.card_sigma]
        refine Nat.card_le_card_of_injective
          (fun p' : (c₁ : S1) × {w₂ : Hab p G r × Row × Short //
              mkVal ((c₀, c₁.1.1), w₂) = 1} =>
            ⟨(p'.1.1.1, p'.2.1), p'.2.2⟩)
          (by
            rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
            simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
            obtain rfl : a1 = b1 := Subtype.ext (Subtype.ext h.1)
            exact Sigma.ext rfl (heq_of_eq (Subtype.ext h.2)))
      set N0 := Nat.card {w : Row × (Hab p G r × Row × Short) // mkVal ((c₀, w.1), w.2) = 1}
      calc Nat.card (Row × (Hab p G r × Row × Short))
          = Nat.card Row * Nat.card (Hab p G r × Row × Short) := Nat.card_prod _ _
        _ ≤ (orderOf z0 * p ^ (δ' + 1) * Nat.card {c₁ : K1 // val1 c₁ = 1}) *
              Nat.card (Hab p G r × Row × Short) := Nat.mul_le_mul_right _ hstep1
        _ = orderOf z0 * p ^ (δ' + 1) *
              (Nat.card {c₁ : K1 // val1 c₁ = 1} * Nat.card (Hab p G r × Row × Short)) := by ring
        _ ≤ orderOf z0 * p ^ (δ' + 1) *
              ((p * (orderOf z1 * orderOf z2) * p ^ (2 * δ')) * N0) :=
              Nat.mul_le_mul_left _ hsum_c1
        _ = (Nat.card (YQuot h3 hpr1_n) * p ^ (2 + 3 * δ')) * N0 := by
              rw [hcardY_prod]
              have hpow : p ^ (δ' + 1) * p * p ^ (2 * δ') = p ^ (2 + 3 * δ') := by
                rw [← pow_succ, ← pow_add]; congr 1; omega
              calc orderOf z0 * p ^ (δ' + 1) *
                    (p * (orderOf z1 * orderOf z2) * p ^ (2 * δ') * N0)
                  = orderOf z0 * (orderOf z1 * orderOf z2) *
                      (p ^ (δ' + 1) * p * p ^ (2 * δ')) * N0 := by ring
                _ = (orderOf z0 * (orderOf z1 * orderOf z2) *
                      p ^ (2 + 3 * δ')) * N0 := by rw [hpow]
    -- Sum `hfix0` over all `c₀ : Row`!
    have hsum0 : ∑ c₀ : Row, Nat.card (Row × (Hab p G r × Row × Short)) ≤
        ∑ c₀ : Row, (Nat.card (YQuot h3 hpr1_n) * p ^ (2 + 3 * δ')) *
          Nat.card {w : Row × (Hab p G r × Row × Short) // mkVal ((c₀, w.1), w.2) = 1} :=
      Finset.sum_le_sum fun c₀ _ => hfix0 c₀
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      ← Finset.mul_sum] at hsum0
    have hdom_eq : Nat.card ((Row × Row) × (Hab p G r × Row × Short)) =
        Nat.card Row * Nat.card (Row × (Hab p G r × Row × Short)) := by
      simp only [Nat.card_prod]; ring
    have hsig_eq : (∑ c₀ : Row,
          Nat.card {w : Row × (Hab p G r × Row × Short) // mkVal ((c₀, w.1), w.2) = 1}) =
        Nat.card {w : (Row × Row) × (Hab p G r × Row × Short) // mkVal w = 1} := by
      rw [← Nat.card_sigma]
      exact Nat.card_congr
        { toFun := fun ⟨c₀, ⟨⟨c₁, w₂⟩, h⟩⟩ => ⟨((c₀, c₁), w₂), h⟩
          invFun := fun ⟨⟨⟨c₀, c₁⟩, w₂⟩, h⟩ => ⟨c₀, ⟨(c₁, w₂), h⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hdom_eq, ← hsig_eq]
    exact hsum0
  -- Transfer from `dom(Φ)` → `Hab × V^mW` (mod `nA`) → `Hab × V^mW` (exact `= 1`) → `FibreBoundWF`!
  have hbound_nA : Nat.card (Hab p G r × (Fin mW → V)) ≤
      (Nat.card (YQuot h3 hpr1_n) * p ^ (2 + 3 * δ')) *
        Nat.card {xv : Hab p G r × (Fin mW → V) //
          sliceValueHabE h3 eD hr hq W hpr1_n f xv.1 xv.2 ∈ nAInE h3 hpr1_n} := by
    refine (density_of_pullback Φ hΦ_surj
      (fun xv => sliceValueHabE h3 eD hr hq W hpr1_n f xv.1 xv.2 ∈ nAInE h3 hpr1_n)
      (Nat.card (YQuot h3 hpr1_n) * p ^ (2 + 3 * δ'))).mp ?_
    refine hbound_dom.trans (Nat.mul_le_mul_left _ (le_of_eq (Nat.card_congr
      (Equiv.subtypeEquivRight fun w => QuotientGroup.eq_one_iff _))))
  rw [card_sliceValueHabE_mem_nAInE h3 eD hr hq W hpr1_n f hdiv] at hbound_nA
  have hbound_exact : Nat.card (Hab p G r × (Fin mW → V)) ≤
      (Nat.card (ESub p h3 r) * p ^ (mI p h3 r + sI p G r)) *
        Nat.card {xv : Hab p G r × (Fin mW → V) //
          sliceValueHabE h3 eD hr hq W hpr1_n f xv.1 xv.2 = 1} := by
    have hpow_le : p ^ (2 + 3 * δ') ≤ p ^ (mI p h3 r + sI p G r + δ') :=
      Nat.pow_le_pow_right hp.pos (by omega)
    calc Nat.card (Hab p G r × (Fin mW → V))
        ≤ Nat.card (YQuot h3 hpr1_n) * p ^ (2 + 3 * δ') *
            (Nat.card (nAInE h3 hpr1_n) *
              Nat.card {xv : Hab p G r × (Fin mW → V) //
                sliceValueHabE h3 eD hr hq W hpr1_n f xv.1 xv.2 = 1}) := hbound_nA
      _ ≤ Nat.card (YQuot h3 hpr1_n) * p ^ (mI p h3 r + sI p G r + δ') *
            (Nat.card (nAInE h3 hpr1_n) *
              Nat.card {xv : Hab p G r × (Fin mW → V) //
                sliceValueHabE h3 eD hr hq W hpr1_n f xv.1 xv.2 = 1}) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow_le)
      _ = (Nat.card (ESub p h3 r) * p ^ (mI p h3 r + sI p G r)) *
            Nat.card {xv : Hab p G r × (Fin mW → V) //
              sliceValueHabE h3 eD hr hq W hpr1_n f xv.1 xv.2 = 1} := by
            rw [card_ESub_eq_card_nAInE_mul_YQuot_DPrime h3 hpr1_n, hcardD', pow_add]; ring
  have hbound_H := (card_HSub_mul_of_sliceValueHabE h3 eD hr hsmith hpr1_n hf 1
    (Nat.card (ESub p h3 r) * p ^ (mI p h3 r + sI p G r))).mpr
    (by rwa [mul_one])
  rw [mul_one, card_HSub_eq_mul_ESub hP h3 eD r] at hbound_H
  have hpos : 0 < Nat.card (ESub p h3 r) * p ^ (mI p h3 r + sI p G r) :=
    Nat.mul_pos Nat.card_pos (pow_pos hp.pos _)
  have h1 : Nat.card G ^ mW ≤
      Nat.card {z : HSub p G r × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1} :=
    Nat.le_of_mul_le_mul_right (by linarith) hpos
  unfold FibreBoundWF
  exact h1.trans (Nat.card_le_card_of_injective (fun z => ⟨((z.1.1 : G), z.1.2), z.2⟩)
    fun a b h => by
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
      exact Subtype.ext (Prod.ext (Subtype.ext h.1) h.2))

end AmitClass3Rank2
