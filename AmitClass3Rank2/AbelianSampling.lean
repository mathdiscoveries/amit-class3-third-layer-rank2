/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.ScalarLift
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.PGroup

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite abelian `p`-group sampling, shift-fill counting, and polynomial conversion

This module supplies the bridge between finite class-three `p`-group word equations and the
integral polynomial zero-counting theorems (`ScalarDensity`, `QuadraticLift`, `SupportBound`):

1. **Fiber & shift-fill counting:**
   - `card_filter_of_surjective_hom`: surjective group homomorphisms preserve filter densities.
   - `card_filter_le_mul_card_zeros_of_shift`: shifting by a subgroup whose image contains the
     error and lies in `M` bounds the zero count from below by `S.card / |M|`.
   - `card_filter_castVec`: projecting `(Fin N → ZMod (p ^ E)) → (Fin N → ZMod (p ^ t))`
     preserves filter densities for `t ≤ E`.
2. **Finite abelian `p`-group structure:**
   - `exists_mulEquiv_zmod_pow_of_isCyclic`: cyclic `p`-group `≃* Multiplicative (ZMod (p ^ d))`.
   - `exists_mulEquiv_pi_zmod_pow`: finite abelian `p`-group `≃* ∏ Multiplicative (ZMod (p ^ e_i))`.
   - `card_hom_zmod_pow_eq_card_torsion`: `|Hom(W, ZMod (p ^ t))| = |W[p ^ t]|`.
   - `exists_cyclic_direct_factor_of_exp`: splits a maximal-order cyclic direct factor `⟨δ⟩ ⊕ P₀`.
3. **Generator sampling & polynomial conversion:**
   - `genHom` maps `Multiplicative (Fin N → ZMod m)` onto the abelian group `H` when `m ≠ 0`
     and the list `g` generates `H` with `g i ^ m = 1` for each `i`.
   - `linPoly`, `quadPoly`, `cubicPoly` give homogeneous integral polynomials of degrees
     `1`, `2`, `3` for linear maps and the diagonal evaluations of bilinear and trilinear maps.
-/

public section

namespace AmitClass3Rank2

open MvPolynomial Multiplicative

/-! ### 1. Surjective homomorphism and shift-fill counting -/

/-- A surjective homomorphism between finite groups preserves the density of any predicate. -/
theorem card_filter_of_surjective_hom {H K : Type*} [Group H] [Group K] [Fintype H] [Fintype K]
    (φ : H →* K) (hsurj : Function.Surjective φ) (P : K → Prop) [DecidablePred P] :
    Fintype.card K * (Finset.univ.filter fun h : H => P (φ h)).card =
      Fintype.card H * (Finset.univ.filter fun k : K => P k).card := by
  classical
  have hker_card : ∀ k : K,
      (Finset.univ.filter fun h : H => φ h = k).card = Nat.card φ.ker := by
    intro k
    obtain ⟨h₀, rfl⟩ := hsurj k
    have heq : (Finset.univ.filter fun h : H => φ h = φ h₀).card =
        Fintype.card {h : H // φ h = φ h₀} := (Fintype.card_subtype _).symm
    rw [heq, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun ⟨h, hh⟩ => ⟨h₀⁻¹ * h, by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hh, inv_mul_cancel]⟩
        invFun := fun ⟨x, hx⟩ => ⟨h₀ * x, by
          rw [map_mul, MonoidHom.mem_ker.mp hx, mul_one]⟩
        left_inv := fun ⟨h, _⟩ => Subtype.ext (mul_inv_cancel_left h₀ h)
        right_inv := fun ⟨x, _⟩ => Subtype.ext (inv_mul_cancel_left h₀ x) }
  have hfib : (Finset.univ.filter fun h : H => P (φ h)).card =
      (Finset.univ.filter fun k : K => P k).card * Nat.card φ.ker := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (g := φ) (f := fun _ => (1 : ℕ))
      (s := Finset.univ.filter fun h : H => P (φ h))
      (t := Finset.univ.filter fun k : K => P k)
      (fun h hh => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hh).2⟩)]
    have hinner : ∀ k ∈ Finset.univ.filter (fun k : K => P k),
        (∑ h ∈ (Finset.univ.filter fun h : H => P (φ h)).filter (fun h => φ h = k), 1) =
          Nat.card φ.ker := by
      intro k hk
      rw [← Finset.card_eq_sum_ones, ← hker_card k]
      congr 1; ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h1 => h1.2, fun h2 => ⟨by rw [h2]; exact (Finset.mem_filter.mp hk).2, h2⟩⟩
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  have hlag : Fintype.card H = Fintype.card K * Nat.card φ.ker := by
    have htop := hfib
    -- Specialize by taking the trivial predicate directly
    have h1 : (Finset.univ : Finset H).card =
        (Finset.univ : Finset K).card * Nat.card φ.ker := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
        (g := φ) (f := fun _ => (1 : ℕ)) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      have h2 : ∀ k ∈ (Finset.univ : Finset K),
          (∑ _h ∈ Finset.univ.filter (fun h : H => φ h = k), 1) = Nat.card φ.ker := fun k _ => by
        rw [← Finset.card_eq_sum_ones, hker_card k]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
    simpa only [Finset.card_univ] using h1
  rw [hfib, hlag]
  ring

/-- **Shift-fill counting lemma.** If shifting `ω` by `t : T` permutes `Ω` and multiplies
`F ω` by `L ω t`, and on a set `S ⊆ Ω` the value `F ω` lies in `(L ω).range ≤ M`, then
`S.card ≤ |M| * #{ω | F ω = 1}`. -/
theorem card_filter_le_mul_card_zeros_of_shift {Ω T Z : Type*}
    [Fintype Ω] [Fintype T] [Finite Z] [Group T] [Group Z] [DecidableEq Z]
    (F : Ω → Z) (shift : Ω → T → Ω) (L : Ω → (T →* Z))
    (S : Finset Ω) (M : Subgroup Z)
    (hbij : ∀ t : T, Function.Bijective fun ω => shift ω t)
    (hshift : ∀ ω t, F (shift ω t) = F ω * L ω t)
    (hS : ∀ ω ∈ S, F ω ∈ (L ω).range ∧ (L ω).range ≤ M) :
    S.card ≤ Nat.card M * (Finset.univ.filter fun ω : Ω => F ω = 1).card := by
  classical
  have hTpos : 0 < Fintype.card T := Fintype.card_pos
  have hdouble : Fintype.card T * (Finset.univ.filter fun ω : Ω => F ω = 1).card =
      ∑ ω : Ω, (Finset.univ.filter fun t : T => F ω * L ω t = 1).card := by
    calc Fintype.card T * (Finset.univ.filter fun ω : Ω => F ω = 1).card
        = ∑ _t : T, (Finset.univ.filter fun ω : Ω => F ω = 1).card := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = ∑ t : T, (Finset.univ.filter fun ω : Ω => F (shift ω t) = 1).card := by
            refine Finset.sum_congr rfl fun t _ => ?_
            symm
            let e := Equiv.ofBijective (fun ω => shift ω t) (hbij t)
            refine Finset.card_bij (fun ω _ => e ω)
              (fun ω hω => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2⟩)
              (fun _ _ _ _ h => e.injective h)
              (fun ω' hω' => ⟨e.symm ω', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                change F (e (e.symm ω')) = 1
                rw [e.apply_symm_apply]
                exact (Finset.mem_filter.mp hω').2⟩, e.apply_symm_apply ω'⟩)
      _ = ∑ t : T, ∑ ω : Ω, if F (shift ω t) = 1 then 1 else 0 := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.card_filter]
      _ = ∑ ω : Ω, ∑ t : T, if F (shift ω t) = 1 then 1 else 0 := Finset.sum_comm
      _ = ∑ ω : Ω, (Finset.univ.filter fun t : T => F ω * L ω t = 1).card := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            simp_rw [hshift, Finset.card_filter]
  have hinner : ∀ ω ∈ S,
      Fintype.card T ≤ Nat.card M * (Finset.univ.filter fun t : T => F ω * L ω t = 1).card := by
    intro ω hω
    obtain ⟨hmem, hle⟩ := hS ω hω
    have hinv_mem : (F ω)⁻¹ ∈ (L ω).range := inv_mem hmem
    obtain ⟨t₀, ht₀⟩ := hinv_mem
    have hker_eq : (Finset.univ.filter fun t : T => F ω * L ω t = 1).card =
        Nat.card (L ω).ker := by
      have h1 : (Finset.univ.filter fun t : T => F ω * L ω t = 1).card =
          Fintype.card {t : T // F ω * L ω t = 1} := (Fintype.card_subtype _).symm
      rw [h1, ← Nat.card_eq_fintype_card]
      refine Nat.card_congr
        { toFun := fun ⟨t, ht⟩ => ⟨t₀⁻¹ * t, by
            rw [MonoidHom.mem_ker, map_mul, map_inv, ht₀, inv_inv]
            exact ht⟩
          invFun := fun ⟨k, hk⟩ => ⟨t₀ * k, by
            rw [map_mul, MonoidHom.mem_ker.mp hk, mul_one, ht₀, mul_inv_cancel]⟩
          left_inv := fun ⟨t, _⟩ => Subtype.ext (mul_inv_cancel_left t₀ t)
          right_inv := fun ⟨k, _⟩ => Subtype.ext (inv_mul_cancel_left t₀ k) }
    rw [hker_eq]
    have : Finite (L ω).range := Finite.of_surjective _ (L ω).rangeRestrict_surjective
    have hlag : Fintype.card T = Nat.card (L ω).range * Nat.card (L ω).ker := by
      rw [← Nat.card_eq_fintype_card, mul_comm]
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (L ω).ker
      have h2 : Nat.card (T ⧸ (L ω).ker) = Nat.card (L ω).range :=
        Nat.card_congr (QuotientGroup.quotientKerEquivRange (L ω)).toEquiv
      rw [h2, mul_comm] at h1
      exact h1
    rw [hlag]
    exact Nat.mul_le_mul_right _
      (Nat.card_mono (Set.toFinite _) (show ((L ω).range : Set Z) ⊆ (M : Set Z) from hle))
  have hsum : Fintype.card T * S.card ≤
      Nat.card M * (Fintype.card T * (Finset.univ.filter fun ω : Ω => F ω = 1).card) := by
    rw [hdouble, Finset.mul_sum]
    calc Fintype.card T * S.card
        = ∑ _ω ∈ S, Fintype.card T := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ ω ∈ S, Nat.card M * (Finset.univ.filter fun t : T => F ω * L ω t = 1).card :=
          Finset.sum_le_sum hinner
      _ ≤ ∑ ω : Ω, Nat.card M * (Finset.univ.filter fun t : T => F ω * L ω t = 1).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  exact Nat.le_of_mul_le_mul_left (by simpa [mul_left_comm] using hsum) hTpos

/-- Projecting `(Fin N → ZMod (p ^ E))` to `(Fin N → ZMod (p ^ t))` for `t ≤ E` preserves
the density of any predicate. -/
theorem card_filter_castVec {N p t E : ℕ} [Fact p.Prime] (hle : t ≤ E)
    (P : (Fin N → ZMod (p ^ t)) → Prop) [DecidablePred P] :
    (p ^ t) ^ N * (Finset.univ.filter fun z : Fin N → ZMod (p ^ E) =>
        P (fun i => ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ t)) (z i))).card =
      (p ^ E) ^ N * (Finset.univ.filter fun u : Fin N → ZMod (p ^ t) => P u).card := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  have : NeZero (p ^ E) := ⟨pow_ne_zero E hp.ne_zero⟩
  let φ : Multiplicative (Fin N → ZMod (p ^ E)) →* Multiplicative (Fin N → ZMod (p ^ t)) :=
    AddMonoidHom.toMultiplicative
      { toFun := fun z i => ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ t)) (z i)
        map_zero' := by funext i; simp
        map_add' := fun a b => by
          funext i
          exact map_add (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ t))) (a i) (b i) }
  have hsurj : Function.Surjective φ := by
    intro u
    refine ⟨ofAdd fun i => ((toAdd u i).val : ZMod (p ^ E)), ?_⟩
    apply toAdd.injective
    funext i
    change ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ t)) ((toAdd u i).val : ZMod (p ^ E)) =
      toAdd u i
    rw [map_natCast, ZMod.natCast_zmod_val]
  have h := card_filter_of_surjective_hom φ hsurj (fun u => P (toAdd u))
  have hcard1 : Fintype.card (Multiplicative (Fin N → ZMod (p ^ t))) = (p ^ t) ^ N := by
    rw [Fintype.card_congr Multiplicative.toAdd, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hcard2 : Fintype.card (Multiplicative (Fin N → ZMod (p ^ E))) = (p ^ E) ^ N := by
    rw [Fintype.card_congr Multiplicative.toAdd, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [hcard1, hcard2] at h
  have hf1 : (Finset.univ.filter fun h : Multiplicative (Fin N → ZMod (p ^ E)) => P (toAdd (φ h))).card =
      (Finset.univ.filter fun z : Fin N → ZMod (p ^ E) =>
        P (fun i => ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ t)) (z i))).card := by
    refine Finset.card_bij (fun h _ => toAdd h)
      (fun _ hh => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hh).2⟩)
      (fun _ _ _ _ h => toAdd.injective h)
      (fun z hz => ⟨ofAdd z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩, rfl⟩)
  have hf2 : (Finset.univ.filter fun k : Multiplicative (Fin N → ZMod (p ^ t)) => P (toAdd k)).card =
      (Finset.univ.filter fun u : Fin N → ZMod (p ^ t) => P u).card := by
    refine Finset.card_bij (fun k _ => toAdd k)
      (fun _ hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ _ _ h => toAdd.injective h)
      (fun u hu => ⟨ofAdd u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, rfl⟩)
  rw [hf1, hf2] at h
  exact h

/-! ### 2. Finite abelian `p`-group structure -/

/-- A cyclic finite `p`-group of order `p ^ d` is isomorphic to `Multiplicative (ZMod (p ^ d))`. -/
theorem exists_mulEquiv_zmod_pow_of_isCyclic {p : ℕ} [Fact p.Prime] {D : Type*} [Group D]
    [Finite D] (hP : IsPGroup p D) (hcyc : IsCyclic D) :
    ∃ d : ℕ, Nat.card D = p ^ d ∧ Nonempty (D ≃* Multiplicative (ZMod (p ^ d))) := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨d, hd⟩ := hP.exists_card_eq
  have : NeZero (p ^ d) := ⟨pow_ne_zero d hp.ne_zero⟩
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  have hord : orderOf g = p ^ d := by
    rw [← Nat.card_zpowers, ← hd]
    have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ => hg x
    rw [htop]
    exact Nat.card_congr Subgroup.topEquiv.toEquiv
  have hgpow : g ^ (p ^ d) = 1 := by rw [← hord]; exact pow_orderOf_eq_one g
  let φ : Multiplicative (ZMod (p ^ d)) →* D :=
    { toFun := fun x => g ^ (toAdd x).val
      map_one' := by simp
      map_mul' := fun x y => by
        rw [toAdd_mul, ZMod.val_add, ← pow_add]
        have hdiv := Nat.div_add_mod ((toAdd x).val + (toAdd y).val) (p ^ d)
        conv_rhs => rw [← hdiv, pow_add, pow_mul, hgpow, one_pow, one_mul] }
  have hinj : Function.Injective φ := by
    intro x y hxy
    have h1 : g ^ ((toAdd x).val : ℤ) = g ^ ((toAdd y).val : ℤ) := by
      have hxy' : g ^ (toAdd x).val = g ^ (toAdd y).val := hxy
      simpa only [zpow_natCast] using hxy'
    have h2 : g ^ (((toAdd x).val : ℤ) - ((toAdd y).val : ℤ)) = 1 := by
      rw [zpow_sub, h1, mul_inv_cancel]
    have hdvd : (p ^ d : ℤ) ∣ ((toAdd x).val : ℤ) - ((toAdd y).val : ℤ) := by
      have h3 := orderOf_dvd_iff_zpow_eq_one.mpr h2
      rw [hord, Nat.cast_pow] at h3
      exact h3
    have hlt1 : (toAdd x).val < p ^ d := (toAdd x).val_lt
    have hlt2 : (toAdd y).val < p ^ d := (toAdd y).val_lt
    have hval : (toAdd x).val = (toAdd y).val := by
      obtain ⟨k, hk⟩ := hdvd
      have hk0 : k = 0 := by nlinarith
      subst hk0; omega
    exact toAdd.injective (ZMod.val_injective _ hval)
  have hsurj : Function.Surjective φ := by
    have := Fintype.ofFinite D
    have hcard : Fintype.card (Multiplicative (ZMod (p ^ d))) = Fintype.card D := by
      rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card, ← Nat.card_eq_fintype_card, hd]
    exact (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard⟩ |>.2
  exact ⟨d, hd, ⟨(MulEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm⟩⟩

/-- Any finite commutative `p`-group is isomorphic to a finite product of
`Multiplicative (ZMod (p ^ e i))` with `1 ≤ e i`. -/
theorem exists_mulEquiv_pi_zmod_pow {p : ℕ} [Fact p.Prime] {P : Type*} [CommGroup P] [Finite P]
    (hP : IsPGroup p P) :
    ∃ (r : ℕ) (e : Fin r → ℕ), (∀ i, 1 ≤ e i) ∧
      Nonempty (P ≃* ((i : Fin r) → Multiplicative (ZMod (p ^ e i)))) := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨ι, hι, n, hn, ⟨f⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite P
  have := hι
  have hP' : IsPGroup p ((i : ι) → Multiplicative (ZMod (n i))) := hP.of_equiv f
  have hex : ∀ i : ι, ∃ k : ℕ, 1 ≤ k ∧ n i = p ^ k := by
    intro i
    have : NeZero (n i) := ⟨by have := hn i; omega⟩
    let x : (j : ι) → Multiplicative (ZMod (n j)) := Pi.mulSingle i (ofAdd 1)
    obtain ⟨m, hm⟩ := hP'.exists_orderOf_eq_pow x
    have hord : orderOf x = n i := by
      have h1 : ∀ k : ℕ, x ^ k = 1 ↔ n i ∣ k := fun k => by
        constructor
        · intro hk
          have hi := congrFun hk i
          simp only [Pi.pow_apply, x, Pi.mulSingle_eq_same, Pi.one_apply] at hi
          have hi' : (k : ZMod (n i)) = 0 := by
            have := congrArg toAdd hi
            simpa [toAdd_pow, smul_eq_mul] using this
          exact (ZMod.natCast_eq_zero_iff k (n i)).mp hi'
        · intro hdvd
          funext j
          by_cases hj : j = i
          · subst hj
            simp only [Pi.pow_apply, x, Pi.mulSingle_eq_same, Pi.one_apply]
            apply toAdd.injective
            simpa [toAdd_pow, smul_eq_mul] using (ZMod.natCast_eq_zero_iff k (n j)).mpr hdvd
          · simp [x, hj]
      exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((h1 (n i)).mpr dvd_rfl))
        ((h1 (orderOf x)).mp (pow_orderOf_eq_one x))
    have hni : n i = p ^ m := hord.symm.trans hm
    have hm1 : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      subst hm0
      simp only [pow_zero] at hni
      have := hn i
      omega
    exact ⟨m, hm1, hni⟩
  choose e he1 hne using hex
  let eqFin : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let e' : Fin (Fintype.card ι) → ℕ := fun j => e (eqFin.symm j)
  refine ⟨Fintype.card ι, e', fun j => he1 (eqFin.symm j), ⟨?_⟩⟩
  let f1 : ((i : ι) → Multiplicative (ZMod (n i))) ≃*
      ((i : ι) → Multiplicative (ZMod (p ^ e i))) :=
    MulEquiv.piCongrRight fun i =>
      (ZMod.ringEquivCongr (hne i)).toAddEquiv.toMultiplicative
  let f2 : ((i : ι) → Multiplicative (ZMod (p ^ e i))) ≃*
      ((j : Fin (Fintype.card ι)) → Multiplicative (ZMod (p ^ e' j))) :=
    { Equiv.piCongrLeft' (fun i => Multiplicative (ZMod (p ^ e i))) eqFin with
      map_mul' := fun _ _ => rfl }
  exact (f.trans f1).trans f2

/-- For a finite abelian `p`-group `W`, `|Hom(W, ZMod (p ^ t))| = |W[p ^ t]|`. -/
theorem card_hom_zmod_pow_eq_card_torsion {p : ℕ} [Fact p.Prime] {W : Type*} [CommGroup W]
    [Finite W] (hW : IsPGroup p W) (t : ℕ) :
    Nat.card (W →* Multiplicative (ZMod (p ^ t))) =
      Nat.card {w : W // w ^ (p ^ t) = 1} := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  obtain ⟨r, e, _, ⟨f⟩⟩ := exists_mulEquiv_pi_zmod_pow hW
  have : ∀ i : Fin r, NeZero (p ^ e i) := fun i => ⟨pow_ne_zero (e i) hp.ne_zero⟩
  let P := (i : Fin r) → Multiplicative (ZMod (p ^ e i))
  -- Both sides transport across f : W ≃* P
  have h1 : Nat.card (W →* Multiplicative (ZMod (p ^ t))) =
      Nat.card (P →* Multiplicative (ZMod (p ^ t))) := by
    refine Nat.card_congr
      { toFun := fun φ => φ.comp f.symm.toMonoidHom
        invFun := fun ψ => ψ.comp f.toMonoidHom
        left_inv := fun φ => by ext w; simp
        right_inv := fun ψ => by ext x; simp }
  have h2 : Nat.card {w : W // w ^ (p ^ t) = 1} = Nat.card {x : P // x ^ (p ^ t) = 1} := by
    refine Nat.card_congr (f.toEquiv.subtypeEquiv fun w => ?_)
    change w ^ (p ^ t) = 1 ↔ (f w) ^ (p ^ t) = 1
    rw [← map_pow, map_eq_one_iff f f.injective]
  rw [h1, h2]
  -- Factor both sides over i : Fin r
  have hhom : Nat.card (P →* Multiplicative (ZMod (p ^ t))) =
      ∏ i : Fin r, Nat.card (Multiplicative (ZMod (p ^ e i)) →* Multiplicative (ZMod (p ^ t))) := by
    rw [← Nat.card_pi]
    refine Nat.card_congr
      { toFun := fun φ i => φ.comp (MonoidHom.mulSingle (fun j => Multiplicative (ZMod (p ^ e j))) i)
        invFun := fun ψ =>
          { toFun := fun x => ∏ i : Fin r, ψ i (x i)
            map_one' := Finset.prod_eq_one fun i _ => map_one (ψ i)
            map_mul' := fun x y => by
              change ∏ i : Fin r, ψ i (x i * y i) = (∏ i : Fin r, ψ i (x i)) * ∏ i : Fin r, ψ i (y i)
              rw [← Finset.prod_mul_distrib]
              exact Finset.prod_congr rfl fun i _ => map_mul (ψ i) _ _ }
        left_inv := fun φ => by
          refine MonoidHom.ext fun x => ?_
          have hx : x = ∏ i : Fin r, Pi.mulSingle i (x i) := by
            funext j
            rw [Finset.prod_apply, Finset.prod_eq_single j]
            · simp
            · intro i _ hij; simp [Pi.mulSingle_eq_of_ne hij.symm]
            · intro h; exact absurd (Finset.mem_univ j) h
          conv_rhs => rw [hx, map_prod]
          rfl
        right_inv := fun ψ => by
          refine funext fun i => MonoidHom.ext fun a => ?_
          change ∏ j, ψ j ((Pi.mulSingle i a : ∀ j, Multiplicative (ZMod (p ^ e j))) j) = ψ i a
          rw [Finset.prod_eq_single i]
          · simp
          · intro j _ hji; simp [Pi.mulSingle_eq_of_ne hji]
          · intro h; exact absurd (Finset.mem_univ i) h }
  have htor : Nat.card {x : P // x ^ (p ^ t) = 1} =
      ∏ i : Fin r, Nat.card {a : Multiplicative (ZMod (p ^ e i)) // a ^ (p ^ t) = 1} := by
    rw [← Nat.card_pi]
    refine Nat.card_congr
      { toFun := fun ⟨x, hx⟩ i => ⟨x i, by
          exact congrFun hx i⟩
        invFun := fun y => ⟨fun i => (y i).1, by
          funext i; exact (y i).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hhom, htor]
  refine Finset.prod_congr rfl fun i _ => ?_
  -- Each factor: |Hom(ZMod (p^a), ZMod (p^t))| = p ^ min(a, t) = |{x : ZMod (p^a) | p^t * x = 0}|
  set a := e i
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have hfactor1 : Nat.card (Multiplicative (ZMod (p ^ a)) →* Multiplicative (ZMod (p ^ t))) =
      Nat.card {c : ZMod (p ^ t) // (p ^ a : ℕ) • c = 0} := by
    refine Nat.card_congr
      { toFun := fun φ => ⟨toAdd (φ (ofAdd 1)), by
          have h0 : (ofAdd (1 : ZMod (p ^ a))) ^ (p ^ a) = 1 := by
            apply toAdd.injective; simp [toAdd_pow]
          have h1 := congrArg (fun z => toAdd (φ z)) h0
          simpa [map_pow, toAdd_pow] using h1⟩
        invFun := fun ⟨c, hc⟩ =>
          { toFun := fun x => ofAdd ((toAdd x).val • c)
            map_one' := by simp
            map_mul' := fun x y => by
              rw [toAdd_mul, ZMod.val_add, ← ofAdd_add, ← add_nsmul]
              congr 1
              have hdiv := Nat.div_add_mod ((toAdd x).val + (toAdd y).val) (p ^ a)
              conv_rhs => rw [← hdiv, add_nsmul, mul_nsmul, hc, smul_zero, zero_add] }
        left_inv := fun φ => by
          refine MonoidHom.ext fun x => ?_
          dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
          have hx : x = (ofAdd (1 : ZMod (p ^ a))) ^ ZMod.val (toAdd x) := by
            apply toAdd.injective
            simp
          conv_rhs => rw [hx, map_pow]
          apply toAdd.injective
          simp [toAdd_pow]
        right_inv := fun ⟨c, _⟩ => by
          apply Subtype.ext
          dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
          by_cases ha0 : p ^ a = 1
          · have hc0 : c = 0 := by simpa [ha0] using ‹(p ^ a : ℕ) • c = 0›
            simp [hc0]
          · have h1 : (1 : ZMod (p ^ a)).val = 1 := ZMod.val_one_eq_one_mod _ |>.trans (Nat.mod_eq_of_lt (by
              have := NeZero.pos (p ^ a); omega))
            simp [h1] }
  have hfactor2 : Nat.card {x : Multiplicative (ZMod (p ^ a)) // x ^ (p ^ t) = 1} =
      Nat.card {x : ZMod (p ^ a) // (p ^ t : ℕ) • x = 0} := by
    refine Nat.card_congr
      { toFun := fun ⟨x, hx⟩ => ⟨toAdd x, by simpa [toAdd_pow] using congrArg toAdd hx⟩
        invFun := fun ⟨x, hx⟩ => ⟨ofAdd x, by apply toAdd.injective; simpa [toAdd_pow] using hx⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hcard_tor : ∀ u v : ℕ,
      Nat.card {c : ZMod (p ^ u) // (p ^ v : ℕ) • c = 0} = p ^ min u v := by
    intro u v
    have : NeZero (p ^ u) := ⟨pow_ne_zero u hp.ne_zero⟩
    have : NeZero (p ^ (min u v)) := ⟨pow_ne_zero (min u v) hp.ne_zero⟩
    rw [Nat.card_eq_fintype_card]
    let f : Fin (p ^ min u v) → {c : ZMod (p ^ u) // (p ^ v : ℕ) • c = 0} :=
      fun k => ⟨((k.val * p ^ (u - min u v) : ℕ) : ZMod (p ^ u)), by
        rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
        have hpow : p ^ u ∣ p ^ v * p ^ (u - min u v) := by
          rw [← pow_add]
          exact pow_dvd_pow p (by omega)
        exact dvd_trans hpow (by rw [show p ^ v * (k.val * p ^ (u - min u v)) =
          (p ^ v * p ^ (u - min u v)) * k.val by ring]; exact dvd_mul_right _ _)⟩
    have hbij : Function.Bijective f := by
      constructor
      · intro k₁ k₂ hk
        have hval := congrArg (fun x => ZMod.val x.1) hk
        dsimp only [f] at hval
        have hlt : ∀ k : Fin (p ^ min u v), k.val * p ^ (u - min u v) < p ^ u := fun k => by
          calc k.val * p ^ (u - min u v)
              < p ^ min u v * p ^ (u - min u v) :=
                Nat.mul_lt_mul_of_pos_right k.isLt (pow_pos hp.pos _)
            _ = p ^ u := by rw [← pow_add, Nat.add_sub_of_le (min_le_left u v)]
        rw [ZMod.val_natCast_of_lt (hlt k₁), ZMod.val_natCast_of_lt (hlt k₂)] at hval
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) hval)
      · rintro ⟨c, hc⟩
        rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val c, ← Nat.cast_mul,
          ZMod.natCast_eq_zero_iff] at hc
        have hdvd : p ^ (u - min u v) ∣ c.val := by
          have h1 : p ^ u = p ^ min u v * p ^ (u - min u v) := by
            rw [← pow_add, Nat.add_sub_of_le (min_le_left u v)]
          have h2 : p ^ v = p ^ min u v * p ^ (v - min u v) := by
            rw [← pow_add, Nat.add_sub_of_le (min_le_right u v)]
          have hc' : p ^ min u v * p ^ (u - min u v) ∣
              p ^ min u v * (p ^ (v - min u v) * c.val) := by
            rw [← mul_assoc, ← h1, ← h2]; exact hc
          have h3 := (mul_dvd_mul_iff_left (pow_ne_zero (min u v) hp.ne_zero)).mp hc'
          have hcop : Nat.Coprime (p ^ (u - min u v)) (p ^ (v - min u v)) := by
            by_cases huv : u ≤ v
            · have : u - min u v = 0 := by omega
              simp [this]
            · have : v - min u v = 0 := by omega
              simp [this]
          exact hcop.dvd_of_dvd_mul_left h3
        obtain ⟨q, hq⟩ := hdvd
        have hq_lt : q < p ^ min u v := by
          have hc_lt : c.val < p ^ u := c.val_lt
          rw [hq, show p ^ u = p ^ (u - min u v) * p ^ min u v by
            rw [← pow_add, Nat.sub_add_cancel (min_le_left u v)]] at hc_lt
          exact Nat.lt_of_mul_lt_mul_left hc_lt
        refine ⟨⟨q, hq_lt⟩, Subtype.ext ?_⟩
        dsimp only [f]
        rw [mul_comm, ← hq, ZMod.natCast_zmod_val]
    rw [← Fintype.card_congr (Equiv.ofBijective f hbij), Fintype.card_fin]
  rw [hfactor1, hfactor2, hcard_tor t a, hcard_tor a t, min_comm]

/-- In a finite abelian `p`-group `P` of exact exponent `p ^ t` (`t ≥ 1`), split off a cyclic
direct factor `⟨δ⟩` of order `p ^ t` with complement `P₀` of exponent dividing `p ^ b`,
where `b ≤ t` and `p ^ (t + b) ≤ |P|`. -/
theorem exists_cyclic_direct_factor_of_exp {p : ℕ} [Fact p.Prime] {P : Type*} [CommGroup P]
    [Finite P] (hP : IsPGroup p P) {t : ℕ} (ht : 1 ≤ t)
    (hexp : ∀ x : P, x ^ (p ^ t) = 1) (hnontriv : ∃ x : P, x ^ (p ^ (t - 1)) ≠ 1) :
    ∃ (δ : P) (P₀ : Subgroup P) (b : ℕ),
      b ≤ t ∧ p ^ (t + b) ≤ Nat.card P ∧
      (∀ x ∈ P₀, x ^ (p ^ b) = 1) ∧
      ∃ e : Fin (p ^ t) × P₀ ≃ P, ∀ s u, e (s, u) = δ ^ s.val * (u : P) := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨r, e, he1, ⟨f⟩⟩ := exists_mulEquiv_pi_zmod_pow hP
  have : ∀ i : Fin r, NeZero (p ^ e i) := fun i => ⟨pow_ne_zero (e i) hp.ne_zero⟩
  have hle_t : ∀ i : Fin r, e i ≤ t := by
    intro i
    by_contra hgt
    have hgt' : t < e i := by omega
    let x := f.symm (Pi.mulSingle i (ofAdd 1))
    have hx := congrArg (fun z => toAdd (f z i)) (hexp x)
    simp only [x, map_pow, f.apply_symm_apply, map_one, Pi.pow_apply, Pi.mulSingle_eq_same,
      Pi.one_apply, toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul, mul_one] at hx
    have hdvd : p ^ e i ∣ p ^ t := (ZMod.natCast_eq_zero_iff (p ^ t) (p ^ e i)).mp hx
    have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
    omega
  have hex_i0 : ∃ i₀ : Fin r, e i₀ = t := by
    obtain ⟨x, hx⟩ := hnontriv
    by_contra hall
    push Not at hall
    apply hx
    apply f.injective
    funext i
    have hi : e i ≤ t - 1 := by have := hle_t i; have := hall i; omega
    simp only [map_pow, map_one, Pi.pow_apply, Pi.one_apply]
    apply toAdd.injective
    simp only [toAdd_pow, toAdd_one, nsmul_eq_mul]
    have h0 : ((p ^ (t - 1) : ℕ) : ZMod (p ^ e i)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow p hi)
    rw [h0, zero_mul]
  obtain ⟨i₀, hi₀⟩ := hex_i0
  let δ : P := f.symm (Pi.mulSingle i₀ (ofAdd 1))
  let P₀ : Subgroup P :=
    { carrier := {x : P | f x i₀ = 1}
      mul_mem' := fun {a b} ha hb => by
        change f (a * b) i₀ = 1
        rw [map_mul, Pi.mul_apply, show f a i₀ = 1 from ha, show f b i₀ = 1 from hb, one_mul]
      one_mem' := by simp
      inv_mem' := fun {a} ha => by
        change f a⁻¹ i₀ = 1
        rw [map_inv, Pi.inv_apply, show f a i₀ = 1 from ha, inv_one] }
  let S_other : Finset (Fin r) := Finset.univ.erase i₀
  let b : ℕ := S_other.sup e
  have hb_le : b ≤ t := Finset.sup_le fun i _ => hle_t i
  have hP₀_exp : ∀ x ∈ P₀, x ^ (p ^ b) = 1 := by
    intro x hx
    apply f.injective
    funext i
    simp only [map_pow, map_one, Pi.pow_apply, Pi.one_apply]
    by_cases hi : i = i₀
    · subst hi; rw [hx, one_pow]
    · have hmem : i ∈ S_other := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
      have hle : e i ≤ b := Finset.le_sup hmem
      apply toAdd.injective
      simp only [toAdd_pow, toAdd_one, nsmul_eq_mul]
      have h0 : ((p ^ b : ℕ) : ZMod (p ^ e i)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow p hle)
      rw [h0, zero_mul]
  have hcardP : Nat.card P = ∏ i : Fin r, p ^ e i := by
    rw [Nat.card_congr f.toEquiv, Nat.card_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hcard_ge : p ^ (t + b) ≤ Nat.card P := by
    rw [hcardP, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hi₀, pow_add]
    refine Nat.mul_le_mul_left (p ^ t) ?_
    by_cases hne : S_other.Nonempty
    · obtain ⟨j, hj, hjb⟩ := Finset.exists_mem_eq_sup S_other hne e
      change p ^ S_other.sup e ≤ ∏ x ∈ S_other, p ^ e x
      rw [hjb]
      have hprod : p ^ e j ∣ ∏ i ∈ S_other, p ^ e i := Finset.dvd_prod_of_mem _ hj
      exact Nat.le_of_dvd (Finset.prod_pos fun i _ => pow_pos hp.pos _) hprod
    · have hemp : S_other = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hb0 : b = 0 := by simp [b, hemp]
      rw [hb0, pow_zero]
      exact Finset.prod_pos fun i _ => pow_pos hp.pos _
  -- Explicit bijection Fin (p ^ t) × P₀ ≃ P
  let eqi0 : ZMod (p ^ e i₀) ≃+* ZMod (p ^ t) := ZMod.ringEquivCongr (by rw [hi₀])
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  let toFun : Fin (p ^ t) × P₀ → P := fun ⟨s, u⟩ => δ ^ s.val * (u : P)
  let invFun : P → Fin (p ^ t) × P₀ := fun x =>
    let s : Fin (p ^ t) := ⟨(eqi0 (toAdd (f x i₀))).val, (eqi0 (toAdd (f x i₀))).val_lt⟩
    ⟨s, ⟨δ⁻¹ ^ s.val * x, by
      change f (δ⁻¹ ^ s.val * x) i₀ = 1
      simp only [map_mul, map_pow, map_inv, δ, f.apply_symm_apply, Pi.mul_apply, Pi.pow_apply,
        Pi.inv_apply, Pi.mulSingle_eq_same]
      apply toAdd.injective
      apply eqi0.injective
      simp only [toAdd_mul, toAdd_pow, toAdd_inv, toAdd_ofAdd, toAdd_one, map_add,
        map_neg, map_zero, map_natCast, nsmul_eq_mul, mul_neg, mul_one, s,
        ZMod.natCast_zmod_val, neg_add_cancel]⟩⟩
  refine ⟨δ, P₀, b, hb_le, hcard_ge, hP₀_exp, ⟨⟨toFun, invFun, ?_, ?_⟩, fun _ _ => rfl⟩⟩
  · rintro ⟨s, ⟨u, hu⟩⟩
    have hu' : f u i₀ = 1 := hu
    have hfx : f (δ ^ s.val * u) i₀ = ofAdd (eqi0.symm (s.val : ZMod (p ^ t))) := by
      simp only [map_mul, map_pow, δ, f.apply_symm_apply, Pi.mul_apply, Pi.pow_apply,
        Pi.mulSingle_eq_same, hu', mul_one]
      apply toAdd.injective
      apply eqi0.injective
      simp [toAdd_pow, nsmul_eq_mul]
    have hs_eq : (⟨(eqi0 (toAdd (f (δ ^ s.val * u) i₀))).val,
        (eqi0 (toAdd (f (δ ^ s.val * u) i₀))).val_lt⟩ : Fin (p ^ t)) = s := by
      apply Fin.ext
      change (eqi0 (toAdd (f (δ ^ s.val * u) i₀))).val = s.val
      rw [hfx, toAdd_ofAdd, eqi0.apply_symm_apply, ZMod.val_natCast_of_lt s.isLt]
    refine Prod.ext hs_eq (Subtype.ext ?_)
    change δ⁻¹ ^ (eqi0 (toAdd (f (δ ^ s.val * u) i₀))).val * (δ ^ s.val * u) = u
    rw [show (eqi0 (toAdd (f (δ ^ s.val * u) i₀))).val = s.val from congrArg Fin.val hs_eq,
      inv_pow, inv_mul_cancel_left]
  · intro x
    dsimp only [toFun, invFun]
    rw [inv_pow, mul_inv_cancel_left]

/-! ### 3. Generator sampling and polynomial conversion -/

/-- For `m ≠ 0` and `g ^ m = 1`, this homomorphism sends `ofAdd (1 : ZMod m)` to `g`. -/
@[expose] def zpowModHom {H : Type*} [CommGroup H] {m : ℕ} [NeZero m] (g : H) (hg : g ^ m = 1) :
    Multiplicative (ZMod m) →* H where
  toFun x := g ^ (toAdd x).val
  map_one' := by simp
  map_mul' x y := by
    rw [toAdd_mul, ZMod.val_add, ← pow_add]
    have hdiv := Nat.div_add_mod ((toAdd x).val + (toAdd y).val) m
    conv_rhs => rw [← hdiv, pow_add, pow_mul, hg, one_pow, one_mul]

/-- The homomorphism `Multiplicative (Fin N → ZMod m) →* H` generated by `g : Fin N → H`. -/
@[expose] def genHom {H : Type*} [CommGroup H] {N m : ℕ} [NeZero m]
    (g : Fin N → H) (hg : ∀ i, g i ^ m = 1) :
    Multiplicative (Fin N → ZMod m) →* H where
  toFun z := ∏ i : Fin N, g i ^ (toAdd z i).val
  map_one' := by simp
  map_mul' z w := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (zpowModHom (g i) (hg i)).map_mul (ofAdd (toAdd z i)) (ofAdd (toAdd w i))

theorem genHom_apply {H : Type*} [CommGroup H] {N m : ℕ} [NeZero m]
    (g : Fin N → H) (hg : ∀ i, g i ^ m = 1) (z : Fin N → ZMod m) :
    genHom g hg (ofAdd z) = ∏ i : Fin N, g i ^ (z i).val := rfl

theorem genHom_surjective_of_closure_eq_top {H : Type*} [CommGroup H] {N m : ℕ} [NeZero m]
    (g : Fin N → H) (hg : ∀ i, g i ^ m = 1)
    (hgen : Subgroup.closure (Set.range g) = ⊤) :
    Function.Surjective (genHom g hg) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← hgen, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  by_cases hm1 : m = 1
  · have hg1 : g i = 1 := by simpa [hm1] using hg i
    rw [hg1]; exact one_mem _
  · refine ⟨ofAdd (Pi.single i (1 : ZMod m)), ?_⟩
    rw [genHom_apply, Finset.prod_eq_single i]
    · have h1 : (1 : ZMod m).val = 1 :=
        (ZMod.val_one_eq_one_mod m).trans (Nat.mod_eq_of_lt (by have := NeZero.pos m; omega))
      simp [Pi.single_eq_same, h1]
    · intro j _ hji; simp [hji]
    · intro h; exact absurd (Finset.mem_univ i) h

/-- For each `t`, every finite commutative `p`-group `H` admits a surjective generator
homomorphism from `Multiplicative (Fin N → ZMod (p ^ E))` for some `N` and some `E ≥ t`
with `p ^ E` killing `H`. -/
theorem exists_surjective_genHom {p : ℕ} [Fact p.Prime] {H : Type*} [CommGroup H] [Fintype H]
    (hH : IsPGroup p H) (t : ℕ) :
    ∃ (N E : ℕ) (_hle : t ≤ E) (g : Fin N → H) (hg : ∀ i, g i ^ (p ^ E) = 1),
      haveI : NeZero (p ^ E) := ⟨pow_ne_zero E (Fact.out : p.Prime).ne_zero⟩
      Function.Surjective (genHom g hg) := by
  obtain ⟨E₀, hE₀⟩ := isPGroup_iff_exists_pow_pow_eq_one.mp hH
  let E := max t E₀
  have hle : t ≤ E := le_max_left t E₀
  have hE : ∀ h : H, h ^ (p ^ E) = 1 := fun h => by
    have hpow : p ^ E = p ^ E₀ * p ^ (E - E₀) := by
      rw [← pow_add, Nat.add_sub_of_le (le_max_right t E₀)]
    rw [hpow, pow_mul, hE₀ h, one_pow]
  let N := Fintype.card H
  let g : Fin N → H := (Fintype.equivFin H).symm
  have hgen : Subgroup.closure (Set.range g) = ⊤ := eq_top_iff.mpr fun h _ =>
    Subgroup.subset_closure ⟨Fintype.equivFin H h, by simp [g]⟩
  have : NeZero (p ^ E) := ⟨pow_ne_zero E (Fact.out : p.Prime).ne_zero⟩
  exact ⟨N, E, hle, g, fun i => hE (g i), genHom_surjective_of_closure_eq_top g _ hgen⟩

/-! ### 4. Integral polynomials representing linear, bilinear, and trilinear maps -/

/-- Homogeneous degree-1 integral polynomial for `φ : H →* Multiplicative (ZMod m)` on `g`. -/
@[expose] noncomputable def linPoly {H : Type*} [CommGroup H] {N m : ℕ}
    (φ : H →* Multiplicative (ZMod m)) (g : Fin N → H) : MvPolynomial (Fin N) ℤ :=
  ∑ i : Fin N, MvPolynomial.C ((toAdd (φ (g i))).val : ℤ) * X i

theorem isHomogeneous_linPoly {H : Type*} [CommGroup H] {N m : ℕ}
    (φ : H →* Multiplicative (ZMod m)) (g : Fin N → H) :
    (linPoly φ g).IsHomogeneous 1 := by
  unfold linPoly
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  exact isHomogeneous_C_mul_X _ i

/-- Homogeneous degree-2 integral polynomial for `B : H →* H →* Multiplicative (ZMod m)` on `g`. -/
@[expose] noncomputable def quadPoly {H : Type*} [CommGroup H] {N m : ℕ}
    (B : H →* H →* Multiplicative (ZMod m)) (g : Fin N → H) : MvPolynomial (Fin N) ℤ :=
  ∑ i : Fin N, ∑ j : Fin N,
    MvPolynomial.C ((toAdd (B (g i) (g j))).val : ℤ) * X i * X j

theorem isHomogeneous_quadPoly {H : Type*} [CommGroup H] {N m : ℕ}
    (B : H →* H →* Multiplicative (ZMod m)) (g : Fin N → H) :
    (quadPoly B g).IsHomogeneous 2 := by
  unfold quadPoly
  refine IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ => ?_
  have h1 : (MvPolynomial.C ((toAdd (B (g i) (g j))).val : ℤ) * X i).IsHomogeneous 1 := by
    exact isHomogeneous_C_mul_X _ i
  exact h1.mul (isHomogeneous_X ℤ j)

/-- Homogeneous degree-3 integral polynomial for a trilinear map `T` on `g`. -/
@[expose] noncomputable def cubicPoly {H : Type*} [CommGroup H] {N m : ℕ}
    (T : H →* H →* H →* Multiplicative (ZMod m)) (g : Fin N → H) : MvPolynomial (Fin N) ℤ :=
  ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
    MvPolynomial.C ((toAdd (T (g i) (g j) (g l))).val : ℤ) * X i * X j * X l

theorem isHomogeneous_cubicPoly {H : Type*} [CommGroup H] {N m : ℕ}
    (T : H →* H →* H →* Multiplicative (ZMod m)) (g : Fin N → H) :
    (cubicPoly T g).IsHomogeneous 3 := by
  unfold cubicPoly
  refine IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ =>
    IsHomogeneous.sum _ _ _ fun l _ => ?_
  have h1 : (MvPolynomial.C ((toAdd (T (g i) (g j) (g l))).val : ℤ) * X i).IsHomogeneous 1 := by
    exact isHomogeneous_C_mul_X _ i
  have h2 : (MvPolynomial.C ((toAdd (T (g i) (g j) (g l))).val : ℤ) * X i * X j).IsHomogeneous 2 := by
    exact h1.mul (isHomogeneous_X ℤ j)
  exact h2.mul (isHomogeneous_X ℤ l)

/-- Evaluate a homomorphism into `Multiplicative (ZMod m)` on a product of powers `∏ g_i ^ (z_i).val`. -/
theorem eval_linPoly_prod {H : Type*} [CommGroup H] {N m : ℕ} [NeZero m]
    (φ : H →* Multiplicative (ZMod m)) (g : Fin N → H) (z : Fin N → ZMod m) :
    toAdd (φ (∏ i : Fin N, g i ^ (z i).val)) = evalMod m z (linPoly φ g) := by
  unfold linPoly evalMod
  rw [map_prod, toAdd_prod, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, map_mul, map_C, map_X, eval_mul,
    eval_C, eval_X, eq_intCast, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm]

/-- Expand the first argument of `B` to evaluate its diagonal quadratic polynomial. -/
theorem evalMod_quadPoly {H : Type*} [CommGroup H] {N m : ℕ}
    (B : H →* H →* Multiplicative (ZMod m)) (g : Fin N → H) (z : Fin N → ZMod m) :
    evalMod m z (quadPoly B g) = ∑ i : Fin N, z i * evalMod m z (linPoly (B (g i)) g) := by
  unfold quadPoly linPoly evalMod
  simp only [map_sum, map_mul, map_C, map_X, eval_C, eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Expand the first argument of `T` to evaluate its diagonal cubic polynomial. -/
theorem evalMod_cubicPoly {H : Type*} [CommGroup H] {N m : ℕ}
    (T : H →* H →* H →* Multiplicative (ZMod m)) (g : Fin N → H) (z : Fin N → ZMod m) :
    evalMod m z (cubicPoly T g) = ∑ i : Fin N, z i * evalMod m z (quadPoly (T (g i)) g) := by
  unfold cubicPoly quadPoly evalMod
  simp only [map_sum, map_mul, map_C, map_X, eval_C, eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  ring

/-- Expand the first slot of a bilinear map along a product of powers. -/
private theorem toAdd_bilin_prod_left {H₁ H₂ : Type*} [CommGroup H₁] [CommGroup H₂] {M m : ℕ}
    (B : H₁ →* H₂ →* Multiplicative (ZMod m)) (g : Fin M → H₁) (n : Fin M → ℕ) (h : H₂) :
    toAdd (B (∏ i : Fin M, g i ^ n i) h) = ∑ i : Fin M, (n i : ZMod m) * toAdd (B (g i) h) := by
  have hB : B (∏ i : Fin M, g i ^ n i) = ∏ i : Fin M, B (g i) ^ n i := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => map_pow B (g i) (n i)
  rw [hB, MonoidHom.finsetProd_apply, toAdd_prod]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MonoidHom.pow_apply, toAdd_pow, nsmul_eq_mul]

/-- Expand the first slot of a trilinear map along a product of powers. -/
private theorem toAdd_trilin_prod_left {H : Type*} [CommGroup H] {M m : ℕ}
    (T : H →* H →* H →* Multiplicative (ZMod m)) (g : Fin M → H) (n : Fin M → ℕ) (h h' : H) :
    toAdd (T (∏ i : Fin M, g i ^ n i) h h') =
      ∑ i : Fin M, (n i : ZMod m) * toAdd (T (g i) h h') := by
  have hT : T (∏ i : Fin M, g i ^ n i) = ∏ i : Fin M, T (g i) ^ n i := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => map_pow T (g i) (n i)
  rw [hT, MonoidHom.finsetProd_apply, MonoidHom.finsetProd_apply, toAdd_prod]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MonoidHom.pow_apply, MonoidHom.pow_apply, toAdd_pow, nsmul_eq_mul]

/-- Evaluate a two-group bilinear map `B : H₁ →* H₂ →* Multiplicative (ZMod m)` on
`(∏ g₁_i ^ (x_i).val, ∏ g₂_j ^ (z_j).val)`. -/
theorem eval_bilin_prod {H₁ H₂ : Type*} [CommGroup H₁] [CommGroup H₂] {M N m : ℕ} [NeZero m]
    (B : H₁ →* H₂ →* Multiplicative (ZMod m)) (g₁ : Fin M → H₁) (g₂ : Fin N → H₂)
    (x : Fin M → ZMod m) (z : Fin N → ZMod m) :
    toAdd (B (∏ i : Fin M, g₁ i ^ (x i).val) (∏ j : Fin N, g₂ j ^ (z j).val)) =
      ∑ i : Fin M, x i * evalMod m z (linPoly (B (g₁ i)) g₂) := by
  rw [toAdd_bilin_prod_left B g₁ fun i => (x i).val]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ZMod.natCast_zmod_val, eval_linPoly_prod]

/-- Evaluate a bilinear map on `∏ g_i ^ (z_i).val` via `quadPoly`. -/
theorem eval_quadPoly_prod {H : Type*} [CommGroup H] {N m : ℕ} [NeZero m]
    (B : H →* H →* Multiplicative (ZMod m)) (g : Fin N → H) (z : Fin N → ZMod m) :
    toAdd (B (∏ i : Fin N, g i ^ (z i).val) (∏ j : Fin N, g j ^ (z j).val)) =
      evalMod m z (quadPoly B g) := by
  rw [eval_bilin_prod, evalMod_quadPoly]

/-- Evaluate a trilinear map on `∏ g_i ^ (z_i).val` via `cubicPoly`. -/
theorem eval_cubicPoly_prod {H : Type*} [CommGroup H] {N m : ℕ} [NeZero m]
    (T : H →* H →* H →* Multiplicative (ZMod m)) (g : Fin N → H) (z : Fin N → ZMod m) :
    toAdd (T (∏ i : Fin N, g i ^ (z i).val) (∏ j : Fin N, g j ^ (z j).val)
        (∏ l : Fin N, g l ^ (z l).val)) =
      evalMod m z (cubicPoly T g) := by
  rw [toAdd_trilin_prod_left T g fun i => (z i).val, evalMod_cubicPoly]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ZMod.natCast_zmod_val, eval_quadPoly_prod]

/-- The `val` of a residue modulo `p ^ E`, cast modulo `p ^ t`, is the reduction map. -/
private theorem natCast_val_eq_castHom {p t E : ℕ} [NeZero (p ^ E)] (hle : t ≤ E)
    (z : ZMod (p ^ E)) :
    ((z.val : ℕ) : ZMod (p ^ t)) = ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ t)) z := by
  rw [← map_natCast (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ t))), ZMod.natCast_zmod_val]

/-- Casting exponents from `ZMod (p ^ E)` to `ZMod (p ^ t)` (`t ≤ E`) inside a homomorphism into
`Multiplicative (ZMod (p ^ t))` commutes with `genHom`. -/
theorem map_genHom_cast {H : Type*} [CommGroup H] {N p t E : ℕ} [Fact p.Prime] (hle : t ≤ E)
    (g : Fin N → H) (hg : ∀ i, g i ^ (p ^ E) = 1)
    (φ : H →* Multiplicative (ZMod (p ^ t))) (z : Fin N → ZMod (p ^ E)) :
    letI : NeZero (p ^ E) := ⟨pow_ne_zero E (Fact.out : p.Prime).ne_zero⟩
    letI : NeZero (p ^ t) := ⟨pow_ne_zero t (Fact.out : p.Prime).ne_zero⟩
    toAdd (φ (genHom g hg (ofAdd z))) =
      evalMod (p ^ t) (fun i => ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ t)) (z i))
        (linPoly φ g) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ E) := ⟨pow_ne_zero E hp.ne_zero⟩
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  rw [genHom_apply, map_prod, toAdd_prod]
  unfold linPoly evalMod
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, toAdd_pow, nsmul_eq_mul, map_mul, map_C, map_X, eval_mul, eval_C, eval_X,
    eq_intCast, Int.cast_natCast, ZMod.natCast_zmod_val (toAdd (φ (g i))),
    natCast_val_eq_castHom hle, mul_comm]

theorem map_bilin_genHom_cast {H₁ H₂ : Type*} [CommGroup H₁] [CommGroup H₂]
    {M N p t E₁ E₂ : ℕ} [Fact p.Prime] (hle₁ : t ≤ E₁) (hle₂ : t ≤ E₂)
    (g₁ : Fin M → H₁) (hg₁ : ∀ i, g₁ i ^ (p ^ E₁) = 1)
    (g₂ : Fin N → H₂) (hg₂ : ∀ j, g₂ j ^ (p ^ E₂) = 1)
    (B : H₁ →* H₂ →* Multiplicative (ZMod (p ^ t)))
    (x : Fin M → ZMod (p ^ E₁)) (z : Fin N → ZMod (p ^ E₂)) :
    letI : NeZero (p ^ E₁) := ⟨pow_ne_zero E₁ (Fact.out : p.Prime).ne_zero⟩
    letI : NeZero (p ^ E₂) := ⟨pow_ne_zero E₂ (Fact.out : p.Prime).ne_zero⟩
    letI : NeZero (p ^ t) := ⟨pow_ne_zero t (Fact.out : p.Prime).ne_zero⟩
    toAdd (B (genHom g₁ hg₁ (ofAdd x)) (genHom g₂ hg₂ (ofAdd z))) =
      ∑ i : Fin M,
        ZMod.castHom (pow_dvd_pow p hle₁) (ZMod (p ^ t)) (x i) *
          evalMod (p ^ t) (fun j => ZMod.castHom (pow_dvd_pow p hle₂) (ZMod (p ^ t)) (z j))
            (linPoly (B (g₁ i)) g₂) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ E₁) := ⟨pow_ne_zero E₁ hp.ne_zero⟩
  have : NeZero (p ^ E₂) := ⟨pow_ne_zero E₂ hp.ne_zero⟩
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  rw [genHom_apply g₁, toAdd_bilin_prod_left B g₁ fun i => (x i).val]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [natCast_val_eq_castHom hle₁, map_genHom_cast hle₂ g₂ hg₂ (B (g₁ i)) z]

/-- `map_bilin_genHom_cast` on the diagonal, in terms of `quadPoly`. -/
theorem map_quad_genHom_cast {H : Type*} [CommGroup H] {N p t E : ℕ} [Fact p.Prime] (hle : t ≤ E)
    (g : Fin N → H) (hg : ∀ i, g i ^ (p ^ E) = 1)
    (B : H →* H →* Multiplicative (ZMod (p ^ t))) (z : Fin N → ZMod (p ^ E)) :
    letI : NeZero (p ^ E) := ⟨pow_ne_zero E (Fact.out : p.Prime).ne_zero⟩
    letI : NeZero (p ^ t) := ⟨pow_ne_zero t (Fact.out : p.Prime).ne_zero⟩
    toAdd (B (genHom g hg (ofAdd z)) (genHom g hg (ofAdd z))) =
      evalMod (p ^ t) (fun i => ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ t)) (z i))
        (quadPoly B g) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ E) := ⟨pow_ne_zero E hp.ne_zero⟩
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  rw [map_bilin_genHom_cast hle hle g hg g hg B z z, evalMod_quadPoly]

theorem map_cubic_genHom_cast {H : Type*} [CommGroup H] {N p t E : ℕ} [Fact p.Prime] (hle : t ≤ E)
    (g : Fin N → H) (hg : ∀ i, g i ^ (p ^ E) = 1)
    (T : H →* H →* H →* Multiplicative (ZMod (p ^ t))) (z : Fin N → ZMod (p ^ E)) :
    letI : NeZero (p ^ E) := ⟨pow_ne_zero E (Fact.out : p.Prime).ne_zero⟩
    letI : NeZero (p ^ t) := ⟨pow_ne_zero t (Fact.out : p.Prime).ne_zero⟩
    toAdd (T (genHom g hg (ofAdd z)) (genHom g hg (ofAdd z)) (genHom g hg (ofAdd z))) =
      evalMod (p ^ t) (fun i => ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ t)) (z i))
        (cubicPoly T g) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ E) := ⟨pow_ne_zero E hp.ne_zero⟩
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  have hexp : ∀ h h' : H, toAdd (T (genHom g hg (ofAdd z)) h h') =
      ∑ i : Fin N, ((z i).val : ZMod (p ^ t)) * toAdd (T (g i) h h') := fun h h' => by
    rw [genHom_apply, toAdd_trilin_prod_left T g fun i => (z i).val]
  rw [hexp, evalMod_cubicPoly]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [natCast_val_eq_castHom hle, map_quad_genHom_cast hle g hg (T (g i)) z]

end AmitClass3Rank2
