/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.QuadraticLift
public import AmitClass3Rank2.RankTwoWSelect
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
# Core engines for Section 20: linear-test index, quadratic + shift count, and unit `x`-row

This file supplies the three independent building blocks used by `RankTwoW`:

1. `card_image_ker_mod_pow_ge` (§20.3): for an additive homomorphism
   `L : (ι → ZMod (p ^ t)) →+ ZMod (p ^ t) × ZMod (p ^ t)` and `h ≤ t`, the reduction modulo
   `p ^ h` of `L.ker` has index at most `p ^ (2 * h)` inside `ι → ZMod (p ^ h)`.
2. `card_zeros_of_quad_and_shift` (§20.4): abstract three-step density bound modulo `cJ`,
   modulo `cWt` (quadratic lift in the cyclic quotient `Q = cJ / cWt` of order `p ^ j`), and
   exact filling of `cWt` by a shift subgroup.
3. `rankTwoW_unit_row` (§20.2) proves `FibreBoundWF` for finite `p`-groups of class at most three
   with cyclic `D`. Take a Smith word whose first pair exponent `e = p^r u` divides all pair
   exponents, with `p ∤ u`, `p^(r+1) ∣ W.n` and `|D/D^e| = p^t` for `t ≥ 1`. The tests are
   `|W/W^p| = p²`, `|W[p^r]| ≥ p³` and some `W.b i` prime to `p`.
-/

public section

namespace AmitClass3Rank2

open scoped commutatorElement
open MvPolynomial Multiplicative

/-! ### 1. Section 20.3 linear-test index bound modulo `p ^ h` -/

/-- For an additive homomorphism `L : (ι → ZMod (p ^ t)) →+ ZMod (p ^ t) × ZMod (p ^ t)` and
`h ≤ t`, the reduction modulo `p ^ h` of `L.ker` has index at most `p ^ (2 * h)` inside
`ι → ZMod (p ^ h)`. -/
theorem card_image_ker_mod_pow_ge {p t h : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    (hht : h ≤ t) (L : (ι → ZMod (p ^ t)) →+ ZMod (p ^ t) × ZMod (p ^ t)) :
    let : NeZero (p ^ t) := ⟨pow_ne_zero t (Fact.out : p.Prime).ne_zero⟩
    let : NeZero (p ^ h) := ⟨pow_ne_zero h (Fact.out : p.Prime).ne_zero⟩
    let π : (ι → ZMod (p ^ t)) →+ (ι → ZMod (p ^ h)) :=
      { toFun := fun u i => ZMod.castHom (pow_dvd_pow p hht) (ZMod (p ^ h)) (u i)
        map_zero' := by funext i; simp
        map_add' := fun a b => by funext i; exact map_add _ _ _ }
    Nat.card (ι → ZMod (p ^ h)) ≤
      p ^ (2 * h) *
        Nat.card {u : ι → ZMod (p ^ h) // ∃ v : ι → ZMod (p ^ t), π v = u ∧ L v = 0} := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  have : NeZero (p ^ h) := ⟨pow_ne_zero h hp.ne_zero⟩
  let π : (ι → ZMod (p ^ t)) →+ (ι → ZMod (p ^ h)) :=
    { toFun := fun u i => ZMod.castHom (pow_dvd_pow p hht) (ZMod (p ^ h)) (u i)
      map_zero' := by funext i; simp
      map_add' := fun a b => by funext i; exact map_add _ _ _ }
  let M := Multiplicative (ι → ZMod (p ^ t))
  let H := Multiplicative (ι → ZMod (p ^ h))
  let R2 := Multiplicative (ZMod (p ^ t) × ZMod (p ^ t))
  let Lm : M →* R2 := AddMonoidHom.toMultiplicative L
  let πm : M →* H := AddMonoidHom.toMultiplicative π
  have hπ_surj : Function.Surjective πm := fun u => by
    refine ⟨ofAdd fun i => ((toAdd u i).val : ZMod (p ^ t)), ?_⟩
    apply toAdd.injective
    funext i
    change ZMod.castHom (pow_dvd_pow p hht) (ZMod (p ^ h)) ((toAdd u i).val : ZMod (p ^ t)) =
      toAdd u i
    rw [map_natCast, ZMod.natCast_zmod_val]
  let I : Subgroup R2 := Lm.range
  let Iph : Subgroup I := (powMonoidHom (p ^ h) : I →* I).range
  let ψ : M →* I ⧸ Iph := (QuotientGroup.mk' Iph).comp Lm.rangeRestrict
  have hker_le : πm.ker ≤ ψ.ker := by
    intro x hx
    have hdiv : ∀ i : ι, p ^ h ∣ (toAdd x i).val := fun i => by
      have hi : ZMod.castHom (pow_dvd_pow p hht) (ZMod (p ^ h)) (toAdd x i) = 0 :=
        congrFun (congrArg toAdd hx) i
      rw [← ZMod.natCast_zmod_val (toAdd x i), map_natCast, ZMod.natCast_eq_zero_iff] at hi
      exact hi
    choose q hq using hdiv
    let y : M := ofAdd fun i => (q i : ZMod (p ^ t))
    have hy : y ^ (p ^ h) = x := by
      apply toAdd.injective
      funext i
      rw [toAdd_pow, Pi.smul_apply, nsmul_eq_mul, toAdd_ofAdd, ← Nat.cast_mul, ← hq i,
        ZMod.natCast_zmod_val]
    rw [MonoidHom.mem_ker]
    change QuotientGroup.mk (Lm.rangeRestrict x) = 1
    rw [QuotientGroup.eq_one_iff]
    exact ⟨Lm.rangeRestrict y, by rw [powMonoidHom_apply, ← map_pow, hy]⟩
  let ψbar : H →* I ⧸ Iph :=
    (QuotientGroup.lift πm.ker ψ hker_le).comp
      (QuotientGroup.quotientKerEquivOfSurjective πm hπ_surj).symm.toMonoidHom
  have hψbar_apply : ∀ v : M, ψbar (πm v) = ψ v := fun v => by
    change QuotientGroup.lift πm.ker ψ hker_le
      ((QuotientGroup.quotientKerEquivOfSurjective πm hπ_surj).symm (πm v)) = ψ v
    have h1 : (QuotientGroup.quotientKerEquivOfSurjective πm hπ_surj)
        (QuotientGroup.mk' πm.ker v) = πm v := rfl
    rw [← h1, MulEquiv.symm_apply_apply]
    rfl
  have hH_exp : ∀ w : H, w ^ (p ^ h) = 1 := fun w => by
    apply toAdd.injective
    funext i
    rw [toAdd_pow, Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, toAdd_one,
      Pi.zero_apply]
  have hker_iff : ∀ u : H, u ∈ ψbar.ker ↔ ∃ v : M, πm v = u ∧ Lm v = 1 := fun u => by
    constructor
    · intro hu
      obtain ⟨v₀, rfl⟩ := hπ_surj u
      have hψ0 : ψ v₀ = 1 := by rw [← hψbar_apply]; exact hu
      obtain ⟨⟨_, w, rfl⟩, hpow⟩ := (QuotientGroup.eq_one_iff _).mp hψ0
      have hLw : Lm w ^ (p ^ h) = Lm v₀ := by
        have h1 : Lm w ^ (p ^ h) = Lm v₀ := congrArg Subtype.val hpow
        exact h1
      refine ⟨v₀ * (w ^ (p ^ h))⁻¹, ?_, ?_⟩
      · rw [map_mul, map_inv, map_pow, hH_exp, inv_one, mul_one]
      · rw [map_mul, map_inv, map_pow, hLw, mul_inv_cancel]
    · rintro ⟨v, rfl, hLv⟩
      rw [MonoidHom.mem_ker, hψbar_apply]
      have hrv : Lm.rangeRestrict v = 1 := Subtype.ext hLv
      change QuotientGroup.mk (Lm.rangeRestrict v) = 1
      rw [hrv]
      rfl
  -- Bound `|I ⧸ Iph| ≤ p ^ (2 * h)`
  have hIph_le : Nat.card (I ⧸ Iph) ≤ p ^ (2 * h) := by
    rw [card_quot_pow_eq_card_ker (M := I) (p ^ h)]
    have hinj : Function.Injective (fun x : (powMonoidHom (p ^ h) : I →* I).ker =>
        (⟨x.1.1, by
          have h1 : x.1 ^ (p ^ h) = 1 := x.2
          exact congrArg Subtype.val h1⟩ : (powMonoidHom (p ^ h) : R2 →* R2).ker)) :=
      fun x y hxy => Subtype.ext (Subtype.ext (Subtype.mk.inj hxy))
    refine (Nat.card_le_card_of_injective _ hinj).trans ?_
    let eR2 : (powMonoidHom (p ^ h) : R2 →* R2).ker ≃
        (powMonoidHom (p ^ h) : Multiplicative (ZMod (p ^ t)) →*
          Multiplicative (ZMod (p ^ t))).ker ×
        (powMonoidHom (p ^ h) : Multiplicative (ZMod (p ^ t)) →*
          Multiplicative (ZMod (p ^ t))).ker :=
      { toFun := fun x =>
          (⟨ofAdd (toAdd x.1).1, by
              apply toAdd.injective
              have h1 := congrArg (fun z => (toAdd z).1) x.2
              change ((p ^ h) • toAdd x.1).1 = 0
              rw [← toAdd_pow]
              exact h1⟩,
           ⟨ofAdd (toAdd x.1).2, by
              apply toAdd.injective
              have h1 := congrArg (fun z => (toAdd z).2) x.2
              change ((p ^ h) • toAdd x.1).2 = 0
              rw [← toAdd_pow]
              exact h1⟩)
        invFun := fun y =>
          ⟨ofAdd (toAdd y.1.1, toAdd y.2.1), by
            apply toAdd.injective
            rw [powMonoidHom_apply, toAdd_pow, toAdd_ofAdd, toAdd_one]
            apply Prod.ext
            · change (p ^ h) • toAdd y.1.1 = 0
              rw [← toAdd_pow]
              exact congrArg toAdd y.1.2
            · change (p ^ h) • toAdd y.2.1 = 0
              rw [← toAdd_pow]
              exact congrArg toAdd y.2.2⟩
        left_inv := fun ⟨_, _⟩ => Subtype.ext rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
    rw [Nat.card_congr eR2, Nat.card_prod, card_pow_ker_zmod_pow h t, Nat.min_eq_left hht,
      ← pow_add, two_mul]
  -- Combine Lagrange on `ψbar` with `hIph_le`
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup ψbar.ker
  have hq : Nat.card (H ⧸ ψbar.ker) = Nat.card ψbar.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange ψbar).toEquiv
  have hrange_le : Nat.card ψbar.range ≤ Nat.card (I ⧸ Iph) :=
    Nat.card_le_card_of_injective _ (Subgroup.subtype_injective _)
  have hH_eq : Nat.card (ι → ZMod (p ^ h)) = Nat.card H :=
    Nat.card_congr Multiplicative.ofAdd
  have hker_eq : Nat.card ψbar.ker =
      Nat.card {u : ι → ZMod (p ^ h) // ∃ v : ι → ZMod (p ^ t), π v = u ∧ L v = 0} := by
    refine Nat.card_congr
      { toFun := fun ⟨u, hu⟩ => ⟨toAdd u, by
          obtain ⟨v, hv1, hv2⟩ := (hker_iff u).mp hu
          exact ⟨toAdd v, congrArg toAdd hv1, congrArg toAdd hv2⟩⟩
        invFun := fun ⟨u, hu⟩ => ⟨ofAdd u, (hker_iff (ofAdd u)).mpr (by
          obtain ⟨v, hv1, hv2⟩ := hu
          exact ⟨ofAdd v, toAdd.injective hv1, toAdd.injective hv2⟩)⟩
        left_inv := fun ⟨_, _⟩ => Subtype.ext rfl
        right_inv := fun ⟨_, _⟩ => Subtype.ext rfl }
  dsimp only
  rw [hH_eq, hlag, hq, ← hker_eq]
  exact Nat.mul_le_mul_right _ (hrange_le.trans hIph_le)

/-! ### 2. Section 20.4 abstract quadratic-lift + shift-fill count -/

private theorem totalDegree_linPoly_le {H : Type*} [CommGroup H] {N m : ℕ}
    (φ : H →* Multiplicative (ZMod m)) (g : Fin N → H) :
    (linPoly φ g).totalDegree ≤ 1 :=
  (isHomogeneous_linPoly φ g).totalDegree_le

private theorem totalDegree_quadPoly_le {H : Type*} [CommGroup H] {N m : ℕ}
    (B : H →* H →* Multiplicative (ZMod m)) (g : Fin N → H) :
    (quadPoly B g).totalDegree ≤ 2 :=
  (isHomogeneous_quadPoly B g).totalDegree_le

private theorem eval_zero_linPoly {H : Type*} [CommGroup H] {N m : ℕ}
    (φ : H →* Multiplicative (ZMod m)) (g : Fin N → H) :
    eval (0 : Fin N → ℤ) (linPoly φ g) = 0 := by
  unfold linPoly
  simp

private theorem eval_zero_quadPoly {H : Type*} [CommGroup H] {N m : ℕ}
    (B : H →* H →* Multiplicative (ZMod m)) (g : Fin N → H) :
    eval (0 : Fin N → ℤ) (quadPoly B g) = 0 := by
  unfold quadPoly
  simp

/-- **Abstract Section 20.4 residual-quadratic + shift-fill count.**
Given a finite abelian `p`-group `Z`, a finite abelian `p`-group `E` with subgroups
`cWt ≤ cJ ≤ E` such that `cJ ⧸ cWt.subgroupOf cJ` is cyclic of order `p ^ j`, a map `F : Z → E`
of the form `F z = c₀ * L z * B z z` (`c₀ ∈ cWt`, `L : Z →* E`, `B : Z →* Z →* cJ`), and a
shift action `shift : Z → T → Z` with `F (shift z w) = F z * Δ w` where `Δ : T →* E` has
`Δ.range = cWt`, we have `|Z| ≤ |E| * p ^ j * #{z : Z | F z = 1}`. -/
theorem card_zeros_of_quad_and_shift {p j : ℕ} [Fact p.Prime] {Z E T : Type*}
    [CommGroup Z] [Finite Z] [CommGroup E] [Finite E] [Group T] [Finite T]
    (hZP : IsPGroup p Z) (hEP : IsPGroup p E)
    (cJ cWt : Subgroup E) (hLe : cWt ≤ cJ)
    (hQcyc : IsCyclic (cJ ⧸ cWt.subgroupOf cJ))
    (hQcard : Nat.card (cJ ⧸ cWt.subgroupOf cJ) = p ^ j)
    (c₀ : E) (hc₀ : c₀ ∈ cWt) (L : Z →* E) (B : Z →* Z →* cJ)
    (F : Z → E) (hF : ∀ z, F z = c₀ * L z * (B z z : E))
    (shift : Z → T → Z) (hbij : ∀ w : T, Function.Bijective fun z => shift z w)
    (Δ : T →* E) (hshift : ∀ z w, F (shift z w) = F z * Δ w)
    (hΔrange : Δ.range = cWt) :
    Nat.card Z ≤ Nat.card E * p ^ j * Nat.card {z : Z // F z = 1} := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ j) := ⟨pow_ne_zero j hp.ne_zero⟩
  have := Fintype.ofFinite Z
  have := Fintype.ofFinite E
  have := Fintype.ofFinite T
  -- Step 1: modulo `cJ`, `L` is a homomorphism
  let πJ : E →* E ⧸ cJ := QuotientGroup.mk' cJ
  let M : Subgroup Z := (πJ.comp L).ker
  have hstep1 : Nat.card Z ≤ Nat.card (E ⧸ cJ) * Nat.card M := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup M
    have hq : Nat.card (Z ⧸ M) = Nat.card (πJ.comp L).range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange (πJ.comp L)).toEquiv
    rw [hlag, hq]
    exact Nat.mul_le_mul_right _
      (Nat.card_le_card_of_injective _ (Subgroup.subtype_injective _))
  -- Step 2: on `M`, `F m ∈ cWt` is a quadratic equation in `Q = cJ ⧸ cWt.subgroupOf cJ`
  let Q := cJ ⧸ cWt.subgroupOf cJ
  let πQ : cJ →* Q := QuotientGroup.mk' (cWt.subgroupOf cJ)
  have hQP : IsPGroup p Q := (hEP.to_subgroup cJ).to_quotient _
  obtain ⟨j', hj'_card, ⟨eQ⟩⟩ := exists_mulEquiv_zmod_pow_of_isCyclic hQP hQcyc
  have hj'_eq : j' = j := Nat.pow_right_injective hp.two_le (hj'_card.symm.trans hQcard)
  subst j'
  let LM : M →* Multiplicative (ZMod (p ^ j)) :=
    eQ.toMonoidHom.comp (πQ.comp ((L.comp M.subtype).codRestrict cJ fun m =>
      (QuotientGroup.eq_one_iff _).mp m.2))
  let BM : M →* M →* Multiplicative (ZMod (p ^ j)) :=
    { toFun := fun m₁ => (eQ.toMonoidHom.comp πQ).comp ((B m₁.1).comp M.subtype)
      map_one' := MonoidHom.ext fun m₂ => by simp
      map_mul' := fun m₁ m₂ => MonoidHom.ext fun m₃ => by
        change eQ (πQ (B (m₁.1 * m₂.1) m₃.1)) =
          eQ (πQ (B m₁.1 m₃.1)) * eQ (πQ (B m₂.1 m₃.1))
        rw [map_mul, MonoidHom.mul_apply, map_mul, map_mul] }
  have hmem_cWt_of_eq : ∀ m : M, LM m * BM m m = 1 → F m.1 ∈ cWt := fun m hm => by
    have hLm : L m.1 ∈ cJ := (QuotientGroup.eq_one_iff _).mp m.2
    have hFmJ : F m.1 ∈ cJ := by
      rw [hF m.1]
      exact mul_mem (mul_mem (hLe hc₀) hLm) (B m.1 m.1).2
    have hπ1 : πQ ⟨F m.1, hFmJ⟩ = 1 := by
      apply eQ.injective
      rw [map_one, ← hm]
      have hsplit : (⟨F m.1, hFmJ⟩ : cJ) =
          ⟨c₀, hLe hc₀⟩ * ⟨L m.1, hLm⟩ * B m.1 m.1 := Subtype.ext (hF m.1)
      have hc0_1 : πQ ⟨c₀, hLe hc₀⟩ = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr hc₀)
      simp only [hsplit, map_mul, hc0_1, one_mul]
      rfl
    exact Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp hπ1)
  have hstep2 : Nat.card M ≤ p ^ (2 * j) * Nat.card {z : Z // F z ∈ cWt} := by
    have := Fintype.ofFinite M
    obtain ⟨L_M, E_M, hle, g, hg, hsurj⟩ := exists_surjective_genHom (p := p) (hZP.to_subgroup M) j
    have : NeZero (p ^ E_M) := ⟨pow_ne_zero E_M hp.ne_zero⟩
    let P_poly : MvPolynomial (Fin L_M) ℤ := linPoly LM g + quadPoly BM g
    have hdeg : P_poly.totalDegree ≤ 2 :=
      (totalDegree_add _ _).trans (max_le ((totalDegree_linPoly_le LM g).trans (Nat.le_succ 1))
        (totalDegree_quadPoly_le BM g))
    have hzero : (p : ℤ) ^ j ∣ eval (0 : Fin L_M → ℤ) P_poly := by
      have h0 : eval (0 : Fin L_M → ℤ) P_poly = 0 := by
        change eval (0 : Fin L_M → ℤ) (linPoly LM g + quadPoly BM g) = 0
        rw [map_add, eval_zero_linPoly, eval_zero_quadPoly, add_zero]
      rw [h0]
      exact dvd_zero _
    have hquad := card_zeros_quadratic_ge p j P_poly hdeg hzero
    -- Lift from `ZMod (p ^ j)` to `ZMod (p ^ E_M)` via `card_filter_castVec`
    have hcast := card_filter_castVec (p := p) hle
      (fun u : Fin L_M → ZMod (p ^ j) => evalMod (p ^ j) u P_poly = 0)
    -- Match `evalMod (p ^ j) (cast z) P_poly = 0` with `LM (genHom g hg (ofAdd z)) * BM ... = 1`
    have heval : ∀ z : Fin L_M → ZMod (p ^ E_M),
        evalMod (p ^ j)
            (fun i => ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ j)) (z i)) P_poly = 0 ↔
          LM (genHom g hg (ofAdd z)) * BM (genHom g hg (ofAdd z)) (genHom g hg (ofAdd z)) = 1 := by
      intro z
      have hsum : evalMod (p ^ j)
            (fun i => ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ j)) (z i)) P_poly =
          toAdd (LM (genHom g hg (ofAdd z)) *
            BM (genHom g hg (ofAdd z)) (genHom g hg (ofAdd z))) := by
        rw [toAdd_mul, map_genHom_cast hle g hg LM z, map_quad_genHom_cast hle g hg BM z]
        simp [P_poly, evalMod]
      rw [hsum]
      constructor
      · intro h0; exact toAdd.injective (h0.trans toAdd_one.symm)
      · intro h1; rw [h1, toAdd_one]
    have hgen_eq :
        (Finset.univ.filter fun z : Fin L_M → ZMod (p ^ E_M) =>
          evalMod (p ^ j)
            (fun i => ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ j)) (z i)) P_poly = 0).card =
        (Finset.univ.filter fun h : Multiplicative (Fin L_M → ZMod (p ^ E_M)) =>
          LM (genHom g hg h) * BM (genHom g hg h) (genHom g hg h) = 1).card := by
      refine Finset.card_bij (fun z _ => ofAdd z)
        (fun z hz => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (heval z).mp (Finset.mem_filter.mp hz).2⟩)
        (fun _ _ _ _ h => ofAdd.injective h)
        (fun w hw => ⟨toAdd w, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (heval (toAdd w)).mpr (Finset.mem_filter.mp hw).2⟩, rfl⟩)
    have hsurj_cnt := card_filter_of_surjective_hom (genHom g hg) hsurj
      (fun m : M => LM m * BM m m = 1)
    have hcard_dom : Fintype.card (Multiplicative (Fin L_M → ZMod (p ^ E_M))) =
        (p ^ E_M) ^ L_M := by
      rw [Fintype.card_congr Multiplicative.toAdd, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [hcard_dom] at hsurj_cnt
    have hM_bound : Fintype.card M ≤
        p ^ (2 * j) * (Finset.univ.filter fun m : M => LM m * BM m m = 1).card := by
      have hpos1 : 0 < (p ^ j) ^ L_M := pow_pos (pow_pos hp.pos j) L_M
      have hpos2 : 0 < (p ^ E_M) ^ L_M := pow_pos (pow_pos hp.pos E_M) L_M
      refine Nat.le_of_mul_le_mul_left ?_ hpos2
      refine Nat.le_of_mul_le_mul_left ?_ hpos1
      calc (p ^ j) ^ L_M * ((p ^ E_M) ^ L_M * Fintype.card M)
          = Fintype.card M * ((p ^ E_M) ^ L_M * (p ^ j) ^ L_M) := by ring
        _ ≤ Fintype.card M * ((p ^ E_M) ^ L_M * (p ^ (2 * j) *
              (Finset.univ.filter fun u : Fin L_M → ZMod (p ^ j) =>
                evalMod (p ^ j) u P_poly = 0).card)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hquad)
        _ = p ^ (2 * j) * (Fintype.card M * ((p ^ E_M) ^ L_M *
              (Finset.univ.filter fun u : Fin L_M → ZMod (p ^ j) =>
                evalMod (p ^ j) u P_poly = 0).card)) := by ring
        _ = p ^ (2 * j) * (Fintype.card M * ((p ^ j) ^ L_M *
              (Finset.univ.filter fun z : Fin L_M → ZMod (p ^ E_M) =>
                evalMod (p ^ j)
                  (fun i => ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ j)) (z i)) P_poly =
                  0).card)) := by rw [hcast]
        _ = p ^ (2 * j) * ((p ^ j) ^ L_M * (Fintype.card M *
              (Finset.univ.filter fun h : Multiplicative (Fin L_M → ZMod (p ^ E_M)) =>
                LM (genHom g hg h) * BM (genHom g hg h) (genHom g hg h) = 1).card)) := by
              rw [hgen_eq]; ring
        _ = (p ^ j) ^ L_M * ((p ^ E_M) ^ L_M * (p ^ (2 * j) *
              (Finset.univ.filter fun m : M => LM m * BM m m = 1).card)) := by
              rw [hsurj_cnt]; ring
    rw [Nat.card_eq_fintype_card (α := M)]
    refine hM_bound.trans (Nat.mul_le_mul_left _ ?_)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact Finset.card_le_card_of_injOn (fun m : M => m.1)
      (fun m hm => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hmem_cWt_of_eq m (Finset.mem_filter.mp hm).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
  -- Step 3: shift by `T` to fill `cWt`
  have hstep3 : Nat.card {z : Z // F z ∈ cWt} ≤ Nat.card cWt * Nat.card {z : Z // F z = 1} := by
    let S : Finset Z := Finset.univ.filter fun z => F z ∈ cWt
    have hsh := card_filter_le_mul_card_zeros_of_shift F shift (fun _ => Δ) S cWt hbij hshift
      (fun z hz => ⟨hΔrange.symm ▸ (Finset.mem_filter.mp hz).2, le_of_eq hΔrange⟩)
    have h1 : Nat.card {z : Z // F z ∈ cWt} = S.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h2 : Nat.card {z : Z // F z = 1} = (Finset.univ.filter fun z => F z = 1).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [h1, h2]
    exact hsh
  -- Simplify `|E ⧸ cJ| * p ^ (2 * j) * |cWt| = |E| * p ^ j`
  have hE_card : Nat.card E = Nat.card (E ⧸ cJ) * p ^ j * Nat.card cWt := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup cJ
    have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (cWt.subgroupOf cJ)
    have h3 : Nat.card (cWt.subgroupOf cJ) = Nat.card cWt :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hLe).toEquiv
    rw [hQcard, h3] at h2
    rw [h1, h2, mul_assoc]
  calc Nat.card Z ≤ Nat.card (E ⧸ cJ) * Nat.card M := hstep1
    _ ≤ Nat.card (E ⧸ cJ) * (p ^ (2 * j) * Nat.card {z : Z // F z ∈ cWt}) :=
        Nat.mul_le_mul_left _ hstep2
    _ ≤ Nat.card (E ⧸ cJ) * (p ^ (2 * j) * (Nat.card cWt * Nat.card {z : Z // F z = 1})) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hstep3)
    _ = (Nat.card (E ⧸ cJ) * p ^ j * Nat.card cWt) * p ^ j * Nat.card {z : Z // F z = 1} := by
        rw [two_mul, pow_add]; ring
    _ = Nat.card E * p ^ j * Nat.card {z : Z // F z = 1} := by rw [hE_card]

/-! ### 3. Section 20.2: unit `x`-row when `|W ⧸ W ^ p| = p ^ 2` -/

section UnitRow

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G] (hP : IsPGroup p G)
  (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
include hP h3

/-- At least `|V| / p` elements `v ∈ V` pair `A` onto `D` when `D` is a cyclic `p`-group. -/
theorem card_good_bracketAV_V (hcyc : IsCyclic (thirdLayer (⊤ : Subgroup G))) :
    Nat.card (G ⧸ commutator G) ≤
      p * Nat.card {v : G ⧸ commutator G // Function.Surjective (fun a => bracketAV h3 a v)} := by
  classical
  have := Fintype.ofFinite G
  have hG := card_good_first_endpoint (p := p) hP h3 hcyc
  let π : G →* G ⧸ commutator G := QuotientGroup.mk' (commutator G)
  have hsurj : Function.Surjective π := QuotientGroup.mk'_surjective (commutator G)
  have hiff : ∀ g : G, (rightBracketHom h3 g).range = ⊤ ↔
      Function.Surjective (fun a => bracketAV h3 a (π g)) := fun g => by
    constructor
    · intro htop d
      have hd : d⁻¹ ∈ (rightBracketHom h3 g).range := htop.symm ▸ Subgroup.mem_top d⁻¹
      obtain ⟨a, ha⟩ := hd
      refine ⟨a, Subtype.ext ?_⟩
      have ha' : ⁅g, (a : G)⁆ = (d : G)⁻¹ := congrArg Subtype.val ha
      rw [coe_bracketAV, ← commutatorElement_inv, ha', inv_inv]
    · intro hsurj'
      rw [eq_top_iff]
      intro d _
      obtain ⟨a, ha⟩ := hsurj' d⁻¹
      refine ⟨a, Subtype.ext ?_⟩
      have ha' : ⁅(a : G), g⁆ = (d : G)⁻¹ := congrArg Subtype.val ha
      rw [coe_rightBracketHom, ← commutatorElement_inv, ha', inv_inv]
  have hpull := card_filter_of_surjective_hom π hsurj
    (fun v : G ⧸ commutator G => Function.Surjective (fun a => bracketAV h3 a v))
  have hfilt : (Finset.univ.filter fun g : G =>
      Function.Surjective (fun a => bracketAV h3 a (π g))).card =
      (Finset.univ.filter fun g : G => (rightBracketHom h3 g).range = ⊤).card := by
    congr 1; ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (hiff g).symm
  rw [hfilt] at hpull
  have hGpos : 0 < Fintype.card G := Fintype.card_pos
  have hVbound : Fintype.card (G ⧸ commutator G) ≤
      p * (Finset.univ.filter fun v : G ⧸ commutator G =>
        Function.Surjective (fun a => bracketAV h3 a v)).card := by
    refine Nat.le_of_mul_le_mul_left ?_ hGpos
    calc Fintype.card G * Fintype.card (G ⧸ commutator G)
        ≤ (p * (Finset.univ.filter fun g : G => (rightBracketHom h3 g).range = ⊤).card) *
            Fintype.card (G ⧸ commutator G) := Nat.mul_le_mul_right _ hG
      _ = p * (Fintype.card (G ⧸ commutator G) *
            (Finset.univ.filter fun g : G => (rightBracketHom h3 g).range = ⊤).card) := by ring
      _ = Fintype.card G * (p * (Finset.univ.filter fun v : G ⧸ commutator G =>
            Function.Surjective (fun a => bracketAV h3 a v)).card) := by rw [hpull]; ring
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact hVbound

/-- **Section 20.2: Unit `x`-row when `|W ⧸ W ^ p| = p ^ 2`.** -/
theorem rankTwoW_unit_row (hcyc : IsCyclic (thirdLayer (⊤ : Subgroup G)))
    {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {W : WordForm m}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q) {e u_e : ℤ} {f : Fin q → ℤ} {r t : ℕ}
    (he_eq : e = diag ⟨0, hq_pos⟩) (hf : ∀ k, diag k = e * f k)
    (he : e = ((p ^ r : ℕ) : ℤ) * u_e) (hu_e : ¬ (p : ℤ) ∣ u_e)
    (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (ht : 1 ≤ t) (ht_card : Nat.card (thirdLayerMod h3 e).range = p ^ t)
    (hW2 : let := derivedThirdQuotCommGroup h3
      Nat.card ((commutator G ⧸ derivedThirdLayer G) ⧸
        (powMonoidHom p : (commutator G ⧸ derivedThirdLayer G) →*
          commutator G ⧸ derivedThirdLayer G).range) = p ^ 2)
    (hWker : let := derivedThirdQuotCommGroup h3
      p ^ 3 ≤ Nat.card (powMonoidHom (p ^ r) : (commutator G ⧸ derivedThirdLayer G) →*
        commutator G ⧸ derivedThirdLayer G).ker)
    (hunit : ∃ i₀ : Fin m, ¬ (p : ℤ) ∣ W.b i₀) :
    FibreBoundWF G h3 W := by
  classical
  have hp : p.Prime := Fact.out
  have := Fintype.ofFinite G
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
  let : CommGroup (commutator G ⧸ derivedThirdLayer G) := derivedThirdQuotCommGroup h3
  let V := G ⧸ commutator G
  let U_idx := {i : Fin m // ¬ IsSecond q i}
  let U := U_idx → V
  let k₀ : U_idx := ⟨⟨0, by omega⟩, not_isSecond_even hq ⟨0, hq_pos⟩⟩
  let Bfun : U → V := fun u => ∏ i : U_idx, u i ^ W.b i.1
  let good : U → Prop := fun u =>
    Function.Surjective (fun a => bracketAV h3 a (u k₀)) ∧
    Function.Surjective (pairW h3 (u k₀)) ∧
    Function.Surjective (fun a => bracketAV h3 a (Bfun u))
  -- `D` is nontrivial since `|D_t| = p ^ t ≥ p > 1`
  have hDne : Nat.card (thirdLayer (⊤ : Subgroup G)) ≠ 1 := by
    intro h1
    have hle : p ^ t ≤ 1 := by
      rw [← ht_card, ← h1]
      exact Nat.card_le_card_of_surjective (thirdLayerMod h3 e).rangeRestrict
        (thirdLayerMod h3 e).rangeRestrict_surjective
    have hge : p ≤ p ^ t := le_self_pow₀ hp.one_lt.le (by omega)
    have := hp.two_le
    omega
  -- Every good `u` has a `z₀` with `tripleV (u k₀) z₀ (Bfun u) ∉ D_t ^ p`
  have hgood_count : ∀ u, good u →
      Nat.card (commutator G) * Nat.card V ^ q ≤
        Nat.card (powMonoidHom (p ^ r) : (commutator G ⧸ derivedThirdLayer G) →*
          commutator G ⧸ derivedThirdLayer G).range * p ^ t *
          Nat.card {z : commutator G × (Fin q → V) //
            sliceValue h3 W hq e f z.1 (combineFS hq u z.2) = 1} := by
    intro u ⟨_, hyW, hBsurj⟩
    obtain ⟨d, hdcard, ⟨eD⟩⟩ := exists_mulEquiv_zmod_pow_of_isCyclic (hP.to_subgroup _) hcyc
    have hd1 : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      rw [hd0, pow_zero] at hdcard
      exact hDne hdcard
    have : NeZero (p ^ d) := ⟨pow_ne_zero d hp.ne_zero⟩
    let d_gen : thirdLayer (⊤ : Subgroup G) := eD.symm (ofAdd 1)
    have hd_gen_not_pow : ¬ ∃ y : thirdLayer (⊤ : Subgroup G), y ^ p = d_gen := by
      rintro ⟨y, hy⟩
      have h1 : (p : ZMod (p ^ d)) * toAdd (eD y) = 1 := by
        have h2 := congrArg (fun x => toAdd (eD x)) hy
        simpa [d_gen, map_pow, toAdd_pow, nsmul_eq_mul] using h2
      have hcast := congrArg (ZMod.castHom (dvd_pow_self p (by omega : d ≠ 0)) (ZMod p)) h1
      simp only [map_mul, map_natCast, ZMod.natCast_self, zero_mul, map_one] at hcast
      exact zero_ne_one hcast
    obtain ⟨a, ha⟩ := hBsurj d_gen
    obtain ⟨z₀, hz₀⟩ := hyW (QuotientGroup.mk' (derivedThirdLayer G) a)
    have htrip_eq : tripleV h3 (u k₀) z₀ (Bfun u) = d_gen := by
      obtain ⟨yg, hyg⟩ := QuotientGroup.mk'_surjective (commutator G) (u k₀)
      obtain ⟨zg, hzg⟩ := QuotientGroup.mk'_surjective (commutator G) z₀
      rw [← hyg, ← hzg, tripleV_eq_bracketAV]
      have hmem : pairOf yg zg * a⁻¹ ∈ derivedThirdLayer G := by
        refine (QuotientGroup.eq_one_iff _).mp ?_
        change QuotientGroup.mk' (derivedThirdLayer G) (pairOf yg zg * a⁻¹) = 1
        rw [map_mul, map_inv, mul_inv_eq_one]
        have h1 : QuotientGroup.mk' (derivedThirdLayer G) (pairOf yg zg) =
            pairW h3 (u k₀) z₀ := by rw [← hyg, ← hzg, pairW_mk]
        exact h1.trans hz₀
      have hbr1 : bracketAV h3 (pairOf yg zg * a⁻¹) (Bfun u) = 1 :=
        bracketAV_eq_one_of_mem_thirdLayer h3 (Subgroup.mem_subgroupOf.mp hmem) (Bfun u)
      have heq : bracketAV h3 (pairOf yg zg) (Bfun u) = bracketAV h3 a (Bfun u) := by
        rw [map_mul, map_inv, MonoidHom.mul_apply, MonoidHom.inv_apply, mul_inv_eq_one] at hbr1
        exact hbr1
      exact heq.trans ha
    refine card_sliceValue_for_fixed_u_of_triple hP h3 hcyc hsmith hq_pos he_eq hf he hu_e hn
      ht_card u z₀ ?_
    dsimp only
    change ¬ ∃ x : (thirdLayerMod h3 e).range,
      (x.1 : commutator G ⧸ endpointPower h3 e) ^ p =
        thirdLayerMod h3 e (tripleV h3 (u k₀) z₀ (Bfun u))
    rw [htrip_eq]
    exact not_mem_pow_Dt_of_not_mem_pow_D hP h3 hcyc ht ht_card hd_gen_not_pow
  -- Bound density of `good u` by `1 / p ^ 3`
  have hgood_dens : Nat.card U ≤ p ^ 3 * Nat.card {u : U // good u} := by
    have hsel_y := rankTwoW_select_group h3 hP hcyc hDne hW2
    let goodY : V → Prop := fun y =>
      Function.Surjective (fun a => bracketAV h3 a y) ∧ Function.Surjective (pairW h3 y)
    by_cases hother : ∃ i₁ : U_idx, i₁ ≠ k₀ ∧ ¬ (p : ℤ) ∣ W.b i₁.1
    · obtain ⟨i₁, hi₁_ne, hi₁_unit⟩ := hother
      -- Split `U` into `(u k₀, u i₁, rest)`
      let RestIdx := {i : U_idx // i ≠ k₀ ∧ i ≠ i₁}
      let pack : V × V × (RestIdx → V) ≃ U :=
        { toFun := fun t i =>
            if h0 : i = k₀ then t.1 else if h1 : i = i₁ then t.2.1 else t.2.2 ⟨i, h0, h1⟩
          invFun := fun u => (u k₀, u i₁, fun j => u j.1)
          left_inv := fun ⟨y, v, r⟩ => by
            refine Prod.ext (by dsimp only; exact dite_eq_left rfl)
              (Prod.ext (by dsimp only; rw [dite_eq_right hi₁_ne, dite_eq_left rfl])
                (funext fun j => by dsimp only; rw [dite_eq_right j.2.1, dite_eq_right j.2.2]))
          right_inv := fun u => funext fun i => by
            dsimp only
            by_cases h0 : i = k₀
            · subst h0; exact dite_eq_left rfl
            · by_cases h1 : i = i₁
              · subst h1; rw [dite_eq_right h0, dite_eq_left rfl]
              · rw [dite_eq_right h0, dite_eq_right h1] }
      have hB_count : ∀ (y : V) (r : RestIdx → V),
          Nat.card V ≤ p * Nat.card {v : V //
            Function.Surjective (fun a => bracketAV h3 a (Bfun (pack (y, v, r))))} := by
        intro y r
        -- `v ↦ Bfun (pack (y, v, r))` is a bijection on `V` since `¬ p ∣ W.b i₁.1`
        let base : V := ∏ i ∈ Finset.univ.erase i₁, pack (y, 1, r) i ^ W.b i.1
        have hB_eq : ∀ v : V, Bfun (pack (y, v, r)) = base * v ^ W.b i₁.1 := fun v => by
          dsimp only [Bfun]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁), mul_comm]
          congr 1
          · refine Finset.prod_congr rfl fun i hi => ?_
            have hne : i ≠ i₁ := (Finset.mem_erase.mp hi).1
            have hpeq : pack (y, v, r) i = pack (y, 1, r) i := by
              simp only [pack, Equiv.coe_fn_mk]
              by_cases h0 : i = k₀
              · rw [dite_eq_left h0, dite_eq_left h0]
              · rw [dite_eq_right h0, dite_eq_right h0, dite_eq_right hne, dite_eq_right hne]
            rw [hpeq]
          · have hpi1 : pack (y, v, r) i₁ = v := by simp [pack, hi₁_ne]
            rw [hpi1]
        have hpow_bij : Function.Bijective (fun v : V => base * v ^ W.b i₁.1) := by
          have hsurj_pow : Function.Surjective (fun v : V => v ^ W.b i₁.1) :=
            isPGroup_surjective_zpow (hP.to_quotient (commutator G)) hi₁_unit
          have hsurj : Function.Surjective (fun v : V => base * v ^ W.b i₁.1) := fun w => by
            obtain ⟨v, hv⟩ := hsurj_pow (base⁻¹ * w)
            exact ⟨v, by dsimp only at hv ⊢; rw [hv, mul_inv_cancel_left]⟩
          exact Finite.surjective_iff_bijective.mp hsurj
        let eB : V ≃ V := Equiv.ofBijective _ hpow_bij
        have hcard_eq : Nat.card {v : V //
              Function.Surjective (fun a => bracketAV h3 a (Bfun (pack (y, v, r))))} =
            Nat.card {w : V // Function.Surjective (fun a => bracketAV h3 a w)} := by
          refine Nat.card_congr (eB.subtypeEquiv fun v => ?_)
          change Function.Surjective (fun a => bracketAV h3 a (Bfun (pack (y, v, r)))) ↔
            Function.Surjective (fun a => bracketAV h3 a (base * v ^ W.b i₁.1))
          rw [hB_eq v]
        rw [hcard_eq]
        exact card_good_bracketAV_V hP h3 hcyc
      have hU_card : Nat.card U = Nat.card V * Nat.card V * Nat.card (RestIdx → V) := by
        rw [← Nat.card_congr pack, Nat.card_prod, Nat.card_prod, mul_assoc]
      have hgood_pack : Nat.card {u : U // good u} =
          ∑ y ∈ Finset.univ.filter goodY, ∑ r : RestIdx → V,
            Nat.card {v : V //
              Function.Surjective (fun a => bracketAV h3 a (Bfun (pack (y, v, r))))} := by
        have h1 : Nat.card {u : U // good u} =
            Nat.card {t : V × V × (RestIdx → V) // good (pack t)} :=
          (Nat.card_congr (pack.subtypeEquiv fun _ => Iff.rfl)).symm
        rw [h1, Nat.card_eq_fintype_card, Fintype.card_subtype]
        have hfib : (Finset.univ.filter fun t : V × V × (RestIdx → V) => good (pack t)).card =
            ((Finset.univ.filter goodY).sigma fun y =>
              Finset.univ.sigma fun r : RestIdx → V =>
                Finset.univ.filter fun v : V =>
                  Function.Surjective (fun a => bracketAV h3 a (Bfun (pack (y, v, r))))).card := by
          refine Finset.card_bij
            (fun t _ => (⟨t.1, ⟨t.2.2, t.2.1⟩⟩ : Σ _ : V, Σ _ : RestIdx → V, V))
            (fun t ht => by
              obtain ⟨h1, h2, h3'⟩ := (Finset.mem_filter.mp ht).2
              have hk0 : pack t k₀ = t.1 := by simp [pack]
              rw [hk0] at h1 h2
              exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩,
                Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3'⟩⟩⟩)
            (fun t₁ _ t₂ _ h => by
              cases t₁ with | mk y₁ p₁ =>
              cases p₁ with | mk v₁ r₁ =>
              cases t₂ with | mk y₂ p₂ =>
              cases p₂ with | mk v₂ r₂ =>
              simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
              rcases h with ⟨rfl, rfl, rfl⟩; rfl)
            (fun s hs => by
              obtain ⟨hy, hs2⟩ := Finset.mem_sigma.mp hs
              obtain ⟨_, hv⟩ := Finset.mem_sigma.mp hs2
              obtain ⟨hy1, hy2⟩ := (Finset.mem_filter.mp hy).2
              have hB := (Finset.mem_filter.mp hv).2
              refine ⟨(s.1, s.2.2, s.2.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
              have hk0 : pack (s.1, s.2.2, s.2.1) k₀ = s.1 := by simp [pack]
              exact ⟨hk0.symm ▸ hy1, hk0.symm ▸ hy2, hB⟩)
        rw [hfib, Finset.card_sigma]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.card_sigma]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hgoodY_card : (Finset.univ.filter goodY).card = Nat.card {y : V // goodY y} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hinner_sum : (Finset.univ.filter goodY).card *
            (Nat.card (RestIdx → V) * Nat.card V) ≤
          p * Nat.card {u : U // good u} := by
        rw [hgood_pack, Finset.mul_sum]
        calc (Finset.univ.filter goodY).card * (Nat.card (RestIdx → V) * Nat.card V)
            = ∑ _y ∈ Finset.univ.filter goodY, (Nat.card (RestIdx → V) * Nat.card V) := by
                rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ y ∈ Finset.univ.filter goodY, p * ∑ r : RestIdx → V,
                Nat.card {v : V //
                  Function.Surjective (fun a => bracketAV h3 a (Bfun (pack (y, v, r))))} := by
                refine Finset.sum_le_sum fun y _ => ?_
                rw [Finset.mul_sum]
                calc Nat.card (RestIdx → V) * Nat.card V
                    = ∑ _r : RestIdx → V, Nat.card V := by
                        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
                          smul_eq_mul]
                  _ ≤ ∑ r : RestIdx → V, p * Nat.card {v : V //
                        Function.Surjective (fun a => bracketAV h3 a (Bfun (pack (y, v, r))))} :=
                        Finset.sum_le_sum fun r _ => hB_count y r
      calc Nat.card U = Nat.card V * (Nat.card (RestIdx → V) * Nat.card V) := by
            rw [hU_card]; ring
        _ ≤ (p ^ 2 * Nat.card {y : V // goodY y}) * (Nat.card (RestIdx → V) * Nat.card V) :=
            Nat.mul_le_mul_right _ hsel_y
        _ = p ^ 2 * ((Finset.univ.filter goodY).card * (Nat.card (RestIdx → V) * Nat.card V)) := by
            rw [hgoodY_card]; ring
        _ ≤ p ^ 2 * (p * Nat.card {u : U // good u}) := Nat.mul_le_mul_left _ hinner_sum
        _ = p ^ 3 * Nat.card {u : U // good u} := by ring
    · -- Only `k₀` has unit `W.b`: `goodY (u k₀)` implies `Surjective (bracketAV · (Bfun u))`
      push Not at hother
      obtain ⟨i₀, hi₀_unit⟩ := hunit
      have hi₀_ns : ¬ IsSecond q i₀ := fun hsec =>
        hi₀_unit ((smith_b_second_eq_zero hsmith i₀ hsec).symm ▸ dvd_zero _)
      have hi₀_eq : (⟨i₀, hi₀_ns⟩ : U_idx) = k₀ := by
        by_contra hne
        exact hi₀_unit (hother ⟨i₀, hi₀_ns⟩ hne)
      have hb0_unit : ¬ (p : ℤ) ∣ W.b k₀.1 := by rw [← hi₀_eq]; exact hi₀_unit
      have hauto : ∀ u : U, goodY (u k₀) → good u := by
        intro u ⟨hyD, hyW⟩
        refine ⟨hyD, hyW, ?_⟩
        -- Pick `a` with `bracketAV h3 a (u k₀) ∉ D ^ p`; then `bracketAV h3 a (Bfun u) ∉ D ^ p`
        obtain ⟨d, hdcard, ⟨eD⟩⟩ := exists_mulEquiv_zmod_pow_of_isCyclic (hP.to_subgroup _) hcyc
        have hd1 : 1 ≤ d := by
          by_contra h0
          have hd0 : d = 0 := by omega
          rw [hd0, pow_zero] at hdcard
          exact hDne hdcard
        have : NeZero (p ^ d) := ⟨pow_ne_zero d hp.ne_zero⟩
        obtain ⟨a, ha⟩ := hyD (eD.symm (ofAdd 1))
        refine surj_bracketAV_of_not_mem_pow_Dt hP h3 hcyc (e := e) (a := a) ?_
        refine not_mem_pow_Dt_of_not_mem_pow_D hP h3 hcyc ht ht_card ?_
        dsimp only
        rintro ⟨yD, hyD_eq⟩
        have hB_exp : bracketAV h3 a (Bfun u) =
            bracketAV h3 a (u k₀) ^ W.b k₀.1 *
              ∏ i ∈ Finset.univ.erase k₀, bracketAV h3 a (u i) ^ W.b i.1 := by
          dsimp only [Bfun]
          rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
          simp only [map_zpow]
        have hrest_pow : ∃ wD : thirdLayer (⊤ : Subgroup G),
            wD ^ p = ∏ i ∈ Finset.univ.erase k₀, bracketAV h3 a (u i) ^ W.b i.1 := by
          choose c hc using fun (i : U_idx) (hi : i ≠ k₀) => hother i hi
          refine ⟨∏ i ∈ Finset.univ.erase k₀,
            if hne : i ≠ k₀ then bracketAV h3 a (u i) ^ c i hne else 1, ?_⟩
          rw [← Finset.prod_pow]
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ k₀ := (Finset.mem_erase.mp hi).1
          rw [dite_eq_left hne, ← zpow_natCast, ← zpow_mul, mul_comm _ (p : ℤ), ← hc i hne]
        obtain ⟨wD, hwD⟩ := hrest_pow
        have hmodp : ((W.b k₀.1 : ZMod p) : ZMod p) = 0 := by
          have ha' : bracketAV h3 a (u k₀) = eD.symm (ofAdd 1) := ha
          have h1 : (yD * wD⁻¹) ^ p = bracketAV h3 a (u k₀) ^ W.b k₀.1 := by
            rw [mul_pow, inv_pow, hwD, hyD_eq, hB_exp, mul_inv_cancel_right]
          have h2 := congrArg (fun x =>
            ZMod.castHom (dvd_pow_self p (by omega : d ≠ 0)) (ZMod p) (toAdd (eD x))) h1
          rw [map_pow, toAdd_pow, nsmul_eq_mul, map_mul, map_natCast, ZMod.natCast_self, zero_mul,
            ha', map_zpow, toAdd_zpow, zsmul_eq_mul, eD.apply_symm_apply, toAdd_ofAdd, mul_one,
            map_intCast] at h2
          exact h2.symm
        exact hb0_unit ((ZMod.intCast_zmod_eq_zero_iff_dvd (W.b k₀.1) p).mp hmodp)
      -- Pull back `goodY` along the surjective projection `u ↦ u k₀`
      let eval0 : U →* V := Pi.evalMonoidHom (fun _ : U_idx => V) k₀
      have heval0_surj : Function.Surjective eval0 := fun y => ⟨fun _ => y, rfl⟩
      have hpull := card_filter_of_surjective_hom eval0 heval0_surj goodY
      have hU_goodY : Nat.card U ≤ p ^ 2 * Nat.card {u : U // goodY (u k₀)} := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
        have hVpos : 0 < Fintype.card V := Fintype.card_pos
        refine Nat.le_of_mul_le_mul_left ?_ hVpos
        change Fintype.card V * Fintype.card U ≤
          Fintype.card V * (p ^ 2 * (Finset.univ.filter fun u : U => goodY (eval0 u)).card)
        rw [mul_left_comm, hpull]
        have hsel' : Fintype.card V ≤ p ^ 2 * (Finset.univ.filter goodY).card := by
          simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using hsel_y
        calc Fintype.card V * Fintype.card U
            = Fintype.card U * Fintype.card V := mul_comm _ _
          _ ≤ Fintype.card U * (p ^ 2 * (Finset.univ.filter goodY).card) :=
              Nat.mul_le_mul_left _ hsel'
          _ = p ^ 2 * (Fintype.card U * (Finset.univ.filter goodY).card) := by ring
      have hle_good : Nat.card {u : U // goodY (u k₀)} ≤ Nat.card {u : U // good u} :=
        Nat.card_le_card_of_injective (fun u => ⟨u.1, hauto u.1 u.2⟩)
          fun _ _ h => Subtype.ext (Subtype.mk.inj h)
      have hp23 : p ^ 2 ≤ p ^ 3 := Nat.pow_le_pow_right hp.pos (by omega)
      exact hU_goodY.trans (Nat.mul_le_mul hp23 hle_good)
  exact fibreBoundWF_of_good_first_shift h3 hsmith hq_pos he_eq hf ht_card good
    (fun u hu => hu.1) hgood_count hgood_dens hWker

end UnitRow

end AmitClass3Rank2
