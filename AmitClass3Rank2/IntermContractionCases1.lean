/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.IntermContractionCore
public import AmitClass3Rank2.IntermContractionSocle
public import Mathlib.Algebra.MvPolynomial.Eval

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Branch 3, §27.2 (Part 2a): Single-Fibre Regular/Singular Lifting and `j₀ ≤ 1` Selection

Internal helper module for `AmitClass3Rank2.IntermContraction`:
- `corank_box_regular_fib`: single-fibre Hensel lifting at a regular point
  (`DQ x ≠ 0`, `Q x = 0`);
- `corank_box_singular_fib_g2`: fibre constancy of `g mod p^2` on a singular fibre;
- `corank_box_singular_g1_deg`: carry-free polynomial degree bound `deg g₁ ≤ dg` on the singular
  slice;
- `corank_box_alpha_of_j0_le_one`: `j₀ ≤ 1` `α`-selection for the §27.3 no-decomposable case.
-/

namespace AmitClass3Rank2

open scoped BigOperators
open MvPolynomial Multiplicative

section RegularAndSingular

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- Single-fibre Hensel lifting for a regular point `x` (`DQ x ≠ 0`, `Q x = 0`). -/
public theorem corank_box_regular_fib [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} (hq : 2 * q ≤ mW) (hq_pos : 0 < q) (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ)
    {y : G} {S : Submodule (ZMod p) (Lspace p G r)}
    (cov : ContractionCover p r y S)
    (eΩ : OmegaSub p G r ≃* Multiplicative (Fin (sI p G r) → ZMod p))
    (lam1 : YRow cov mW (by omega))
    {N l : ℕ} (hl2 : 2 ≤ l) (hlN : l ≤ N) (hlM : l ≤ cov.M)
    (πC : letI := ESubCommGroup p h3 r
      ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) (QuotientGroup.mk' (commutator G) y) →*
        Multiplicative (ZMod (p ^ N)))
    (lamC : Pspace p h3 r →ₗ[ZMod p] ZMod p)
    (hlamC_ker : ∀ z, lamC (betaPlus p h3 r
      (lspaceMk p r (QuotientGroup.mk' (commutator G) y)) z) = 0)
    (hlamC_F : letI := ESubCommGroup p h3 r
      ∀ z : ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) (QuotientGroup.mk' (commutator G) y),
        ZMod.castHom (dvd_pow_self p (n := N) (by omega)) (ZMod p) (toAdd (πC z)) =
          lamC (EspaceToPspace p h3 r
            ((espaceEquivContrFModP h3 eD hr hpr1_n (f ⟨0, hq_pos⟩)
              (QuotientGroup.mk' (commutator G) y)).symm (ModPVec.mk p z))))
    {rS : ℕ} (hrS_le : rS ≤ sI p G r - 1)
    (hrad : ∀ k : Fin (sI p G r - 1), rS ≤ k.val →
      ∀ w ∈ S, lamC (betaPlus p h3 r (cov.bS k).1 w) = 0)
    (hnondeg : ∀ c : Fin rS → ZMod p,
      (∀ w ∈ S, lamC (betaPlus p h3 r
        (∑ k : Fin rS, c k • (cov.bS ⟨k.val, by omega⟩ : S)).1 w) = 0) → c = 0)
    (fk' : Fin q → ℤ) (soc : (Fin (boxDim cov mW) → ZMod p) → ZMod p)
    (g : BoxDomain cov mW (by omega) → ZMod (p ^ l))
    (hg_def : ∀ b : BoxDomain cov mW (by omega),
      letI := commutatorQuotientCommGroup G
      let := ESubCommGroup p h3 r
      let yV := QuotientGroup.mk' (commutator G) y
      let v := withFirst (by omega) yV (boxToV cov (by omega) lam1 b)
      g b = mulPow1Hom (p := p) (show 1 ≤ l by omega)
          (soc (toAdd (boxModP cov (by omega) eΩ b))) +
        ∑ k ∈ (Finset.univ : Finset (Fin q)).filter (fun k : Fin q => 0 < k.val),
          (fk' k : ZMod (p ^ l)) *
            ZMod.castHom (pow_dvd_pow p hlN) (ZMod (p ^ l))
              (toAdd (πC (contrMk h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
                (pairPowE p h3 eD hr (v ⟨2 * k.val, by omega⟩)
                  (v ⟨2 * k.val + 1, by omega⟩))))))
    (x : Fin (boxDim cov mW) → ZMod p)
    (hg_x_p : ∀ b : BoxDomain cov mW (by omega), boxModP cov (by omega) eΩ b = ofAdd x →
      ZMod.castHom (dvd_pow_self p (n := l) (by omega)) (ZMod p) (g b) = 0)
    (k₀ : Fin q) (hk₀_pos : 0 < k₀.val) (hk₀_unit : ¬ (p : ℤ) ∣ fk' k₀)
    (side₀ : Fin 2)
    (hne : (fun j : Fin rS => x (boxIdxEquiv cov (by omega) (Sum.inr
      (⟨⟨2 * k₀.val + side₀.val, by omega⟩, by
        intro h; have := congrArg Fin.val h; dsimp at this; omega⟩,
       Sum.inl ⟨j.val, by omega⟩)))) ≠ 0) :
    p ^ (l - 1) * Nat.card {b : BoxDomain cov mW (by omega) //
        boxModP cov (by omega) eΩ b = ofAdd x ∧ g b = 0} =
      Nat.card {b : BoxDomain cov mW (by omega) // boxModP cov (by omega) eΩ b = ofAdd x} := by
  classical
  let := commutatorQuotientCommGroup G
  let := ESubCommGroup p h3 r
  have hp : p.Prime := Fact.out
  have hm : 0 < mW := by omega
  have : NeZero (p ^ cov.M) := ⟨pow_ne_zero cov.M hp.ne_zero⟩
  have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.ne_zero⟩
  have : NeZero (p ^ l) := ⟨pow_ne_zero l hp.ne_zero⟩
  let yV := QuotientGroup.mk' (commutator G) y
  let cMk := contrMk h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
  let γP (u w : G ⧸ commutator G) : ZMod (p ^ l) :=
    ZMod.castHom (pow_dvd_pow p hlN) (ZMod (p ^ l))
      (toAdd (πC (cMk (pairPowE p h3 eD hr u w))))
  have hγP_cast : ∀ u w, ZMod.castHom (dvd_pow_self p (n := l) (by omega)) (ZMod p) (γP u w) =
      lamC (betaPlus p h3 r (lspaceMk p r u) (lspaceMk p r w)) := fun u w => by
    dsimp only [γP]
    rw [cast_zmod_pow_one (show 1 ≤ l by omega) hlN, hlamC_F,
      ← espaceEquivContrFModP_mk, LinearEquiv.symm_apply_apply, EspaceToPspace_pairPowE h3 eD hr]
  let i_fix : {i : Fin mW // i ≠ ⟨0, hm⟩} :=
    ⟨⟨2 * k₀.val + side₀.val, by omega⟩, by
      intro h; have := congrArg Fin.val h; dsimp at this; omega⟩
  let cSlot : Fin rS → ZMod p := fun j =>
    x (boxIdxEquiv cov hm (Sum.inr (i_fix, Sum.inl ⟨j.val, by omega⟩)))
  obtain ⟨a₁, ha₁_ne⟩ : ∃ a₁ : Fin (sI p G r - 1),
      lamC (betaPlus p h3 r
        (∑ j : Fin rS, cSlot j • (cov.bS ⟨j.val, by omega⟩ : S)).1
        (cov.bS a₁).1) ≠ 0 := by
    by_contra hall; push Not at hall
    apply hne
    refine hnondeg cSlot fun w hw => ?_
    have hw_sum : (⟨w, hw⟩ : S) = ∑ a', cov.bS.repr ⟨w, hw⟩ a' • cov.bS a' :=
      (cov.bS.sum_repr ⟨w, hw⟩).symm
    have hw_val : w = ∑ a', cov.bS.repr ⟨w, hw⟩ a' • (cov.bS a' : Lspace p G r) := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val hw_sum
    rw [hw_val, map_sum, map_sum]
    exact Finset.sum_eq_zero fun a' _ => by rw [map_smul, map_smul, hall a', smul_zero]
  let oppSide : Fin 2 := if side₀ = 0 then 1 else 0
  let i_var : {i : Fin mW // i ≠ ⟨0, hm⟩} :=
    ⟨⟨2 * k₀.val + oppSide.val, by omega⟩, by
      intro h; have := congrArg Fin.val h; dsimp at this; omega⟩
  have hfix_ne_var : i_fix ≠ i_var := by
    intro h; have := congrArg (fun z => z.1.val) h
    dsimp [i_fix, i_var, oppSide] at this
    fin_cases side₀ <;> simp at this
  refine hensel_fibre_card cov hm eΩ hl2 hlM g x hg_x_p i_var a₁ ?_
  intro b hbx
  let sgn : ZMod (p ^ l) := if side₀ = 0 then 1 else -1
  let v_fix := boxToV cov hm lam1 b i_fix
  let γ : ZMod (p ^ l) := sgn * (fk' k₀ : ZMod (p ^ l)) * γP v_fix (cov.eS a₁)
  have hγ_unit : IsUnit γ := by
    refine isUnit_of_cast_zmod_ne_zero (by omega) γ ?_
    dsimp only [γ]
    rw [map_mul, map_mul, map_intCast, hγP_cast, cov.heS]
    have hsgn_ne : ZMod.castHom (dvd_pow_self p (n := l) (by omega)) (ZMod p) sgn ≠ 0 := by
      dsimp only [sgn]; split_ifs
      · rw [map_one]; exact one_ne_zero
      · rw [map_neg, map_one]; exact neg_ne_zero.mpr one_ne_zero
    have hfk_ne : (fk' k₀ : ZMod p) ≠ 0 := fun h0 =>
      hk₀_unit ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
    have hpair_ne : lamC (betaPlus p h3 r (lspaceMk p r v_fix) (cov.bS a₁).1) ≠ 0 := by
      rw [lspaceMk_boxToV cov hm lam1 b i_fix, map_add, LinearMap.add_apply, map_add,
        map_smul, LinearMap.smul_apply, map_smul, hlamC_ker, smul_zero, zero_add]
      have hslot_eq : lamC (betaPlus p h3 r (boxSlotS cov hm b i_fix) (cov.bS a₁).1) =
          lamC (betaPlus p h3 r
            (∑ j : Fin rS, cSlot j • (cov.bS ⟨j.val, by omega⟩ : S)).1
            (cov.bS a₁).1) := by
        dsimp only [boxSlotS]
        rw [map_sum, LinearMap.sum_apply, map_sum, Submodule.coe_sum, map_sum,
          LinearMap.sum_apply, map_sum]
        rw [← Finset.sum_filter_of_ne (p := fun a' : Fin (sI p G r - 1) => a'.val < rS)
          fun a' _ hne' => by
            by_contra hlt; push Not at hlt
            apply hne'; rw [map_smul, LinearMap.smul_apply, map_smul,
              hrad a' hlt _ (cov.bS a₁).2, smul_zero]]
        symm
        refine Finset.sum_bij (fun (j : Fin rS) _ => (⟨j.val, by omega⟩ : Fin (sI p G r - 1)))
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
          (fun _ _ _ _ h => Fin.ext (congrArg (fun z : Fin (sI p G r - 1) => z.val) h))
          (fun a' ha' => ⟨⟨a'.val, (Finset.mem_filter.mp ha').2⟩, Finset.mem_univ _, rfl⟩)
          (fun j _ => by
            have hbx_coord : cSlot j =
                ZMod.castHom (dvd_pow_self p (by have := cov.hM2; omega)) (ZMod p)
                  (toAdd ((b.2 i_fix).1 ⟨j.val, by omega⟩)) := by
              dsimp only [cSlot]
              rw [← toAdd_ofAdd x, ← hbx, boxModP_apply_inr_inl]
            rw [SetLike.val_smul, hbx_coord])
      rw [hslot_eq]; exact ha₁_ne
    exact mul_ne_zero (mul_ne_zero hsgn_ne hfk_ne) hpair_ne
  refine ⟨γ, hγ_unit, fun t => ?_⟩
  dsimp only
  let b' : BoxDomain cov mW hm :=
    (b.1, fun i => if i = i_var then
      (fun a => if a = a₁ then (b.2 i).1 a *
          ofAdd (((p : ℕ) : ZMod (p ^ cov.M)) * t) else (b.2 i).1 a,
        (b.2 i).2)
    else b.2 i)
  have hb'_mod : boxModP cov hm eΩ b' = boxModP cov hm eΩ b := by
    apply toAdd.injective; funext idx
    obtain ⟨s, rfl⟩ := (boxIdxEquiv cov hm).surjective idx
    rcases s with a | ⟨i, a | c⟩
    · rw [boxModP_apply_inl, boxModP_apply_inl]
    · rw [boxModP_apply_inr_inl, boxModP_apply_inr_inl]
      dsimp only [b']
      by_cases hi : i = i_var
      · simp only [hi, ↓reduceIte]
        by_cases ha : a = a₁
        · simp only [ha, ↓reduceIte]
          rw [toAdd_mul, toAdd_ofAdd, map_add, map_mul, map_natCast, ZMod.natCast_self,
            zero_mul, add_zero]
        · simp only [ha, ↓reduceIte]
      · simp only [hi, ↓reduceIte]
    · rw [boxModP_apply_inr_inr, boxModP_apply_inr_inr]
      dsimp only [b']
      by_cases hi : i = i_var <;> simp only [hi, ↓reduceIte]
  have hbox_var : boxToV cov hm lam1 b' i_var =
      boxToV cov hm lam1 b i_var *
        cov.eS a₁ ^ (((p : ℕ) : ZMod (p ^ cov.M)) * t).val := by
    change cov.psi (lam1 i_var, b'.2 i_var) = _
    have hbi : b'.2 i_var = (fun a => if a = a₁ then (b.2 i_var).1 a *
        ofAdd (((p : ℕ) : ZMod (p ^ cov.M)) * t) else (b.2 i_var).1 a, (b.2 i_var).2) := by
      simp [b']
    rw [hbi]
    have hprod : (∏ a : Fin (sI p G r - 1),
        zmodPowHom (cov.eS a) (cov.hV_exp (cov.eS a))
          (if a = a₁ then (b.2 i_var).1 a *
            ofAdd (((p : ℕ) : ZMod (p ^ cov.M)) * t) else (b.2 i_var).1 a)) =
        (∏ a : Fin (sI p G r - 1),
          zmodPowHom (cov.eS a) (cov.hV_exp (cov.eS a)) ((b.2 i_var).1 a)) *
          cov.eS a₁ ^ (((p : ℕ) : ZMod (p ^ cov.M)) * t).val := by
      have hf : ∀ a : Fin (sI p G r - 1),
          zmodPowHom (cov.eS a) (cov.hV_exp (cov.eS a))
            (if a = a₁ then (b.2 i_var).1 a *
              ofAdd (((p : ℕ) : ZMod (p ^ cov.M)) * t) else (b.2 i_var).1 a) =
          zmodPowHom (cov.eS a) (cov.hV_exp (cov.eS a)) ((b.2 i_var).1 a) *
            (if a = a₁ then cov.eS a₁ ^ (((p : ℕ) : ZMod (p ^ cov.M)) * t).val else 1) :=
        fun a => by
          by_cases ha : a = a₁
          · subst ha; simp only [↓reduceIte]; rw [map_mul, zmodPowHom_ofAdd]
          · simp only [ha, ↓reduceIte, mul_one]
      simp_rw [hf, Finset.prod_mul_distrib]; simp
    change zmodPowHom yV (cov.hV_exp yV) (lam1 i_var) *
      ((∏ a, zmodPowHom (cov.eS a) (cov.hV_exp (cov.eS a))
          (if a = a₁ then (b.2 i_var).1 a *
            ofAdd (((p : ℕ) : ZMod (p ^ cov.M)) * t) else (b.2 i_var).1 a)) *
        (∏ c, zmodPowHom (cov.σ c).1 (cov.hV_exp (cov.σ c).1) ((b.2 i_var).2 c))) =
      zmodPowHom yV (cov.hV_exp yV) (lam1 i_var) *
      ((∏ a, zmodPowHom (cov.eS a) (cov.hV_exp (cov.eS a)) ((b.2 i_var).1 a)) *
        (∏ c, zmodPowHom (cov.σ c).1 (cov.hV_exp (cov.σ c).1) ((b.2 i_var).2 c))) *
      cov.eS a₁ ^ (((p : ℕ) : ZMod (p ^ cov.M)) * t).val
    rw [hprod]; ac_rfl
  have hbox_other : ∀ i : {i : Fin mW // i ≠ ⟨0, hm⟩}, i ≠ i_var →
      boxToV cov hm lam1 b' i = boxToV cov hm lam1 b i := fun i hi => by
    simp [boxToV, b', hi]
  have hval_cast : ((((p : ℕ) : ZMod (p ^ cov.M)) * t).val : ZMod (p ^ l)) =
      ((p : ℕ) : ZMod (p ^ l)) * ZMod.castHom (pow_dvd_pow p hlM) (ZMod (p ^ l)) t := by
    have h1 : ((((p : ℕ) : ZMod (p ^ cov.M)) * t).val : ZMod (p ^ l)) =
        ZMod.castHom (pow_dvd_pow p hlM) (ZMod (p ^ l))
          (((p : ℕ) : ZMod (p ^ cov.M)) * t) := by
      conv_rhs => rw [← ZMod.natCast_zmod_val (((p : ℕ) : ZMod (p ^ cov.M)) * t), map_natCast]
    rw [h1, map_mul, map_natCast]
  have hdiff : g b' - g b = ((p : ℕ) : ZMod (p ^ l)) *
      (γ * ZMod.castHom (pow_dvd_pow p hlM) (ZMod (p ^ l)) t) := by
    rw [hg_def b', hg_def b, hb'_mod]
    have hsub : ∀ A B C : ZMod (p ^ l), (A + B) - (A + C) = B - C := fun _ _ _ => by ring
    rw [hsub, ← Finset.sum_sub_distrib]
    have hk₀_mem : k₀ ∈ (Finset.univ : Finset (Fin q)).filter (fun k : Fin q => 0 < k.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀_pos⟩
    rw [Finset.sum_eq_single k₀]
    · have hw : ∀ (b₁ : BoxDomain cov mW hm) (s : Fin 2),
          withFirst hm yV (boxToV cov hm lam1 b₁) ⟨2 * k₀.val + s.val, by omega⟩ =
          boxToV cov hm lam1 b₁ ⟨⟨2 * k₀.val + s.val, by omega⟩, by
            intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ := fun b₁ s => by
        unfold withFirst; split_ifs with h
        · have := congrArg Fin.val h; dsimp at this; omega
        · rfl
      have hγ_mul_r : ∀ u w₁ w₂, γP u (w₁ * w₂) = γP u w₁ + γP u w₂ :=
        fun u w₁ w₂ => by
        dsimp only [γP]
        rw [map_mul (pairPowE p h3 eD hr u), map_mul cMk, map_mul πC, toAdd_mul, map_add]
      have hγ_mul_l : ∀ u₁ u₂ w, γP (u₁ * u₂) w = γP u₁ w + γP u₂ w :=
        fun u₁ u₂ w => by
        dsimp only [γP]
        rw [map_mul (pairPowE p h3 eD hr), MonoidHom.mul_apply, map_mul cMk, map_mul πC,
          toAdd_mul, map_add]
      have hγ_pow_r : ∀ u w (n : ℕ), γP u (w ^ n) = (n : ZMod (p ^ l)) * γP u w :=
        fun u w n => by
          dsimp only [γP]
          rw [map_pow (pairPowE p h3 eD hr u), map_pow cMk, map_pow πC, toAdd_pow, map_nsmul,
            nsmul_eq_mul]
      have hγ_pow_l : ∀ u (n : ℕ) w, γP (u ^ n) w = (n : ZMod (p ^ l)) * γP u w :=
        fun u n w => by
          dsimp only [γP]
          rw [map_pow (pairPowE p h3 eD hr), MonoidHom.pow_apply, map_pow cMk, map_pow πC,
            toAdd_pow, map_nsmul, nsmul_eq_mul]
      have hγ_anti : ∀ u w, γP w u = - γP u w := fun u w => by
        dsimp only [γP]
        rw [pairPowE_antisymm h3 eD hr u w, map_inv, map_inv, toAdd_inv, map_neg]
      fin_cases side₀
      · have hw0 : ∀ b₁,
            withFirst hm yV (boxToV cov hm lam1 b₁) ⟨2 * k₀.val, by omega⟩ =
            boxToV cov hm lam1 b₁ i_fix := fun b₁ => hw b₁ 0
        have hw1 : ∀ b₁,
            withFirst hm yV (boxToV cov hm lam1 b₁) ⟨2 * k₀.val + 1, by omega⟩ =
            boxToV cov hm lam1 b₁ i_var := fun b₁ => hw b₁ 1
        change (fk' k₀ : ZMod (p ^ l)) * γP _ _ - (fk' k₀ : ZMod (p ^ l)) * γP _ _ = _
        rw [hw0, hw1, hw0, hw1, hbox_other i_fix hfix_ne_var, hbox_var, hγ_mul_r, hγ_pow_r,
          hval_cast]
        have hsgn1 : sgn = 1 := by simp [sgn]
        rw [show γ = 1 * (fk' k₀ : ZMod (p ^ l)) * γP v_fix (cov.eS a₁) from by
          dsimp only [γ]; rw [hsgn1]]
        dsimp only [v_fix]; ring
      · have hw0 : ∀ b₁,
            withFirst hm yV (boxToV cov hm lam1 b₁) ⟨2 * k₀.val, by omega⟩ =
            boxToV cov hm lam1 b₁ i_var := fun b₁ => hw b₁ 0
        have hw1 : ∀ b₁,
            withFirst hm yV (boxToV cov hm lam1 b₁) ⟨2 * k₀.val + 1, by omega⟩ =
            boxToV cov hm lam1 b₁ i_fix := fun b₁ => hw b₁ 1
        change (fk' k₀ : ZMod (p ^ l)) * γP _ _ - (fk' k₀ : ZMod (p ^ l)) * γP _ _ = _
        rw [hw0, hw1, hw0, hw1, hbox_other i_fix hfix_ne_var, hbox_var, hγ_mul_l, hγ_pow_l,
          hval_cast, hγ_anti v_fix (cov.eS a₁)]
        have hsgnm1 : sgn = -1 := by simp [sgn]
        rw [show γ = (-1) * (fk' k₀ : ZMod (p ^ l)) * γP v_fix (cov.eS a₁) from by
          dsimp only [γ]; rw [hsgnm1]]
        dsimp only [v_fix]; ring
    · intro k hk hne'
      have hkp : 0 < k.val := (Finset.mem_filter.mp hk).2
      have hi_ne : ∀ (s : Fin 2),
          (⟨⟨2 * k.val + s.val, by omega⟩, by
            intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ :
            {i : Fin mW // i ≠ ⟨0, hm⟩}) ≠ i_var := fun s h => by
        apply hne'; ext
        have := congrArg (fun z => z.1.val) h
        dsimp [i_var, oppSide] at this
        fin_cases side₀ <;> fin_cases s <;> simp at this <;> omega
      have heq : ∀ (s : Fin 2),
          withFirst hm yV (boxToV cov hm lam1 b') ⟨2 * k.val + s.val, by omega⟩ =
          withFirst hm yV (boxToV cov hm lam1 b) ⟨2 * k.val + s.val, by omega⟩ := fun s => by
        unfold withFirst; split_ifs with h
        · rfl
        · exact hbox_other ⟨_, h⟩ (hi_ne s)
      have h0 := heq 0; have h1 := heq 1
      simp only [Fin.val_zero, add_zero, Fin.val_one] at h0 h1
      rw [h0, h1, sub_self]
    · intro h; exact absurd hk₀_mem h
  exact eq_add_of_sub_eq' hdiff

/-- Fibre invariance of `g mod p^2` in the singular (`j₀ = 0`) case (Lemma 6.1). -/
public theorem corank_box_singular_fib_g2 [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} (hq : 2 * q ≤ mW) (hq_pos : 0 < q) (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ)
    {y : G} {S : Submodule (ZMod p) (Lspace p G r)}
    (hS : IsCompl (ZMod p ∙ lspaceMk p r (QuotientGroup.mk' (commutator G) y)) S)
    (cov : ContractionCover p r y S)
    (eΩ : OmegaSub p G r ≃* Multiplicative (Fin (sI p G r) → ZMod p))
    (lam1 : YRow cov mW (by omega))
    {N l : ℕ} (hl2 : 2 ≤ l) (hlN : l ≤ N)
    (πC : letI := ESubCommGroup p h3 r
      ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) (QuotientGroup.mk' (commutator G) y) →*
        Multiplicative (ZMod (p ^ N)))
    (lamC : Pspace p h3 r →ₗ[ZMod p] ZMod p)
    (hlamC_ker : ∀ z, lamC (betaPlus p h3 r
      (lspaceMk p r (QuotientGroup.mk' (commutator G) y)) z) = 0)
    (hlamC_F : letI := ESubCommGroup p h3 r
      ∀ z : ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) (QuotientGroup.mk' (commutator G) y),
        ZMod.castHom (dvd_pow_self p (n := N) (by omega)) (ZMod p) (toAdd (πC z)) =
          lamC (EspaceToPspace p h3 r
            ((espaceEquivContrFModP h3 eD hr hpr1_n (f ⟨0, hq_pos⟩)
              (QuotientGroup.mk' (commutator G) y)).symm (ModPVec.mk p z))))
    {rS : ℕ} (hrS_le : rS ≤ sI p G r - 1)
    (hrad : ∀ k : Fin (sI p G r - 1), rS ≤ k.val →
      ∀ w ∈ S, lamC (betaPlus p h3 r (cov.bS k).1 w) = 0)
    (fk' : Fin q → ℤ)
    (soc : (Fin (boxDim cov mW) → ZMod p) → ZMod p)
    (g : BoxDomain cov mW (by omega) → ZMod (p ^ l))
    (hg_def : ∀ b : BoxDomain cov mW (by omega),
      letI := commutatorQuotientCommGroup G
      letI := ESubCommGroup p h3 r
      let yV := QuotientGroup.mk' (commutator G) y
      let v := withFirst (by omega) yV (boxToV cov (by omega) lam1 b)
      g b = mulPow1Hom (p := p) (show 1 ≤ l by omega)
          (soc (toAdd (boxModP cov (by omega) eΩ b))) +
        ∑ k ∈ (Finset.univ : Finset (Fin q)).filter (fun k : Fin q => 0 < k.val),
          (fk' k : ZMod (p ^ l)) *
            ZMod.castHom (pow_dvd_pow p hlN) (ZMod (p ^ l))
              (toAdd (πC (contrMk h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
                (pairPowE p h3 eD hr (v ⟨2 * k.val, by omega⟩)
                  (v ⟨2 * k.val + 1, by omega⟩))))))
    {c K' : ℕ} (eSplit : Fin (c + K') ≃ Fin (boxDim cov mW))
    (hembed_bad : ∀ (x' : Fin K' → ZMod p) (k : Fin q) (hk : 0 < k.val),
      ¬ (p : ℤ) ∣ fk' k → ∀ (side : Fin 2) (j : Fin rS),
        ((Fin.append (0 : Fin c → ZMod p) x') ∘ eSplit.symm)
          (boxIdxEquiv cov (by omega) (Sum.inr
            (⟨⟨2 * k.val + side.val, by omega⟩, by
              intro h; have := congrArg Fin.val h; dsimp at this; omega⟩,
             Sum.inl ⟨j.val, by omega⟩))) = 0) :
    letI := commutatorQuotientCommGroup G
    let embedX (x' : Fin K' → ZMod p) : Fin (boxDim cov mW) → ZMod p :=
      (Fin.append 0 x') ∘ eSplit.symm
    let g₁ (x' : Fin K' → ZMod p) : ZMod p :=
      divPModP hl2 (g (boxLift cov (by omega) eΩ (embedX x')))
    (∀ (x' : Fin K' → ZMod p) (b : BoxDomain cov mW (by omega)),
      boxModP cov (by omega) eΩ b = ofAdd (embedX x') →
      ∀ (k : Fin q) (hk : 0 < k.val), ¬ (p : ℤ) ∣ fk' k →
        ∀ (side : Fin 2) (w : G ⧸ commutator G),
        lamC (betaPlus p h3 r (lspaceMk p r (boxToV cov (by omega) lam1 b
          ⟨⟨2 * k.val + side.val, by omega⟩, by
            intro h; have := congrArg Fin.val h; dsimp at this; omega⟩))
          (lspaceMk p r w)) = 0) ∧
    (∀ (x' : Fin K' → ZMod p) (b : BoxDomain cov mW (by omega)),
      boxModP cov (by omega) eΩ b = ofAdd (embedX x') →
      ZMod.castHom (pow_dvd_pow p hl2) (ZMod (p ^ 2)) (g b) =
        mulPow1Hom (p := p) (show 1 ≤ 2 by norm_num) (g₁ x')) := by
  classical
  let := commutatorQuotientCommGroup G
  let := ESubCommGroup p h3 r
  have hp : p.Prime := Fact.out
  have hm : 0 < mW := by omega
  have : NeZero (p ^ cov.M) := ⟨pow_ne_zero cov.M hp.ne_zero⟩
  have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.ne_zero⟩
  have : NeZero (p ^ l) := ⟨pow_ne_zero l hp.ne_zero⟩
  let yV := QuotientGroup.mk' (commutator G) y
  let cMk := contrMk h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
  let M₀ : Finset (Fin q) :=
    Finset.univ.filter fun k : Fin q => 0 < k.val ∧ ¬ (p : ℤ) ∣ fk' k
  let γP (u w : G ⧸ commutator G) : ZMod (p ^ l) :=
    ZMod.castHom (pow_dvd_pow p hlN) (ZMod (p ^ l))
      (toAdd (πC (cMk (pairPowE p h3 eD hr u w))))
  have hγP_cast : ∀ u w, ZMod.castHom (dvd_pow_self p (n := l) (by omega)) (ZMod p) (γP u w) =
      lamC (betaPlus p h3 r (lspaceMk p r u) (lspaceMk p r w)) := fun u w => by
    dsimp only [γP]
    rw [cast_zmod_pow_one (show 1 ≤ l by omega) hlN, hlamC_F,
      ← espaceEquivContrFModP_mk, LinearEquiv.symm_apply_apply, EspaceToPspace_pairPowE h3 eD hr]
  let embedX (x' : Fin K' → ZMod p) : Fin (boxDim cov mW) → ZMod p :=
    (Fin.append 0 x') ∘ eSplit.symm
  let liftZero (x' : Fin K' → ZMod p) : BoxDomain cov mW hm := boxLift cov hm eΩ (embedX x')
  let g₁ (x' : Fin K' → ZMod p) : ZMod p := divPModP hl2 (g (liftZero x'))
  have hrad_all : ∀ a' : Fin (sI p G r - 1), rS ≤ a'.val → ∀ w : Lspace p G r,
      lamC (betaPlus p h3 r (cov.bS a').1 w) = 0 := fun a' ha' w => by
    have hw : w ∈ (ZMod p ∙ lspaceMk p r yV) ⊔ S := by rw [hS.sup_eq_top]; trivial
    obtain ⟨w₁, hw₁, s, hs, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
    rw [map_add, map_smul, map_add, map_smul, betaPlus_antisymm h3 r, map_neg, hlamC_ker,
      neg_zero, smul_zero, zero_add, hrad a' ha' s hs]
  have hrad_lift : ∀ (x' : Fin K' → ZMod p) (b : BoxDomain cov mW hm),
      boxModP cov hm eΩ b = ofAdd (embedX x') →
      ∀ (k : Fin q) (hk : 0 < k.val), ¬ (p : ℤ) ∣ fk' k →
        ∀ (side : Fin 2) (w : G ⧸ commutator G),
        ZMod.castHom (dvd_pow_self p (n := l) (by omega)) (ZMod p)
          (γP (boxToV cov hm lam1 b ⟨⟨2 * k.val + side.val, by omega⟩, by
            intro h; have := congrArg Fin.val h; dsimp at this; omega⟩) w) = 0 := by
    intro x' b hbx k hk hnd side w
    let i : {i : Fin mW // i ≠ ⟨0, hm⟩} :=
      ⟨⟨2 * k.val + side.val, by omega⟩, by
        intro h; have := congrArg Fin.val h; dsimp at this; omega⟩
    rw [hγP_cast, lspaceMk_boxToV cov hm lam1 b i, map_add, LinearMap.add_apply, map_add,
      map_smul, LinearMap.smul_apply, map_smul, hlamC_ker, smul_zero, zero_add]
    dsimp only [boxSlotS]
    rw [map_sum, LinearMap.sum_apply, map_sum]
    refine Finset.sum_eq_zero fun a' _ => ?_
    rw [map_smul, LinearMap.smul_apply, map_smul]
    by_cases hlt : a'.val < rS
    · have hcoord : ZMod.castHom (dvd_pow_self p (by have := cov.hM2; omega)) (ZMod p)
          (toAdd ((b.2 i).1 a')) = 0 := by
        rw [← boxModP_apply_inr_inl cov hm eΩ b i a', hbx, toAdd_ofAdd]
        exact hembed_bad x' k hk hnd side ⟨a'.val, hlt⟩
      rw [hcoord, zero_smul]
    · rw [hrad_all a' (by omega), smul_zero]
  have hrad_lam : ∀ (x' : Fin K' → ZMod p) (b : BoxDomain cov mW hm),
      boxModP cov hm eΩ b = ofAdd (embedX x') →
      ∀ (k : Fin q) (hk : 0 < k.val), ¬ (p : ℤ) ∣ fk' k →
        ∀ (side : Fin 2) (w : G ⧸ commutator G),
        lamC (betaPlus p h3 r (lspaceMk p r (boxToV cov hm lam1 b
          ⟨⟨2 * k.val + side.val, by omega⟩, by
            intro h; have := congrArg Fin.val h; dsimp at this; omega⟩))
          (lspaceMk p r w)) = 0 := fun x' b hbx k hk hnd side w => by
    rw [← hγP_cast]; exact hrad_lift x' b hbx k hk hnd side w
  have hfib_g2 : ∀ (x' : Fin K' → ZMod p) (b : BoxDomain cov mW hm),
      boxModP cov hm eΩ b = ofAdd (embedX x') →
      ZMod.castHom (pow_dvd_pow p hl2) (ZMod (p ^ 2)) (g b) =
        mulPow1Hom (p := p) (show 1 ≤ 2 by norm_num) (g₁ x') := by
    intro x' b hbx
    let b₀ := liftZero x'
    have hb₀_mod : boxModP cov hm eΩ b₀ = ofAdd (embedX x') := boxModP_boxLift cov hm eΩ _
    have hg₀_p : ZMod.castHom (dvd_pow_self p (n := l) (by omega)) (ZMod p) (g b₀) = 0 := by
      rw [hg_def b₀, map_add, mulPow1Hom_cast_one hl2, zero_add, map_sum]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk_pos : 0 < k.val := (Finset.mem_filter.mp hk).2
      rw [map_mul, map_intCast]
      by_cases hdvd : (p : ℤ) ∣ fk' k
      · rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd, zero_mul]
      · have hwf0 : withFirst hm yV (boxToV cov hm lam1 b₀) ⟨2 * k.val, by omega⟩ =
            boxToV cov hm lam1 b₀ ⟨⟨2 * k.val, by omega⟩, by
              intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ := by
          unfold withFirst; split_ifs with h
          · have := congrArg Fin.val h; dsimp at this; omega
          · rfl
        rw [hwf0]
        change (fk' k : ZMod p) *
          ZMod.castHom (dvd_pow_self p (n := l) (by omega)) (ZMod p) (γP _ _) = 0
        have h0 := hrad_lift x' b₀ hb₀_mod k hk_pos hdvd 0
          (withFirst hm yV (boxToV cov hm lam1 b₀) ⟨2 * k.val + 1, by omega⟩)
        simpa only [Fin.val_zero, add_zero] using congrArg ((fk' k : ZMod p) * ·) h0 |>.trans
          (mul_zero _)
    rw [mulPow1Hom_divPModP hl2 (g b₀) hg₀_p]
    refine sub_eq_zero.mp ?_
    rw [← map_sub]
    have hdiff_pow : ∀ i : {i : Fin mW // i ≠ ⟨0, hm⟩},
        ∃ w : G ⧸ commutator G,
          boxToV cov hm lam1 b i = boxToV cov hm lam1 b₀ i * w ^ p := fun i => by
      have hS_p : ∀ a : Fin (sI p G r - 1),
          ∃ t : ZMod (p ^ cov.M),
            (b.2 i).1 a * ((b₀.2 i).1 a)⁻¹ = ofAdd t ^ p := fun a => by
        have hmod_eq : ZMod.castHom (dvd_pow_self p (by have := cov.hM2; omega)) (ZMod p)
            (toAdd ((b.2 i).1 a * ((b₀.2 i).1 a)⁻¹)) = 0 := by
          rw [toAdd_mul, toAdd_inv, map_add, map_neg]
          have h1 : toAdd (boxModP cov hm eΩ b) (boxIdxEquiv cov hm (Sum.inr (i, Sum.inl a))) =
              toAdd (boxModP cov hm eΩ b₀) (boxIdxEquiv cov hm (Sum.inr (i, Sum.inl a))) := by
            rw [hbx, hb₀_mod]
          rw [boxModP_apply_inr_inl, boxModP_apply_inr_inl] at h1
          rw [h1, add_neg_cancel]
        obtain ⟨t, ht⟩ := exists_mul_p_of_cast_eq_zero (by have := cov.hM2; omega) _ hmod_eq
        refine ⟨t, toAdd.injective ?_⟩
        rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, ← ht]
      have hK_p : ∀ c' : Fin cov.s',
          ∃ t : ZMod (p ^ cov.M),
            (b.2 i).2 c' * ((b₀.2 i).2 c')⁻¹ = ofAdd t ^ p := fun c' => by
        have hmod_eq : ZMod.castHom (dvd_pow_self p (by have := cov.hM2; omega)) (ZMod p)
            (toAdd ((b.2 i).2 c' * ((b₀.2 i).2 c')⁻¹)) = 0 := by
          rw [toAdd_mul, toAdd_inv, map_add, map_neg]
          have h1 : toAdd (boxModP cov hm eΩ b) (boxIdxEquiv cov hm (Sum.inr (i, Sum.inr c'))) =
              toAdd (boxModP cov hm eΩ b₀) (boxIdxEquiv cov hm (Sum.inr (i, Sum.inr c'))) := by
            rw [hbx, hb₀_mod]
          rw [boxModP_apply_inr_inr, boxModP_apply_inr_inr] at h1
          rw [h1, add_neg_cancel]
        obtain ⟨t, ht⟩ := exists_mul_p_of_cast_eq_zero (by have := cov.hM2; omega) _ hmod_eq
        refine ⟨t, toAdd.injective ?_⟩
        rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, ← ht]
      choose tS htS using hS_p
      choose tK htK using hK_p
      refine ⟨cov.psi (1, (fun a => ofAdd (tS a), fun c' => ofAdd (tK c'))), ?_⟩
      rw [← map_pow cov.psi]
      change cov.psi (lam1 i, b.2 i) = cov.psi (lam1 i, b₀.2 i) * cov.psi _
      rw [← map_mul cov.psi]
      congr 1
      refine Prod.ext (by simp) (Prod.ext (funext fun a => ?_) (funext fun c' => ?_))
      · change (b.2 i).1 a = (b₀.2 i).1 a * ofAdd (tS a) ^ p
        rw [← htS a, mul_left_comm, mul_inv_cancel, mul_one]
      · change (b.2 i).2 c' = (b₀.2 i).2 c' * ofAdd (tK c') ^ p
        rw [← htK c', mul_left_comm, mul_inv_cancel, mul_one]
    have hγ_mul_r : ∀ u w₁ w₂, γP u (w₁ * w₂) = γP u w₁ + γP u w₂ :=
      fun u w₁ w₂ => by
      dsimp only [γP]
      rw [map_mul (pairPowE p h3 eD hr u), map_mul cMk, map_mul πC, toAdd_mul, map_add]
    have hγ_mul_l : ∀ u₁ u₂ w, γP (u₁ * u₂) w = γP u₁ w + γP u₂ w :=
      fun u₁ u₂ w => by
      dsimp only [γP]
      rw [map_mul (pairPowE p h3 eD hr), MonoidHom.mul_apply, map_mul cMk, map_mul πC,
        toAdd_mul, map_add]
    have hγ_pow_r : ∀ u w (n : ℕ), γP u (w ^ n) = (n : ZMod (p ^ l)) * γP u w :=
      fun u w n => by
        dsimp only [γP]
        rw [map_pow (pairPowE p h3 eD hr u), map_pow cMk, map_pow πC, toAdd_pow, map_nsmul,
          nsmul_eq_mul]
    have hγ_pow_l : ∀ u (n : ℕ) w, γP (u ^ n) w = (n : ZMod (p ^ l)) * γP u w :=
      fun u n w => by
        dsimp only [γP]
        rw [map_pow (pairPowE p h3 eD hr), MonoidHom.pow_apply, map_pow cMk, map_pow πC,
          toAdd_pow, map_nsmul, nsmul_eq_mul]
    have hγ_anti : ∀ u w, γP w u = - γP u w := fun u w => by
      dsimp only [γP]
      rw [pairPowE_antisymm h3 eD hr u w, map_inv, map_inv, toAdd_inv, map_neg]
    rw [hg_def b, hg_def b₀, hbx, hb₀_mod]
    have hsub : ∀ A B C : ZMod (p ^ l), (A + B) - (A + C) = B - C := fun _ _ _ => by ring
    rw [hsub, ← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_pos : 0 < k.val := (Finset.mem_filter.mp hk).2
    let i₀ : {i : Fin mW // i ≠ ⟨0, hm⟩} :=
      ⟨⟨2 * k.val, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp at this; omega⟩
    let i₁ : {i : Fin mW // i ≠ ⟨0, hm⟩} :=
      ⟨⟨2 * k.val + 1, by omega⟩, by
        intro h; have := congrArg Fin.val h; dsimp at this; omega⟩
    obtain ⟨w₀, hw₀⟩ := hdiff_pow i₀
    obtain ⟨w₁, hw₁⟩ := hdiff_pow i₁
    have hwf0 : ∀ b', withFirst hm yV (boxToV cov hm lam1 b') ⟨2 * k.val, by omega⟩ =
        boxToV cov hm lam1 b' i₀ := fun b' => by
      unfold withFirst; split_ifs with h
      · exact absurd h i₀.2
      · rfl
    have hwf1 : ∀ b', withFirst hm yV (boxToV cov hm lam1 b') ⟨2 * k.val + 1, by omega⟩ =
        boxToV cov hm lam1 b' i₁ := fun b' => by
      unfold withFirst; split_ifs with h
      · exact absurd h i₁.2
      · rfl
    change ZMod.castHom (pow_dvd_pow p hl2) (ZMod (p ^ 2))
      ((fk' k : ZMod (p ^ l)) * γP _ _ - (fk' k : ZMod (p ^ l)) * γP _ _) = 0
    rw [hwf0, hwf1, hwf0, hwf1, hw₀, hw₁, ← mul_sub]
    have hexp :
        γP (boxToV cov hm lam1 b₀ i₀ * w₀ ^ p) (boxToV cov hm lam1 b₀ i₁ * w₁ ^ p) -
          γP (boxToV cov hm lam1 b₀ i₀) (boxToV cov hm lam1 b₀ i₁) =
        ((p : ℕ) : ZMod (p ^ l)) * γP (boxToV cov hm lam1 b₀ i₀) w₁ +
        ((p : ℕ) : ZMod (p ^ l)) * γP w₀ (boxToV cov hm lam1 b₀ i₁) +
        ((p ^ 2 : ℕ) : ZMod (p ^ l)) * γP w₀ w₁ := by
      simp only [hγ_mul_l, hγ_mul_r, hγ_pow_l, hγ_pow_r, pow_two, Nat.cast_mul]; ring
    rw [hexp]
    by_cases hkM : k ∈ M₀
    · have hk_nd : ¬ (p : ℤ) ∣ fk' k := (Finset.mem_filter.mp hkM).2.2
      have hp2_zero : ∀ z : ZMod (p ^ l),
          ZMod.castHom (dvd_pow_self p (n := l) (by omega)) (ZMod p) z = 0 →
          ZMod.castHom (pow_dvd_pow p hl2) (ZMod (p ^ 2))
            (((p : ℕ) : ZMod (p ^ l)) * z) = 0 := fun z hz => by
        obtain ⟨m, rfl⟩ := exists_mul_p_of_cast_eq_zero (by omega) z hz
        rw [← mul_assoc]
        have hpp : ((p : ℕ) : ZMod (p ^ l)) * ((p : ℕ) : ZMod (p ^ l)) =
            ((p ^ 2 : ℕ) : ZMod (p ^ l)) := by rw [pow_two, Nat.cast_mul]
        rw [hpp, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
      have h1 : ZMod.castHom (dvd_pow_self p (n := l) (by omega)) (ZMod p)
          (γP (boxToV cov hm lam1 b₀ i₀) w₁) = 0 := by
        simpa only [Fin.val_zero, add_zero] using hrad_lift x' b₀ hb₀_mod k hk_pos hk_nd 0 w₁
      have h2 : ZMod.castHom (dvd_pow_self p (n := l) (by omega)) (ZMod p)
          (γP w₀ (boxToV cov hm lam1 b₀ i₁)) = 0 := by
        rw [hγ_anti, map_neg]
        simpa only [Fin.val_one] using congrArg Neg.neg
          (hrad_lift x' b₀ hb₀_mod k hk_pos hk_nd 1 w₀) |>.trans neg_zero
      rw [map_mul, map_add, map_add, hp2_zero _ h1, hp2_zero _ h2, map_mul, map_natCast,
        ZMod.natCast_self, zero_mul, add_zero, add_zero, mul_zero]
    · have hp_fk : (p : ℤ) ∣ fk' k := by
        by_contra hnd; exact hkM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_pos, hnd⟩)
      obtain ⟨m, hm'⟩ := hp_fk
      have hfact : (fk' k : ZMod (p ^ l)) *
          (((p : ℕ) : ZMod (p ^ l)) * γP (boxToV cov hm lam1 b₀ i₀) w₁ +
           ((p : ℕ) : ZMod (p ^ l)) * γP w₀ (boxToV cov hm lam1 b₀ i₁) +
           ((p ^ 2 : ℕ) : ZMod (p ^ l)) * γP w₀ w₁) =
          ((p ^ 2 : ℕ) : ZMod (p ^ l)) * ((m : ZMod (p ^ l)) *
            (γP (boxToV cov hm lam1 b₀ i₀) w₁ + γP w₀ (boxToV cov hm lam1 b₀ i₁) +
             ((p : ℕ) : ZMod (p ^ l)) * γP w₀ w₁)) := by
        rw [hm', Int.cast_mul, Int.cast_natCast, pow_two, Nat.cast_mul]; ring
      rw [hfact, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  exact ⟨hrad_lam, hfib_g2⟩

/-- Carry-free polynomial degree bound for `g₁ = divPModP ∘ g ∘ liftZero` in the singular
(`j₀ = 0`) case (Lemma 6.2). -/
public theorem corank_box_singular_g1_deg [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} (hq : 2 * q ≤ mW) (hq_pos : 0 < q) (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ)
    {y : G} {S : Submodule (ZMod p) (Lspace p G r)}
    (hS : IsCompl (ZMod p ∙ lspaceMk p r (QuotientGroup.mk' (commutator G) y)) S)
    (cov : ContractionCover p r y S)
    (eΩ : OmegaSub p G r ≃* Multiplicative (Fin (sI p G r) → ZMod p))
    (lam1 : YRow cov mW (by omega))
    {N l : ℕ} (hl2 : 2 ≤ l) (hlN : l ≤ N)
    (πC : letI := ESubCommGroup p h3 r
      ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) (QuotientGroup.mk' (commutator G) y) →*
        Multiplicative (ZMod (p ^ N)))
    (lamC : Pspace p h3 r →ₗ[ZMod p] ZMod p)
    (hlamC_ker : ∀ z, lamC (betaPlus p h3 r
      (lspaceMk p r (QuotientGroup.mk' (commutator G) y)) z) = 0)
    (hlamC_F : letI := ESubCommGroup p h3 r
      ∀ z : ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) (QuotientGroup.mk' (commutator G) y),
        ZMod.castHom (dvd_pow_self p (n := N) (by omega)) (ZMod p) (toAdd (πC z)) =
          lamC (EspaceToPspace p h3 r
            ((espaceEquivContrFModP h3 eD hr hpr1_n (f ⟨0, hq_pos⟩)
              (QuotientGroup.mk' (commutator G) y)).symm (ModPVec.mk p z))))
    {rS : ℕ} (hrS_le : rS ≤ sI p G r - 1)
    (hrad : ∀ k : Fin (sI p G r - 1), rS ≤ k.val →
      ∀ w ∈ S, lamC (betaPlus p h3 r (cov.bS k).1 w) = 0)
    (fk' : Fin q → ℤ)
    (soc : (Fin (boxDim cov mW) → ZMod p) → ZMod p)
    (hsoc_deg : HasPolyDeg (if deltaI p h3 r = 2 then 1 else 3) soc)
    (g : BoxDomain cov mW (by omega) → ZMod (p ^ l))
    (hg_def : ∀ b : BoxDomain cov mW (by omega),
      letI := commutatorQuotientCommGroup G
      letI := ESubCommGroup p h3 r
      let yV := QuotientGroup.mk' (commutator G) y
      let v := withFirst (by omega) yV (boxToV cov (by omega) lam1 b)
      g b = mulPow1Hom (p := p) (show 1 ≤ l by omega)
          (soc (toAdd (boxModP cov (by omega) eΩ b))) +
        ∑ k ∈ (Finset.univ : Finset (Fin q)).filter (fun k : Fin q => 0 < k.val),
          (fk' k : ZMod (p ^ l)) *
            ZMod.castHom (pow_dvd_pow p hlN) (ZMod (p ^ l))
              (toAdd (πC (contrMk h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
                (pairPowE p h3 eD hr (v ⟨2 * k.val, by omega⟩)
                  (v ⟨2 * k.val + 1, by omega⟩))))))
    (hg1 : g 1 = 0)
    {c K' : ℕ} (eSplit : Fin (c + K') ≃ Fin (boxDim cov mW))
    (hembed_bad : ∀ (x' : Fin K' → ZMod p) (k : Fin q) (hk : 0 < k.val),
      ¬ (p : ℤ) ∣ fk' k → ∀ (side : Fin 2) (j : Fin rS),
        ((Fin.append (0 : Fin c → ZMod p) x') ∘ eSplit.symm)
          (boxIdxEquiv cov (by omega) (Sum.inr
            (⟨⟨2 * k.val + side.val, by omega⟩, by
              intro h; have := congrArg Fin.val h; dsimp at this; omega⟩,
             Sum.inl ⟨j.val, by omega⟩))) = 0)
    (hrad_lam : ∀ (x' : Fin K' → ZMod p) (b : BoxDomain cov mW (by omega)),
      boxModP cov (by omega) eΩ b = ofAdd ((Fin.append 0 x') ∘ eSplit.symm) →
      ∀ (k : Fin q) (hk : 0 < k.val), ¬ (p : ℤ) ∣ fk' k →
        ∀ (side : Fin 2) (w : G ⧸ commutator G),
        lamC (betaPlus p h3 r (lspaceMk p r (boxToV cov (by omega) lam1 b
          ⟨⟨2 * k.val + side.val, by omega⟩, by
            intro h; have := congrArg Fin.val h; dsimp at this; omega⟩))
          (lspaceMk p r w)) = 0) :
    let embedX (x' : Fin K' → ZMod p) : Fin (boxDim cov mW) → ZMod p :=
      (Fin.append 0 x') ∘ eSplit.symm
    let g₁ (x' : Fin K' → ZMod p) : ZMod p :=
      divPModP hl2 (g (boxLift cov (by omega) eΩ (embedX x')))
    let dg := if 3 ≤ l ∨ deltaI p h3 r = 2 then 2 else 3
    HasPolyDeg dg g₁ ∧ g₁ 0 = 0 := by
  classical
  let := commutatorQuotientCommGroup G
  let := ESubCommGroup p h3 r
  have hp : p.Prime := Fact.out
  have hm : 0 < mW := by omega
  have : NeZero (p ^ cov.M) := ⟨pow_ne_zero cov.M hp.ne_zero⟩
  have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.ne_zero⟩
  have : NeZero (p ^ l) := ⟨pow_ne_zero l hp.ne_zero⟩
  let yV := QuotientGroup.mk' (commutator G) y
  let cMk := contrMk h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
  let M₀ : Finset (Fin q) :=
    Finset.univ.filter fun k : Fin q => 0 < k.val ∧ ¬ (p : ℤ) ∣ fk' k
  let γP (u w : G ⧸ commutator G) : ZMod (p ^ l) :=
    ZMod.castHom (pow_dvd_pow p hlN) (ZMod (p ^ l))
      (toAdd (πC (cMk (pairPowE p h3 eD hr u w))))
  have hγP_cast : ∀ u w, ZMod.castHom (dvd_pow_self p (n := l) (by omega)) (ZMod p) (γP u w) =
      lamC (betaPlus p h3 r (lspaceMk p r u) (lspaceMk p r w)) := fun u w => by
    dsimp only [γP]
    rw [cast_zmod_pow_one (show 1 ≤ l by omega) hlN, hlamC_F,
      ← espaceEquivContrFModP_mk, LinearEquiv.symm_apply_apply, EspaceToPspace_pairPowE h3 eD hr]
  let embedX (x' : Fin K' → ZMod p) : Fin (boxDim cov mW) → ZMod p :=
    (Fin.append 0 x') ∘ eSplit.symm
  let liftZero (x' : Fin K' → ZMod p) : BoxDomain cov mW hm := boxLift cov hm eΩ (embedX x')
  let g₁ (x' : Fin K' → ZMod p) : ZMod p := divPModP hl2 (g (liftZero x'))
  have hg₁_0 : g₁ 0 = 0 := by
    have he0 : embedX 0 = 0 := by
      funext i; dsimp only [embedX, Function.comp_apply, Pi.zero_apply]
      cases h : eSplit.symm i using Fin.addCases with
      | left _ => simp [Fin.append_left]
      | right _ => simp [Fin.append_right]
    dsimp only [g₁, liftZero]
    rw [he0, boxLift_zero, hg1, divPModP_zero hl2]
  have hrad_all : ∀ a' : Fin (sI p G r - 1), rS ≤ a'.val → ∀ w : Lspace p G r,
      lamC (betaPlus p h3 r (cov.bS a').1 w) = 0 := fun a' ha' w => by
    have hw : w ∈ (ZMod p ∙ lspaceMk p r yV) ⊔ S := by rw [hS.sup_eq_top]; trivial
    obtain ⟨w₁, hw₁, s, hs, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
    rw [map_add, map_smul, map_add, map_smul, betaPlus_antisymm h3 r, map_neg, hlamC_ker,
      neg_zero, smul_zero, zero_add, hrad a' ha' s hs]
  let dg := if 3 ≤ l ∨ deltaI p h3 r = 2 then 2 else 3
  have hcomp_embed : ∀ {d : ℕ} {fn : (Fin (boxDim cov mW) → ZMod p) → ZMod p},
      HasPolyDeg d fn → HasPolyDeg d (fun x' => fn (embedX x')) :=
    fun hfn => HasPolyDeg.comp_embed eSplit hfn
  have hg₁_deg : HasPolyDeg dg g₁ := by
    let Gen := (Unit ⊕ {a' : Fin (sI p G r - 1) // rS ≤ a'.val}) ⊕ Fin cov.s'
    let genVal : Gen → G ⧸ commutator G := fun g' => match g' with
      | Sum.inl (Sum.inl ()) => yV
      | Sum.inl (Sum.inr a') => cov.eS a'.1
      | Sum.inr c' => (cov.σ c').1
    let genExp (i : {i : Fin mW // i ≠ ⟨0, hm⟩}) (x' : Fin K' → ZMod p) : Gen → ℕ :=
      fun g' => match g' with
        | Sum.inl (Sum.inl ()) => (toAdd (lam1 i)).val
        | Sum.inl (Sum.inr a') =>
            (embedX x' (boxIdxEquiv cov hm (Sum.inr (i, Sum.inl a'.1)))).val
        | Sum.inr c' =>
            (embedX x' (boxIdxEquiv cov hm (Sum.inr (i, Sum.inr c')))).val
    have hgen_p : ∀ g₁' g₂' : Gen,
        ZMod.castHom (dvd_pow_self p (n := l) (by omega)) (ZMod p)
          (γP (genVal g₁') (genVal g₂')) = 0 := fun g₁' g₂' => by
      rw [hγP_cast]
      rcases g₁' with (⟨⟩ | a₁') | c₁'
      · exact hlamC_ker _
      · dsimp only [genVal]; rw [cov.heS]; exact hrad_all a₁'.1 a₁'.2 _
      · have hσ0 : lspaceMk p r (cov.σ c₁').1 = 0 := by
          change ModPVec.mk p (QuotientGroup.mk' (torsV p G r) (cov.σ c₁').1) = 0
          have hq1 : QuotientGroup.mk' (torsV p G r) (cov.σ c₁').1 = 1 :=
            (QuotientGroup.eq_one_iff (cov.σ c₁').1).mpr (cov.σ c₁').2
          rw [hq1, ModPVec.mk_one]
        dsimp only [genVal]; rw [hσ0, map_zero, LinearMap.zero_apply, map_zero]
    have hgen_prod : ∀ (x' : Fin K' → ZMod p) (k : M₀) (side : Fin 2),
        let i : {i : Fin mW // i ≠ ⟨0, hm⟩} :=
          ⟨⟨2 * k.1.val + side.val, by have := (Finset.mem_filter.mp k.2).2.1; omega⟩, by
            have := (Finset.mem_filter.mp k.2).2.1
            intro h; have := congrArg Fin.val h; dsimp at this; omega⟩
        boxToV cov hm lam1 (liftZero x') i = ∏ g' : Gen, genVal g' ^ genExp i x' g' := by
      intro x' k side i
      have hk_pos : 0 < k.1.val := (Finset.mem_filter.mp k.2).2.1
      have hk_nd : ¬ (p : ℤ) ∣ fk' k.1 := (Finset.mem_filter.mp k.2).2.2
      change zmodPowHom yV (cov.hV_exp yV) (lam1 i) *
        ((∏ a' : Fin (sI p G r - 1),
            zmodPowHom (cov.eS a') (cov.hV_exp (cov.eS a'))
              (ofAdd ((embedX x' (boxIdxEquiv cov hm (Sum.inr (i, Sum.inl a')))).val :
                ZMod (p ^ cov.M)))) *
         (∏ c' : Fin cov.s',
            zmodPowHom (cov.σ c').1 (cov.hV_exp (cov.σ c').1)
              (ofAdd ((embedX x' (boxIdxEquiv cov hm (Sum.inr (i, Sum.inr c')))).val :
                ZMod (p ^ cov.M))))) = _
      have hval_lt : ∀ z : ZMod p, z.val < p ^ cov.M := fun z =>
        lt_of_lt_of_le z.val_lt (by
          calc p = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ cov.M := Nat.pow_le_pow_right hp.pos (by have := cov.hM2; omega))
      have hS_eq : (∏ a' : Fin (sI p G r - 1),
            zmodPowHom (cov.eS a') (cov.hV_exp (cov.eS a'))
              (ofAdd ((embedX x' (boxIdxEquiv cov hm (Sum.inr (i, Sum.inl a')))).val :
                ZMod (p ^ cov.M)))) =
          ∏ a' : {a' : Fin (sI p G r - 1) // rS ≤ a'.val},
            cov.eS a'.1 ^ (embedX x' (boxIdxEquiv cov hm (Sum.inr (i, Sum.inl a'.1)))).val := by
        rw [← Finset.prod_filter_of_ne (p := fun a' : Fin (sI p G r - 1) => rS ≤ a'.val)
          fun a' _ hne => by
            by_contra hge; push Not at hge
            apply hne
            have hz : embedX x' (boxIdxEquiv cov hm (Sum.inr (i, Sum.inl a'))) = 0 :=
              hembed_bad x' k.1 hk_pos hk_nd side ⟨a'.val, hge⟩
            rw [hz, ZMod.val_zero, Nat.cast_zero, ofAdd_zero, map_one]]
        symm
        refine Finset.prod_bij (fun (a' : {a' : Fin (sI p G r - 1) // rS ≤ a'.val}) _ => a'.1)
          (fun a' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a'.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun a' ha' => ⟨⟨a', (Finset.mem_filter.mp ha').2⟩, Finset.mem_univ _, rfl⟩)
          (fun a' _ => by rw [zmodPowHom_ofAdd, ZMod.val_natCast_of_lt (hval_lt _)])
      have hK_eq : (∏ c' : Fin cov.s',
            zmodPowHom (cov.σ c').1 (cov.hV_exp (cov.σ c').1)
              (ofAdd ((embedX x' (boxIdxEquiv cov hm (Sum.inr (i, Sum.inr c')))).val :
                ZMod (p ^ cov.M)))) =
          ∏ c' : Fin cov.s',
            (cov.σ c').1 ^ (embedX x' (boxIdxEquiv cov hm (Sum.inr (i, Sum.inr c')))).val :=
        Finset.prod_congr rfl fun c' _ => by
          rw [zmodPowHom_ofAdd, ZMod.val_natCast_of_lt (hval_lt _)]
      rw [hS_eq, hK_eq]
      simp only [Gen, Fintype.prod_sum_type, Finset.univ_unique, Finset.prod_singleton,
        genVal, genExp, mul_assoc]
      rfl
    have hγ_finset_prod : ∀ (s t : Finset Gen) (eu ev : Gen → ℕ),
        γP (∏ a ∈ s, genVal a ^ eu a) (∏ b ∈ t, genVal b ^ ev b) =
          ∑ a ∈ s, ∑ b ∈ t,
            ((eu a * ev b : ℕ) : ZMod (p ^ l)) * γP (genVal a) (genVal b) := by
      intro s t eu ev
      have hL : ∀ w, γP (∏ a ∈ s, genVal a ^ eu a) w =
          ∑ a ∈ s, (eu a : ZMod (p ^ l)) * γP (genVal a) w := by
        intro w
        induction s using Finset.induction_on with
        | empty =>
          dsimp only [γP]
          rw [Finset.prod_empty, Finset.sum_empty, map_one (pairPowE p h3 eD hr),
            MonoidHom.one_apply, map_one, map_one, toAdd_one, map_zero]
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ← ih]
          dsimp only [γP]
          rw [map_mul (pairPowE p h3 eD hr), MonoidHom.mul_apply, map_mul cMk, map_mul πC,
            toAdd_mul, map_add, map_pow (pairPowE p h3 eD hr), MonoidHom.pow_apply, map_pow cMk,
            map_pow πC, toAdd_pow, map_nsmul, nsmul_eq_mul]
      have hR : ∀ u', γP u' (∏ b ∈ t, genVal b ^ ev b) =
          ∑ b ∈ t, (ev b : ZMod (p ^ l)) * γP u' (genVal b) := by
        intro u'
        induction t using Finset.induction_on with
        | empty =>
          dsimp only [γP]
          rw [Finset.prod_empty, Finset.sum_empty, map_one (pairPowE p h3 eD hr u'),
            map_one, map_one, toAdd_one, map_zero]
        | insert b t hb ih =>
          rw [Finset.prod_insert hb, Finset.sum_insert hb, ← ih]
          dsimp only [γP]
          rw [map_mul (pairPowE p h3 eD hr u'), map_mul cMk, map_mul πC, toAdd_mul, map_add,
            map_pow (pairPowE p h3 eD hr u'), map_pow cMk, map_pow πC, toAdd_pow, map_nsmul,
            nsmul_eq_mul]
      rw [hL]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hR, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by push_cast; ring
    let M_high : Finset (Fin q) :=
      Finset.univ.filter fun k : Fin q => 0 < k.val ∧ (p : ℤ) ∣ fk' k
    let fk'' : Fin q → ℤ := fun k => fk' k / (p : ℤ)
    have hfk'_high : ∀ k ∈ M_high, fk' k = (p : ℤ) * fk'' k := fun k hk =>
      (Int.mul_ediv_cancel' (Finset.mem_filter.mp hk).2.2).symm
    let projM : ZMod (p ^ cov.M) →+* ZMod p :=
      ZMod.castHom (dvd_pow_self p (by have := cov.hM2; omega)) (ZMod p)
    let cV1 : Fin mW → V1Space p G := fun i =>
      if h : i = ⟨0, hm⟩ then ModPVec.mk p yV
      else projM (toAdd (lam1 ⟨i, h⟩)) • ModPVec.mk p yV
    let linV1 : Fin mW → (Fin (boxDim cov mW) → ZMod p) →ₗ[ZMod p] V1Space p G := fun i =>
      if h : i = ⟨0, hm⟩ then 0
      else
        (∑ a' : Fin (sI p G r - 1),
          (LinearMap.proj (R := ZMod p) (φ := fun _ : Fin (boxDim cov mW) => ZMod p)
            (boxIdxEquiv cov hm (Sum.inr (⟨i, h⟩, Sum.inl a')))).smulRight
            (ModPVec.mk p (cov.eS a'))) +
        (∑ c' : Fin cov.s',
          (LinearMap.proj (R := ZMod p) (φ := fun _ : Fin (boxDim cov mW) => ZMod p)
            (boxIdxEquiv cov hm (Sum.inr (⟨i, h⟩, Sum.inr c')))).smulRight
            (ModPVec.mk p (cov.σ c').1))
    have hletter_V1 : ∀ (b : BoxDomain cov mW hm) (i : Fin mW),
        ModPVec.mk p (withFirst hm yV (boxToV cov hm lam1 b) i) =
          cV1 i + linV1 i (toAdd (boxModP cov hm eΩ b)) := fun b i => by
      unfold withFirst cV1 linV1
      split_ifs with hi
      · simp
      · rw [modPVec_boxToV cov hm eΩ lam1 b ⟨i, hi⟩, LinearMap.add_apply, LinearMap.sum_apply,
          LinearMap.sum_apply]
        simp only [LinearMap.smulRight_apply, LinearMap.proj_apply, add_assoc]; rfl
    let B_C : V1Space p G →ₗ[ZMod p] V1Space p G →ₗ[ZMod p] ZMod p :=
      LinearMap.mk₂ (ZMod p) (fun u w =>
        lamC (betaPlus p h3 r (v1ToLspace p G r u) (v1ToLspace p G r w)))
        (fun a b c => by simp) (fun c a b => by simp)
        (fun a b c => by simp) (fun c a b => by simp)
    have hpart : (Finset.univ.filter fun k : Fin q => 0 < k.val) = M₀ ∪ M_high := by
      ext k
      simp only [M₀, M_high, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hdivk : (p : ℤ) ∣ fk' k <;> simp [hdivk]
    have hdisj : Disjoint M₀ M_high := by
      rw [Finset.disjoint_left]; intro k h1 h2
      exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
    have hg₁_formula : ∀ x' : Fin K' → ZMod p,
        g₁ x' =
          (if l = 2 then soc (embedX x') else 0) +
          ((∑ k : M₀, (fk' k.1 : ZMod p) *
            ∑ g₁' : Gen, ∑ g₂' : Gen,
              (genExp ⟨⟨2 * k.1.val, by omega⟩, by
                  have := (Finset.mem_filter.mp k.2).2.1
                  intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ x' g₁' : ZMod p) *
              (genExp ⟨⟨2 * k.1.val + 1, by omega⟩, by
                  have := (Finset.mem_filter.mp k.2).2.1
                  intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ x' g₂' : ZMod p) *
              divPModP hl2 (γP (genVal g₁') (genVal g₂'))) +
           (∑ k ∈ M_high, (fk'' k : ZMod p) *
              B_C (cV1 ⟨2 * k.val, by omega⟩ + linV1 ⟨2 * k.val, by omega⟩ (embedX x'))
                (cV1 ⟨2 * k.val + 1, by omega⟩ +
                  linV1 ⟨2 * k.val + 1, by omega⟩ (embedX x')))) := by
      intro x'
      let v := withFirst hm yV (boxToV cov hm lam1 (liftZero x'))
      have hg_x' : g (liftZero x') =
          mulPow1Hom (p := p) (show 1 ≤ l by omega) (soc (embedX x')) +
          ((∑ k ∈ M₀, (fk' k : ZMod (p ^ l)) *
              γP (v ⟨2 * k.val, by omega⟩) (v ⟨2 * k.val + 1, by omega⟩)) +
           (∑ k ∈ M_high, (fk' k : ZMod (p ^ l)) *
              γP (v ⟨2 * k.val, by omega⟩) (v ⟨2 * k.val + 1, by omega⟩))) := by
        rw [hg_def (liftZero x'), boxModP_boxLift, toAdd_ofAdd, hpart, Finset.sum_union hdisj]
      dsimp only [g₁]
      rw [hg_x']
      have hterm_M0_p : ∀ k ∈ M₀, ZMod.castHom (dvd_pow_self p (n := l) (by omega)) (ZMod p)
          ((fk' k : ZMod (p ^ l)) *
            γP (v ⟨2 * k.val, by omega⟩) (v ⟨2 * k.val + 1, by omega⟩)) = 0 :=
        fun k hk => by
        rw [map_mul, hγP_cast]
        have hk_pos : 0 < k.val := (Finset.mem_filter.mp hk).2.1
        have hk_nd : ¬ (p : ℤ) ∣ fk' k := (Finset.mem_filter.mp hk).2.2
        have hwf0 : v ⟨2 * k.val, by omega⟩ =
            boxToV cov hm lam1 (liftZero x') ⟨⟨2 * k.val, by omega⟩, by
              intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ := by
          dsimp only [v]; unfold withFirst; split_ifs with h
          · have := congrArg Fin.val h; dsimp at this; omega
          · rfl
        rw [hwf0]
        have h0 := hrad_lam x' (liftZero x') (boxModP_boxLift cov hm eΩ _) k hk_pos hk_nd 0
          (v ⟨2 * k.val + 1, by omega⟩)
        simp only [Fin.val_zero, add_zero] at h0
        rw [h0, mul_zero]
      have hterm_high_p : ∀ k ∈ M_high,
          ZMod.castHom (dvd_pow_self p (n := l) (by omega)) (ZMod p)
            ((fk' k : ZMod (p ^ l)) *
              γP (v ⟨2 * k.val, by omega⟩) (v ⟨2 * k.val + 1, by omega⟩)) = 0 :=
        fun k hk => by
        rw [map_mul, map_intCast,
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Finset.mem_filter.mp hk).2.2, zero_mul]
      have hsum_M0_p : ZMod.castHom (dvd_pow_self p (n := l) (by omega)) (ZMod p)
          (∑ k ∈ M₀, (fk' k : ZMod (p ^ l)) *
            γP (v ⟨2 * k.val, by omega⟩) (v ⟨2 * k.val + 1, by omega⟩)) = 0 := by
        rw [map_sum]; exact Finset.sum_eq_zero hterm_M0_p
      have hsum_high_p : ZMod.castHom (dvd_pow_self p (n := l) (by omega)) (ZMod p)
          (∑ k ∈ M_high, (fk' k : ZMod (p ^ l)) *
            γP (v ⟨2 * k.val, by omega⟩) (v ⟨2 * k.val + 1, by omega⟩)) = 0 := by
        rw [map_sum]; exact Finset.sum_eq_zero hterm_high_p
      rw [divPModP_add hl2 _ _ (mulPow1Hom_cast_one hl2 _) (by
            rw [map_add, hsum_M0_p, hsum_high_p, add_zero]),
        divPModP_mulPow1Hom_socle hl2,
        divPModP_add hl2 _ _ hsum_M0_p hsum_high_p,
        divPModP_sum hl2 M₀ _ hterm_M0_p,
        divPModP_sum hl2 M_high _ hterm_high_p]
      congr 1; congr 1
      · rw [← Finset.sum_attach M₀]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk_pos : 0 < k.1.val := (Finset.mem_filter.mp k.2).2.1
        have hk_nd : ¬ (p : ℤ) ∣ fk' k.1 := (Finset.mem_filter.mp k.2).2.2
        have hwf0 : v ⟨2 * k.1.val, by omega⟩ =
            boxToV cov hm lam1 (liftZero x') ⟨⟨2 * k.1.val, by omega⟩, by
              intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ := by
          dsimp only [v]; unfold withFirst; split_ifs with h
          · have := congrArg Fin.val h; dsimp at this; omega
          · rfl
        have hwf1 : v ⟨2 * k.1.val + 1, by omega⟩ =
            boxToV cov hm lam1 (liftZero x') ⟨⟨2 * k.1.val + 1, by omega⟩, by
              intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ := by
          dsimp only [v]; unfold withFirst; split_ifs with h
          · have := congrArg Fin.val h; dsimp at this; omega
          · rfl
        have h0_rad : ZMod.castHom (dvd_pow_self p (n := l) (by omega)) (ZMod p)
            (γP (boxToV cov hm lam1 (liftZero x') ⟨⟨2 * k.1.val, by omega⟩, by
                intro h; have := congrArg Fin.val h; dsimp at this; omega⟩)
              (boxToV cov hm lam1 (liftZero x') ⟨⟨2 * k.1.val + 1, by omega⟩, by
                intro h; have := congrArg Fin.val h; dsimp at this; omega⟩)) = 0 := by
          rw [hγP_cast]
          simpa only [Fin.val_zero, add_zero] using
            hrad_lam x' (liftZero x') (boxModP_boxLift cov hm eΩ _) k.1 hk_pos hk_nd 0 _
        rw [hwf0, hwf1, divPModP_mul_int hl2 _ _ h0_rad]
        have hp0 := hgen_prod x' k 0
        have hp1 := hgen_prod x' k 1
        simp only [Fin.val_zero, add_zero, Fin.val_one] at hp0 hp1
        rw [hp0, hp1, hγ_finset_prod Finset.univ Finset.univ]
        congr 1
        rw [divPModP_sum hl2 Finset.univ _ (fun g₁' _ => by
          rw [map_sum]
          exact Finset.sum_eq_zero fun g₂' _ => by rw [map_mul, hgen_p, mul_zero])]
        refine Finset.sum_congr rfl fun g₁' _ => ?_
        rw [divPModP_sum hl2 Finset.univ _ (fun g₂' _ => by rw [map_mul, hgen_p, mul_zero])]
        refine Finset.sum_congr rfl fun g₂' _ => ?_
        rw [divPModP_mul_nat hl2 _ _ (hgen_p g₁' g₂'), Nat.cast_mul]
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [hfk'_high k hk, Int.cast_mul, Int.cast_natCast, mul_assoc, divPModP_p_mul hl2,
          map_mul, map_intCast, hγP_cast]
        congr 1
        have h1 := hletter_V1 (liftZero x') ⟨2 * k.val, by omega⟩
        have h2 := hletter_V1 (liftZero x') ⟨2 * k.val + 1, by omega⟩
        rw [boxModP_boxLift, toAdd_ofAdd] at h1 h2
        change lamC (betaPlus p h3 r (lspaceMk p r (v ⟨2 * k.val, by omega⟩))
          (lspaceMk p r (v ⟨2 * k.val + 1, by omega⟩))) = _
        dsimp only [v]
        rw [← h1, ← h2]
        simp [B_C, v1ToLspace_mk]
    rw [show g₁ = _ from funext hg₁_formula]
    have hdeg_soc : HasPolyDeg dg (fun x' => if l = 2 then soc (embedX x') else 0) := by
      split_ifs with hl2'
      · refine (hcomp_embed hsoc_deg).mono ?_
        dsimp only [dg]; split_ifs <;> omega
      · exact (HasPolyDeg.const 0).mono (Nat.zero_le _)
    have hdeg_gen : ∀ (i : {i : Fin mW // i ≠ ⟨0, hm⟩}) (g' : Gen),
        HasPolyDeg 1 (fun x' : Fin K' → ZMod p => (genExp i x' g' : ZMod p)) := fun i g' => by
      rcases g' with (u | a') | c'
      · cases u
        exact (HasPolyDeg.const (((toAdd (lam1 i)).val : ℕ) : ZMod p)).mono (Nat.zero_le 1)
      · exact (hcomp_embed (HasPolyDeg.coord _)).imp_eq fun x' => by
          dsimp only [genExp]; exact (ZMod.natCast_zmod_val _).symm
      · exact (hcomp_embed (HasPolyDeg.coord _)).imp_eq fun x' => by
          dsimp only [genExp]; exact (ZMod.natCast_zmod_val _).symm
    have hdeg_M0 : HasPolyDeg dg (fun x' => ∑ k : M₀, (fk' k.1 : ZMod p) *
        ∑ g₁' : Gen, ∑ g₂' : Gen,
          (genExp ⟨⟨2 * k.1.val, by omega⟩, by
              have := (Finset.mem_filter.mp k.2).2.1
              intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ x' g₁' : ZMod p) *
          (genExp ⟨⟨2 * k.1.val + 1, by omega⟩, by
              have := (Finset.mem_filter.mp k.2).2.1
              intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ x' g₂' : ZMod p) *
          divPModP hl2 (γP (genVal g₁') (genVal g₂'))) :=
      (HasPolyDeg.sum Finset.univ fun k _ => HasPolyDeg.smul _
        (HasPolyDeg.sum Finset.univ fun g₁' _ => HasPolyDeg.sum Finset.univ fun g₂' _ =>
          (HasPolyDeg.smul (divPModP hl2 (γP (genVal g₁') (genVal g₂')))
            ((hdeg_gen _ g₁').mul (hdeg_gen _ g₂'))).imp_eq fun x' => by ring)).mono (by
              dsimp only [dg]; split_ifs <;> omega)
    have hdeg_high : HasPolyDeg dg (fun x' => ∑ k ∈ M_high, (fk'' k : ZMod p) *
        B_C (cV1 ⟨2 * k.val, by omega⟩ + linV1 ⟨2 * k.val, by omega⟩ (embedX x'))
          (cV1 ⟨2 * k.val + 1, by omega⟩ + linV1 ⟨2 * k.val + 1, by omega⟩ (embedX x'))) :=
      (HasPolyDeg.sum M_high fun k _ => HasPolyDeg.smul _
        (hcomp_embed (hasPolyDeg_bilin_affine' B_C _ _ _ _))).mono (by
          dsimp only [dg]; split_ifs <;> omega)
    exact hdeg_soc.add (hdeg_M0.add hdeg_high)
  exact ⟨hg₁_deg, hg₁_0⟩

/-- Helper for `j₀ ≤ 1` `aL`-selection when `a = 0 ∧ deltaI = 2` (used in both regular
`j₀ = 1` and singular `j₀ = 0` branches of `corank_box_analysis_of_a_lt`). -/
public lemma corank_box_alpha_of_j0_le_one [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} (hq : 2 * q ≤ mW) (hq_pos : 0 < q) (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ)
    {y : G} {S : Submodule (ZMod p) (Lspace p G r)}
    (cov : ContractionCover p r y S)
    (eΩ : OmegaSub p G r ≃* Multiplicative (Fin (sI p G r) → ZMod p))
    (lam1 : YRow cov mW (by omega))
    (lamC : Pspace p h3 r →ₗ[ZMod p] ZMod p)
    {rS : ℕ} (hrS2 : 2 ≤ rS) (hrS_le : rS ≤ sI p G r - 1)
    (hrad : ∀ k : Fin (sI p G r - 1), rS ≤ k.val →
      ∀ w ∈ S, lamC (betaPlus p h3 r (cov.bS k).1 w) = 0)
    (hnondeg : ∀ c : Fin rS → ZMod p,
      (∀ w ∈ S, lamC (betaPlus p h3 r
        (∑ k : Fin rS, c k • (cov.bS ⟨k.val, by omega⟩ : S)).1 w) = 0) → c = 0)
    (fk' : Fin q → ℤ) (hfk0 : ∀ k, fk' k = f k)
    (PSig : MvPolynomial (Fin (boxDim cov mW)) (ZMod p))
    (hzero_in_Sig : ∀ b : BoxDomain cov mW (by omega),
      evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1 →
      eval (toAdd (boxModP cov (by omega) eΩ b)) PSig ≠ 0)
    (DQ : (Fin (boxDim cov mW) → ZMod p) →ₗ[ZMod p]
      (↥(Finset.univ.filter fun k : Fin q => 0 < k.val ∧ ¬ (p : ℤ) ∣ fk' k) →
        Fin 2 → Fin rS → ZMod p))
    (hDQ_apply : ∀ x
      (k : ↥(Finset.univ.filter fun k : Fin q => 0 < k.val ∧ ¬ (p : ℤ) ∣ fk' k))
      (side : Fin 2) (j : Fin rS),
      DQ x k side j = x (boxIdxEquiv cov (by omega) (Sum.inr
        (⟨⟨2 * k.1.val + side.val, by have := (Finset.mem_filter.mp k.2).2.1; omega⟩, by
          have := (Finset.mem_filter.mp k.2).2.1
          intro h; have := congrArg Fin.val h; dsimp at this; omega⟩,
         Sum.inl ⟨j.val, by omega⟩))))
    (hj01 : Module.finrank (ZMod p)
      (Submodule.span (ZMod p) {u | ∃ x, eval x PSig ≠ 0 ∧ DQ x = u}) ≤ 1) :
    ∃ aL ∈ S, (∃ bL ∈ S, lamC (betaPlus p h3 r aL bL) ≠ 0) ∧
      ∀ b : BoxDomain cov mW (by omega),
        evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1 →
        (∀ k : Fin q, ∀ hk : 0 < k.val, ¬ (p : ℤ) ∣ f k →
          (∃ c : ZMod p, ∀ w ∈ S, lamC (betaPlus p h3 r
            (boxSlotS cov (by omega) b ⟨⟨2 * k.val, by omega⟩, by
              intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ - c • aL) w) = 0) ∧
          (∃ c : ZMod p, ∀ w ∈ S, lamC (betaPlus p h3 r
            (boxSlotS cov (by omega) b ⟨⟨2 * k.val + 1, by omega⟩, by
              intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ - c • aL) w) = 0)) →
        ∀ k : Fin q, ∀ hk : 0 < k.val, ¬ (p : ℤ) ∣ f k →
          (∀ w ∈ S, lamC (betaPlus p h3 r
            (boxSlotS cov (by omega) b ⟨⟨2 * k.val, by omega⟩, by
              intro h; have := congrArg Fin.val h; dsimp at this; omega⟩) w) = 0) ∧
          (∀ w ∈ S, lamC (betaPlus p h3 r
            (boxSlotS cov (by omega) b ⟨⟨2 * k.val + 1, by omega⟩, by
              intro h; have := congrArg Fin.val h; dsimp at this; omega⟩) w) = 0) := by
  let := ESubCommGroup p h3 r
  have hm : 0 < mW := by omega
  let M₀ : Finset (Fin q) :=
    Finset.univ.filter fun k : Fin q => 0 < k.val ∧ ¬ (p : ℤ) ∣ fk' k
  let U := M₀ → Fin 2 → Fin rS → ZMod p
  let U₀ : Submodule (ZMod p) U :=
    Submodule.span (ZMod p) {u : U | ∃ x : Fin (boxDim cov mW) → ZMod p,
      eval x PSig ≠ 0 ∧ DQ x = u}
  let j₀ := Module.finrank (ZMod p) U₀
  have hslot_rad : ∀ (b : BoxDomain cov mW hm) (k : M₀) (side : Fin 2),
      let i : {i : Fin mW // i ≠ ⟨0, hm⟩} :=
        ⟨⟨2 * k.1.val + side.val, by have := (Finset.mem_filter.mp k.2).2.1; omega⟩,
          by have := (Finset.mem_filter.mp k.2).2.1
             intro h; have := congrArg Fin.val h; dsimp at this; omega⟩
      ∀ w ∈ S, lamC (betaPlus p h3 r
        (boxSlotS cov hm b i -
          (∑ j : Fin rS, DQ (toAdd (boxModP cov hm eΩ b)) k side j •
            (cov.bS ⟨j.val, by omega⟩ : S)).1) w) = 0 := by
    intro b k side i w hw
    have hdiff : boxSlotS cov hm b i -
        (∑ j : Fin rS, DQ (toAdd (boxModP cov hm eΩ b)) k side j •
          (cov.bS ⟨j.val, by omega⟩ : S)).1 =
        ∑ a' ∈ Finset.univ.filter (fun a' : Fin (sI p G r - 1) => rS ≤ a'.val),
          (ZMod.castHom (dvd_pow_self p (by have := cov.hM2; omega)) (ZMod p)
            (toAdd ((b.2 i).1 a'))) • (cov.bS a' : Lspace p G r) := by
      dsimp only [boxSlotS]
      have hsplit := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun a' : Fin (sI p G r - 1) => a'.val < rS)
        (f := fun a' : Fin (sI p G r - 1) =>
          (ZMod.castHom (dvd_pow_self p (by have := cov.hM2; omega)) (ZMod p)
            (toAdd ((b.2 i).1 a'))) • (cov.bS a' : Lspace p G r))).symm
      have hnot : (Finset.univ.filter fun a' : Fin (sI p G r - 1) => ¬ a'.val < rS) =
          Finset.univ.filter fun a' : Fin (sI p G r - 1) => rS ≤ a'.val := by
        ext a'; simp [not_lt]
      have hlt_eq : (∑ a' ∈ Finset.univ.filter (fun a' : Fin (sI p G r - 1) => a'.val < rS),
          (ZMod.castHom (dvd_pow_self p (by have := cov.hM2; omega)) (ZMod p)
            (toAdd ((b.2 i).1 a'))) • (cov.bS a' : Lspace p G r)) =
          (∑ j : Fin rS, DQ (toAdd (boxModP cov hm eΩ b)) k side j •
            (cov.bS ⟨j.val, by omega⟩ : S)).1 := by
        rw [Submodule.coe_sum]
        symm
        refine Finset.sum_bij (fun (j : Fin rS) _ => (⟨j.val, by omega⟩ : Fin (sI p G r - 1)))
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
          (fun _ _ _ _ h => Fin.ext (congrArg (fun z : Fin (sI p G r - 1) => z.val) h))
          (fun a' ha' => ⟨⟨a'.val, (Finset.mem_filter.mp ha').2⟩, Finset.mem_univ _, rfl⟩)
          (fun j _ => by
            rw [SetLike.val_smul, hDQ_apply, boxModP_apply_inr_inl])
      rw [hsplit, hnot, hlt_eq, add_sub_cancel_left]
    rw [hdiff, map_sum, LinearMap.sum_apply, map_sum]
    refine Finset.sum_eq_zero fun a' ha' => ?_
    rw [map_smul, LinearMap.smul_apply, map_smul,
      hrad a' (Finset.mem_filter.mp ha').2 w hw, smul_zero]
  have hex_w : ∃ wα : Fin rS → ZMod p, wα ≠ 0 ∧
      ∀ u ∈ U₀,
        (∀ (k : M₀) (side : Fin 2), ∃ c : ZMod p, u k side = c • wα) → u = 0 := by
    have hj0_le : j₀ ≤ 1 := hj01
    by_cases hj0 : j₀ = 0
    · refine ⟨Pi.single ⟨0, by omega⟩ (1 : ZMod p),
        fun h => (one_ne_zero : (1 : ZMod p) ≠ 0) (by
          have := congrFun h ⟨0, by omega⟩; simp at this), fun u hu _ => ?_⟩
      have hbot : U₀ = ⊥ := (Submodule.finrank_eq_zero (R := ZMod p) (S := U₀)).mp hj0
      rw [hbot, Submodule.mem_bot] at hu; exact hu
    · have hj1 : j₀ = 1 := by omega
      obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (show U₀ ≠ ⊥ from fun hbot => hj0 (by dsimp only [j₀]; rw [hbot, finrank_bot]))
      have hspan : Submodule.span (ZMod p) {u₀} = U₀ := by
        have hle : Submodule.span (ZMod p) {u₀} ≤ U₀ :=
          (Submodule.span_singleton_le_iff_mem u₀ U₀).mpr hu₀_mem
        have hdim : Module.finrank (ZMod p) (Submodule.span (ZMod p) {u₀}) = 1 :=
          finrank_span_singleton hu₀_ne
        exact Submodule.eq_of_le_of_finrank_eq hle (hdim.trans hj1.symm)
      obtain ⟨k₀, side₀, hv₀⟩ :
          ∃ (k₀ : M₀) (side₀ : Fin 2), u₀ k₀ side₀ ≠ 0 := by
        by_contra hall; push Not at hall
        exact hu₀_ne (funext fun k => funext fun side => hall k side)
      let v₀ : Fin rS → ZMod p := u₀ k₀ side₀
      have hprop : Submodule.span (ZMod p) {v₀} ≠ ⊤ := by
        intro htop
        have h1 : Module.finrank (ZMod p) (Submodule.span (ZMod p) {v₀}) = 1 :=
          finrank_span_singleton hv₀
        rw [htop, finrank_top, Module.finrank_fin_fun] at h1
        omega
      obtain ⟨wα, hwα⟩ :
          ∃ wα : Fin rS → ZMod p, wα ∉ Submodule.span (ZMod p) {v₀} := by
        by_contra hall; push Not at hall
        apply hprop; rw [eq_top_iff]; intro x _; exact hall x
      refine ⟨wα, fun h0 => hwα (h0 ▸ Submodule.zero_mem _), fun u hu hall => ?_⟩
      rw [← hspan, Submodule.mem_span_singleton] at hu
      obtain ⟨c, rfl⟩ := hu
      obtain ⟨d, hd⟩ := hall k₀ side₀
      by_cases hc : c = 0
      · rw [hc, zero_smul]
      · exfalso
        have hcd : c • v₀ = d • wα := hd
        have hd_ne : d ≠ 0 := fun h0 => by
          rw [h0, zero_smul] at hcd
          exact smul_ne_zero hc hv₀ hcd
        apply hwα
        rw [Submodule.mem_span_singleton]
        refine ⟨d⁻¹ * c, ?_⟩
        rw [mul_smul, hcd, inv_smul_smul₀ hd_ne]
  obtain ⟨wα, hwα_ne, hwα_kill⟩ := hex_w
  let αS : S := ∑ j : Fin rS, wα j • cov.bS ⟨j.val, by omega⟩
  have hα_nonrad : ∃ bL ∈ S, lamC (betaPlus p h3 r αS.1 bL) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hwα_ne (hnondeg wα hall)
  refine ⟨αS.1, αS.2, hα_nonrad, fun b hb1 halign k hk_pos hfk_ndvd => ?_⟩
  have hk_mem : k ∈ M₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_pos, by rwa [hfk0]⟩
  have hDQ_mem : DQ (toAdd (boxModP cov hm eΩ b)) ∈ U₀ :=
    Submodule.subset_span ⟨toAdd (boxModP cov hm eΩ b), hzero_in_Sig b hb1, rfl⟩
  have hDQ_align : ∀ (k' : M₀) (side : Fin 2),
      ∃ c : ZMod p, DQ (toAdd (boxModP cov hm eΩ b)) k' side = c • wα := fun k' side => by
    have hk'_p := (Finset.mem_filter.mp k'.2).2.1
    have hk'_nd : ¬ (p : ℤ) ∣ f k'.1 := by
      have := (Finset.mem_filter.mp k'.2).2.2; rwa [hfk0] at this
    have hpair := halign k'.1 hk'_p hk'_nd
    have hside_c : ∃ c : ZMod p, ∀ w ∈ S, lamC (betaPlus p h3 r
        (boxSlotS cov hm b ⟨⟨2 * k'.1.val + side.val, by omega⟩, by
          intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ - c • αS.1) w) = 0 := by
      fin_cases side
      · simpa only [Fin.val_zero, add_zero] using hpair.1
      · simpa only [Fin.val_one] using hpair.2
    obtain ⟨c, hc⟩ := hside_c
    refine ⟨c, ?_⟩
    have hdiff0 : DQ (toAdd (boxModP cov hm eΩ b)) k' side - c • wα = 0 := by
      refine hnondeg _ fun w hw => ?_
      have h1 := hslot_rad b k' side w hw
      have h2 := hc w hw
      have hlin : (∑ j : Fin rS, (DQ (toAdd (boxModP cov hm eΩ b)) k' side - c • wα) j •
          (cov.bS ⟨j.val, by omega⟩ : S)).1 =
          (∑ j : Fin rS, DQ (toAdd (boxModP cov hm eΩ b)) k' side j •
            (cov.bS ⟨j.val, by omega⟩ : S)).1 - c • αS.1 := by
        simp only [Pi.sub_apply, Pi.smul_apply, sub_smul, Finset.sum_sub_distrib,
          Submodule.coe_sub, Submodule.coe_sum, SetLike.val_smul, αS, Finset.smul_sum,
          smul_smul, smul_eq_mul]
      rw [hlin]
      have hsub : (∑ j : Fin rS, DQ (toAdd (boxModP cov hm eΩ b)) k' side j •
            (cov.bS ⟨j.val, by omega⟩ : S)).1 - c • αS.1 =
          (boxSlotS cov hm b ⟨⟨2 * k'.1.val + side.val, by omega⟩, by
            intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ - c • αS.1) -
          (boxSlotS cov hm b ⟨⟨2 * k'.1.val + side.val, by omega⟩, by
            intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ -
            (∑ j : Fin rS, DQ (toAdd (boxModP cov hm eΩ b)) k' side j •
              (cov.bS ⟨j.val, by omega⟩ : S)).1) := by abel
      rw [hsub, map_sub, LinearMap.sub_apply, map_sub, h2, h1, sub_self]
    exact sub_eq_zero.mp hdiff0
  have hDQ0 : DQ (toAdd (boxModP cov hm eΩ b)) = 0 := hwα_kill _ hDQ_mem hDQ_align
  constructor
  · intro w hw
    have h1 := hslot_rad b ⟨k, hk_mem⟩ 0 w hw
    have h0j : ∀ j : Fin rS, (0 : U) ⟨k, hk_mem⟩ 0 j = 0 := fun _ => rfl
    rw [hDQ0] at h1
    simpa only [Fin.val_zero, add_zero, h0j, zero_smul, Finset.sum_const_zero,
      Submodule.coe_zero, sub_zero] using h1
  · intro w hw
    have h1 := hslot_rad b ⟨k, hk_mem⟩ 1 w hw
    have h0j : ∀ j : Fin rS, (0 : U) ⟨k, hk_mem⟩ 1 j = 0 := fun _ => rfl
    rw [hDQ0] at h1
    simpa only [Fin.val_one, h0j, zero_smul, Finset.sum_const_zero, Submodule.coe_zero,
      sub_zero] using h1


end RegularAndSingular

end AmitClass3Rank2
