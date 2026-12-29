/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.IntermContractionCore
public import AmitClass3Rank2.IntermContractionSocle
public import Mathlib.Algebra.MvPolynomial.Eval
import AmitClass3Rank2.IntermContractionCases1

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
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
# Branch 3, §27.2 (Part 2b-i): `Q`/`g`, Indicator `PSig`, Fibre Sum, and Regular Branch

Internal helper module for `AmitClass3Rank2.IntermContractionCases`.
-/

namespace AmitClass3Rank2

open scoped BigOperators
open MvPolynomial Multiplicative

section RegularBranch

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- Build the reduced `ZMod (p ^ l)` map `g` and its mod-`p` quadratic form `Qfun` (Lemma 4.5). -/
public theorem exists_corank_Q_and_g [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} (hq : 2 * q ≤ mW) (hq_pos : 0 < q) (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i)
    {y : G} {S : Submodule (ZMod p) (Lspace p G r)}
    (cov : ContractionCover p r y S)
    (eΩ : OmegaSub p G r ≃* Multiplicative (Fin (sI p G r) → ZMod p))
    (lam1 : YRow cov mW (by omega))
    {N a l : ℕ} (hal : a + l = N) (hl2 : 2 ≤ l)
    (πC : letI := ESubCommGroup p h3 r
      ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) (QuotientGroup.mk' (commutator G) y) →*
        Multiplicative (ZMod (p ^ N)))
    (lamC : Pspace p h3 r →ₗ[ZMod p] ZMod p)
    (hlamC_ker : ∀ z, lamC (betaPlus p h3 r
      (lspaceMk p r (QuotientGroup.mk' (commutator G) y)) z) = 0)
    (hlamC_F : letI := ESubCommGroup p h3 r
      ∀ z : ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) (QuotientGroup.mk' (commutator G) y),
        ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (toAdd (πC z)) =
          lamC (EspaceToPspace p h3 r
            ((espaceEquivContrFModP h3 eD hr hpr1_n (f ⟨0, hq_pos⟩)
              (QuotientGroup.mk' (commutator G) y)).symm (ModPVec.mk p z))))
    {rS : ℕ} (hrS_le : rS ≤ sI p G r - 1)
    (hrad : ∀ k : Fin (sI p G r - 1), rS ≤ k.val →
      ∀ w ∈ S, lamC (betaPlus p h3 r (cov.bS k).1 w) = 0)
    (hf_dvd : ∀ k : Fin q, 0 < k.val → ((p ^ a : ℕ) : ℤ) ∣ f k)
    (soc : (Fin (boxDim cov mW) → ZMod p) → ZMod p)
    (hsoc_eq : ∀ b : BoxDomain cov mW (by omega),
      letI := commutatorQuotientCommGroup G
      letI := ESubCommGroup p h3 r
      let yV := QuotientGroup.mk' (commutator G) y
      let v := withFirst (by omega) yV (boxToV cov (by omega) lam1 b)
      toAdd (πC (evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b)) =
        mulPow1Hom (p := p) (show 1 ≤ N by omega)
          (soc (toAdd (boxModP cov (by omega) eΩ b))) +
        ∑ k ∈ (Finset.univ : Finset (Fin q)).filter (fun k : Fin q => 0 < k.val),
          (f k : ZMod (p ^ N)) * toAdd (πC (contrMk h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
            (pairPowE p h3 eD hr (v ⟨2 * k.val, by omega⟩)
              (v ⟨2 * k.val + 1, by omega⟩))))) :
    letI := ESubCommGroup p h3 r
    let yV := QuotientGroup.mk' (commutator G) y
    let fk' : Fin q → ℤ := fun k => f k / ((p ^ a : ℕ) : ℤ)
    ∃ (g : BoxDomain cov mW (by omega) → ZMod (p ^ l))
      (Qfun : (Fin (boxDim cov mW) → ZMod p) → ZMod p),
      (∀ b : BoxDomain cov mW (by omega),
        letI := commutatorQuotientCommGroup G
        let v := withFirst (by omega) yV (boxToV cov (by omega) lam1 b)
        g b = mulPow1Hom (p := p) (show 1 ≤ l by omega)
            (soc (toAdd (boxModP cov (by omega) eΩ b))) +
          ∑ k ∈ (Finset.univ : Finset (Fin q)).filter (fun k : Fin q => 0 < k.val),
            (fk' k : ZMod (p ^ l)) *
              ZMod.castHom (pow_dvd_pow p (show l ≤ N by omega)) (ZMod (p ^ l))
                (toAdd (πC (contrMk h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
                  (pairPowE p h3 eD hr (v ⟨2 * k.val, by omega⟩)
                    (v ⟨2 * k.val + 1, by omega⟩)))))) ∧
      (∀ b : BoxDomain cov mW (by omega),
        mulPowHom (p := p) hal (g b) =
          toAdd (πC (evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b))) ∧
      g 1 = 0 ∧
      HasPolyDeg 2 Qfun ∧
      Qfun 0 = 0 ∧
      (∀ b : BoxDomain cov mW (by omega),
        ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (g b) =
          Qfun (toAdd (boxModP cov (by omega) eΩ b))) := by
  classical
  let := commutatorQuotientCommGroup G
  let := ESubCommGroup p h3 r
  have hp : p.Prime := Fact.out
  have hm : 0 < mW := by omega
  have hlN : l ≤ N := by omega
  have : NeZero (p ^ cov.M) := ⟨pow_ne_zero cov.M hp.ne_zero⟩
  have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.ne_zero⟩
  have : NeZero (p ^ l) := ⟨pow_ne_zero l hp.ne_zero⟩
  let yV := QuotientGroup.mk' (commutator G) y
  let cMk := contrMk h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
  let fk' : Fin q → ℤ := fun k => f k / ((p ^ a : ℕ) : ℤ)
  have hfk_eq : ∀ k : Fin q, 0 < k.val → f k = ((p ^ a : ℕ) : ℤ) * fk' k :=
    fun k hk => (Int.mul_ediv_cancel' (hf_dvd k hk)).symm
  let M₀ : Finset (Fin q) :=
    Finset.univ.filter fun k : Fin q => 0 < k.val ∧ ¬ (p : ℤ) ∣ fk' k
  let γP (u w : G ⧸ commutator G) : ZMod (p ^ l) :=
    ZMod.castHom (pow_dvd_pow p hlN) (ZMod (p ^ l))
      (toAdd (πC (cMk (pairPowE p h3 eD hr u w))))
  have hγP_cast : ∀ u w, ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (γP u w) =
      lamC (betaPlus p h3 r (lspaceMk p r u) (lspaceMk p r w)) := fun u w => by
    dsimp only [γP]
    rw [cast_zmod_pow_one (show 1 ≤ l by omega) hlN, hlamC_F,
      ← espaceEquivContrFModP_mk, LinearEquiv.symm_apply_apply,
      EspaceToPspace_pairPowE h3 eD hr]
  let g : BoxDomain cov mW hm → ZMod (p ^ l) := fun b =>
    let v := withFirst hm yV (boxToV cov hm lam1 b)
    mulPow1Hom (p := p) (show 1 ≤ l by omega)
      (soc (toAdd (boxModP cov hm eΩ b))) +
    ∑ k ∈ (Finset.univ : Finset (Fin q)).filter (fun k : Fin q => 0 < k.val),
      (fk' k : ZMod (p ^ l)) * γP (v ⟨2 * k.val, by omega⟩) (v ⟨2 * k.val + 1, by omega⟩)
  have hmul_g : ∀ b : BoxDomain cov mW hm,
      mulPowHom (p := p) hal (g b) =
        toAdd (πC (evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b)) := fun b => by
    rw [hsoc_eq b]
    dsimp only [g, γP]
    rw [map_add, mulPowHom_assoc_socle hal (by omega), map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_pos : 0 < k.val := (Finset.mem_filter.mp hk).2
    let v := withFirst hm yV (boxToV cov hm lam1 b)
    rw [hfk_eq k hk_pos, Int.cast_mul, Int.cast_natCast, Nat.cast_pow, mul_assoc]
    have h1 : (fk' k : ZMod (p ^ l)) *
        ZMod.castHom (pow_dvd_pow p hlN) (ZMod (p ^ l))
          (toAdd (πC (cMk (pairPowE p h3 eD hr
            (v ⟨2 * k.val, by omega⟩) (v ⟨2 * k.val + 1, by omega⟩))))) =
        ZMod.castHom (pow_dvd_pow p hlN) (ZMod (p ^ l))
          ((fk' k : ZMod (p ^ N)) * toAdd (πC (cMk (pairPowE p h3 eD hr
            (v ⟨2 * k.val, by omega⟩) (v ⟨2 * k.val + 1, by omega⟩))))) := by
      rw [map_mul, map_intCast]
    rw [h1, mulPowHom_cast hal]
  have hg1 : g 1 = 0 :=
    mulPowHom_injective (p := p) hal (by
      rw [hmul_g 1, evalBox_one h3 eD hr hq hq_pos W hpr1_n f hdiv, map_one, toAdd_one, map_zero])
  let slotIdx (k : Fin q) (hk : 0 < k.val) (side : Fin 2) (j : Fin rS) : Fin (boxDim cov mW) :=
    boxIdxEquiv cov hm (Sum.inr
      (⟨⟨2 * k.val + side.val, by omega⟩, by
        intro h; have := congrArg Fin.val h; dsimp at this; omega⟩,
       Sum.inl ⟨j.val, by omega⟩))
  let ωC (u v : Lspace p G r) : ZMod p := lamC (betaPlus p h3 r u v)
  let Qfun : (Fin (boxDim cov mW) → ZMod p) → ZMod p := fun x =>
    ∑ k : M₀, (fk' k.1 : ZMod p) *
      ∑ j₁ : Fin rS, ∑ j₂ : Fin rS,
        x (slotIdx k.1 (Finset.mem_filter.mp k.2).2.1 0 j₁) *
        x (slotIdx k.1 (Finset.mem_filter.mp k.2).2.1 1 j₂) *
        ωC (cov.bS ⟨j₁.val, by omega⟩).1 (cov.bS ⟨j₂.val, by omega⟩).1
  have hQ_deg : HasPolyDeg 2 Qfun :=
    HasPolyDeg.sum Finset.univ fun k _ => HasPolyDeg.smul _
      (HasPolyDeg.sum Finset.univ fun j₁ _ => HasPolyDeg.sum Finset.univ fun j₂ _ => by
        have h1 : HasPolyDeg 2 (fun x : Fin (boxDim cov mW) → ZMod p =>
            x (slotIdx k.1 (Finset.mem_filter.mp k.2).2.1 0 j₁) *
            x (slotIdx k.1 (Finset.mem_filter.mp k.2).2.1 1 j₂)) :=
          (HasPolyDeg.coord _).mul (HasPolyDeg.coord _)
        exact (HasPolyDeg.smul
          (ωC (cov.bS ⟨j₁.val, by omega⟩).1 (cov.bS ⟨j₂.val, by omega⟩).1)
          h1).imp_eq fun x => by ring)
  have hQ0 : Qfun 0 = 0 := by simp [Qfun]
  have hωC_boxToV : ∀ (b : BoxDomain cov mW hm) (k : M₀),
      ωC (lspaceMk p r (boxToV cov hm lam1 b ⟨⟨2 * k.1.val, by omega⟩, by
            have := (Finset.mem_filter.mp k.2).2.1
            intro h; have := congrArg Fin.val h; dsimp at this; omega⟩))
         (lspaceMk p r (boxToV cov hm lam1 b ⟨⟨2 * k.1.val + 1, by omega⟩, by
            have := (Finset.mem_filter.mp k.2).2.1
            intro h; have := congrArg Fin.val h; dsimp at this; omega⟩)) =
      ∑ j₁ : Fin rS, ∑ j₂ : Fin rS,
        toAdd (boxModP cov hm eΩ b) (slotIdx k.1 (Finset.mem_filter.mp k.2).2.1 0 j₁) *
        toAdd (boxModP cov hm eΩ b) (slotIdx k.1 (Finset.mem_filter.mp k.2).2.1 1 j₂) *
        ωC (cov.bS ⟨j₁.val, by omega⟩).1 (cov.bS ⟨j₂.val, by omega⟩).1 := fun b k => by
    have hk_pos : 0 < k.1.val := (Finset.mem_filter.mp k.2).2.1
    let i₀ : {i : Fin mW // i ≠ ⟨0, hm⟩} :=
      ⟨⟨2 * k.1.val, by omega⟩, by
        intro h; have := congrArg Fin.val h; dsimp at this; omega⟩
    let i₁ : {i : Fin mW // i ≠ ⟨0, hm⟩} :=
      ⟨⟨2 * k.1.val + 1, by omega⟩, by
        intro h; have := congrArg Fin.val h; dsimp at this; omega⟩
    rw [lspaceMk_boxToV cov hm lam1 b i₀, lspaceMk_boxToV cov hm lam1 b i₁]
    have hkill_yL : ∀ z, lamC (betaPlus p h3 r (lspaceMk p r yV) z) = 0 := hlamC_ker
    have hkill_yR : ∀ u, lamC (betaPlus p h3 r u (lspaceMk p r yV)) = 0 := fun u => by
      rw [betaPlus_antisymm h3 r, map_neg, hkill_yL, neg_zero]
    have hlin : ∀ c₁ c₂ : ZMod p, ωC (c₁ • lspaceMk p r yV + boxSlotS cov hm b i₀)
        (c₂ • lspaceMk p r yV + boxSlotS cov hm b i₁) =
        ωC (boxSlotS cov hm b i₀) (boxSlotS cov hm b i₁) := fun c₁ c₂ => by
      dsimp only [ωC]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hkill_yL, hkill_yR, mul_zero, zero_add]
    rw [hlin]
    dsimp only [boxSlotS, ωC]
    rw [map_sum (betaPlus p h3 r), LinearMap.sum_apply, map_sum]
    have hdrop : ∀ (Ffn : Fin (sI p G r - 1) → ZMod p),
        (∀ a : Fin (sI p G r - 1), rS ≤ a.val → Ffn a = 0) →
        (∑ a : Fin (sI p G r - 1), Ffn a) = ∑ j : Fin rS, Ffn ⟨j.val, by omega⟩ := by
      intro Ffn hzero
      rw [← Finset.sum_filter_of_ne (p := fun a : Fin (sI p G r - 1) => a.val < rS)
        fun a _ hne => by by_contra hlt; push Not at hlt; exact hne (hzero a hlt)]
      symm
      refine Finset.sum_bij (fun (j : Fin rS) _ => (⟨j.val, by omega⟩ : Fin (sI p G r - 1)))
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
        (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun a ha => ⟨⟨a.val, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hdrop _ (fun a ha => by
      rw [map_smul, LinearMap.smul_apply, map_smul, map_sum, map_sum]
      refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun b' _ => ?_)
      rw [map_smul, map_smul, hrad a ha _ (cov.bS b').2, smul_zero])]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [map_smul, LinearMap.smul_apply, map_smul, map_sum, map_sum, Finset.smul_sum]
    rw [hdrop _ (fun a ha => by
      rw [map_smul, map_smul, betaPlus_antisymm h3 r, map_neg, hrad a ha _ (cov.bS _).2,
        neg_zero, smul_zero, smul_zero])]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hx1 : ZMod.castHom (dvd_pow_self p (by have := cov.hM2; omega)) (ZMod p)
        (toAdd ((b.2 i₀).1 ⟨j₁.val, by omega⟩)) =
        toAdd (boxModP cov hm eΩ b) (slotIdx k.1 hk_pos 0 j₁) := by
      dsimp only [slotIdx, i₀]
      simp only [Fin.val_zero, add_zero]
      exact (boxModP_apply_inr_inl cov hm eΩ b _ ⟨j₁.val, by omega⟩).symm
    have hx2 : ZMod.castHom (dvd_pow_self p (by have := cov.hM2; omega)) (ZMod p)
        (toAdd ((b.2 i₁).1 ⟨j₂.val, by omega⟩)) =
        toAdd (boxModP cov hm eΩ b) (slotIdx k.1 hk_pos 1 j₂) := by
      dsimp only [slotIdx, i₁]
      simp only [Fin.val_one]
      exact (boxModP_apply_inr_inl cov hm eΩ b _ ⟨j₂.val, by omega⟩).symm
    rw [hx1, hx2]; ring
  have hg_cast_p : ∀ b : BoxDomain cov mW hm,
      ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (g b) =
        Qfun (toAdd (boxModP cov hm eΩ b)) := fun b => by
    dsimp only [g]
    rw [map_add, mulPow1Hom_cast_one hl2, zero_add, map_sum]
    rw [← Finset.sum_filter_of_ne (p := fun k : Fin q => ¬ (p : ℤ) ∣ fk' k)
      fun k _ hne => by
        intro hdvd
        apply hne
        rw [map_mul, map_intCast, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd, zero_mul]]
    have hfilt : ((Finset.univ : Finset (Fin q)).filter (fun k : Fin q => 0 < k.val)).filter
        (fun k : Fin q => ¬ (p : ℤ) ∣ fk' k) = M₀ := by
      ext k; simp [M₀]
    rw [hfilt, ← Finset.sum_attach M₀]
    dsimp only [Qfun]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk_pos : 0 < k.1.val := (Finset.mem_filter.mp k.2).2.1
    rw [map_mul, map_intCast, hγP_cast]
    have hw0 : withFirst hm yV (boxToV cov hm lam1 b) ⟨2 * k.1.val, by omega⟩ =
        boxToV cov hm lam1 b ⟨⟨2 * k.1.val, by omega⟩, by
          intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ := by
      unfold withFirst; split_ifs with h
      · have := congrArg Fin.val h; dsimp at this; omega
      · rfl
    have hw1 : withFirst hm yV (boxToV cov hm lam1 b) ⟨2 * k.1.val + 1, by omega⟩ =
        boxToV cov hm lam1 b ⟨⟨2 * k.1.val + 1, by omega⟩, by
          intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ := by
      unfold withFirst; split_ifs with h
      · have := congrArg Fin.val h; dsimp at this; omega
      · rfl
    rw [hw0, hw1]
    exact congrArg ((fk' k.1 : ZMod p) * ·) (hωC_boxToV b k)
  exact ⟨g, Qfun, fun _ => rfl, hmul_g, hg1, hQ_deg, hQ0, hg_cast_p⟩

/-- Build the mod-`p` indicator polynomial `PSig` of total degree at most `(t + d + 3δ) * (p - 1)`.
On each fibre over its nonvanishing locus we have `evalBox b = 1 ↔ g b = 0`. -/
public theorem exists_corank_PSig [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} (hq : 2 * q ≤ mW) (hq_pos : 0 < q) (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i)
    {y : G} {S : Submodule (ZMod p) (Lspace p G r)}
    (cov : ContractionCover p r y S)
    (eΩ : OmegaSub p G r ≃* Multiplicative (Fin (sI p G r) → ZMod p))
    (lam1 : YRow cov mW (by omega))
    {N a l : ℕ} (hal : a + l = N) (hl2 : 2 ≤ l)
    {F₀ : Subgroup (letI := ESubCommGroup p h3 r
      ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) (QuotientGroup.mk' (commutator G) y))}
    (eF : letI := ESubCommGroup p h3 r
      ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) (QuotientGroup.mk' (commutator G) y) ≃*
        Multiplicative (ZMod (p ^ N)) × F₀)
    (hF₀_pow : ∀ x : F₀, x ^ p = 1)
    (lamC : Pspace p h3 r →ₗ[ZMod p] ZMod p)
    (hlamC_S : ∃ u ∈ S, ∃ v ∈ S, lamC (betaPlus p h3 r u v) ≠ 0)
    (hlamC_F : letI := ESubCommGroup p h3 r
      ∀ z : ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) (QuotientGroup.mk' (commutator G) y),
        ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (toAdd (eF z).1) =
          lamC (EspaceToPspace p h3 r
            ((espaceEquivContrFModP h3 eD hr hpr1_n (f ⟨0, hq_pos⟩)
              (QuotientGroup.mk' (commutator G) y)).symm (ModPVec.mk p z))))
    (g : BoxDomain cov mW (by omega) → ZMod (p ^ l))
    (hmul_g : ∀ b : BoxDomain cov mW (by omega),
      mulPowHom (p := p) hal (g b) =
        toAdd (eF (evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b)).1)
    (Qfun : (Fin (boxDim cov mW) → ZMod p) → ZMod p)
    (hQ_deg : HasPolyDeg 2 Qfun) (hQ0 : Qfun 0 = 0)
    (hg_cast_p : ∀ b : BoxDomain cov mW (by omega),
      ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (g b) =
        Qfun (toAdd (boxModP cov (by omega) eΩ b))) :
    ∃ PSig : MvPolynomial (Fin (boxDim cov mW)) (ZMod p),
      PSig.totalDegree ≤ (tI p h3 r + dI p h3 r S + 3 * deltaI p h3 r) * (p - 1) ∧
      eval (0 : Fin (boxDim cov mW) → ZMod p) PSig ≠ 0 ∧
      (∀ x, eval x PSig ≠ 0 → Qfun x = 0) ∧
      (∀ b : BoxDomain cov mW (by omega),
        evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1 →
        eval (toAdd (boxModP cov (by omega) eΩ b)) PSig ≠ 0) ∧
      (∀ b : BoxDomain cov mW (by omega),
        eval (toAdd (boxModP cov (by omega) eΩ b)) PSig ≠ 0 →
        (evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1 ↔ g b = 0)) := by
  classical
  let := commutatorQuotientCommGroup G
  let := ESubCommGroup p h3 r
  have hm : 0 < mW := by omega
  let yV := QuotientGroup.mk' (commutator G) y
  obtain ⟨hd1, fLin, fQuad, fCub, hfLinS, hsep⟩ :=
    exists_adapted_espace_functionals_corank h3 eD r S lamC hlamC_S
  obtain ⟨hfactor, hwbar0, hdeg1, hdeg2, hdeg3⟩ :=
    evalBox_modP_factor_and_deg h3 eD hr hq hq_pos W hpr1_n f hdiv cov eΩ lam1
  let wbar := evalBoxModP h3 eD hr hq hq_pos W hpr1_n f cov eΩ lam1
  let ι := ((Fin (tI p h3 r - dI p h3 r S) ⊕ Fin (dI p h3 r S - 1)) ⊕
    Fin (deltaI p h3 r)) ⊕ Unit
  let degs : ι → ℕ := fun i => match i with
    | Sum.inl (Sum.inl (Sum.inl _)) => 1
    | Sum.inl (Sum.inl (Sum.inr _)) => 2
    | Sum.inl (Sum.inr _) => 3
    | Sum.inr () => 2
  let eqs : ι → (Fin (boxDim cov mW) → ZMod p) → ZMod p := fun i x => match i with
    | Sum.inl (Sum.inl (Sum.inl a')) => fLin a' (EspaceToPspace p h3 r (wbar x))
    | Sum.inl (Sum.inl (Sum.inr j')) => fQuad j' (EspaceToPspace p h3 r (wbar x))
    | Sum.inl (Sum.inr c') => fCub c' (wbar x)
    | Sum.inr () => Qfun x
  have heqs_deg : ∀ i, HasPolyDeg (degs i) (eqs i) := fun i => by
    rcases i with ((a' | j') | c') | ⟨⟩
    · exact hdeg1 (fLin a') (hfLinS a')
    · exact hdeg2 (fQuad j')
    · exact hdeg3 (fCub c')
    · exact hQ_deg
  have heqs_zero : ∀ i, eqs i 0 = 0 := fun i => by
    rcases i with ((a' | j') | c') | ⟨⟩
    · change fLin a' (EspaceToPspace p h3 r (wbar 0)) = 0
      dsimp only [wbar]; rw [hwbar0, map_zero, map_zero]
    · change fQuad j' (EspaceToPspace p h3 r (wbar 0)) = 0
      dsimp only [wbar]; rw [hwbar0, map_zero, map_zero]
    · change fCub c' (wbar 0) = 0; dsimp only [wbar]; rw [hwbar0, map_zero]
    · exact hQ0
  let D := tI p h3 r + dI p h3 r S + 3 * deltaI p h3 r
  have hsum_deg : (∑ i : ι, degs i) = D := by
    have hd_le : dI p h3 r S ≤ tI p h3 r := dI_le_tI h3 r S
    simp only [ι, degs, D, Fintype.sum_sum_type, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_unit, smul_eq_mul]
    omega
  obtain ⟨PSig, hPSig_deg, hPSig_ev⟩ := HasPolyDeg.exists_indicator heqs_deg
  rw [hsum_deg] at hPSig_deg
  have hPSig_iff : ∀ x, eval x PSig ≠ 0 ↔ ∀ i : ι, eqs i x = 0 := fun x => by
    rw [hPSig_ev]; split_ifs with h <;> simp [h]
  refine ⟨PSig, hPSig_deg, (hPSig_iff 0).mpr heqs_zero,
    fun x hx => (hPSig_iff x).mp hx (Sum.inr ()),
    fun b hb => (hPSig_iff _).mpr fun i => ?_, fun b hbP => ?_⟩
  · have hwb : wbar (toAdd (boxModP cov hm eΩ b)) = 0 := by
      dsimp only [wbar]; rw [← hfactor b, hb, ModPVec.mk_one, map_zero]
    rcases i with ((a' | j') | c') | ⟨⟩
    · change fLin a' (EspaceToPspace p h3 r (wbar _)) = 0; rw [hwb, map_zero, map_zero]
    · change fQuad j' (EspaceToPspace p h3 r (wbar _)) = 0; rw [hwb, map_zero, map_zero]
    · change fCub c' (wbar _) = 0; rw [hwb, map_zero]
    · change Qfun (toAdd (boxModP cov hm eΩ b)) = 0
      have hg0 : g b = 0 := mulPowHom_injective (p := p) hal (by
        rw [hmul_g b, hb, map_one]; exact toAdd_one.trans (map_zero _).symm)
      rw [← hg_cast_p b, hg0, map_zero]
  · have hall := (hPSig_iff _).mp hbP
    constructor
    · intro hb1
      exact mulPowHom_injective (p := p) hal (by
        rw [hmul_g b, hb1, map_one]; exact toAdd_one.trans (map_zero _).symm)
    · intro hg0
      apply eF.injective; rw [map_one]
      have hC1 : (eF (evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b)).1 = 1 := by
        apply toAdd.injective; rw [toAdd_one, ← hmul_g b, hg0, map_zero]
      have hlam0 : lamC (EspaceToPspace p h3 r (wbar (toAdd (boxModP cov hm eΩ b)))) = 0 := by
        dsimp only [wbar]
        rw [← hfactor b, ← hlamC_F, hC1, toAdd_one, map_zero]
      have hwb0 : wbar (toAdd (boxModP cov hm eΩ b)) = 0 :=
        hsep _ hlam0 (fun a' => hall (Sum.inl (Sum.inl (Sum.inl a'))))
          (fun j' => hall (Sum.inl (Sum.inl (Sum.inr j'))))
          (fun c' => hall (Sum.inl (Sum.inr c')))
      have hmk0 : ModPVec.mk p (evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b) = 0 := by
        have hfb := (hfactor b).trans hwb0
        have h1 := congrArg (espaceEquivContrFModP h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV) hfb
        rw [LinearEquiv.apply_symm_apply, map_zero] at h1; exact h1
      obtain ⟨z, hz⟩ := (ModPVec.mk_eq_zero_iff p _).mp hmk0
      have hF01 : (eF (evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b)).2 = 1 := by
        have h1 := congrArg (fun t => (eF t).2) hz
        rw [map_pow] at h1
        change (eF z).2 ^ p = (eF (evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b)).2 at h1
        rw [← h1, hF₀_pow]
      exact Prod.ext hC1 hF01

/-- Fibre-summation lemma: uniform lower bound on `g = 0` inside each fibre `x ∈ T ⊆ Σ`
transfers to a lower bound on `#{evalBox = 1}`. -/
public theorem corank_box_sum_fib [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} (hq : 2 * q ≤ mW) (hq_pos : 0 < q) (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ)
    {y : G} {S : Submodule (ZMod p) (Lspace p G r)}
    (cov : ContractionCover p r y S)
    (eΩ : OmegaSub p G r ≃* Multiplicative (Fin (sI p G r) → ZMod p))
    (lam1 : YRow cov mW (by omega))
    {l : ℕ} (g : BoxDomain cov mW (by omega) → ZMod (p ^ l))
    (PSig : MvPolynomial (Fin (boxDim cov mW)) (ZMod p))
    (hSig_eval_iff : ∀ b : BoxDomain cov mW (by omega),
      eval (toAdd (boxModP cov (by omega) eΩ b)) PSig ≠ 0 →
      (evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1 ↔ g b = 0))
    (T : Finset (Fin (boxDim cov mW) → ZMod p)) (A B : ℕ)
    (hTSig : ∀ x ∈ T, eval x PSig ≠ 0)
    (hTfib : ∀ x ∈ T,
      A * Nat.card {b : BoxDomain cov mW (by omega) // boxModP cov (by omega) eΩ b = ofAdd x} ≤
      B * Nat.card {b : BoxDomain cov mW (by omega) //
        boxModP cov (by omega) eΩ b = ofAdd x ∧ g b = 0}) :
    A * T.card * Nat.card (BoxDomain cov mW (by omega)) ≤
      B * p ^ boxDim cov mW *
        Nat.card {b : BoxDomain cov mW (by omega) //
          evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1} := by
  classical
  have hm : 0 < mW := by omega
  have := Fintype.ofFinite (BoxDomain cov mW hm)
  have hcard_X : Nat.card (Multiplicative (Fin (boxDim cov mW) → ZMod p)) =
      p ^ boxDim cov mW := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have hfib_card : ∀ x : Fin (boxDim cov mW) → ZMod p,
      p ^ boxDim cov mW * Nat.card {b : BoxDomain cov mW hm // boxModP cov hm eΩ b = ofAdd x} =
        Nat.card (BoxDomain cov mW hm) := fun x => by
    have hpull := card_pullback_mul (boxModP cov hm eΩ) (boxModP_surjective cov hm eΩ)
      (fun z => z = ofAdd x)
    have h1 : Nat.card {z : Multiplicative (Fin (boxDim cov mW) → ZMod p) // z = ofAdd x} = 1 :=
      Nat.card_eq_one_iff_exists.mpr ⟨⟨ofAdd x, rfl⟩, fun ⟨_, hz⟩ => Subtype.ext hz⟩
    rw [hcard_X, h1, mul_one] at hpull
    exact hpull
  have hdisj : (∑ x ∈ T,
      Nat.card {b : BoxDomain cov mW hm // boxModP cov hm eΩ b = ofAdd x ∧ g b = 0}) ≤
      Nat.card {b : BoxDomain cov mW hm //
        evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1} := by
    have hcard_each : ∀ x ∈ T,
        Nat.card {b : BoxDomain cov mW hm // boxModP cov hm eΩ b = ofAdd x ∧ g b = 0} =
        (Finset.univ.filter fun b : BoxDomain cov mW hm =>
          boxModP cov hm eΩ b = ofAdd x ∧
            evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1).card := fun x hx => by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hbx, hgb⟩
        refine ⟨hbx, (hSig_eval_iff b ?_).mpr hgb⟩
        rw [hbx, toAdd_ofAdd]; exact hTSig x hx
      · rintro ⟨hbx, hbe⟩
        refine ⟨hbx, (hSig_eval_iff b ?_).mp hbe⟩
        rw [hbx, toAdd_ofAdd]; exact hTSig x hx
    rw [Finset.sum_congr rfl hcard_each, ← Finset.card_biUnion]
    · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine Finset.card_le_card fun b hb => ?_
      rw [Finset.mem_biUnion] at hb
      obtain ⟨x, _, hbx⟩ := hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hbx).2.2⟩
    · intro x₁ _ x₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro b h1 h2
      exact hne (ofAdd.injective ((Finset.mem_filter.mp h1).2.1.symm.trans
        (Finset.mem_filter.mp h2).2.1))
  calc A * T.card * Nat.card (BoxDomain cov mW hm)
      = ∑ x ∈ T, A * (p ^ boxDim cov mW *
          Nat.card {b : BoxDomain cov mW hm // boxModP cov hm eΩ b = ofAdd x}) := by
        simp_rw [hfib_card, Finset.sum_const, smul_eq_mul]; ring
    _ = p ^ boxDim cov mW * ∑ x ∈ T,
          A * Nat.card {b : BoxDomain cov mW hm // boxModP cov hm eΩ b = ofAdd x} := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ p ^ boxDim cov mW * ∑ x ∈ T,
          B * Nat.card {b : BoxDomain cov mW hm // boxModP cov hm eΩ b = ofAdd x ∧ g b = 0} :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum hTfib)
    _ = B * p ^ boxDim cov mW * ∑ x ∈ T,
          Nat.card {b : BoxDomain cov mW hm // boxModP cov hm eΩ b = ofAdd x ∧ g b = 0} := by
        rw [← Finset.mul_sum]; ring
    _ ≤ B * p ^ boxDim cov mW *
          Nat.card {b : BoxDomain cov mW hm //
            evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1} :=
        Nat.mul_le_mul_left _ hdisj

/-- Pure arithmetic reduction for the regular (`1 ≤ j₀`) branch. -/
private lemma arith_regular_branch {p N a l t d δ dim Nbox NF NS Nsol : ℕ}
    (hp2 : 2 ≤ p) (hal : a + l = N) (hl2 : 2 ≤ l) (hδ2 : δ ≤ 2)
    (hF : NF = p ^ (N + t + δ - 1))
    (h1 : p ^ dim ≤ p ^ (t + d + 3 * δ + 1) * NS)
    (hsum : NS * Nbox ≤ p ^ (l - 1) * p ^ dim * Nsol) :
    ((p ^ 2 - 1) * Nbox ≤ p ^ (d + 7) * NF * Nsol) ∧
    (((p + 1) * p ^ dim ≤ p ^ (t + d + 3 * δ + 2) * NS) →
      (p + 1) * Nbox ≤ p ^ (d + 6) * NF * Nsol) ∧
    ((1 ≤ a ∨ δ < 2) → (p + 1) * Nbox ≤ p ^ (d + 6) * NF * Nsol) := by
  have hp_pos : 0 < p := by omega
  have hpos_X : 0 < p ^ dim := pow_pos hp_pos dim
  have hp1_le : p + 1 ≤ p ^ 2 := by nlinarith
  have hsplit : ∀ c : ℕ, p ^ a * p ^ (t + d + 3 * δ + c) * p ^ (l - 1) =
      p ^ (d + 2 * δ + c) * NF := fun c => by
    rw [hF, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  have hbound1 : p ^ a * Nbox ≤ p ^ (d + 2 * δ + 1) * NF * Nsol := by
    refine Nat.le_of_mul_le_mul_left ?_ hpos_X
    calc p ^ dim * (p ^ a * Nbox)
        = p ^ a * (p ^ dim * Nbox) := by ring
      _ ≤ p ^ a * (p ^ (t + d + 3 * δ + 1) * NS * Nbox) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)
      _ = p ^ a * p ^ (t + d + 3 * δ + 1) * (NS * Nbox) := by ring
      _ ≤ p ^ a * p ^ (t + d + 3 * δ + 1) * (p ^ (l - 1) * p ^ dim * Nsol) :=
          Nat.mul_le_mul_left _ hsum
      _ = p ^ dim * (p ^ a * p ^ (t + d + 3 * δ + 1) * p ^ (l - 1) * Nsol) := by ring
      _ = p ^ dim * (p ^ (d + 2 * δ + 1) * NF * Nsol) := by rw [hsplit 1]
  refine ⟨?_, fun h2 => ?_, fun hgood => ?_⟩
  · have h1' : Nbox ≤ p ^ (d + 2 * δ + 1) * NF * Nsol :=
      (Nat.le_mul_of_pos_left _ (pow_pos hp_pos a)).trans hbound1
    calc (p ^ 2 - 1) * Nbox
        ≤ p ^ 2 * (p ^ (d + 2 * δ + 1) * NF * Nsol) := Nat.mul_le_mul (Nat.sub_le _ _) h1'
      _ = p ^ (d + 2 * δ + 3) * NF * Nsol := by
          rw [← mul_assoc, ← mul_assoc, ← pow_add]; congr 3; omega
      _ ≤ p ^ (d + 7) * NF * Nsol :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp_pos (by omega)))
  · have hb2 : (p + 1) * p ^ a * Nbox ≤ p ^ (d + 2 * δ + 2) * NF * Nsol := by
      refine Nat.le_of_mul_le_mul_left ?_ hpos_X
      calc p ^ dim * ((p + 1) * p ^ a * Nbox)
          = p ^ a * ((p + 1) * p ^ dim * Nbox) := by ring
        _ ≤ p ^ a * (p ^ (t + d + 3 * δ + 2) * NS * Nbox) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)
        _ = p ^ a * p ^ (t + d + 3 * δ + 2) * (NS * Nbox) := by ring
        _ ≤ p ^ a * p ^ (t + d + 3 * δ + 2) * (p ^ (l - 1) * p ^ dim * Nsol) :=
            Nat.mul_le_mul_left _ hsum
        _ = p ^ dim * (p ^ a * p ^ (t + d + 3 * δ + 2) * p ^ (l - 1) * Nsol) := by ring
        _ = p ^ dim * (p ^ (d + 2 * δ + 2) * NF * Nsol) := by rw [hsplit 2]
    calc (p + 1) * Nbox
        ≤ (p + 1) * p ^ a * Nbox := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (pow_pos hp_pos a))
      _ ≤ p ^ (d + 2 * δ + 2) * NF * Nsol := hb2
      _ ≤ p ^ (d + 6) * NF * Nsol :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp_pos (by omega)))
  · rcases hgood with ha1 | hδ1
    · have hp_dvd : p * Nbox ≤ p * (p ^ (d + 4) * NF * Nsol) := by
        calc p * Nbox
            ≤ p ^ a * Nbox := Nat.mul_le_mul_right _
              ((pow_one p).symm.trans_le (Nat.pow_le_pow_right hp_pos ha1))
          _ ≤ p ^ (d + 5) * NF * Nsol :=
              hbound1.trans (Nat.mul_le_mul_right _
                (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp_pos (by omega))))
          _ = p * (p ^ (d + 4) * NF * Nsol) := by
              rw [show d + 5 = (d + 4) + 1 by omega, pow_succ]; ring
      have h1' := Nat.le_of_mul_le_mul_left hp_dvd hp_pos
      calc (p + 1) * Nbox
          ≤ p ^ 2 * (p ^ (d + 4) * NF * Nsol) := Nat.mul_le_mul hp1_le h1'
        _ = p ^ (d + 6) * NF * Nsol := by
            rw [← mul_assoc, ← mul_assoc, ← pow_add]; congr 3; omega
    · have h1' : Nbox ≤ p ^ (d + 3) * NF * Nsol :=
        (Nat.le_mul_of_pos_left _ (pow_pos hp_pos a)).trans
          (hbound1.trans (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp_pos (by omega)))))
      calc (p + 1) * Nbox
          ≤ p ^ 2 * (p ^ (d + 3) * NF * Nsol) := Nat.mul_le_mul hp1_le h1'
        _ = p ^ (d + 5) * NF * Nsol := by
            rw [← mul_assoc, ← mul_assoc, ← pow_add]; congr 3; omega
        _ ≤ p ^ (d + 6) * NF * Nsol :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp_pos (by omega)))

/-- Fibre lifting helper for a single regular point `x` (`eval x PSig ≠ 0`, `DQ x ≠ 0`). -/
public theorem corank_box_regular_fib_pt [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} (hq : 2 * q ≤ mW) (hq_pos : 0 < q) (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ)
    {y : G} {S : Submodule (ZMod p) (Lspace p G r)}
    (cov : ContractionCover p r y S)
    (eΩ : OmegaSub p G r ≃* Multiplicative (Fin (sI p G r) → ZMod p))
    (lam1 : YRow cov mW (by omega))
    {N a l : ℕ} (hal : a + l = N) (hl2 : 2 ≤ l) (hNM : N ≤ cov.M)
    (πC : letI := ESubCommGroup p h3 r
      ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) (QuotientGroup.mk' (commutator G) y) →*
        Multiplicative (ZMod (p ^ N)))
    (lamC : Pspace p h3 r →ₗ[ZMod p] ZMod p)
    (hlamC_ker : ∀ z, lamC (betaPlus p h3 r
      (lspaceMk p r (QuotientGroup.mk' (commutator G) y)) z) = 0)
    (hlamC_F : letI := ESubCommGroup p h3 r
      ∀ z : ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) (QuotientGroup.mk' (commutator G) y),
        ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (toAdd (πC z)) =
          lamC (EspaceToPspace p h3 r
            ((espaceEquivContrFModP h3 eD hr hpr1_n (f ⟨0, hq_pos⟩)
              (QuotientGroup.mk' (commutator G) y)).symm (ModPVec.mk p z))))
    {rS : ℕ} (hrS_le : rS ≤ sI p G r - 1)
    (hrad : ∀ k : Fin (sI p G r - 1), rS ≤ k.val →
      ∀ w ∈ S, lamC (betaPlus p h3 r (cov.bS k).1 w) = 0)
    (hnondeg : ∀ c : Fin rS → ZMod p,
      (∀ w ∈ S, lamC (betaPlus p h3 r
        (∑ k : Fin rS, c k • (cov.bS ⟨k.val, by omega⟩ : S)).1 w) = 0) → c = 0)
    (fk' : Fin q → ℤ)
    (soc : (Fin (boxDim cov mW) → ZMod p) → ZMod p)
    (g : BoxDomain cov mW (by omega) → ZMod (p ^ l))
    (hg_def : letI := ESubCommGroup p h3 r
      let yV := QuotientGroup.mk' (commutator G) y
      let cMk := contrMk h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
      ∀ b, g b =
        mulPow1Hom (p := p) (show 1 ≤ l by omega) (soc (toAdd (boxModP cov (by omega) eΩ b))) +
        ∑ k ∈ (Finset.univ : Finset (Fin q)).filter (fun k : Fin q => 0 < k.val),
          (fk' k : ZMod (p ^ l)) *
            ZMod.castHom (pow_dvd_pow p (show l ≤ N by omega)) (ZMod (p ^ l))
              (toAdd (πC (cMk (pairPowE p h3 eD hr
                (withFirst (by omega) yV (boxToV cov (by omega) lam1 b) ⟨2 * k.val, by omega⟩)
                (withFirst (by omega) yV (boxToV cov (by omega) lam1 b)
                  ⟨2 * k.val + 1, by omega⟩))))))
    (Qfun : (Fin (boxDim cov mW) → ZMod p) → ZMod p)
    (hg_cast_p : ∀ b : BoxDomain cov mW (by omega),
      ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (g b) =
        Qfun (toAdd (boxModP cov (by omega) eΩ b)))
    {M₀ : Finset (Fin q)} (hM₀ : ∀ k ∈ M₀, 0 < k.val ∧ ¬ (p : ℤ) ∣ fk' k)
    (DQ : (Fin (boxDim cov mW) → ZMod p) →ₗ[ZMod p] (M₀ → Fin 2 → Fin rS → ZMod p))
    (hDQ_apply : ∀ x (k : M₀) (side : Fin 2) (j : Fin rS),
      DQ x k side j = x (boxIdxEquiv cov (by omega) (Sum.inr
        (⟨⟨2 * k.1.val + side.val, by have := (hM₀ k.1 k.2).1; omega⟩, by
          have := (hM₀ k.1 k.2).1
          intro h; have := congrArg Fin.val h; dsimp at this; omega⟩,
         Sum.inl ⟨j.val, by omega⟩))))
    (x : Fin (boxDim cov mW) → ZMod p) (hxQ0 : Qfun x = 0) (hxQ : DQ x ≠ 0) :
    p ^ (l - 1) * Nat.card {b : BoxDomain cov mW (by omega) //
        boxModP cov (by omega) eΩ b = ofAdd x ∧ g b = 0} =
      Nat.card {b : BoxDomain cov mW (by omega) // boxModP cov (by omega) eΩ b = ofAdd x} := by
  have hm : 0 < mW := by omega
  have hlN : l ≤ N := by omega
  have hlM : l ≤ cov.M := by omega
  obtain ⟨k₀, side₀, hne⟩ : ∃ (k₀ : M₀) (side₀ : Fin 2), DQ x k₀ side₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hxQ (funext fun k => funext fun s => hall k s)
  have hk₀_pos : 0 < k₀.1.val := (hM₀ k₀.1 k₀.2).1
  have hk₀_unit : ¬ (p : ℤ) ∣ fk' k₀.1 := (hM₀ k₀.1 k₀.2).2
  have hne' : (fun j : Fin rS => x (boxIdxEquiv cov hm (Sum.inr
      (⟨⟨2 * k₀.1.val + side₀.val, by omega⟩, by
        intro h; have := congrArg Fin.val h; dsimp at this; omega⟩,
       Sum.inl ⟨j.val, by omega⟩)))) ≠ 0 := by
    intro h0; apply hne; funext j; rw [hDQ_apply]; exact congrFun h0 j
  exact corank_box_regular_fib h3 eD hr hq hq_pos W hpr1_n f cov eΩ lam1 hl2 hlN hlM πC lamC
    hlamC_ker hlamC_F hrS_le hrad hnondeg fk' soc g hg_def x
    (fun b hb => by rw [hg_cast_p b, hb, toAdd_ofAdd, hxQ0])
    k₀.1 hk₀_pos hk₀_unit side₀ hne'

/-- Regular (`1 ≤ j₀`) branch of `corank_box_analysis_of_a_lt` (Lemmas 5.1–5.3). -/
public theorem corank_box_regular_branch [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} (hq : 2 * q ≤ mW) (hq_pos : 0 < q) (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ)
    {y : G} {S : Submodule (ZMod p) (Lspace p G r)}
    (cov : ContractionCover p r y S)
    (eΩ : OmegaSub p G r ≃* Multiplicative (Fin (sI p G r) → ZMod p))
    (lam1 : YRow cov mW (by omega))
    {N a l : ℕ} (hal : a + l = N) (hl2 : 2 ≤ l)
    (hF_card : letI := ESubCommGroup p h3 r
      Nat.card (ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) (QuotientGroup.mk' (commutator G) y)) =
        p ^ (N + tI p h3 r + deltaI p h3 r - 1))
    (g : BoxDomain cov mW (by omega) → ZMod (p ^ l))
    (PSig : MvPolynomial (Fin (boxDim cov mW)) (ZMod p))
    (hPSig_deg : PSig.totalDegree ≤ (tI p h3 r + dI p h3 r S + 3 * deltaI p h3 r) * (p - 1))
    {U : Type*} [AddCommGroup U] [Module (ZMod p) U] [Finite U]
    (DQ : (Fin (boxDim cov mW) → ZMod p) →ₗ[ZMod p] U)
    (hj0 : 1 ≤ Module.finrank (ZMod p)
      (Submodule.span (ZMod p) {u | ∃ x, eval x PSig ≠ 0 ∧ DQ x = u}))
    (hreg_fib : ∀ x : Fin (boxDim cov mW) → ZMod p, eval x PSig ≠ 0 → DQ x ≠ 0 →
      p ^ (l - 1) * Nat.card {b : BoxDomain cov mW (by omega) //
          boxModP cov (by omega) eΩ b = ofAdd x ∧ g b = 0} =
        Nat.card {b : BoxDomain cov mW (by omega) // boxModP cov (by omega) eΩ b = ofAdd x})
    (hsum_fib : ∀ (T : Finset (Fin (boxDim cov mW) → ZMod p)) (A B : ℕ),
      (∀ x ∈ T, eval x PSig ≠ 0) →
      (∀ x ∈ T, A * Nat.card {b : BoxDomain cov mW (by omega) //
          boxModP cov (by omega) eΩ b = ofAdd x} ≤
        B * Nat.card {b : BoxDomain cov mW (by omega) //
          boxModP cov (by omega) eΩ b = ofAdd x ∧ g b = 0}) →
      A * T.card * Nat.card (BoxDomain cov mW (by omega)) ≤
        B * p ^ boxDim cov mW *
          Nat.card {b : BoxDomain cov mW (by omega) //
            evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1})
    {P_alpha : Prop}
    (hα_wit : deltaI p h3 r = 2 → a = 0 →
      Module.finrank (ZMod p)
        (Submodule.span (ZMod p) {u | ∃ x, eval x PSig ≠ 0 ∧ DQ x = u}) ≤ 1 → P_alpha) :
    letI := ESubCommGroup p h3 r
    let yV := QuotientGroup.mk' (commutator G) y
    let F := ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
    ((p ^ 2 - 1) * Nat.card (BoxDomain cov mW (by omega)) ≤
      p ^ (dI p h3 r S + 7) * Nat.card F *
        Nat.card {b : BoxDomain cov mW (by omega) //
          evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1}) ∧
    (((p + 1) * Nat.card (BoxDomain cov mW (by omega)) ≤
      p ^ (dI p h3 r S + 6) * Nat.card F *
        Nat.card {b : BoxDomain cov mW (by omega) //
          evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1}) ∨
     (deltaI p h3 r = 2 ∧ a = 0 ∧ P_alpha)) := by
  classical
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hδ_le : deltaI p h3 r ≤ 2 := deltaI_le_two h3 eD r
  let j₀ := Module.finrank (ZMod p)
    (Submodule.span (ZMod p) {u | ∃ x, eval x PSig ≠ 0 ∧ DQ x = u})
  let Sreg := Finset.univ.filter fun x : Fin (boxDim cov mW) → ZMod p =>
    eval x PSig ≠ 0 ∧ DQ x ≠ 0
  obtain ⟨hreg1, hreg2⟩ := HasPolyDeg.card_reg_ge PSig hPSig_deg DQ
  have hSreg_card : ∀ (dp : DecidablePred fun x : Fin (boxDim cov mW) → ZMod p =>
      eval x PSig ≠ 0 ∧ DQ x ≠ 0),
      (@Finset.filter _ _ dp Finset.univ).card = Sreg.card := fun dp => by
    congr 1; ext x; simp [Sreg]
  have hsum_dir := hsum_fib Sreg 1 (p ^ (l - 1))
    (fun x hx => (Finset.mem_filter.mp hx).2.1)
    (fun x hx => by
      rw [one_mul, hreg_fib x (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hx).2.2])
  rw [one_mul] at hsum_dir
  have h1 : p ^ boxDim cov mW ≤ p ^ (tI p h3 r + dI p h3 r S + 3 * deltaI p h3 r + 1) *
      Sreg.card := by
    rw [← hSreg_card]; exact hreg1 hj0
  obtain ⟨hmain, h2_imp, hgood_imp⟩ :=
    arith_regular_branch hp2 hal hl2 hδ_le hF_card h1 hsum_dir
  refine ⟨hmain, ?_⟩
  by_cases hj2 : 2 ≤ j₀
  · left
    have h2 : (p + 1) * p ^ boxDim cov mW ≤
        p ^ (tI p h3 r + dI p h3 r S + 3 * deltaI p h3 r + 2) * Sreg.card := by
      rw [← hSreg_card]; exact hreg2 hj2
    exact h2_imp h2
  · by_cases hgood : 1 ≤ a ∨ deltaI p h3 r < 2
    · exact Or.inl (hgood_imp hgood)
    · right
      push Not at hgood hj2
      have ha0 : a = 0 := by omega
      have hδ2 : deltaI p h3 r = 2 := by omega
      exact ⟨hδ2, ha0, hα_wit hδ2 ha0 (by omega)⟩

end RegularBranch

end AmitClass3Rank2
