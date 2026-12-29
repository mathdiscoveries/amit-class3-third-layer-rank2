/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.ExpandedSlice
public import AmitClass3Rank2.OneDigitTarget
public import AmitClass3Rank2.RankTwoWSelect

import AmitClass3Rank2.OneDigit
import AmitClass3Rank2.OneDigitForms
import AmitClass3Rank2.PolyMap
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Foundations for elementary abelian rank-two third layer `D ≅ C_p × C_p`

Sets up the `𝔽_p`-linear algebra infrastructure shared across all noncyclic `D ≅ C_p × C_p`
branches (§§R13, 23–27):

1. `ModPVec p M`: the quotient `M ⧸ M ^ p` equipped with its canonical `ZMod p`-vector space
   structure, universal linear lift `ModPVec.liftLinear`, and cardinality/finrank identities.
2. `elemThirdLayer_pow_p`, `elemThirdLayer_card`: basic properties of
   `eD : thirdLayer ⊤ ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)`.
3. `beta1Lin`, `gamma1Lin`, `gamma1_jacobi`, `weffSubspace`, `weff`, `gammaKer`: the induced
   alternating pairing `β₁ : V₁ × V₁ → W₁`, action `Γ₁ : V₁ → Hom(W₁, 𝔽_p²)`, Jacobi identity,
   common kernel `R_W`, effective rank `w_eff`, and action kernel `K = ker Γ₁`.
4. `exists_surj_of_span_top_and_weff_ge_two`, `exists_surj_rightBracketHom_of_weff_ge_two`, and
   `card_surj_rightBracketHom_ge`: Lemma N11a (`w_eff ≥ 2 ⇒ ∃ g₀, [A, g₀] = D`) and minor bounds
   (`ρ ≥ 1 / p ^ 2` for all `p ≥ 2`, `ρ ≥ 1 / p` for odd `p ≥ 3`).
-/

public section

namespace AmitClass3Rank2

open scoped commutatorElement
open Multiplicative

/-! ### 1. The `𝔽_p`-vector space `ModPVec p M = M ⧸ M ^ p` -/

section ModPVecSection

/-- `M ⧸ M ^ p` viewed as an `𝔽_p`-vector space. -/
@[expose] def ModPVec (p : ℕ) (M : Type*) [CommGroup M] : Type _ :=
  Additive (M ⧸ (powMonoidHom p : M →* M).range)

instance (p : ℕ) (M : Type*) [CommGroup M] : AddCommGroup (ModPVec p M) :=
  inferInstanceAs (AddCommGroup (Additive (M ⧸ (powMonoidHom p : M →* M).range)))

instance (p : ℕ) (M : Type*) [CommGroup M] [Finite M] : Finite (ModPVec p M) :=
  inferInstanceAs (Finite (Additive (M ⧸ (powMonoidHom p : M →* M).range)))

theorem modPVec_nsmul_eq_zero (p : ℕ) {M : Type*} [CommGroup M] (x : ModPVec p M) :
    p • x = 0 := by
  change Additive.ofMul ((Additive.toMul x) ^ p) = Additive.ofMul 1
  congr 1
  obtain ⟨m, hm⟩ :=
    QuotientGroup.mk'_surjective (powMonoidHom p : M →* M).range (Additive.toMul x)
  rw [← hm, ← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨m, rfl⟩

noncomputable instance (p : ℕ) [Fact p.Prime] (M : Type*) [CommGroup M] :
    Module (ZMod p) (ModPVec p M) :=
  AddCommGroup.zmodModule (modPVec_nsmul_eq_zero p)

/-- Canonical projection `M → ModPVec p M`. -/
@[expose] def ModPVec.mk (p : ℕ) {M : Type*} [CommGroup M] (x : M) : ModPVec p M :=
  Additive.ofMul (QuotientGroup.mk' (powMonoidHom p : M →* M).range x)

/-- Canonical projection as a multiplicative homomorphism into `Multiplicative (ModPVec p M)`. -/
@[expose] def ModPVec.mkHom (p : ℕ) (M : Type*) [CommGroup M] :
    M →* Multiplicative (ModPVec p M) where
  toFun x := ofAdd (ModPVec.mk p x)
  map_one' := by
    change ofAdd (Additive.ofMul (QuotientGroup.mk' _ (1 : M))) = 1
    rw [map_one]; rfl
  map_mul' x y := by
    change ofAdd (Additive.ofMul (QuotientGroup.mk' _ (x * y))) =
      ofAdd (Additive.ofMul (QuotientGroup.mk' _ x)) *
      ofAdd (Additive.ofMul (QuotientGroup.mk' _ y))
    rw [map_mul]; rfl

theorem ModPVec.mk_surjective (p : ℕ) {M : Type*} [CommGroup M] :
    Function.Surjective (ModPVec.mk p (M := M)) := fun y => by
  obtain ⟨m, hm⟩ :=
    QuotientGroup.mk'_surjective (powMonoidHom p : M →* M).range (Additive.toMul y)
  exact ⟨m, by change Additive.ofMul (QuotientGroup.mk' _ m) = y; rw [hm]; rfl⟩

theorem ModPVec.mk_one (p : ℕ) {M : Type*} [CommGroup M] : ModPVec.mk p (1 : M) = 0 := by
  change Additive.ofMul (QuotientGroup.mk' _ (1 : M)) = 0
  rw [map_one]; rfl

theorem ModPVec.mk_mul (p : ℕ) {M : Type*} [CommGroup M] (x y : M) :
    ModPVec.mk p (x * y) = ModPVec.mk p x + ModPVec.mk p y := by
  change Additive.ofMul (QuotientGroup.mk' _ (x * y)) =
    Additive.ofMul (QuotientGroup.mk' _ x) + Additive.ofMul (QuotientGroup.mk' _ y)
  rw [map_mul]; rfl

theorem ModPVec.mk_inv (p : ℕ) {M : Type*} [CommGroup M] (x : M) :
    ModPVec.mk p x⁻¹ = -ModPVec.mk p x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← ModPVec.mk_mul, inv_mul_cancel, ModPVec.mk_one]

theorem ModPVec.mk_pow (p : ℕ) {M : Type*} [CommGroup M] (x : M) (n : ℕ) :
    ModPVec.mk p (x ^ n) = n • ModPVec.mk p x := by
  induction n with
  | zero => rw [pow_zero, zero_nsmul, ModPVec.mk_one]
  | succ n ih => rw [pow_succ, ModPVec.mk_mul, ih, succ_nsmul]

theorem ModPVec.mk_zpow (p : ℕ) {M : Type*} [CommGroup M] (x : M) (k : ℤ) :
    ModPVec.mk p (x ^ k) = k • ModPVec.mk p x := by
  induction k using Int.induction_on with
  | zero => rw [zpow_zero, zero_zsmul, ModPVec.mk_one]
  | succ n ih =>
    rw [zpow_add_one, ModPVec.mk_mul, ih, add_zsmul, one_zsmul]
  | pred n ih =>
    rw [zpow_sub_one, ModPVec.mk_mul, ModPVec.mk_inv, ih, sub_eq_add_neg, add_zsmul]
    simp only [neg_zsmul, one_zsmul]

theorem ModPVec.mk_eq_zero_iff (p : ℕ) {M : Type*} [CommGroup M] (x : M) :
    ModPVec.mk p x = 0 ↔ ∃ y : M, y ^ p = x := by
  change Additive.ofMul (QuotientGroup.mk' _ x) = Additive.ofMul 1 ↔ _
  constructor
  · intro h
    have h1 : QuotientGroup.mk' (powMonoidHom p : M →* M).range x = 1 :=
      Additive.ofMul.injective h
    exact (QuotientGroup.eq_one_iff x).mp h1
  · intro h
    exact congrArg Additive.ofMul ((QuotientGroup.eq_one_iff x).mpr h)

/-- Lift a homomorphism `M →* Multiplicative N` (for an `𝔽_p`-vector space `N`) to a
`ZMod p`-linear map `ModPVec p M →ₗ[ZMod p] N`. -/
@[expose] noncomputable def ModPVec.liftLinear {p : ℕ} [Fact p.Prime] {M N : Type*}
    [CommGroup M] [AddCommGroup N] [Module (ZMod p) N]
    (φ : M →* Multiplicative N) : ModPVec p M →ₗ[ZMod p] N :=
  let ψ : (M ⧸ (powMonoidHom p : M →* M).range) →* Multiplicative N :=
    QuotientGroup.lift (powMonoidHom p : M →* M).range φ fun x hx => by
      obtain ⟨y, rfl⟩ := hx
      rw [MonoidHom.mem_ker, powMonoidHom_apply, map_pow]
      apply toAdd.injective
      rw [toAdd_pow, toAdd_one, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
  { toFun := fun v => toAdd (ψ (Additive.toMul v))
    map_add' := fun u v => by
      change toAdd (ψ (Additive.toMul u * Additive.toMul v)) = _
      rw [map_mul, toAdd_mul]
    map_smul' := fun c v => by
      change toAdd (ψ (Additive.toMul (c • v))) = c • toAdd (ψ (Additive.toMul v))
      have hcv : c • v = c.val • v := by
        rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
      rw [hcv]
      have hpow : Additive.toMul (c.val • v) = (Additive.toMul v) ^ c.val := by
        induction c.val with
        | zero => rfl
        | succ n ih =>
          rw [succ_nsmul, pow_succ]
          exact congrArg (· * Additive.toMul v) ih
      rw [hpow, map_pow, toAdd_pow, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val] }

theorem ModPVec.liftLinear_mk {p : ℕ} [Fact p.Prime] {M N : Type*}
    [CommGroup M] [AddCommGroup N] [Module (ZMod p) N]
    (φ : M →* Multiplicative N) (x : M) :
    ModPVec.liftLinear φ (ModPVec.mk p x) = toAdd (φ x) := rfl

theorem ModPVec.card_eq_pow_finrank {p : ℕ} [Fact p.Prime] (M : Type*) [CommGroup M] [Finite M] :
    Nat.card (ModPVec p M) = p ^ Module.finrank (ZMod p) (ModPVec p M) := by
  have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := ModPVec p M)
  rwa [Nat.card_zmod] at h

theorem ModPVec.card_eq_card_quot (p : ℕ) (M : Type*) [CommGroup M] :
    Nat.card (ModPVec p M) = Nat.card (M ⧸ (powMonoidHom p : M →* M).range) := rfl

theorem ModPVec.card_eq_card_ker (p : ℕ) (M : Type*) [CommGroup M] [Finite M] :
    Nat.card (ModPVec p M) = Nat.card (powMonoidHom p : M →* M).ker :=
  card_quot_pow_eq_card_ker (M := M) p

end ModPVecSection

/-! ### 2. Elementary abelian rank-two third layer `D ≅ C_p × C_p` -/

section ElemRankTwo

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
  (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
  (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))

theorem elemThirdLayer_pow_p
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    (d : thirdLayer (⊤ : Subgroup G)) : d ^ p = 1 := by
  apply eD.injective
  rw [map_pow, map_one]
  refine Prod.ext (toAdd.injective ?_) (toAdd.injective ?_)
  · change toAdd ((eD d).1 ^ p) = 0
    rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · change toAdd ((eD d).2 ^ p) = 0
    rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem elemThirdLayer_card
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) :
    Nat.card (thirdLayer (⊤ : Subgroup G)) = p ^ 2 := by
  rw [Nat.card_congr eD.toEquiv, Nat.card_prod, Nat.card_eq_fintype_card,
    Fintype.card_multiplicative, ZMod.card, sq]

/-- Additive isomorphism `thirdLayer ⊤ →* Multiplicative (ZMod p × ZMod p)` from `eD`. -/
@[expose] def eDToVec :
    thirdLayer (⊤ : Subgroup G) →* Multiplicative (ZMod p × ZMod p) where
  toFun d := ofAdd (toAdd (eD d).1, toAdd (eD d).2)
  map_one' := by
    rw [map_one]
    change ofAdd (toAdd (1 : Multiplicative (ZMod p)), toAdd (1 : Multiplicative (ZMod p))) = 1
    rw [toAdd_one]; rfl
  map_mul' d₁ d₂ := by
    rw [map_mul]
    change ofAdd (toAdd ((eD d₁).1 * (eD d₂).1), toAdd ((eD d₁).2 * (eD d₂).2)) =
      ofAdd (toAdd (eD d₁).1, toAdd (eD d₁).2) * ofAdd (toAdd (eD d₂).1, toAdd (eD d₂).2)
    rw [toAdd_mul, toAdd_mul]; rfl

theorem eDToVec_bijective : Function.Bijective (eDToVec eD) := by
  refine ⟨fun d₁ d₂ h => eD.injective ?_, fun z => ?_⟩
  · have h' := congrArg toAdd h
    have h1 : (eD d₁).1 = (eD d₂).1 := toAdd.injective (congrArg Prod.fst h')
    have h2 : (eD d₁).2 = (eD d₂).2 := toAdd.injective (congrArg Prod.snd h')
    exact Prod.ext h1 h2
  · refine ⟨eD.symm (ofAdd (toAdd z).1, ofAdd (toAdd z).2), ?_⟩
    unfold eDToVec
    dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
    rw [eD.apply_symm_apply]
    apply toAdd.injective
    rfl

/-- `V₁ = V ⧸ V ^ p` as an `𝔽_p`-vector space. -/
abbrev V1Space (p : ℕ) (G : Type*) [Group G] : Type _ :=
  letI := commutatorQuotientCommGroup G
  ModPVec p (G ⧸ commutator G)

/-- `W₁ = W ⧸ W ^ p` as an `𝔽_p`-vector space. -/
abbrev W1Space (p : ℕ) {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) : Type _ :=
  letI := derivedThirdQuotCommGroup h3
  ModPVec p (commutator G ⧸ derivedThirdLayer G)

/-- Alternating `𝔽_p`-bilinear pairing `β₁ : V₁ × V₁ → W₁` induced by `pairW`. -/
@[expose] noncomputable def beta1Lin :
    V1Space p G →ₗ[ZMod p] V1Space p G →ₗ[ZMod p] W1Space p h3 :=
  letI := commutatorQuotientCommGroup G
  letI := derivedThirdQuotCommGroup h3
  let φ : (G ⧸ commutator G) →* Multiplicative (V1Space p G →ₗ[ZMod p] W1Space p h3) :=
    { toFun := fun v => ofAdd (ModPVec.liftLinear
        ((ModPVec.mkHom p (commutator G ⧸ derivedThirdLayer G)).comp (pairW h3 v)))
      map_one' := by
        apply toAdd.injective
        ext w
        obtain ⟨u, rfl⟩ := ModPVec.mk_surjective p (M := G ⧸ commutator G) w
        change ModPVec.mk p (pairW h3 1 u) = 0
        rw [map_one (pairW h3), MonoidHom.one_apply, ModPVec.mk_one]
      map_mul' := fun v₁ v₂ => by
        apply toAdd.injective
        ext w
        obtain ⟨u, rfl⟩ := ModPVec.mk_surjective p (M := G ⧸ commutator G) w
        change ModPVec.mk p (pairW h3 (v₁ * v₂) u) =
          ModPVec.mk p (pairW h3 v₁ u) + ModPVec.mk p (pairW h3 v₂ u)
        rw [map_mul (pairW h3), MonoidHom.mul_apply, ModPVec.mk_mul] }
  ModPVec.liftLinear φ

theorem beta1Lin_mk (u v : G ⧸ commutator G) :
    letI := commutatorQuotientCommGroup G
    letI := derivedThirdQuotCommGroup h3
    beta1Lin (p := p) h3 (ModPVec.mk p u) (ModPVec.mk p v) = ModPVec.mk p (pairW h3 u v) := rfl

theorem beta1Lin_self (v : V1Space p G) : beta1Lin (p := p) h3 v v = 0 := by
  let := commutatorQuotientCommGroup G
  let := derivedThirdQuotCommGroup h3
  obtain ⟨u, rfl⟩ := ModPVec.mk_surjective p (M := G ⧸ commutator G) v
  rw [beta1Lin_mk, pairW_self, ModPVec.mk_one]

theorem beta1Lin_span_eq_top :
    Submodule.span (ZMod p) {w : W1Space p h3 | ∃ u v, beta1Lin (p := p) h3 u v = w} = ⊤ := by
  let := commutatorQuotientCommGroup G
  let := derivedThirdQuotCommGroup h3
  let W := commutator G ⧸ derivedThirdLayer G
  let S : Submodule (ZMod p) (W1Space p h3) :=
    Submodule.span (ZMod p) {w | ∃ u v, beta1Lin (p := p) h3 u v = w}
  rw [eq_top_iff]
  intro w _
  obtain ⟨x, rfl⟩ := ModPVec.mk_surjective p (M := W) w
  have hx : x ∈ Subgroup.closure {y : W | ∃ u v : G ⧸ commutator G, pairW h3 u v = y} := by
    rw [closure_pairW_eq_top h3]; trivial
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
  · rintro y ⟨u, v, rfl⟩
    exact Submodule.subset_span ⟨ModPVec.mk p u, ModPVec.mk p v, rfl⟩
  · rw [ModPVec.mk_one]; exact S.zero_mem
  · intro a b _ _ ha hb
    rw [ModPVec.mk_mul]; exact S.add_mem ha hb
  · intro a _ ha
    rw [ModPVec.mk_inv]; exact S.neg_mem ha

/-- Action of `v ∈ G ⧸ [G, G]` on `W = A / D` valued in `Multiplicative (ZMod p × ZMod p)`. -/
@[expose] def actWVec (v : G ⧸ commutator G) :
    (commutator G ⧸ derivedThirdLayer G) →* Multiplicative (ZMod p × ZMod p) :=
  letI := derivedCommGroup h3
  letI := thirdLayerCommGroup h3
  QuotientGroup.lift (derivedThirdLayer G)
    ((eDToVec eD).comp ((bracketAV h3).flip v)) fun a ha => by
      change eDToVec eD (bracketAV h3 a v) = 1
      rw [bracketAV_eq_one_of_mem_thirdLayer h3 (Subgroup.mem_subgroupOf.mp ha) v, map_one]

/-- Action map `Γ₁ : V₁ → Hom(W₁, 𝔽_p²)` induced by `bracketAV h3` and `eD`. -/
@[expose] noncomputable def gamma1Lin :
    V1Space p G →ₗ[ZMod p] W1Space p h3 →ₗ[ZMod p] (ZMod p × ZMod p) :=
  letI := commutatorQuotientCommGroup G
  letI := derivedThirdQuotCommGroup h3
  let W := commutator G ⧸ derivedThirdLayer G
  let φ : (G ⧸ commutator G) →*
      Multiplicative (W1Space p h3 →ₗ[ZMod p] (ZMod p × ZMod p)) :=
    { toFun := fun v => ofAdd (ModPVec.liftLinear (actWVec h3 eD v))
      map_one' := by
        apply toAdd.injective
        refine LinearMap.ext fun w => ?_
        obtain ⟨y, rfl⟩ := ModPVec.mk_surjective p (M := W) w
        obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (derivedThirdLayer G) y
        change toAdd (actWVec h3 eD 1 (QuotientGroup.mk' (derivedThirdLayer G) a)) = 0
        change toAdd (eDToVec eD (bracketAV h3 a 1)) = 0
        rw [map_one (bracketAV h3 a), map_one, toAdd_one]
      map_mul' := fun v₁ v₂ => by
        apply toAdd.injective
        refine LinearMap.ext fun w => ?_
        obtain ⟨y, rfl⟩ := ModPVec.mk_surjective p (M := W) w
        obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (derivedThirdLayer G) y
        change toAdd (actWVec h3 eD (v₁ * v₂) (QuotientGroup.mk' (derivedThirdLayer G) a)) =
          toAdd (actWVec h3 eD v₁ (QuotientGroup.mk' (derivedThirdLayer G) a)) +
          toAdd (actWVec h3 eD v₂ (QuotientGroup.mk' (derivedThirdLayer G) a))
        change toAdd (eDToVec eD (bracketAV h3 a (v₁ * v₂))) =
          toAdd (eDToVec eD (bracketAV h3 a v₁)) + toAdd (eDToVec eD (bracketAV h3 a v₂))
        rw [map_mul (bracketAV h3 a), map_mul, toAdd_mul] }
  ModPVec.liftLinear φ

theorem gamma1Lin_mk (v : G ⧸ commutator G) (a : commutator G) :
    letI := commutatorQuotientCommGroup G
    letI := derivedThirdQuotCommGroup h3
    gamma1Lin (p := p) h3 eD (ModPVec.mk p v)
      (ModPVec.mk p (QuotientGroup.mk' (derivedThirdLayer G) a)) =
      toAdd (eDToVec eD (bracketAV h3 a v)) := rfl

theorem gamma1Lin_beta1Lin_mk (u v w : G ⧸ commutator G) :
    letI := commutatorQuotientCommGroup G
    gamma1Lin (p := p) h3 eD (ModPVec.mk p w)
      (beta1Lin (p := p) h3 (ModPVec.mk p u) (ModPVec.mk p v)) =
      toAdd (eDToVec eD (tripleV h3 u v w)) := by
  let := commutatorQuotientCommGroup G
  let := derivedThirdQuotCommGroup h3
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) u
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
  rw [beta1Lin_mk, pairW_mk, gamma1Lin_mk, tripleV_eq_bracketAV h3 x y w]

/-- Exact Jacobi identity for `(β₁, Γ₁)` in every characteristic `p ≥ 2`. -/
theorem gamma1_jacobi (a b c : V1Space p G) :
    gamma1Lin (p := p) h3 eD c (beta1Lin (p := p) h3 a b) +
      gamma1Lin (p := p) h3 eD a (beta1Lin (p := p) h3 b c) +
      gamma1Lin (p := p) h3 eD b (beta1Lin (p := p) h3 c a) = 0 := by
  let := commutatorQuotientCommGroup G
  obtain ⟨u, rfl⟩ := ModPVec.mk_surjective p (M := G ⧸ commutator G) a
  obtain ⟨v, rfl⟩ := ModPVec.mk_surjective p (M := G ⧸ commutator G) b
  obtain ⟨w, rfl⟩ := ModPVec.mk_surjective p (M := G ⧸ commutator G) c
  rw [gamma1Lin_beta1Lin_mk, gamma1Lin_beta1Lin_mk, gamma1Lin_beta1Lin_mk,
    ← toAdd_mul, ← toAdd_mul, ← map_mul, ← map_mul, tripleV_jacobi h3 u v w, map_one,
    toAdd_one]

/-- The images of `Γ₁` span `ZMod p × ZMod p`. -/
theorem gamma1Lin_span_eq_top :
    Submodule.span (ZMod p)
      {d : ZMod p × ZMod p | ∃ v w, gamma1Lin (p := p) h3 eD v w = d} = ⊤ := by
  let := commutatorQuotientCommGroup G
  let := thirdLayerCommGroup h3
  let := derivedThirdQuotCommGroup h3
  let S : Submodule (ZMod p) (ZMod p × ZMod p) :=
    Submodule.span (ZMod p) {d | ∃ v w, gamma1Lin (p := p) h3 eD v w = d}
  rw [eq_top_iff]
  intro d _
  obtain ⟨t, ht⟩ := (eDToVec_bijective eD).2 (ofAdd d)
  have ht_mem : t ∈ Subgroup.closure {x : thirdLayer (⊤ : Subgroup G) |
      ∃ (a : commutator G) (v : G ⧸ commutator G), bracketAV h3 a v = x} := by
    rw [closure_bracketAV h3]; trivial
  have hmem : toAdd (eDToVec eD t) ∈ S := by
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ ht_mem
    · rintro x ⟨a, v, rfl⟩
      exact Submodule.subset_span ⟨ModPVec.mk p v,
        ModPVec.mk p (QuotientGroup.mk' (derivedThirdLayer G) a), rfl⟩
    · rw [map_one, toAdd_one]; exact S.zero_mem
    · intro x y _ _ hx hy
      rw [map_mul, toAdd_mul]; exact S.add_mem hx hy
    · intro x _ hx
      rw [map_inv, toAdd_inv]; exact S.neg_mem hx
  rwa [ht, toAdd_ofAdd] at hmem

/-- The common kernel `R_W = ⋂_{v ∈ V₁} ker Γ₁(v) ≤ W₁`. -/
@[expose] noncomputable def weffSubspace : Submodule (ZMod p) (W1Space p h3) :=
  ⨅ v : V1Space p G, LinearMap.ker (gamma1Lin (p := p) h3 eD v)

/-- The effective rank `w_eff = dim(W₁ / R_W)`. -/
@[expose] noncomputable def weff : ℕ :=
  Module.finrank (ZMod p) (W1Space p h3 ⧸ weffSubspace (p := p) h3 eD)

/-- The action kernel `K = ker Γ₁ ≤ V₁`. -/
@[expose] noncomputable def gammaKer : Submodule (ZMod p) (V1Space p G) :=
  LinearMap.ker (gamma1Lin (p := p) h3 eD)

/-- `w_eff ≥ 1` because `Γ₁` spans `ZMod p × ZMod p`. -/
theorem one_le_weff [Finite G] : 1 ≤ weff (p := p) h3 eD := by
  by_contra hlt
  have h0 : weff (p := p) h3 eD = 0 := by omega
  have hsub : Subsingleton (W1Space p h3 ⧸ weffSubspace (p := p) h3 eD) :=
    Module.finrank_zero_iff.mp h0
  have hall : ∀ v w, gamma1Lin (p := p) h3 eD v w = 0 := fun v w => by
    have hq : Submodule.Quotient.mk (p := weffSubspace (p := p) h3 eD) w = 0 :=
      Subsingleton.elim _ _
    have hw : w ∈ weffSubspace (p := p) h3 eD := (Submodule.Quotient.mk_eq_zero _).mp hq
    exact (Submodule.mem_iInf _).mp hw v
  have hspan := gamma1Lin_span_eq_top (p := p) h3 eD
  have hbot : Submodule.span (ZMod p)
      {d : ZMod p × ZMod p | ∃ v w, gamma1Lin (p := p) h3 eD v w = d} = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro d ⟨v, w, rfl⟩
    exact hall v w
  rw [hbot] at hspan
  have h10 : ((1 : ZMod p), (0 : ZMod p)) ∈ (⊥ : Submodule (ZMod p) (ZMod p × ZMod p)) := by
    rw [hspan]; trivial
  have h1 : (1 : ZMod p) = 0 := congrArg Prod.fst ((Submodule.mem_bot _).mp h10)
  exact one_ne_zero h1

/-- If `dim W₁ ≥ 2`, then `dim V₁ ≥ 3` (since `Λ²(𝔽_p²)` has dimension `1`). -/
theorem three_le_finrank_V1_of_two_le_W1 [Finite G]
    (hW2 : 2 ≤ Module.finrank (ZMod p) (W1Space p h3)) :
    3 ≤ Module.finrank (ZMod p) (V1Space p G) := by
  by_contra hlt
  have hV2 : Module.finrank (ZMod p) (V1Space p G) ≤ 2 := by omega
  obtain ⟨w₀, hw₀⟩ := alt_values_of_finrank_le_two (beta1Lin (p := p) h3)
    (beta1Lin_self (p := p) h3) hV2
  have hle : (⊤ : Submodule (ZMod p) (W1Space p h3)) ≤ Submodule.span (ZMod p) {w₀} := by
    rw [← beta1Lin_span_eq_top (p := p) h3, Submodule.span_le]
    rintro _ ⟨u, v, rfl⟩
    obtain ⟨c, hc⟩ := hw₀ u v
    exact Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩
  have hspan_le : Module.finrank (ZMod p) (Submodule.span (ZMod p) {w₀}) ≤ 1 := by
    by_cases hw0 : w₀ = 0
    · rw [hw0, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
    · rw [finrank_span_singleton hw0]
  have hfin1 : Module.finrank (ZMod p) (W1Space p h3) ≤ 1 := by
    calc Module.finrank (ZMod p) (W1Space p h3)
        = Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (W1Space p h3)) :=
            (finrank_top _ _).symm
      _ ≤ Module.finrank (ZMod p) (Submodule.span (ZMod p) {w₀}) := Submodule.finrank_mono hle
      _ ≤ 1 := hspan_le
  omega

/-- Surjectivity of `rightBracketHom h3 g` is equivalent to surjectivity of `Γ₁(mk g)`. -/
theorem rightBracketHom_range_eq_top_iff (g : G) :
    letI := commutatorQuotientCommGroup G
    (rightBracketHom h3 g).range = ⊤ ↔
      Function.Surjective (gamma1Lin (p := p) h3 eD
        (ModPVec.mk p (QuotientGroup.mk' (commutator G) g))) := by
  let := commutatorQuotientCommGroup G
  let := thirdLayerCommGroup h3
  let := derivedThirdQuotCommGroup h3
  have hneg : ∀ a : commutator G,
      rightBracketHom h3 g a = (bracketAV h3 a (QuotientGroup.mk' (commutator G) g))⁻¹ :=
    fun a => Subtype.ext (by
      rw [coe_rightBracketHom, Subgroup.coe_inv, coe_bracketAV, commutatorElement_inv])
  constructor
  · intro htop z
    obtain ⟨d, hd⟩ := (eDToVec_bijective eD).2 (ofAdd (-z))
    have hd_mem : d ∈ (rightBracketHom h3 g).range := htop ▸ Subgroup.mem_top d
    obtain ⟨a, ha⟩ := hd_mem
    refine ⟨ModPVec.mk p (QuotientGroup.mk' (derivedThirdLayer G) a), ?_⟩
    rw [gamma1Lin_mk]
    have hbr : bracketAV h3 a (QuotientGroup.mk' (commutator G) g) = d⁻¹ := by
      rw [← ha, hneg, inv_inv]
    rw [hbr, map_inv, toAdd_inv, hd, toAdd_ofAdd, neg_neg]
  · intro hsurj
    rw [eq_top_iff]
    intro d _
    obtain ⟨w, hw⟩ := hsurj (-toAdd (eDToVec eD d))
    obtain ⟨y, rfl⟩ := ModPVec.mk_surjective p (M := commutator G ⧸ derivedThirdLayer G) w
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (derivedThirdLayer G) y
    refine ⟨a, ?_⟩
    rw [hneg]
    apply (eDToVec_bijective eD).1
    apply toAdd.injective
    rw [map_inv, toAdd_inv]
    change -gamma1Lin (p := p) h3 eD (ModPVec.mk p (QuotientGroup.mk' (commutator G) g))
      (ModPVec.mk p (QuotientGroup.mk' (derivedThirdLayer G) a)) = _
    rw [hw, neg_neg]

end ElemRankTwo

/-! ### 3. Lemma N11a: rank-two existence and minor density bounds -/

section LemmaN11a

private theorem surj_pair_of_indep {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {ℓ₁ ℓ₂ : W →ₗ[K] K} (hℓ : ¬ ∃ c : K, ℓ₂ = c • ℓ₁)
    (hℓ₁ : ℓ₁ ≠ 0)
    {d₁ d₂ : K × K} (hdet : d₁.1 * d₂.2 - d₁.2 * d₂.1 ≠ 0) :
    Function.Surjective (fun w : W => ℓ₁ w • d₁ + ℓ₂ w • d₂) := by
  have hker_not : ¬ LinearMap.ker ℓ₁ ≤ LinearMap.ker ℓ₂ := by
    intro hle
    obtain ⟨w₀, hw₀⟩ : ∃ w₀ : W, ℓ₁ w₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hℓ₁ (LinearMap.ext hall)
    refine hℓ ⟨ℓ₂ w₀ * (ℓ₁ w₀)⁻¹, LinearMap.ext fun w => ?_⟩
    have hm : w - (ℓ₁ w * (ℓ₁ w₀)⁻¹) • w₀ ∈ LinearMap.ker ℓ₁ := by
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hw₀,
        mul_one, sub_self]
    have hm2 : ℓ₂ (w - (ℓ₁ w * (ℓ₁ w₀)⁻¹) • w₀) = 0 := hle hm
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hm2
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [hm2]; ring
  have hex2 : ∃ w₂ : W, ℓ₁ w₂ = 0 ∧ ℓ₂ w₂ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hker_not fun w hw => LinearMap.mem_ker.mpr (hall w (LinearMap.mem_ker.mp hw))
  obtain ⟨w₂, hw₂1, hw₂2⟩ := hex2
  obtain ⟨w₁, hw₁1⟩ : ∃ w₁ : W, ℓ₁ w₁ ≠ 0 := by
    by_contra hall; push Not at hall; exact hℓ₁ (LinearMap.ext hall)
  let e₂ : W := (ℓ₂ w₂)⁻¹ • w₂
  let e₁ : W := (ℓ₁ w₁)⁻¹ • (w₁ - (ℓ₂ w₁) • e₂)
  have he₂1 : ℓ₁ e₂ = 0 := by simp [e₂, hw₂1]
  have he₂2 : ℓ₂ e₂ = 1 := by simp [e₂, inv_mul_cancel₀ hw₂2]
  have he₁1 : ℓ₁ e₁ = 1 := by simp [e₁, he₂1, inv_mul_cancel₀ hw₁1]
  have he₁2 : ℓ₂ e₁ = 0 := by simp [e₁, he₂2]
  intro y
  let Δ := d₁.1 * d₂.2 - d₁.2 * d₂.1
  let c₁ := (y.1 * d₂.2 - y.2 * d₂.1) * Δ⁻¹
  let c₂ := (d₁.1 * y.2 - d₁.2 * y.1) * Δ⁻¹
  refine ⟨c₁ • e₁ + c₂ • e₂, Prod.ext ?_ ?_⟩
  · simp only [map_add, map_smul, smul_eq_mul, he₁1, he₁2, he₂1, he₂2, mul_one, mul_zero,
      add_zero, zero_add, Prod.fst_add, Prod.smul_fst]
    dsimp only [c₁, c₂, Δ]
    calc (y.1 * d₂.2 - y.2 * d₂.1) * (d₁.1 * d₂.2 - d₁.2 * d₂.1)⁻¹ * d₁.1 +
          (d₁.1 * y.2 - d₁.2 * y.1) * (d₁.1 * d₂.2 - d₁.2 * d₂.1)⁻¹ * d₂.1
        = y.1 * ((d₁.1 * d₂.2 - d₁.2 * d₂.1) *
            (d₁.1 * d₂.2 - d₁.2 * d₂.1)⁻¹) := by ring
      _ = y.1 := by rw [mul_inv_cancel₀ hdet, mul_one]
  · simp only [map_add, map_smul, smul_eq_mul, he₁1, he₁2, he₂1, he₂2, mul_one, mul_zero,
      add_zero, zero_add, Prod.snd_add, Prod.smul_snd]
    dsimp only [c₁, c₂, Δ]
    calc (y.1 * d₂.2 - y.2 * d₂.1) * (d₁.1 * d₂.2 - d₁.2 * d₂.1)⁻¹ * d₁.2 +
          (d₁.1 * y.2 - d₁.2 * y.1) * (d₁.1 * d₂.2 - d₁.2 * d₂.1)⁻¹ * d₂.2
        = y.2 * ((d₁.1 * d₂.2 - d₁.2 * d₂.1) *
            (d₁.1 * d₂.2 - d₁.2 * d₂.1)⁻¹) := by ring
      _ = y.2 := by rw [mul_inv_cancel₀ hdet, mul_one]

private theorem det_ne_zero_of_not_mem_span {K : Type*} [Field K] {d₁ d₂ : K × K}
    (hd₁ : d₁ ≠ 0) (hnot : d₂ ∉ Submodule.span K {d₁}) :
    d₁.1 * d₂.2 - d₁.2 * d₂.1 ≠ 0 := by
  intro h0
  apply hnot
  rw [Submodule.mem_span_singleton]
  by_cases h1 : d₁.1 ≠ 0
  · refine ⟨d₂.1 * d₁.1⁻¹, Prod.ext ?_ ?_⟩
    · change d₂.1 * d₁.1⁻¹ * d₁.1 = d₂.1
      rw [mul_assoc, inv_mul_cancel₀ h1, mul_one]
    · change d₂.1 * d₁.1⁻¹ * d₁.2 = d₂.2
      have hmul : d₁.1 * d₂.2 = d₁.2 * d₂.1 := sub_eq_zero.mp h0
      calc d₂.1 * d₁.1⁻¹ * d₁.2 = d₁.1⁻¹ * (d₁.2 * d₂.1) := by ring
        _ = d₁.1⁻¹ * (d₁.1 * d₂.2) := by rw [hmul]
        _ = d₂.2 := by rw [← mul_assoc, inv_mul_cancel₀ h1, one_mul]
  · push Not at h1
    have h2 : d₁.2 ≠ 0 := fun h2' => hd₁ (Prod.ext h1 h2')
    have hd₂1 : d₂.1 = 0 := by
      rw [h1, zero_mul, zero_sub, neg_eq_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left h2
    refine ⟨d₂.2 * d₁.2⁻¹, Prod.ext ?_ ?_⟩
    · change d₂.2 * d₁.2⁻¹ * d₁.1 = d₂.1
      rw [h1, mul_zero, hd₂1]
    · change d₂.2 * d₁.2⁻¹ * d₁.2 = d₂.2
      rw [mul_assoc, inv_mul_cancel₀ h2, mul_one]

private theorem exists_linear_factor_of_finrank_le_one {K W : Type*} [Field K]
    [AddCommGroup W] [Module K W] (f : W →ₗ[K] K × K)
    (hrk : Module.finrank K (LinearMap.range f) ≤ 1) {d : K × K} (hd : d ≠ 0)
    (hmem : d ∈ LinearMap.range f) :
    ∃ ℓ : W →ₗ[K] K, ℓ ≠ 0 ∧ ∀ w : W, f w = ℓ w • d := by
  have hle : Submodule.span K {d} ≤ LinearMap.range f :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
  have hfin_eq : Module.finrank K (Submodule.span K {d}) = Module.finrank K (LinearMap.range f) :=
    le_antisymm (Submodule.finrank_mono hle) (by rw [finrank_span_singleton hd]; exact hrk)
  have heq : Submodule.span K {d} = LinearMap.range f :=
    Submodule.eq_of_le_of_finrank_eq hle hfin_eq
  have hex : ∀ w : W, ∃ c : K, c • d = f w := fun w =>
    Submodule.mem_span_singleton.mp (heq.symm ▸ LinearMap.mem_range_self f w)
  choose c hc using hex
  have huniq : ∀ x y : K, x • d = y • d → x = y := fun x y hxy =>
    smul_left_injective K hd hxy
  let ℓ : W →ₗ[K] K :=
    { toFun := c
      map_add' := fun u v => huniq _ _ (by rw [add_smul, hc u, hc v, hc (u + v), map_add])
      map_smul' := fun a u => huniq _ _ (by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [mul_smul, hc u, hc (a • u), map_smul]) }
  refine ⟨ℓ, fun h0 => ?_, fun w => (hc w).symm⟩
  obtain ⟨w₀, hw₀⟩ := hmem
  have h1 : f w₀ = 0 := by rw [← hc w₀, show c w₀ = ℓ w₀ from rfl, h0]; simp
  exact hd (hw₀.symm.trans h1)

/-- **Lemma N11a (abstract linear algebra):** if `Γ : U →ₗ[K] W →ₗ[K] K × K` spans `K × K`
and `dim(W / ⋂ ker Γ(u)) ≥ 2`, then some `u₀ ∈ U` has `Γ u₀` surjective. -/
theorem exists_surj_of_span_top_and_weff_ge_two {K U W : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W] [Module.Finite K W]
    (Γ : U →ₗ[K] W →ₗ[K] K × K)
    (hspan : Submodule.span K {d : K × K | ∃ u w, Γ u w = d} = ⊤)
    (hweff : 2 ≤ Module.finrank K (W ⧸ (⨅ u : U, LinearMap.ker (Γ u)))) :
    ∃ u₀ : U, Function.Surjective (Γ u₀) := by
  by_contra hall
  push Not at hall
  have hrk : ∀ u : U, Module.finrank K (LinearMap.range (Γ u)) ≤ 1 := fun u => by
    by_contra hgt
    have h2 : 2 ≤ Module.finrank K (LinearMap.range (Γ u)) := by omega
    have htop : LinearMap.range (Γ u) = ⊤ := Submodule.eq_top_of_finrank_eq
      (le_antisymm ((Submodule.finrank_le _).trans (by
        rw [Module.finrank_prod, Module.finrank_self])) (by
        rw [Module.finrank_prod, Module.finrank_self]; exact h2))
    exact hall u (LinearMap.range_eq_top.mp htop)
  -- Pick `u₁, w₁` with `d₁ = Γ u₁ w₁ ≠ 0`.
  have hex1 : ∃ u₁ w₁, Γ u₁ w₁ ≠ 0 := by
    by_contra h0; push Not at h0
    have hbot : Submodule.span K {d : K × K | ∃ u w, Γ u w = d} = ⊥ := by
      rw [Submodule.span_eq_bot]; rintro d ⟨u, w, rfl⟩; exact h0 u w
    rw [hbot] at hspan
    have h10 : ((1 : K), (0 : K)) ∈ (⊥ : Submodule K (K × K)) := by rw [hspan]; trivial
    exact one_ne_zero (congrArg Prod.fst ((Submodule.mem_bot _).mp h10))
  obtain ⟨u₁, w₁, hd₁⟩ := hex1
  set d₁ := Γ u₁ w₁
  -- Pick `u₂, w₂` with `d₂ = Γ u₂ w₂` not in `K ∙ d₁`.
  have hex2 : ∃ u₂ w₂, Γ u₂ w₂ ∉ Submodule.span K {d₁} := by
    by_contra h0; push Not at h0
    have hle : (⊤ : Submodule K (K × K)) ≤ Submodule.span K {d₁} := by
      rw [← hspan, Submodule.span_le]; rintro d ⟨u, w, rfl⟩; exact h0 u w
    have hfin : 2 ≤ 1 := by
      calc 2 = Module.finrank K (⊤ : Submodule K (K × K)) := by
            rw [finrank_top, Module.finrank_prod, Module.finrank_self]
        _ ≤ Module.finrank K (Submodule.span K {d₁}) := Submodule.finrank_mono hle
        _ = 1 := finrank_span_singleton hd₁
    omega
  obtain ⟨u₂, w₂, hd₂_not⟩ := hex2
  set d₂ := Γ u₂ w₂
  have hd₂ : d₂ ≠ 0 := fun h => hd₂_not (h ▸ Submodule.zero_mem _)
  have hdet12 : d₁.1 * d₂.2 - d₁.2 * d₂.1 ≠ 0 :=
    det_ne_zero_of_not_mem_span hd₁ hd₂_not
  obtain ⟨ℓ₁, hℓ₁_ne, hℓ₁⟩ :=
    exists_linear_factor_of_finrank_le_one (Γ u₁) (hrk u₁) hd₁ ⟨w₁, rfl⟩
  obtain ⟨ℓ₂, hℓ₂_ne, hℓ₂⟩ :=
    exists_linear_factor_of_finrank_le_one (Γ u₂) (hrk u₂) hd₂ ⟨w₂, rfl⟩
  have hdep12 : ∃ c : K, ℓ₂ = c • ℓ₁ := by
    by_contra hnot
    refine hall (u₁ + u₂) ?_
    have heq : (Γ (u₁ + u₂) : W → K × K) = fun w => ℓ₁ w • d₁ + ℓ₂ w • d₂ :=
      funext fun w => by rw [map_add, LinearMap.add_apply, hℓ₁ w, hℓ₂ w]
    rw [heq]
    exact surj_pair_of_indep hnot hℓ₁_ne hdet12
  obtain ⟨c, hc⟩ := hdep12
  -- Since `dim(W / R_W) ≥ 2` and `codim(ker ℓ₁) = 1`, some `w₃ ∈ ker ℓ₁` has `Γ u₃ w₃ ≠ 0`.
  have hker_not_le : ¬ LinearMap.ker ℓ₁ ≤ ⨅ u : U, LinearMap.ker (Γ u) := by
    intro hle
    have hq_le : Module.finrank K (W ⧸ (⨅ u : U, LinearMap.ker (Γ u))) ≤
        Module.finrank K (W ⧸ LinearMap.ker ℓ₁) :=
      LinearMap.finrank_le_finrank_of_surjective (Submodule.factor_surjective hle)
    have hq1 : Module.finrank K (W ⧸ LinearMap.ker ℓ₁) ≤ 1 := by
      have he := LinearMap.quotKerEquivRange ℓ₁
      rw [LinearEquiv.finrank_eq he]
      exact (Submodule.finrank_le _).trans (by rw [Module.finrank_self])
    omega
  have hex3 : ∃ (w₃ : W) (u₃ : U), ℓ₁ w₃ = 0 ∧ Γ u₃ w₃ ≠ 0 := by
    by_contra h0; push Not at h0
    exact hker_not_le fun w hw => (Submodule.mem_iInf _).mpr fun u =>
      LinearMap.mem_ker.mpr (h0 w u (LinearMap.mem_ker.mp hw))
  obtain ⟨w₃, u₃, hw₃_ker, hd₃⟩ := hex3
  set d₃ := Γ u₃ w₃
  obtain ⟨ℓ₃, _, hℓ₃⟩ :=
    exists_linear_factor_of_finrank_le_one (Γ u₃) (hrk u₃) hd₃ ⟨w₃, rfl⟩
  have hℓ₃_w₃ : ℓ₃ w₃ ≠ 0 := fun h =>
    hd₃ (by rw [show d₃ = Γ u₃ w₃ from rfl, hℓ₃ w₃, h, zero_smul])
  have hnot13 : ¬ ∃ a : K, ℓ₃ = a • ℓ₁ := by
    rintro ⟨a, ha⟩
    have h0 : ℓ₃ w₃ = 0 := by rw [ha, LinearMap.smul_apply, hw₃_ker, smul_zero]
    exact hℓ₃_w₃ h0
  have hnot23 : ¬ ∃ a : K, ℓ₃ = a • ℓ₂ := by
    rintro ⟨a, ha⟩
    exact hnot13 ⟨a * c, by rw [ha, hc, mul_smul]⟩
  by_cases h13 : d₃ ∉ Submodule.span K {d₁}
  · refine hall (u₁ + u₃) ?_
    have heq : (Γ (u₁ + u₃) : W → K × K) = fun w => ℓ₁ w • d₁ + ℓ₃ w • d₃ :=
      funext fun w => by rw [map_add, LinearMap.add_apply, hℓ₁ w, hℓ₃ w]
    rw [heq]
    exact surj_pair_of_indep hnot13 hℓ₁_ne (det_ne_zero_of_not_mem_span hd₁ h13)
  · push Not at h13
    have h23 : d₃ ∉ Submodule.span K {d₂} := by
      intro hmem2
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h13
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hmem2
      have ha_ne : a ≠ 0 := fun h => hd₃ (by rw [← ha, h, zero_smul])
      have hb_ne : b ≠ 0 := fun h => hd₃ (by rw [← hb, h, zero_smul])
      have hd2_span : d₂ ∈ Submodule.span K {d₁} := Submodule.mem_span_singleton.mpr
        ⟨b⁻¹ * a, by rw [mul_smul, ha, ← hb, smul_smul, inv_mul_cancel₀ hb_ne, one_smul]⟩
      exact hd₂_not hd2_span
    refine hall (u₂ + u₃) ?_
    have heq : (Γ (u₂ + u₃) : W → K × K) = fun w => ℓ₂ w • d₂ + ℓ₃ w • d₃ :=
      funext fun w => by rw [map_add, LinearMap.add_apply, hℓ₂ w, hℓ₃ w]
    rw [heq]
    exact surj_pair_of_indep hnot23 hℓ₂_ne (det_ne_zero_of_not_mem_span hd₂ h23)

/-- **Lemma N11a (group version):** if `D ≅ C_p × C_p` and `w_eff ≥ 2`, then there exists
`g₀ ∈ G` with `[g₀, A] = D`. -/
theorem exists_surj_rightBracketHom_of_weff_ge_two {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    (hweff : 2 ≤ weff (p := p) h3 eD) :
    ∃ g₀ : G, (rightBracketHom h3 g₀).range = ⊤ := by
  let := commutatorQuotientCommGroup G
  obtain ⟨v₀, hv₀⟩ := exists_surj_of_span_top_and_weff_ge_two (gamma1Lin (p := p) h3 eD)
    (gamma1Lin_span_eq_top (p := p) h3 eD) hweff
  obtain ⟨q₀, rfl⟩ := ModPVec.mk_surjective p (M := G ⧸ commutator G) v₀
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) q₀
  exact ⟨g₀, (rightBracketHom_range_eq_top_iff h3 eD g₀).mpr hv₀⟩

/-- **Corollary N10a density bound for `D ≅ C_p × C_p`:** if some `g₀` has `[g₀, A] = D`,
then `ρ = Pr_g([g, A] = D)` obeys `ρ ≥ 1 / p ^ 2` (`p ≥ 2`) and `ρ ≥ 1 / p` (`p ≥ 3`). -/
theorem card_surj_rightBracketHom_ge {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    (hex : ∃ g₀ : G, (rightBracketHom h3 g₀).range = ⊤) :
    Nat.card G ≤ p ^ 2 * Nat.card {g : G // (rightBracketHom h3 g).range = ⊤} ∧
      (3 ≤ p → Nat.card G ≤ p * Nat.card {g : G // (rightBracketHom h3 g).range = ⊤}) := by
  have hp : p.Prime := Fact.out
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let V := G ⧸ commutator G
  obtain ⟨g₀, hg₀⟩ := hex
  have hsurj0 := (rightBracketHom_range_eq_top_iff h3 eD g₀).mp hg₀
  obtain ⟨w₁, hw₁⟩ := hsurj0 (1, 0)
  obtain ⟨w₂, hw₂⟩ := hsurj0 (0, 1)
  let c11 : V →* Multiplicative (ZMod p) :=
    { toFun := fun v => ofAdd (gamma1Lin (p := p) h3 eD (ModPVec.mk p v) w₁).1
      map_one' := by rw [ModPVec.mk_one, map_zero]; rfl
      map_mul' := fun x y => by rw [ModPVec.mk_mul, map_add]; rfl }
  let c12 : V →* Multiplicative (ZMod p) :=
    { toFun := fun v => ofAdd (gamma1Lin (p := p) h3 eD (ModPVec.mk p v) w₂).1
      map_one' := by rw [ModPVec.mk_one, map_zero]; rfl
      map_mul' := fun x y => by rw [ModPVec.mk_mul, map_add]; rfl }
  let c21 : V →* Multiplicative (ZMod p) :=
    { toFun := fun v => ofAdd (gamma1Lin (p := p) h3 eD (ModPVec.mk p v) w₁).2
      map_one' := by rw [ModPVec.mk_one, map_zero]; rfl
      map_mul' := fun x y => by rw [ModPVec.mk_mul, map_add]; rfl }
  let c22 : V →* Multiplicative (ZMod p) :=
    { toFun := fun v => ofAdd (gamma1Lin (p := p) h3 eD (ModPVec.mk p v) w₂).2
      map_one' := by rw [ModPVec.mk_one, map_zero]; rfl
      map_mul' := fun x y => by rw [ModPVec.mk_mul, map_add]; rfl }
  let detFn : V → ZMod p := fun v =>
    toAdd (c11 v) * toAdd (c22 v) + (-1 : ZMod p) * (toAdd (c12 v) * toAdd (c21 v))
  have hdet_poly : IsPolyMap p 2 detFn :=
    ((IsPolyMap.hom c11).mul (IsPolyMap.hom c22)).add
      (((IsPolyMap.const (-1 : ZMod p)).mul
        ((IsPolyMap.hom c12).mul (IsPolyMap.hom c21))).mono (by norm_num))
  have hdet_v0 : detFn (QuotientGroup.mk' (commutator G) g₀) ≠ 0 := by
    change (gamma1Lin (p := p) h3 eD _ w₁).1 * (gamma1Lin (p := p) h3 eD _ w₂).2 +
      (-1 : ZMod p) * ((gamma1Lin (p := p) h3 eD _ w₂).1 *
        (gamma1Lin (p := p) h3 eD _ w₁).2) ≠ 0
    rw [hw₁, hw₂]
    norm_num
  have hdet_imp : ∀ v : V, detFn v ≠ 0 →
      Function.Surjective (gamma1Lin (p := p) h3 eD (ModPVec.mk p v)) := by
    intro v hne z
    let a := (gamma1Lin (p := p) h3 eD (ModPVec.mk p v) w₁).1
    let b := (gamma1Lin (p := p) h3 eD (ModPVec.mk p v) w₂).1
    let c := (gamma1Lin (p := p) h3 eD (ModPVec.mk p v) w₁).2
    let d := (gamma1Lin (p := p) h3 eD (ModPVec.mk p v) w₂).2
    have hΔ : a * d - b * c ≠ 0 := by
      have h' : a * d + (-1 : ZMod p) * (b * c) ≠ 0 := hne
      simpa only [neg_one_mul, ← sub_eq_add_neg] using h'
    let s₁ := (d * z.1 - b * z.2) * (a * d - b * c)⁻¹
    let s₂ := (-c * z.1 + a * z.2) * (a * d - b * c)⁻¹
    refine ⟨s₁ • w₁ + s₂ • w₂, Prod.ext ?_ ?_⟩
    · rw [map_add, map_smul, map_smul, Prod.fst_add, Prod.smul_fst, Prod.smul_fst,
        smul_eq_mul, smul_eq_mul]
      change s₁ * a + s₂ * b = z.1
      dsimp only [s₁, s₂]
      calc (d * z.1 - b * z.2) * (a * d - b * c)⁻¹ * a +
            (-c * z.1 + a * z.2) * (a * d - b * c)⁻¹ * b
          = z.1 * ((a * d - b * c) * (a * d - b * c)⁻¹) := by ring
        _ = z.1 := by rw [mul_inv_cancel₀ hΔ, mul_one]
    · rw [map_add, map_smul, map_smul, Prod.snd_add, Prod.smul_snd, Prod.smul_snd,
        smul_eq_mul, smul_eq_mul]
      change s₁ * c + s₂ * d = z.2
      dsimp only [s₁, s₂]
      calc (d * z.1 - b * z.2) * (a * d - b * c)⁻¹ * c +
            (-c * z.1 + a * z.2) * (a * d - b * c)⁻¹ * d
          = z.2 * ((a * d - b * c) * (a * d - b * c)⁻¹) := by ring
        _ = z.2 := by rw [mul_inv_cancel₀ hΔ, mul_one]
  have hpull : ∀ r : ℕ, 2 ≤ r * (p - 1) →
      Nat.card G ≤ p ^ r * Nat.card {g : G // (rightBracketHom h3 g).range = ⊤} :=
    fun r hr => by
      have hV_cnt := card_zeros_system_ne_ge (p := p) (hP.to_quotient (commutator G))
        (ι := Empty) (f := Empty.elim) (k := Empty.elim) (fun e => Empty.elim e)
        hdet_poly hr (QuotientGroup.mk' (commutator G) g₀) (fun e => Empty.elim e) hdet_v0
      simp only [Fintype.sum_empty, add_zero] at hV_cnt
      have hV_surj : Nat.card V ≤ p ^ r *
          Nat.card {v : V // Function.Surjective (gamma1Lin (p := p) h3 eD (ModPVec.mk p v))} :=
        hV_cnt.trans (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective
          (fun x => ⟨x.1, hdet_imp x.1 x.2.2⟩)
          (fun _ _ h => Subtype.ext (Subtype.mk.inj h))))
      have hG_pull := (density_of_pullback (QuotientGroup.mk' (commutator G))
        (QuotientGroup.mk'_surjective (commutator G))
        (fun v => Function.Surjective (gamma1Lin (p := p) h3 eD (ModPVec.mk p v))) (p ^ r)).mpr
        hV_surj
      refine hG_pull.trans (Nat.mul_le_mul_left _ (le_of_eq (Nat.card_congr
        (Equiv.subtypeEquivRight fun g => (rightBracketHom_range_eq_top_iff h3 eD g).symm))))
  refine ⟨hpull 2 (by have := hp.two_le; omega), fun hp3 => ?_⟩
  simpa only [pow_one] using hpull 1 (by omega)

end LemmaN11a

end AmitClass3Rank2
