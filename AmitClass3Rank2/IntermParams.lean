/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.NoncyclicSetup
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Branch 3, §2.0: the intermediate-layer parameters

For a level `r`, with `A = [G, G]`, `D = [[G, G], G]`, `W = A ⧸ D` and `V = G ⧸ A`:

* `torsW r = W[pʳ]`, `pRW r = pʳW`, `mI r = log_p |W[pʳ]|`;
* `Pspace r = pʳW ⧸ pʳ⁺¹W` with `tI r = dim Pspace r`;
* `Lspace r = V ⧸ (pV + V[pʳ])` with `sI r = dim Lspace r`;
* `OmegaSub r = (pʳV)[p]`, `HSub r = π⁻¹(OmegaSub r)`;
* `betaPlus r : L × L → P`, `(ȳ, z̄) ↦ pʳ[y, z] mod pʳ⁺¹W`, alternating and spanning;
* `ESub r = pʳA · D`, the ranks `rhoI`, `dI`, and `deltaI r = dim D ⧸ (D ⊓ pE)`, which is at most
  2 when `D ≅ C_p × C_p`.

The definitions take the prime `p` explicitly; only the counting lemmas need `IsPGroup p G`.
-/

public section

namespace AmitClass3Rank2

open Multiplicative

/-! ### The `W`-side parameters -/

/-- `W[pʳ]`, the `pʳ`-torsion of `W = A ⧸ D`. -/
@[expose] def torsW (p : ℕ) {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) :
    Subgroup (commutator G ⧸ derivedThirdLayer G) :=
  letI := derivedThirdQuotCommGroup h3
  (powMonoidHom (p ^ r) : commutator G ⧸ derivedThirdLayer G →* _).ker

/-- `mI r = log_p |W[pʳ]|`, so `|W[pʳ]| = p ^ mI r` for a `p`-group (`card_torsW`). -/
@[expose] noncomputable def mI (p : ℕ) {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) : ℕ :=
  Nat.log p (Nat.card (torsW p h3 r))

/-- `pʳW`, the range of `w ↦ w ^ pʳ` on `W`. -/
@[expose] def pRW (p : ℕ) {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) :
    Subgroup (commutator G ⧸ derivedThirdLayer G) :=
  letI := derivedThirdQuotCommGroup h3
  (powMonoidHom (p ^ r) : commutator G ⧸ derivedThirdLayer G →* _).range

/-- `P = pʳW ⧸ pʳ⁺¹W`, as the `𝔽_p`-space `ModPVec p (pʳW)`. -/
abbrev Pspace (p : ℕ) {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) : Type _ :=
  letI := derivedThirdQuotCommGroup h3
  ModPVec p (pRW p h3 r)

/-- `tI r = dim_{𝔽_p} (pʳW ⧸ pʳ⁺¹W)`. -/
@[expose] noncomputable def tI (p : ℕ) [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) : ℕ :=
  Module.finrank (ZMod p) (Pspace p h3 r)

/-! ### The `V`-side parameters -/

/-- `V[pʳ]`, the `pʳ`-torsion of `V = G ⧸ A`. -/
@[expose] def torsV (p : ℕ) (G : Type*) [Group G] (r : ℕ) : Subgroup (G ⧸ commutator G) :=
  letI := commutatorQuotientCommGroup G
  (powMonoidHom (p ^ r) : G ⧸ commutator G →* _).ker

instance torsV_normal (p : ℕ) (G : Type*) [Group G] (r : ℕ) : (torsV p G r).Normal := by
  let := commutatorQuotientCommGroup G
  exact Subgroup.normal_of_isMulCommutative _

/-- `pʳV`, the range of `v ↦ v ^ pʳ` on `V`. -/
@[expose] def pRV (p : ℕ) (G : Type*) [Group G] (r : ℕ) : Subgroup (G ⧸ commutator G) :=
  letI := commutatorQuotientCommGroup G
  (powMonoidHom (p ^ r) : G ⧸ commutator G →* _).range

/-- `L = V ⧸ (pV + V[pʳ])`, as the `𝔽_p`-space `ModPVec p (V ⧸ V[pʳ])`. -/
abbrev Lspace (p : ℕ) (G : Type*) [Group G] (r : ℕ) : Type _ :=
  letI := commutatorQuotientCommGroup G
  ModPVec p ((G ⧸ commutator G) ⧸ torsV p G r)

/-- `sI r = dim_{𝔽_p} (V ⧸ (pV + V[pʳ]))`. -/
@[expose] noncomputable def sI (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] (r : ℕ) : ℕ :=
  Module.finrank (ZMod p) (Lspace p G r)

/-- `Ω = (pʳV)[p] = pʳV ⊓ V[p]`. -/
@[expose] def OmegaSub (p : ℕ) (G : Type*) [Group G] (r : ℕ) : Subgroup (G ⧸ commutator G) :=
  letI := commutatorQuotientCommGroup G
  pRV p G r ⊓ (powMonoidHom p : G ⧸ commutator G →* _).ker

/-- `H = π⁻¹(Ω)` for the projection `π : G → V`. -/
@[expose] def HSub (p : ℕ) (G : Type*) [Group G] (r : ℕ) : Subgroup G :=
  (OmegaSub p G r).comap (QuotientGroup.mk' (commutator G))

/-- The projection `V → L`. -/
@[expose] def lspaceMk (p : ℕ) {G : Type*} [Group G] (r : ℕ) (v : G ⧸ commutator G) :
    Lspace p G r :=
  letI := commutatorQuotientCommGroup G
  ModPVec.mk p (QuotientGroup.mk' (torsV p G r) v)

theorem lspaceMk_surjective (p : ℕ) {G : Type*} [Group G] (r : ℕ) :
    Function.Surjective (lspaceMk p (G := G) r) := by
  let := commutatorQuotientCommGroup G
  intro x
  obtain ⟨y, rfl⟩ := ModPVec.mk_surjective p (M := (G ⧸ commutator G) ⧸ torsV p G r) x
  obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective (torsV p G r) y
  exact ⟨v, rfl⟩

/-- Lift a homomorphism on `V` killing `V[pʳ]` to an `𝔽_p`-linear map on `L`. -/
@[expose] noncomputable def lspaceLift (p : ℕ) [Fact p.Prime] {G : Type*} [Group G] (r : ℕ)
    {N : Type*} [AddCommGroup N] [Module (ZMod p) N]
    (φ : G ⧸ commutator G →* Multiplicative N) (hφ : ∀ v ∈ torsV p G r, φ v = 1) :
    Lspace p G r →ₗ[ZMod p] N :=
  letI := commutatorQuotientCommGroup G
  ModPVec.liftLinear
    (QuotientGroup.lift (torsV p G r) φ fun v hv => MonoidHom.mem_ker.mpr (hφ v hv))

theorem lspaceLift_mk (p : ℕ) [Fact p.Prime] {G : Type*} [Group G] (r : ℕ)
    {N : Type*} [AddCommGroup N] [Module (ZMod p) N]
    (φ : G ⧸ commutator G →* Multiplicative N) (hφ : ∀ v ∈ torsV p G r, φ v = 1)
    (v : G ⧸ commutator G) :
    lspaceLift p r φ hφ (lspaceMk p r v) = toAdd (φ v) := rfl

/-! ### The pairing `β₊ : L × L → P` -/

/-- `w ↦ wᵖʳ mod pʳ⁺¹W`, the map `W → pʳW → P`. -/
@[expose] def pspaceMkHom (p : ℕ) {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) :
    commutator G ⧸ derivedThirdLayer G →* Multiplicative (Pspace p h3 r) :=
  letI := derivedThirdQuotCommGroup h3
  (ModPVec.mkHom p (pRW p h3 r)).comp
    (powMonoidHom (p ^ r) : commutator G ⧸ derivedThirdLayer G →* _).rangeRestrict

theorem pspaceMkHom_eq_one (p : ℕ) {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ)
    (x : commutator G ⧸ derivedThirdLayer G) (hx : x ^ p ^ r = 1) :
    pspaceMkHom p h3 r x = 1 := by
  let := derivedThirdQuotCommGroup h3
  have h : (powMonoidHom (p ^ r) : commutator G ⧸ derivedThirdLayer G →* _).rangeRestrict x =
      1 := by
    apply Subtype.ext
    exact hx
  change ModPVec.mkHom p (pRW p h3 r)
    ((powMonoidHom (p ^ r) : commutator G ⧸ derivedThirdLayer G →* _).rangeRestrict x) = 1
  rw [h]
  exact map_one (ModPVec.mkHom p (pRW p h3 r))

theorem pairW_pow_left {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (y z : G ⧸ commutator G) (n : ℕ) : pairW h3 (y ^ n) z = pairW h3 y z ^ n := by
  let := commutatorQuotientCommGroup G
  let := derivedThirdQuotCommGroup h3
  induction n with
  | zero => rw [pow_zero, pow_zero, map_one (pairW h3), MonoidHom.one_apply]
  | succ n ih => rw [pow_succ, pow_succ, map_mul (pairW h3), MonoidHom.mul_apply, ih]

/-- `β₊(ȳ, z̄) = pʳ[y, z] mod pʳ⁺¹W`, well defined on `L × L` and `𝔽_p`-bilinear. -/
@[expose] noncomputable def betaPlus (p : ℕ) [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) :
    Lspace p G r →ₗ[ZMod p] Lspace p G r →ₗ[ZMod p] Pspace p h3 r :=
  letI := commutatorQuotientCommGroup G
  letI := derivedThirdQuotCommGroup h3
  let inner : G ⧸ commutator G → (Lspace p G r →ₗ[ZMod p] Pspace p h3 r) := fun y =>
    lspaceLift p r ((pspaceMkHom p h3 r).comp (pairW h3 y)) fun z hz => by
      have hz' : z ^ p ^ r = 1 := MonoidHom.mem_ker.mp hz
      rw [MonoidHom.comp_apply]
      apply pspaceMkHom_eq_one
      rw [← map_pow (pairW h3 y), hz', map_one]
  lspaceLift p r
    { toFun := fun y => ofAdd (inner y)
      map_one' := by
        apply toAdd.injective
        refine LinearMap.ext fun w => ?_
        obtain ⟨z, rfl⟩ := lspaceMk_surjective p r w
        change toAdd (pspaceMkHom p h3 r (pairW h3 1 z)) = 0
        rw [map_one (pairW h3), MonoidHom.one_apply, map_one, toAdd_one]
      map_mul' := fun y₁ y₂ => by
        apply toAdd.injective
        refine LinearMap.ext fun w => ?_
        obtain ⟨z, rfl⟩ := lspaceMk_surjective p r w
        change toAdd (pspaceMkHom p h3 r (pairW h3 (y₁ * y₂) z)) =
          toAdd (pspaceMkHom p h3 r (pairW h3 y₁ z)) +
            toAdd (pspaceMkHom p h3 r (pairW h3 y₂ z))
        rw [map_mul (pairW h3), MonoidHom.mul_apply, map_mul, toAdd_mul] }
    fun y hy => by
      have hy' : y ^ p ^ r = 1 := MonoidHom.mem_ker.mp hy
      apply toAdd.injective
      refine LinearMap.ext fun w => ?_
      obtain ⟨z, rfl⟩ := lspaceMk_surjective p r w
      change toAdd (pspaceMkHom p h3 r (pairW h3 y z)) = 0
      rw [pspaceMkHom_eq_one p h3 r _
        (by rw [← pairW_pow_left h3, hy', map_one (pairW h3), MonoidHom.one_apply]), toAdd_one]

theorem betaPlus_mk (p : ℕ) [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ)
    (y z : G ⧸ commutator G) :
    betaPlus p h3 r (lspaceMk p r y) (lspaceMk p r z) =
      toAdd (pspaceMkHom p h3 r (pairW h3 y z)) := rfl

theorem betaPlus_self (p : ℕ) [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) (y : Lspace p G r) :
    betaPlus p h3 r y y = 0 := by
  obtain ⟨v, rfl⟩ := lspaceMk_surjective p r y
  rw [betaPlus_mk, pairW_self, map_one, toAdd_one]

theorem betaPlus_span_eq_top (p : ℕ) [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) :
    Submodule.span (ZMod p) {w : Pspace p h3 r | ∃ u v, betaPlus p h3 r u v = w} = ⊤ := by
  let := commutatorQuotientCommGroup G
  let := derivedThirdQuotCommGroup h3
  let W := commutator G ⧸ derivedThirdLayer G
  let S : Submodule (ZMod p) (Pspace p h3 r) :=
    Submodule.span (ZMod p) {w | ∃ u v, betaPlus p h3 r u v = w}
  rw [eq_top_iff]
  intro w _
  obtain ⟨x, rfl⟩ := ModPVec.mk_surjective p (M := pRW p h3 r) w
  obtain ⟨a, rfl⟩ := (powMonoidHom (p ^ r) : W →* W).rangeRestrict_surjective x
  change toAdd (pspaceMkHom p h3 r a) ∈ S
  have ha : a ∈ Subgroup.closure {y : W | ∃ u v : G ⧸ commutator G, pairW h3 u v = y} := by
    rw [closure_pairW_eq_top h3]; trivial
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ ha
  · rintro y ⟨u, v, rfl⟩
    exact Submodule.subset_span ⟨lspaceMk p r u, lspaceMk p r v, rfl⟩
  · rw [map_one, toAdd_one]; exact S.zero_mem
  · intro b c _ _ hb hc
    rw [map_mul, toAdd_mul]; exact S.add_mem hb hc
  · intro b _ hb
    rw [map_inv, toAdd_inv]; exact S.neg_mem hb

/-! ### `E`, `δ`, `ρ` and `d` -/

/-- `E = pʳA · D` inside `A`. -/
@[expose] def ESub (p : ℕ) {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) :
    Subgroup (commutator G) :=
  letI := derivedCommGroup h3
  (powMonoidHom (p ^ r) : commutator G →* commutator G).range ⊔ derivedThirdLayer G

/-- `pE`, the image of `E` under `a ↦ aᵖ`. -/
@[expose] def pESub (p : ℕ) {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) :
    Subgroup (commutator G) :=
  letI := derivedCommGroup h3
  (ESub p h3 r).map (powMonoidHom p : commutator G →* commutator G)

/-- `D ⧸ (D ⊓ pE)`, with `D` viewed inside `A`. -/
abbrev DmodpE (p : ℕ) {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) : Type _ :=
  derivedThirdLayer G ⧸ (pESub p h3 r).subgroupOf (derivedThirdLayer G)

/-- `δ r = dim_{𝔽_p} (D ⧸ (D ⊓ pE))`. Since `D ≤ E`, the quotient is killed by `p`, so `ModPVec`
changes nothing. -/
@[expose] noncomputable def deltaI (p : ℕ) [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) : ℕ :=
  letI := derivedCommGroup h3
  Module.finrank (ZMod p) (ModPVec p (DmodpE p h3 r))

/-- `ρ(y) = dim β₊(y, L)`. -/
@[expose] noncomputable def rhoI (p : ℕ) [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) (y : Lspace p G r) : ℕ :=
  Module.finrank (ZMod p) (LinearMap.range (betaPlus p h3 r y))

/-- `d(S) = dim span β₊(S × S)`, the dimension of the image of `Λ²S`. -/
@[expose] noncomputable def dI (p : ℕ) [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ)
    (S : Submodule (ZMod p) (Lspace p G r)) : ℕ :=
  Module.finrank (ZMod p)
    (Submodule.span (ZMod p) {w | ∃ u ∈ S, ∃ v ∈ S, betaPlus p h3 r u v = w})

/-! ### Cardinalities -/

theorem card_Pspace (p : ℕ) [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) :
    Nat.card (Pspace p h3 r) = p ^ tI p h3 r := by
  let := derivedThirdQuotCommGroup h3
  exact ModPVec.card_eq_pow_finrank (pRW p h3 r)

theorem card_Lspace (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [Finite G] (r : ℕ) :
    Nat.card (Lspace p G r) = p ^ sI p G r := by
  let := commutatorQuotientCommGroup G
  exact ModPVec.card_eq_pow_finrank ((G ⧸ commutator G) ⧸ torsV p G r)

theorem card_torsW (p : ℕ) [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) :
    Nat.card (torsW p h3 r) = p ^ mI p h3 r := by
  have hW : IsPGroup p (commutator G ⧸ derivedThirdLayer G) :=
    (hP.to_subgroup (commutator G)).to_quotient (derivedThirdLayer G)
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp (hW.to_subgroup (torsW p h3 r))
  unfold mI
  rw [hn, Nat.log_pow (Fact.out : p.Prime).one_lt]

/-- First isomorphism theorem for `w ↦ w ^ pʳ` on `W`. -/
theorem card_W_eq (p : ℕ) {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) :
    Nat.card (commutator G ⧸ derivedThirdLayer G) =
      Nat.card (torsW p h3 r) * Nat.card (pRW p h3 r) := by
  let := derivedThirdQuotCommGroup h3
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (torsW p h3 r), mul_comm]
  congr 1
  exact Nat.card_congr (QuotientGroup.quotientKerEquivRange
    (powMonoidHom (p ^ r) : commutator G ⧸ derivedThirdLayer G →* _)).toEquiv

/-- Isomorphic abelian groups have equally many `n`-torsion points. -/
theorem card_ker_pow_congr {M N : Type*} [CommGroup M] [CommGroup N] (e : M ≃* N) (n : ℕ) :
    Nat.card (powMonoidHom n : M →* M).ker = Nat.card (powMonoidHom n : N →* N).ker := by
  have hf : ∀ x : M, x ^ n = 1 → e x ^ n = 1 := fun x hx => by
    rw [← map_pow, hx, map_one]
  have hg : ∀ y : N, y ^ n = 1 → e.symm y ^ n = 1 := fun y hy => by
    rw [← map_pow, hy, map_one]
  exact Nat.card_congr
    { toFun := fun x => ⟨e x, MonoidHom.mem_ker.mpr (hf x (MonoidHom.mem_ker.mp x.2))⟩
      invFun := fun y => ⟨e.symm y, MonoidHom.mem_ker.mpr (hg y (MonoidHom.mem_ker.mp y.2))⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }

/-- `|Ω| = |L|`: `L ≅ pʳV ⧸ pʳ⁺¹V`, and `|X ⧸ pX| = |X[p]|` for `X = pʳV`. -/
theorem card_Omega (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [Finite G] (r : ℕ) :
    Nat.card (OmegaSub p G r) = p ^ sI p G r := by
  let := commutatorQuotientCommGroup G
  have h1 : Nat.card (OmegaSub p G r) =
      Nat.card (powMonoidHom p : pRV p G r →* pRV p G r).ker :=
    Nat.card_congr
      { toFun := fun x => ⟨⟨x.1, (Subgroup.mem_inf.mp x.2).1⟩, MonoidHom.mem_ker.mpr
          (Subtype.ext (MonoidHom.mem_ker.mp (Subgroup.mem_inf.mp x.2).2))⟩
        invFun := fun y => ⟨y.1.1, Subgroup.mem_inf.mpr ⟨y.1.2, MonoidHom.mem_ker.mpr
          (congrArg Subtype.val (MonoidHom.mem_ker.mp y.2))⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  calc Nat.card (OmegaSub p G r)
      = Nat.card (powMonoidHom p : pRV p G r →* pRV p G r).ker := h1
    _ = Nat.card (powMonoidHom p :
          (G ⧸ commutator G) ⧸ torsV p G r →* (G ⧸ commutator G) ⧸ torsV p G r).ker :=
        (card_ker_pow_congr (QuotientGroup.quotientKerEquivRange
          (powMonoidHom (p ^ r) : G ⧸ commutator G →* G ⧸ commutator G)) p).symm
    _ = Nat.card (Lspace p G r) := (ModPVec.card_eq_card_ker p _).symm
    _ = p ^ sI p G r := card_Lspace p G r

theorem card_derivedThirdLayer {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) :
    Nat.card (derivedThirdLayer G) = p ^ 2 :=
  (Nat.card_congr (Subgroup.subgroupOfEquivOfLe thirdLayer_le_commutator).toEquiv).trans
    (elemThirdLayer_card eD)

theorem deltaI_le_two {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    (r : ℕ) : deltaI p h3 r ≤ 2 := by
  let := derivedCommGroup h3
  have key : p ^ deltaI p h3 r ≤ p ^ 2 :=
    calc p ^ deltaI p h3 r = Nat.card (ModPVec p (DmodpE p h3 r)) :=
          (ModPVec.card_eq_pow_finrank (DmodpE p h3 r)).symm
      _ ≤ Nat.card (DmodpE p h3 r) :=
          Nat.card_le_card_of_surjective _ (ModPVec.mk_surjective p (M := DmodpE p h3 r))
      _ ≤ Nat.card (derivedThirdLayer G) :=
          Nat.card_le_card_of_surjective _ QuotientGroup.mk_surjective
      _ = p ^ 2 := card_derivedThirdLayer eD
  exact (pow_le_pow_iff_right₀ (Fact.out : p.Prime).one_lt).mp key

/-- `|H| = |pʳW| · p ^ (m + s + 2)`, from `|H| = |A| · |Ω|` and `|A| = |W[pʳ]| |pʳW| |D|`. -/
theorem card_HSub {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    (r : ℕ) :
    Nat.card (HSub p G r) = Nat.card (pRW p h3 r) * p ^ (mI p h3 r + sI p G r + 2) := by
  have hA : Nat.card (commutator G) = Nat.card (pRW p h3 r) * p ^ (mI p h3 r + 2) := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (derivedThirdLayer G),
      card_W_eq p h3 r, card_torsW p hP h3 r, card_derivedThirdLayer eD]
    ring
  have hidx : (HSub p G r).index = (OmegaSub p G r).index :=
    Subgroup.index_comap_of_surjective (OmegaSub p G r) (QuotientGroup.mk'_surjective _)
  have hH := (HSub p G r).card_mul_index
  have hΩ := (OmegaSub p G r).card_mul_index
  have hG : Nat.card G = Nat.card (G ⧸ commutator G) * Nat.card (commutator G) :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup _
  have hne : (OmegaSub p G r).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hne)
  rw [← hidx, hH, hidx, hG, ← hΩ, hA, card_Omega p G r]
  ring

/-! ### Arithmetic lemmas -/

/-- `tI r ≤ mI r` for `r ≥ 1`, since `(pʳW)[p] ⊆ W[pʳ]`. At `r = 0` it can fail
(`W[1] = 1` while `W ⧸ pW` need not vanish), hence `1 ≤ r`. -/
theorem tI_le_mI {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    {r : ℕ} (hr : 1 ≤ r) : tI p h3 r ≤ mI p h3 r := by
  let := derivedThirdQuotCommGroup h3
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have hmem : ∀ x : (powMonoidHom p : pRW p h3 (k + 1) →* pRW p h3 (k + 1)).ker,
      x.1.1 ∈ torsW p h3 (k + 1) := fun x => by
    have hx : x.1.1 ^ p = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp x.2)
    apply MonoidHom.mem_ker.mpr
    rw [powMonoidHom_apply, pow_succ' p k, pow_mul, hx, one_pow]
  have key : p ^ tI p h3 (k + 1) ≤ p ^ mI p h3 (k + 1) :=
    calc p ^ tI p h3 (k + 1) = Nat.card (Pspace p h3 (k + 1)) := (card_Pspace p h3 _).symm
      _ = Nat.card (powMonoidHom p : pRW p h3 (k + 1) →* pRW p h3 (k + 1)).ker :=
          ModPVec.card_eq_card_ker p _
      _ ≤ Nat.card (torsW p h3 (k + 1)) :=
          Nat.card_le_card_of_injective (fun x => ⟨x.1.1, hmem x⟩) fun a b h => by
            have h' := congrArg Subtype.val h
            exact Subtype.ext (Subtype.ext h')
      _ = p ^ mI p h3 (k + 1) := card_torsW p hP h3 _
  exact (pow_le_pow_iff_right₀ (Fact.out : p.Prime).one_lt).mp key

/-- An alternating bilinear map on an `n`-dimensional space whose values span `P`
forces `dim P ≤ n(n-1)/2`. -/
theorem finrank_le_choose_of_alt_basis {K U P : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup P] [Module K P] {n : ℕ}
    (b : Module.Basis (Fin n) K U) (B : U →ₗ[K] U →ₗ[K] P) (hself : ∀ u, B u u = 0)
    (hspan : Submodule.span K {w | ∃ u v, B u v = w} = ⊤) :
    Module.finrank K P ≤ n * (n - 1) / 2 := by
  classical
  have hanti : ∀ u v, B u v = -B v u := fun u v => by
    have h := hself (u + v)
    rw [LinearMap.map_add₂, map_add (B u), map_add (B v), hself u, hself v, zero_add,
      add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  let T : Finset (Σ _ : Fin n, Fin n) := Finset.univ.sigma fun j => Finset.Iio j
  let f : (Σ _ : Fin n, Fin n) → P := fun x => B (b x.2) (b x.1)
  let Q : Submodule K P := Submodule.span K ((T.image f : Finset P) : Set P)
  have hT : ∀ i j : Fin n, i < j → B (b i) (b j) ∈ Q := fun i j h =>
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨⟨j, i⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Iio.mpr h⟩, rfl⟩))
  have hbasis : ∀ i j, B (b i) (b j) ∈ Q := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · exact hT i j h
    · rw [h, hself]; exact Q.zero_mem
    · rw [hanti (b i) (b j)]; exact Q.neg_mem (hT j i h)
  have hzero : B.compr₂ Q.mkQ = 0 := by
    refine b.ext fun i => b.ext fun j => ?_
    rw [LinearMap.compr₂_apply, LinearMap.zero_apply, LinearMap.zero_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact hbasis i j
  have hQ : Q = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro w ⟨u, v, rfl⟩
    have h := LinearMap.congr_fun (LinearMap.congr_fun hzero u) v
    rw [LinearMap.compr₂_apply, LinearMap.zero_apply, LinearMap.zero_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at h
    exact h
  have hcard : T.card = n * (n - 1) / 2 := by
    rw [Finset.card_sigma]
    simp only [Fin.card_Iio]
    exact (Fin.sum_univ_eq_sum_range (fun i => i) n).trans (Finset.sum_range_id n)
  calc Module.finrank K P = Module.finrank K Q := by rw [hQ, finrank_top]
    _ ≤ (T.image f).card := finrank_span_finset_le_card _
    _ ≤ T.card := Finset.card_image_le
    _ = n * (n - 1) / 2 := hcard

/-- `tI r ≤ sI r (sI r - 1) / 2`: `β₊` is alternating and its values span `P`. -/
theorem tI_le_choose (p : ℕ) [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) :
    tI p h3 r ≤ sI p G r * (sI p G r - 1) / 2 :=
  finrank_le_choose_of_alt_basis (Module.finBasis (ZMod p) (Lspace p G r)) (betaPlus p h3 r)
    (betaPlus_self p h3 r) (betaPlus_span_eq_top p h3 r)

/-- Either `P ≠ 0`, or `pʳW` is trivial (a nontrivial `p`-group has a point of order `p`). -/
theorem one_le_tI_or_pRW_bot {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) :
    1 ≤ tI p h3 r ∨ pRW p h3 r = ⊥ := by
  let := derivedThirdQuotCommGroup h3
  by_cases h0 : tI p h3 r = 0
  · right
    have hc : Nat.card (powMonoidHom p : pRW p h3 r →* pRW p h3 r).ker = 1 :=
      (ModPVec.card_eq_card_ker p (pRW p h3 r)).symm.trans
        ((card_Pspace p h3 r).trans (by rw [h0, pow_zero]))
    have hW : IsPGroup p (pRW p h3 r) :=
      ((hP.to_subgroup (commutator G)).to_quotient (derivedThirdLayer G)).to_subgroup _
    rcases hW.card_eq_or_dvd with h1 | h1
    · exact Subgroup.card_eq_one.mp h1
    · obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p h1
      have hxp : x ^ p = 1 := by
        have h := pow_orderOf_eq_one x
        rwa [hx] at h
      have hxk : x ∈ (powMonoidHom p : pRW p h3 r →* pRW p h3 r).ker :=
        MonoidHom.mem_ker.mpr hxp
      rw [Subgroup.card_eq_one.mp hc, Subgroup.mem_bot] at hxk
      rw [hxk, orderOf_one] at hx
      exact absurd hx (Fact.out : p.Prime).one_lt.ne
  · left
    omega

end AmitClass3Rank2
