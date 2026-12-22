/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.IntermContractionCore
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PGroup

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.OrderOfElement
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
# Branch 3, §27.2 (Part 1): Corank-1 Structure, Socle Decomposition, and Lifting Primitives

Internal helper module for `AmitClass3Rank2.IntermContraction`:
- Modular `ZMod (p ^ k)` division (`mulPow1Hom`, `divPModP`), socle pullback, polynomial helpers;
- Corank-1 cyclic splitting `F ≃* Multiplicative (ZMod (p^N)) × F₀`, `δ = 2` adjustment,
  and symplectic-adapted basis of `S` for `ω_C = λ_C ∘ β₊`;
- Socle decomposition (`exists_socle_part`) and `a = N - 1` box bound;
- Hensel lifting (`hensel_fibre_card`) and two-vector bilinear lifting (`two_vec_lift_fibre_card`).
-/

namespace AmitClass3Rank2

open scoped BigOperators
open MvPolynomial Multiplicative
open scoped commutatorElement

/-! ### 0. Modular `ZMod (p ^ k)` division, socle pullback, and polynomial helpers -/

section ModPowHelpers

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private lemma cast_zmod_pow_comp {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (z : ZMod (p ^ c)) :
    ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a))
      (ZMod.castHom (pow_dvd_pow p hbc) (ZMod (p ^ b)) z) =
    ZMod.castHom (pow_dvd_pow p (hab.trans hbc)) (ZMod (p ^ a)) z := by
  have hcomp := ZMod.castHom_comp (pow_dvd_pow p hab) (pow_dvd_pow p hbc)
  exact congrArg (fun f : ZMod (p ^ c) →+* ZMod (p ^ a) => f z) hcomp

private lemma cast_zmod_one {k : ℕ} (hk : 1 ≤ k) (z : ZMod (p ^ k)) :
    ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) z = (z.val : ZMod p) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val z, map_natCast]

public lemma cast_zmod_p_eq_zero_iff_dvd {k : ℕ} (hk : 1 ≤ k) (z : ZMod (p ^ k)) :
    ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) z = 0 ↔ p ∣ z.val := by
  rw [cast_zmod_one hk, ZMod.natCast_eq_zero_iff]

public lemma cast_zmod_eq_zero_iff_dvd {a b : ℕ} (hab : a ≤ b) (z : ZMod (p ^ b)) :
    ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a)) z = 0 ↔ p ^ a ∣ z.val := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ b) := ⟨pow_ne_zero b hp.ne_zero⟩
  have hc : ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a)) z = (z.val : ZMod (p ^ a)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z, map_natCast]
  rw [hc, ZMod.natCast_eq_zero_iff]

public lemma cast_zmod_pow_one {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (z : ZMod (p ^ b)) :
    ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
      (ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a)) z) =
    ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) z := by
  have hcomp := ZMod.castHom_comp (dvd_pow_self p (by omega : a ≠ 0)) (pow_dvd_pow p hab)
  exact congrArg (fun f : ZMod (p ^ b) →+* ZMod p => f z) hcomp

/-- Canonical injective embedding `ZMod p →+ ZMod (p ^ N)` (`1 ≤ N`) multiplying by
`p ^ (N - 1)`. -/
@[expose] public noncomputable def mulPow1Hom {N : ℕ} (hN : 1 ≤ N) :
    ZMod p →+ ZMod (p ^ N) where
  toFun u := ((p ^ (N - 1) * u.val : ℕ) : ZMod (p ^ N))
  map_zero' := by simp
  map_add' x y := by
    have hp : p.Prime := Fact.out
    have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.ne_zero⟩
    have hdiv := Nat.div_add_mod (x.val + y.val) p
    have hN' : p ^ N = p ^ (N - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hN]
    have h1 : p ^ (N - 1) * (x.val + y.val) =
        p ^ N * ((x.val + y.val) / p) + p ^ (N - 1) * (x + y).val := by
      calc p ^ (N - 1) * (x.val + y.val)
          = p ^ (N - 1) * (p * ((x.val + y.val) / p) + (x.val + y.val) % p) := by rw [hdiv]
        _ = (p ^ (N - 1) * p) * ((x.val + y.val) / p) + p ^ (N - 1) * ((x.val + y.val) % p) := by
            ring
        _ = p ^ N * ((x.val + y.val) / p) + p ^ (N - 1) * (x + y).val := by
            rw [hN', ZMod.val_add]
    change ((p ^ (N - 1) * (x + y).val : ℕ) : ZMod (p ^ N)) =
      ((p ^ (N - 1) * x.val : ℕ) : ZMod (p ^ N)) + ((p ^ (N - 1) * y.val : ℕ) : ZMod (p ^ N))
    symm
    rw [← Nat.cast_add, ← mul_add, h1, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      zero_add]

private lemma mulPow1Hom_injective {N : ℕ} (hN : 1 ≤ N) :
    Function.Injective (mulPow1Hom (p := p) hN) := by
  have hp : p.Prime := Fact.out
  refine (injective_iff_map_eq_zero _).mpr fun u hu => ?_
  have hdvd : p ^ N ∣ p ^ (N - 1) * u.val := (ZMod.natCast_eq_zero_iff _ _).mp hu
  have hN' : p ^ (N - 1) * p = p ^ N := by rw [← pow_succ, Nat.sub_add_cancel hN]
  have hdvd' : p ^ (N - 1) * p ∣ p ^ (N - 1) * u.val := hN'.symm ▸ hdvd
  have hdvd'' : p ∣ u.val := (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)).mp hdvd'
  exact ZMod.val_injective p (by rw [ZMod.val_zero]; exact Nat.eq_zero_of_dvd_of_lt hdvd'' u.val_lt)

private lemma mulPow1Hom_div {N : ℕ} (hN : 1 ≤ N) (z : ZMod (p ^ N))
    (hz : p ^ (N - 1) ∣ z.val) :
    mulPow1Hom (p := p) hN ((z.val / p ^ (N - 1) : ℕ) : ZMod p) = z := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.ne_zero⟩
  have hN' : p ^ N = p ^ (N - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hN]
  have hlt : z.val / p ^ (N - 1) < p := by
    have hzv : z.val < p ^ (N - 1) * p := hN' ▸ z.val_lt
    exact (Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr (by rwa [mul_comm])
  change ((p ^ (N - 1) * ((z.val / p ^ (N - 1) : ℕ) : ZMod p).val : ℕ) : ZMod (p ^ N)) = z
  rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel' hz, ZMod.natCast_zmod_val]

private lemma mulPow1Hom_cast {N : ℕ} (hN : 1 ≤ N) (w : ZMod (p ^ N)) :
    mulPow1Hom (p := p) hN (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) w) =
      ((p ^ (N - 1) : ℕ) : ZMod (p ^ N)) * w := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.ne_zero⟩
  have hcast : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) w = (w.val : ZMod p) :=
    cast_zmod_one hN w
  change ((p ^ (N - 1) * (ZMod.castHom _ (ZMod p) w).val : ℕ) : ZMod (p ^ N)) = _
  rw [hcast, ZMod.val_natCast]
  have hN' : p ^ (N - 1) * p = p ^ N := by rw [← pow_succ, Nat.sub_add_cancel hN]
  have h1 : p ^ (N - 1) * w.val = p ^ N * (w.val / p) + p ^ (N - 1) * (w.val % p) := by
    calc p ^ (N - 1) * w.val = p ^ (N - 1) * (p * (w.val / p) + w.val % p) := by
          rw [Nat.div_add_mod]
      _ = (p ^ (N - 1) * p) * (w.val / p) + p ^ (N - 1) * (w.val % p) := by ring
      _ = p ^ N * (w.val / p) + p ^ (N - 1) * (w.val % p) := by rw [hN']
  have h2 : ((p ^ (N - 1) * w.val : ℕ) : ZMod (p ^ N)) =
      ((p ^ (N - 1) * (w.val % p) : ℕ) : ZMod (p ^ N)) := by
    rw [h1, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  rw [← h2, Nat.cast_mul, ZMod.natCast_zmod_val]

public lemma mulPowHom_assoc_socle {a l N : ℕ} (hal : a + l = N) (hl : 1 ≤ l) (u : ZMod p) :
    mulPowHom (p := p) hal (mulPow1Hom (p := p) hl u) =
      mulPow1Hom (p := p) (show 1 ≤ N by omega) u := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ l) := ⟨pow_ne_zero l hp.ne_zero⟩
  have hlt : p ^ (l - 1) * u.val < p ^ l := by
    calc p ^ (l - 1) * u.val < p ^ (l - 1) * p :=
          Nat.mul_lt_mul_of_pos_left u.val_lt (pow_pos hp.pos _)
      _ = p ^ l := by rw [← pow_succ, Nat.sub_add_cancel hl]
  change ((p ^ a * ((p ^ (l - 1) * u.val : ℕ) : ZMod (p ^ l)).val : ℕ) : ZMod (p ^ N)) =
    ((p ^ (N - 1) * u.val : ℕ) : ZMod (p ^ N))
  rw [ZMod.val_natCast_of_lt hlt, ← mul_assoc, ← pow_add]
  have hexp : a + (l - 1) = N - 1 := by omega
  rw [hexp]

public lemma mulPow1Hom_cast_one {N : ℕ} (hN : 2 ≤ N) (u : ZMod p) :
    ZMod.castHom (dvd_pow_self p (n := N) (by omega)) (ZMod p)
      (mulPow1Hom (p := p) (show 1 ≤ N by omega) u) = 0 := by
  change ZMod.castHom (dvd_pow_self p (n := N) (by omega)) (ZMod p)
    ((p ^ (N - 1) * u.val : ℕ) : ZMod (p ^ N)) = 0
  rw [map_natCast, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_self, zero_pow (by omega), zero_mul]

/-- Pull back a `p`-torsion element of `ZMod (p ^ N)` (`N ≥ 1`) to `ZMod p`. -/
private noncomputable def soclePullback {N : ℕ} (z : ZMod (p ^ N)) : ZMod p :=
  ((z.val / p ^ (N - 1) : ℕ) : ZMod p)

private lemma mulPow1Hom_soclePullback {N : ℕ} (hN : 1 ≤ N) (z : ZMod (p ^ N))
    (hz : p • z = 0) :
    mulPow1Hom (p := p) hN (soclePullback (p := p) z) = z := by
  have hdvd : p ^ (N - 1) ∣ z.val := dvd_val_of_nsmul_eq_zero hN z hz
  exact mulPow1Hom_div (p := p) hN z hdvd

private lemma soclePullback_zero {N : ℕ} (hN : 1 ≤ N) :
    soclePullback (p := p) (0 : ZMod (p ^ N)) = 0 :=
  mulPow1Hom_injective (p := p) hN (by
    rw [mulPow1Hom_soclePullback hN 0 (smul_zero _), map_zero])

private lemma soclePullback_add {N : ℕ} (hN : 1 ≤ N) (z₁ z₂ : ZMod (p ^ N))
    (h₁ : p • z₁ = 0) (h₂ : p • z₂ = 0) :
    soclePullback (p := p) (z₁ + z₂) =
      soclePullback (p := p) z₁ + soclePullback (p := p) z₂ :=
  mulPow1Hom_injective (p := p) hN (by
    rw [map_add, mulPow1Hom_soclePullback hN z₁ h₁, mulPow1Hom_soclePullback hN z₂ h₂,
      mulPow1Hom_soclePullback hN (z₁ + z₂) (by rw [smul_add, h₁, h₂, add_zero])])

private lemma soclePullback_zsmul {N : ℕ} (hN : 1 ≤ N) (m : ℤ) (z : ZMod (p ^ N))
    (hz : p • z = 0) :
    soclePullback (p := p) (m • z) = (m : ZMod p) * soclePullback (p := p) z := by
  refine mulPow1Hom_injective (p := p) hN ?_
  have hmz : p • (m • z) = 0 := by rw [smul_comm, hz, smul_zero]
  rw [mulPow1Hom_soclePullback hN _ hmz]
  have hmul : (m : ZMod p) * soclePullback (p := p) z = m • soclePullback (p := p) z := by
    rw [zsmul_eq_mul]
  rw [hmul, map_zsmul, mulPow1Hom_soclePullback hN z hz]

/-- Any homomorphism `φ : M →* Multiplicative (ZMod (p ^ N))` landing in the socle
(`φ m ^ p = 1`) factors uniquely through a `ZMod p`-linear functional
`ModPVec p M →ₗ[ZMod p] ZMod p`. -/
private noncomputable def socleLinearOfHom {M : Type*} [CommGroup M] {N : ℕ} (hN : 1 ≤ N)
    (φ : M →* Multiplicative (ZMod (p ^ N))) (hφ : ∀ m, φ m ^ p = 1) :
    ModPVec p M →ₗ[ZMod p] ZMod p :=
  have hp_zero : ∀ m, p • toAdd (φ m) = 0 := fun m => by
    have h1 := congrArg toAdd (hφ m)
    simpa [toAdd_pow] using h1
  ModPVec.liftLinear
    (MonoidHom.mk' (fun m => ofAdd (soclePullback (p := p) (toAdd (φ m)))) fun m₁ m₂ => by
      apply toAdd.injective
      rw [toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd, map_mul, toAdd_mul,
        soclePullback_add hN _ _ (hp_zero m₁) (hp_zero m₂)])

private lemma socleLinearOfHom_mk {M : Type*} [CommGroup M] {N : ℕ} (hN : 1 ≤ N)
    (φ : M →* Multiplicative (ZMod (p ^ N))) (hφ : ∀ m, φ m ^ p = 1) (m : M) :
    socleLinearOfHom hN φ hφ (ModPVec.mk p m) = soclePullback (p := p) (toAdd (φ m)) := rfl

private noncomputable def socleBilinOfHom {M₁ M₂ : Type*} [CommGroup M₁] [CommGroup M₂]
    {N : ℕ} (hN : 1 ≤ N)
    (φ : M₁ →* M₂ →* Multiplicative (ZMod (p ^ N))) (hφ : ∀ a b, φ a b ^ p = 1) :
    ModPVec p M₁ →ₗ[ZMod p] ModPVec p M₂ →ₗ[ZMod p] ZMod p :=
  ModPVec.liftLinear
    (MonoidHom.mk' (fun a => ofAdd (socleLinearOfHom hN (φ a) (hφ a))) fun a₁ a₂ => by
      apply toAdd.injective
      rw [toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd]
      refine LinearMap.ext fun v => ?_
      obtain ⟨b, rfl⟩ := ModPVec.mk_surjective p (M := M₂) v
      rw [LinearMap.add_apply, socleLinearOfHom_mk, socleLinearOfHom_mk, socleLinearOfHom_mk,
        map_mul, MonoidHom.mul_apply, toAdd_mul]
      exact soclePullback_add hN _ _
        (by simpa [toAdd_pow] using congrArg toAdd (hφ a₁ b))
        (by simpa [toAdd_pow] using congrArg toAdd (hφ a₂ b)))

private lemma socleBilinOfHom_mk {M₁ M₂ : Type*} [CommGroup M₁] [CommGroup M₂]
    {N : ℕ} (hN : 1 ≤ N)
    (φ : M₁ →* M₂ →* Multiplicative (ZMod (p ^ N))) (hφ : ∀ a b, φ a b ^ p = 1)
    (a : M₁) (b : M₂) :
    socleBilinOfHom hN φ hφ (ModPVec.mk p a) (ModPVec.mk p b) =
      soclePullback (p := p) (toAdd (φ a b)) := rfl

private noncomputable def socleTrilinOfHom {M₁ M₂ M₃ : Type*}
    [CommGroup M₁] [CommGroup M₂] [CommGroup M₃] {N : ℕ} (hN : 1 ≤ N)
    (φ : M₁ →* M₂ →* M₃ →* Multiplicative (ZMod (p ^ N)))
    (hφ : ∀ a b c, φ a b c ^ p = 1) :
    ModPVec p M₁ →ₗ[ZMod p]
      ModPVec p M₂ →ₗ[ZMod p] ModPVec p M₃ →ₗ[ZMod p] ZMod p :=
  ModPVec.liftLinear
    (MonoidHom.mk' (fun a => ofAdd (socleBilinOfHom hN (φ a) (hφ a))) fun a₁ a₂ => by
      apply toAdd.injective
      rw [toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd]
      refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
      obtain ⟨b, rfl⟩ := ModPVec.mk_surjective p (M := M₂) v
      obtain ⟨c, rfl⟩ := ModPVec.mk_surjective p (M := M₃) w
      rw [LinearMap.add_apply, LinearMap.add_apply, socleBilinOfHom_mk, socleBilinOfHom_mk,
        socleBilinOfHom_mk, map_mul, MonoidHom.mul_apply, MonoidHom.mul_apply, toAdd_mul]
      exact soclePullback_add hN _ _
        (by simpa [toAdd_pow] using congrArg toAdd (hφ a₁ b c))
        (by simpa [toAdd_pow] using congrArg toAdd (hφ a₂ b c)))

private lemma socleTrilinOfHom_mk {M₁ M₂ M₃ : Type*}
    [CommGroup M₁] [CommGroup M₂] [CommGroup M₃] {N : ℕ} (hN : 1 ≤ N)
    (φ : M₁ →* M₂ →* M₃ →* Multiplicative (ZMod (p ^ N)))
    (hφ : ∀ a b c, φ a b c ^ p = 1) (a : M₁) (b : M₂) (c : M₃) :
    socleTrilinOfHom hN φ hφ (ModPVec.mk p a) (ModPVec.mk p b) (ModPVec.mk p c) =
      soclePullback (p := p) (toAdd (φ a b c)) := rfl

/-- Divide a `p`-divisible element of `ZMod (p ^ l)` (`2 ≤ l`) by `p`, returning the residue
in `ZMod p` (well-defined mod `p^2`, completely carry-free on sums of `p`-divisible terms!). -/
@[expose] public noncomputable def divPModP {l : ℕ} (hl : 2 ≤ l) (z : ZMod (p ^ l)) : ZMod p :=
  (((ZMod.castHom (pow_dvd_pow p hl) (ZMod (p ^ 2)) z).val / p : ℕ) : ZMod p)

public lemma mulPow1Hom_divPModP {l : ℕ} (hl : 2 ≤ l) (z : ZMod (p ^ l))
    (hz : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) z = 0) :
    mulPow1Hom (p := p) (show 1 ≤ 2 by norm_num) (divPModP hl z) =
      ZMod.castHom (pow_dvd_pow p hl) (ZMod (p ^ 2)) z := by
  let z2 := ZMod.castHom (pow_dvd_pow p hl) (ZMod (p ^ 2)) z
  have hz2 : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) z2 = 0 :=
    (cast_zmod_pow_one (show 1 ≤ 2 by norm_num) hl z).trans hz
  have hdvd : p ^ (2 - 1) ∣ z2.val := by
    simpa using (cast_zmod_p_eq_zero_iff_dvd (show 1 ≤ 2 by norm_num) z2).mp hz2
  simpa [divPModP, z2] using mulPow1Hom_div (p := p) (show 1 ≤ 2 by norm_num) z2 hdvd

public lemma divPModP_zero {l : ℕ} (hl : 2 ≤ l) :
    divPModP (p := p) hl 0 = 0 :=
  mulPow1Hom_injective (p := p) (show 1 ≤ 2 by norm_num) (by
    rw [mulPow1Hom_divPModP hl 0 (map_zero _), map_zero, map_zero])

public lemma divPModP_add {l : ℕ} (hl : 2 ≤ l) (z₁ z₂ : ZMod (p ^ l))
    (h₁ : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) z₁ = 0)
    (h₂ : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) z₂ = 0) :
    divPModP hl (z₁ + z₂) = divPModP hl z₁ + divPModP hl z₂ :=
  mulPow1Hom_injective (p := p) (show 1 ≤ 2 by norm_num) (by
    rw [map_add, mulPow1Hom_divPModP hl z₁ h₁, mulPow1Hom_divPModP hl z₂ h₂,
      ← map_add, mulPow1Hom_divPModP hl (z₁ + z₂) (by rw [map_add, h₁, h₂, add_zero])])

public lemma divPModP_sum {ι : Type*} {l : ℕ} (hl : 2 ≤ l) (s : Finset ι)
    (f : ι → ZMod (p ^ l))
    (hf : ∀ i ∈ s, ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (f i) = 0) :
    divPModP hl (∑ i ∈ s, f i) = ∑ i ∈ s, divPModP hl (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [divPModP_zero hl]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, divPModP_add hl]
    · rw [ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
    · exact hf a (Finset.mem_insert_self a s)
    · rw [map_sum]
      exact Finset.sum_eq_zero fun i hi => hf i (Finset.mem_insert_of_mem hi)

public lemma divPModP_mul_int {l : ℕ} (hl : 2 ≤ l) (m : ℤ) (z : ZMod (p ^ l))
    (hz : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) z = 0) :
    divPModP hl ((m : ZMod (p ^ l)) * z) = (m : ZMod p) * divPModP hl z :=
  mulPow1Hom_injective (p := p) (show 1 ≤ 2 by norm_num) (by
    have hmz : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
        ((m : ZMod (p ^ l)) * z) = 0 := by rw [map_mul, hz, mul_zero]
    rw [mulPow1Hom_divPModP hl _ hmz, map_mul, map_intCast, ← mulPow1Hom_divPModP hl z hz]
    have h1 : (m : ZMod p) * divPModP hl z = m • divPModP hl z := (zsmul_eq_mul _ _).symm
    have h2 : (m : ZMod (p ^ 2)) * mulPow1Hom (p := p) (show 1 ≤ 2 by norm_num) (divPModP hl z) =
        m • mulPow1Hom (p := p) (show 1 ≤ 2 by norm_num) (divPModP hl z) :=
      (zsmul_eq_mul _ _).symm
    rw [h1, h2, map_zsmul])

public lemma divPModP_mul_nat {l : ℕ} (hl : 2 ≤ l) (n : ℕ) (z : ZMod (p ^ l))
    (hz : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) z = 0) :
    divPModP hl ((n : ZMod (p ^ l)) * z) = (n : ZMod p) * divPModP hl z := by
  simpa using divPModP_mul_int hl (n : ℤ) z hz

public lemma divPModP_p_mul {l : ℕ} (hl : 2 ≤ l) (w : ZMod (p ^ l)) :
    divPModP hl (((p : ℕ) : ZMod (p ^ l)) * w) =
      ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) w := by
  have hpw : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
      (((p : ℕ) : ZMod (p ^ l)) * w) = 0 := by
    rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  refine mulPow1Hom_injective (p := p) (show 1 ≤ 2 by norm_num) ?_
  rw [mulPow1Hom_divPModP hl _ hpw, map_mul, map_natCast]
  have h2 := mulPow1Hom_cast (p := p) (show 1 ≤ 2 by norm_num)
    (ZMod.castHom (pow_dvd_pow p hl) (ZMod (p ^ 2)) w)
  rw [cast_zmod_pow_one (show 1 ≤ 2 by norm_num) hl w] at h2
  simpa using h2.symm

public lemma divPModP_mulPow1Hom_socle {l : ℕ} (hl : 2 ≤ l) (u : ZMod p) :
    divPModP hl (mulPow1Hom (p := p) (show 1 ≤ l by omega) u) =
      if l = 2 then u else 0 := by
  have hz : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
      (mulPow1Hom (p := p) (show 1 ≤ l by omega) u) = 0 :=
    mulPow1Hom_cast_one hl u
  refine mulPow1Hom_injective (p := p) (show 1 ≤ 2 by norm_num) ?_
  rw [mulPow1Hom_divPModP hl _ hz]
  split_ifs with h2
  · subst h2
    have hid : ∀ z : ZMod (p ^ 2),
        ZMod.castHom (pow_dvd_pow p (le_refl 2)) (ZMod (p ^ 2)) z = z := fun z => by
      have hp : p.Prime := Fact.out
      have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
      conv_lhs => rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.natCast_zmod_val]
    exact hid (mulPow1Hom (p := p) (show 1 ≤ 2 by norm_num) u)
  · rw [map_zero]
    change ZMod.castHom (pow_dvd_pow p hl) (ZMod (p ^ 2))
      ((p ^ (l - 1) * u.val : ℕ) : ZMod (p ^ l)) = 0
    rw [map_natCast, Nat.cast_mul]
    have hdvd : p ^ 2 ∣ p ^ (l - 1) := Nat.pow_dvd_pow p (by omega)
    obtain ⟨m, hm⟩ := hdvd
    rw [hm, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul]

private lemma cast_two_eq_zero_iff_divPModP {l : ℕ} (hl : 2 ≤ l) (z : ZMod (p ^ l))
    (hz : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) z = 0) :
    ZMod.castHom (pow_dvd_pow p hl) (ZMod (p ^ 2)) z = 0 ↔ divPModP hl z = 0 := by
  rw [← mulPow1Hom_divPModP hl z hz]
  exact ⟨fun h => mulPow1Hom_injective (p := p) (show 1 ≤ 2 by norm_num)
      (h.trans (map_zero _).symm),
    fun h => by rw [h, map_zero]⟩

public lemma exists_mul_p_of_cast_eq_zero {l : ℕ} (hl : 1 ≤ l) (z : ZMod (p ^ l))
    (hz : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) z = 0) :
    ∃ w : ZMod (p ^ l), z = ((p : ℕ) : ZMod (p ^ l)) * w := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ l) := ⟨pow_ne_zero l hp.ne_zero⟩
  have hdvd : p ∣ z.val := (cast_zmod_p_eq_zero_iff_dvd hl z).mp hz
  refine ⟨((z.val / p : ℕ) : ZMod (p ^ l)), ?_⟩
  rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val]

private lemma mul_p_eq_zero_iff_cast {l : ℕ} (hl : 2 ≤ l) (w : ZMod (p ^ l)) :
    ((p : ℕ) : ZMod (p ^ l)) * w = 0 ↔
      ZMod.castHom (pow_dvd_pow p (show l - 1 ≤ l by omega)) (ZMod (p ^ (l - 1))) w = 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ l) := ⟨pow_ne_zero l hp.ne_zero⟩
  rw [cast_zmod_eq_zero_iff_dvd (show l - 1 ≤ l by omega)]
  constructor
  · intro h
    refine dvd_val_of_nsmul_eq_zero (by omega) w ?_
    rwa [nsmul_eq_mul]
  · intro hdvd
    obtain ⟨m, hm⟩ := hdvd
    have h1 : p * w.val = p ^ l * m := by
      calc p * w.val = p * (p ^ (l - 1) * m) := by rw [hm]
        _ = (p * p ^ (l - 1)) * m := by ring
        _ = p ^ l * m := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [← ZMod.natCast_zmod_val w, ← Nat.cast_mul, h1, Nat.cast_mul,
      ZMod.natCast_self, zero_mul]

private lemma exists_mulPowHom_two_of_cast_two {l : ℕ} (hl : 3 ≤ l) (z : ZMod (p ^ l))
    (hz : ZMod.castHom (pow_dvd_pow p (show 2 ≤ l by omega)) (ZMod (p ^ 2)) z = 0) :
    ∃ c : ZMod (p ^ (l - 2)),
      z = mulPowHom (p := p) (show 2 + (l - 2) = l by omega) c := by
  have hdvd : p ^ 2 ∣ z.val :=
    (cast_zmod_eq_zero_iff_dvd (show 2 ≤ l by omega) z).mp hz
  exact ⟨((z.val / p ^ 2 : ℕ) : ZMod (p ^ (l - 2))),
    (mulPowHom_div (p := p) (show 2 + (l - 2) = l by omega) z hdvd).symm⟩

omit [Fact p.Prime] in
public lemma HasPolyDeg.imp_eq {K d : ℕ} {f g : (Fin K → ZMod p) → ZMod p}
    (hf : HasPolyDeg d f) (h : ∀ x, f x = g x) : HasPolyDeg d g := by
  have hfg : f = g := funext h
  rwa [← hfg]

public lemma HasPolyDeg.comp_embed {c K' M d : ℕ} (eSplit : Fin (c + K') ≃ Fin M)
    {fn : (Fin M → ZMod p) → ZMod p} (hfn : HasPolyDeg d fn) :
    HasPolyDeg d (fun x' : Fin K' → ZMod p => fn ((Fin.append 0 x') ∘ eSplit.symm)) := by
  obtain ⟨P, hPdeg, hPev⟩ := hfn
  let subs : Fin M → MvPolynomial (Fin K') (ZMod p) := fun idx =>
    if h : (eSplit.symm idx).val < c then 0
    else X ⟨(eSplit.symm idx).val - c, by omega⟩
  refine ⟨aeval subs P, ?_, fun x' => ?_⟩
  · have haeval_le : (aeval subs P).totalDegree ≤ P.totalDegree := by
      rw [aeval_def, eval₂_eq']
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
      have hm_le : m.sum (fun _ e => e) ≤ P.totalDegree :=
        Finset.le_sup (f := fun s : Fin M →₀ ℕ => s.sum fun _ e => e) hm
      rw [MvPolynomial.algebraMap_eq]
      have hprod_eq : (∏ i : Fin M, subs i ^ m i) = ∏ i ∈ m.support, subs i ^ m i :=
        (Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
          rw [Finsupp.notMem_support_iff.mp hi, pow_zero]).symm
      rw [hprod_eq]
      calc (C (P.coeff m) * ∏ i ∈ m.support, subs i ^ m i).totalDegree
          ≤ (C (P.coeff m)).totalDegree +
              (∏ i ∈ m.support, subs i ^ m i).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ = (∏ i ∈ m.support, subs i ^ m i).totalDegree := by
            rw [MvPolynomial.totalDegree_C, zero_add]
        _ ≤ ∑ i ∈ m.support, (subs i ^ m i).totalDegree :=
            MvPolynomial.totalDegree_finsetProd _ _
        _ ≤ ∑ i ∈ m.support, m i * (subs i).totalDegree :=
            Finset.sum_le_sum fun i _ => MvPolynomial.totalDegree_pow _ _
        _ ≤ ∑ i ∈ m.support, m i * 1 := Finset.sum_le_sum fun i _ => by
            apply Nat.mul_le_mul_left
            dsimp only [subs]; split_ifs
            · rw [MvPolynomial.totalDegree_zero]; exact Nat.zero_le 1
            · rw [MvPolynomial.totalDegree_X]
        _ = m.sum (fun _ e => e) := by simp [Finsupp.sum]
        _ ≤ P.totalDegree := hm_le
    exact haeval_le.trans hPdeg
  · have hcomp_eq : ∀ idx : Fin M,
        eval x' (subs idx) = ((Fin.append (0 : Fin c → ZMod p) x') ∘ eSplit.symm) idx := by
      intro idx
      dsimp only [subs, Function.comp_apply]
      split_ifs with hlt
      · rw [map_zero]
        have hc' : eSplit.symm idx = Fin.castAdd K' ⟨(eSplit.symm idx).val, hlt⟩ := by
          ext; rfl
        rw [hc', Fin.append_left]; rfl
      · rw [eval_X]
        have hc' : eSplit.symm idx = Fin.natAdd c ⟨(eSplit.symm idx).val - c, by omega⟩ := by
          ext; simp; omega
        exact (Fin.append_right (0 : Fin c → ZMod p) x'
          ⟨(eSplit.symm idx).val - c, by omega⟩).symm.trans
          (congrArg (Fin.append 0 x') hc'.symm)
    change eval x' (aeval subs P) = fn ((Fin.append 0 x') ∘ eSplit.symm)
    rw [← hPev ((Fin.append 0 x') ∘ eSplit.symm), aeval_def, MvPolynomial.hom_eval₂]
    have hcomp_id : (eval x').comp (algebraMap (ZMod p) (MvPolynomial (Fin K') (ZMod p))) =
        RingHom.id (ZMod p) := RingHom.ext fun c => by simp
    have hfun : (fun idx => eval x' (subs idx)) = (Fin.append 0 x') ∘ eSplit.symm :=
      funext hcomp_eq
    rw [hcomp_id, hfun]; rfl

public theorem hasPolyDeg_bilin_affine' {K : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (B : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (u₀ v₀ : V)
    (Lu Lv : (Fin K → ZMod p) →ₗ[ZMod p] V) :
    HasPolyDeg 2 fun x => B (u₀ + Lu x) (v₀ + Lv x) := by
  have hfun : (fun x => B (u₀ + Lu x) (v₀ + Lv x)) = fun x =>
      (B u₀ v₀ + B u₀ (Lv x)) + (B (Lu x) v₀ + B (Lu x) (Lv x)) := funext fun x => by
    simp [map_add]; ring
  rw [hfun]
  let B' : (Fin K → ZMod p) →ₗ[ZMod p] (Fin K → ZMod p) →ₗ[ZMod p] ZMod p :=
    LinearMap.mk₂ (ZMod p) (fun x₁ x₂ => B (Lu x₁) (Lv x₂))
      (fun a b c => by simp) (fun c a b => by simp)
      (fun a b c => by simp) (fun c a b => by simp)
  exact ((((HasPolyDeg.const (B u₀ v₀)).mono (Nat.zero_le 2)).add
    ((HasPolyDeg.linear ((B u₀).comp Lv)).mono (by norm_num)))).add
    (((HasPolyDeg.linear ((B.flip v₀).comp Lu)).mono (by norm_num)).add (HasPolyDeg.bilin B'))

private theorem hasPolyDeg_trilin_affine' {K : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (T : V →ₗ[ZMod p] V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (u₀ v₀ w₀ : V)
    (Lu Lv Lw : (Fin K → ZMod p) →ₗ[ZMod p] V) :
    HasPolyDeg 3 fun x => T (u₀ + Lu x) (v₀ + Lv x) (w₀ + Lw x) := by
  have hfun : (fun x => T (u₀ + Lu x) (v₀ + Lv x) (w₀ + Lw x)) = fun x =>
      T u₀ (v₀ + Lv x) (w₀ + Lw x) +
      (T (Lu x) v₀ (w₀ + Lw x) + (T (Lu x) (Lv x) w₀ + T (Lu x) (Lv x) (Lw x))) :=
    funext fun x => by
      simp only [map_add, LinearMap.add_apply]; ring
  rw [hfun]
  have h1 : HasPolyDeg 3 fun x => T u₀ (v₀ + Lv x) (w₀ + Lw x) :=
    (hasPolyDeg_bilin_affine' (T u₀) v₀ w₀ Lv Lw).mono (by norm_num)
  have h2 : HasPolyDeg 3 fun x => T (Lu x) v₀ (w₀ + Lw x) := by
    let B₂ : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p :=
      LinearMap.mk₂ (ZMod p) (fun u w => T u v₀ w)
        (fun a b c => by simp) (fun c a b => by simp)
        (fun a b c => by simp) (fun c a b => by simp)
    simpa [B₂] using (hasPolyDeg_bilin_affine' B₂ 0 w₀ Lu Lw).mono (by norm_num)
  have h3 : HasPolyDeg 3 fun x => T (Lu x) (Lv x) w₀ := by
    let B₃ : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p :=
      LinearMap.mk₂ (ZMod p) (fun u v => T u v w₀)
        (fun a b c => by simp) (fun c a b => by simp)
        (fun a b c => by simp) (fun c a b => by simp)
    simpa [B₃] using (hasPolyDeg_bilin_affine' B₃ 0 0 Lu Lv).mono (by norm_num)
  have h4 : HasPolyDeg 3 fun x => T (Lu x) (Lv x) (Lw x) := by
    let T' : (Fin K → ZMod p) →ₗ[ZMod p] (Fin K → ZMod p) →ₗ[ZMod p]
        (Fin K → ZMod p) →ₗ[ZMod p] ZMod p :=
      LinearMap.mk₂ (ZMod p) (fun x₁ x₂ => (T (Lu x₁) (Lv x₂)).comp Lw)
        (fun a b c => by ext z; simp) (fun c a b => by ext z; simp)
        (fun a b c => by ext z; simp) (fun c a b => by ext z; simp)
    exact HasPolyDeg.trilin T'
  exact h1.add (h2.add (h3.add h4))

end ModPowHelpers

/-! ### 1. Corank-1 structure, cyclic splitting, `δ = 2` adjustment, and symplectic basis -/

section CorankStructure

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

omit [Fact p.Prime] in
public lemma lspaceMk_pow (r : ℕ) (v : G ⧸ commutator G) (n : ℕ) :
    letI := commutatorQuotientCommGroup G
    lspaceMk p r (v ^ n) = n • lspaceMk p r v := by
  let := commutatorQuotientCommGroup G
  change ModPVec.mk p (QuotientGroup.mk' (torsV p G r) (v ^ n)) = _
  rw [map_pow, ModPVec.mk_pow]; rfl

omit [Fact p.Prime] in
public lemma lspaceMk_finset_prod {ι : Type*} (r : ℕ) (s : Finset ι)
    (g : ι → G ⧸ commutator G) :
    letI := commutatorQuotientCommGroup G
    lspaceMk p r (∏ j ∈ s, g j) = ∑ j ∈ s, lspaceMk p r (g j) := by
  classical
  let := commutatorQuotientCommGroup G
  induction s using Finset.induction_on with
  | empty =>
    change ModPVec.mk p (QuotientGroup.mk' (torsV p G r) 1) = 0
    rw [map_one, ModPVec.mk_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ← ih]
    change ModPVec.mk p (QuotientGroup.mk' (torsV p G r) (g a * ∏ j ∈ s, g j)) = _
    rw [map_mul, ModPVec.mk_mul]; rfl

public lemma betaPlus_antisymm (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (r : ℕ) (u v : Lspace p G r) :
    betaPlus p h3 r v u = - betaPlus p h3 r u v := by
  have h := betaPlus_self p h3 r (u + v)
  rw [map_add (betaPlus p h3 r), LinearMap.add_apply, map_add, map_add, betaPlus_self,
    betaPlus_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Any nonzero functional `lamC : P →ₗ ZMod p` killing `range (betaPlus ȳ)` is nonzero
on `β₊(S × S)` whenever `IsCompl (ZMod p ∙ ȳ) S` (Lemma 4.1(1)). -/
public theorem corank_nonzero_on_S
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ)
    {yL : Lspace p G r} {S : Submodule (ZMod p) (Lspace p G r)}
    (hS : IsCompl (ZMod p ∙ yL) S)
    (lamC : Pspace p h3 r →ₗ[ZMod p] ZMod p) (hlamC_ne : lamC ≠ 0)
    (hlamC_ker : ∀ z, lamC (betaPlus p h3 r yL z) = 0) :
    ∃ u ∈ S, ∃ v ∈ S, lamC (betaPlus p h3 r u v) ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hlamC_ne
  have hzero : ∀ a b : Lspace p G r, lamC (betaPlus p h3 r a b) = 0 := fun a b => by
    have ha : a ∈ (ZMod p ∙ yL) ⊔ S := by rw [hS.sup_eq_top]; trivial
    have hb : b ∈ (ZMod p ∙ yL) ⊔ S := by rw [hS.sup_eq_top]; trivial
    obtain ⟨a₁, ha₁, s₁, hs₁, rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨b₁, hb₁, s₂, hs₂, rfl⟩ := Submodule.mem_sup.mp hb
    obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp ha₁
    obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hb₁
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      betaPlus_self, map_zero, mul_zero, hlamC_ker, zero_add, add_zero, hall s₁ hs₁ s₂ hs₂]
    rw [betaPlus_antisymm h3 r yL s₁, map_neg, hlamC_ker, neg_zero, mul_zero]
  ext w
  have hw : w ∈ Submodule.span (ZMod p) {z | ∃ a b, betaPlus p h3 r a b = z} := by
    rw [betaPlus_span_eq_top p h3 r]; trivial
  have hle : Submodule.span (ZMod p) {z | ∃ a b, betaPlus p h3 r a b = z} ≤
      LinearMap.ker lamC := by
    rw [Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    exact hzero a b
  exact LinearMap.mem_ker.mp (hle hw)

/-- Any two nonzero functionals on `P` killing `range (betaPlus ȳ)` when `ρ + 1 = t` are
nonzero scalar multiples of each other. -/
public theorem corank_lamC_proportional [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) {yL : Lspace p G r}
    (hρ : rhoI p h3 r yL + 1 = tI p h3 r)
    (lam₁ lam₂ : Pspace p h3 r →ₗ[ZMod p] ZMod p)
    (h₁_ne : lam₁ ≠ 0) (h₁_ker : ∀ z, lam₁ (betaPlus p h3 r yL z) = 0)
    (h₂_ne : lam₂ ≠ 0) (h₂_ker : ∀ z, lam₂ (betaPlus p h3 r yL z) = 0) :
    ∃ c : ZMod p, c ≠ 0 ∧ lam₂ = c • lam₁ := by
  let R := LinearMap.range (betaPlus p h3 r yL)
  have hker_eq : ∀ lam : Pspace p h3 r →ₗ[ZMod p] ZMod p,
      lam ≠ 0 → (∀ z, lam (betaPlus p h3 r yL z) = 0) → LinearMap.ker lam = R := by
    intro lam hne hker
    have hle : R ≤ LinearMap.ker lam := by
      rintro _ ⟨z, rfl⟩; exact LinearMap.mem_ker.mpr (hker z)
    have hr_ne : LinearMap.range lam ≠ ⊥ := by
      intro hbot; apply hne; ext x
      have hx : lam x ∈ LinearMap.range lam := ⟨x, rfl⟩
      rw [hbot, Submodule.mem_bot] at hx; exact hx
    have hrank_r : Module.finrank (ZMod p) (LinearMap.range lam) = 1 := by
      have hle1 : Module.finrank (ZMod p) (LinearMap.range lam) ≤ 1 := by
        simpa using Submodule.finrank_le (LinearMap.range lam)
      have hpos : 0 < Module.finrank (ZMod p) (LinearMap.range lam) := by
        by_contra h0; push Not at h0
        exact hr_ne (Submodule.finrank_eq_zero.mp (by omega))
      omega
    have hnull := LinearMap.finrank_range_add_finrank_ker lam
    have hdimK : Module.finrank (ZMod p) (LinearMap.ker lam) = rhoI p h3 r yL := by
      have ht : Module.finrank (ZMod p) (Pspace p h3 r) = tI p h3 r := rfl
      omega
    exact (Submodule.eq_of_le_of_finrank_eq hle hdimK.symm).symm
  have hker₁ : LinearMap.ker lam₁ = R := hker_eq lam₁ h₁_ne h₁_ker
  have hker₂ : LinearMap.ker lam₂ = R := hker_eq lam₂ h₂_ne h₂_ker
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, lam₁ v₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact h₁_ne (LinearMap.ext hall)
  have hv₀2 : lam₂ v₀ ≠ 0 := by
    intro h0
    have hm : v₀ ∈ LinearMap.ker lam₁ := by
      rw [hker₁, ← hker₂]; exact LinearMap.mem_ker.mpr h0
    exact hv₀ (LinearMap.mem_ker.mp hm)
  let c : ZMod p := lam₂ v₀ * (lam₁ v₀)⁻¹
  refine ⟨c, mul_ne_zero hv₀2 (inv_ne_zero hv₀), LinearMap.ext fun w => ?_⟩
  have hw : w - (lam₁ w * (lam₁ v₀)⁻¹) • v₀ ∈ LinearMap.ker lam₁ := by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv₀,
      mul_one, sub_self]
  rw [hker₁, ← hker₂, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul] at hw
  have h2 := sub_eq_zero.mp hw
  rw [h2, LinearMap.smul_apply, smul_eq_mul]
  dsimp only [c]; ring

/-- Burnside's criterion for cyclicity of a finite abelian `p`-group: if
`finrank (ModPVec p Q) ≤ 1`, then `Q` is cyclic! (Zero structure theorem needed.) -/
private theorem isCyclic_of_finrank_modPVec_le_one {Q : Type*} [CommGroup Q] [Finite Q]
    (hQ : IsPGroup p Q) (hdim : Module.finrank (ZMod p) (ModPVec p Q) ≤ 1) :
    IsCyclic Q := by
  have hp : p.Prime := Fact.out
  have hex : ∃ q : Q, ∀ v : ModPVec p Q, ∃ c : ZMod p, c • ModPVec.mk p q = v := by
    by_cases h0 : Module.finrank (ZMod p) (ModPVec p Q) = 0
    · refine ⟨1, fun v => ⟨0, ?_⟩⟩
      rw [zero_smul]
      exact (Module.finrank_zero_iff.mp h0).elim v 0 |>.symm
    · have h1 : Module.finrank (ZMod p) (ModPVec p Q) = 1 := by omega
      let b := (Module.finBasis (ZMod p) (ModPVec p Q)).reindex (finCongr h1)
      obtain ⟨q, hq⟩ := ModPVec.mk_surjective p (M := Q) (b 0)
      refine ⟨q, fun v => ⟨b.repr v 0, ?_⟩⟩
      have hsum := b.sum_repr v
      rw [Fin.sum_univ_one] at hsum
      rwa [hq]
  obtain ⟨q, hq⟩ := hex
  let H := Subgroup.zpowers q
  have htop : H = ⊤ := by
    by_contra hne
    let Q' := Q ⧸ H
    have hQ'_pg : IsPGroup p Q' := hQ.to_quotient H
    have hQ'_ne1 : Nat.card Q' ≠ 1 := by
      intro h1; apply hne
      have hsub : Subsingleton Q' := (Nat.card_eq_one_iff_exists.mp h1).elim fun a ha =>
        ⟨fun x y => (ha x).trans (ha y).symm⟩
      rw [eq_top_iff]; intro x _
      exact (QuotientGroup.eq_one_iff x).mp (Subsingleton.elim _ _)
    have hp_dvd : p ∣ Nat.card Q' := by
      rcases hQ'_pg.card_eq_or_dvd with h1 | h2
      · exact absurd h1 hQ'_ne1
      · exact h2
    obtain ⟨q₀, hq₀⟩ := exists_prime_orderOf_dvd_card' p hp_dvd
    have hcard_mod : 1 < Nat.card (ModPVec p Q') := by
      rw [ModPVec.card_eq_card_ker p Q']
      have hqp : q₀ ^ p = 1 :=
        (congrArg (fun k : ℕ => q₀ ^ k) hq₀.symm).trans (pow_orderOf_eq_one q₀)
      have hmem : q₀ ∈ (powMonoidHom p : Q' →* Q').ker :=
        MonoidHom.mem_ker.mpr (by rw [powMonoidHom_apply]; exact hqp)
      have hq₀_ne1 : q₀ ≠ 1 := fun h => hp.ne_one (by rw [← hq₀, h, orderOf_one])
      have : Fintype (powMonoidHom p : Q' →* Q').ker := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card_iff.mpr
        ⟨⟨q₀, hmem⟩, 1, fun h => hq₀_ne1 (congrArg Subtype.val h)⟩
    obtain ⟨x, hx⟩ : ∃ x : ModPVec p Q', x ≠ 0 := by
      by_contra hall; push Not at hall
      have h1 : Nat.card (ModPVec p Q') = 1 :=
        Nat.card_eq_one_iff_exists.mpr ⟨0, fun a => hall a⟩
      omega
    obtain ⟨q', rfl⟩ := ModPVec.mk_surjective p (M := Q') x
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective H q'
    obtain ⟨c, hc⟩ := hq (ModPVec.mk p v)
    have hmod : ModPVec.mk p (v * (q ^ c.val)⁻¹) = 0 := by
      rw [ModPVec.mk_mul, ModPVec.mk_inv, ModPVec.mk_pow,
        ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val, hc, add_neg_cancel]
    obtain ⟨z, hz⟩ := (ModPVec.mk_eq_zero_iff p _).mp hmod
    apply hx
    refine (ModPVec.mk_eq_zero_iff p _).mpr ⟨QuotientGroup.mk' H z, ?_⟩
    rw [← map_pow, hz, map_mul, map_inv]
    have hqH : QuotientGroup.mk' H (q ^ c.val) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (H.pow_mem (Subgroup.mem_zpowers q) _)
    rw [hqH, inv_one, mul_one]
  exact ⟨⟨q, fun x => by
    have : x ∈ H := by rw [htop]; trivial
    exact Subgroup.mem_zpowers_iff.mp this⟩⟩

/-- **Cyclicity of `pF` at corank 1 (Lemma 4.1(2)):** when `ρ(ȳ) + 1 = t` and `¬ p ∣ u`,
the subgroup `pF ≤ F` is cyclic! -/
private theorem isCyclic_pF_of_corank [Finite G] (hP : IsPGroup p G)
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {n : ℤ} (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n)
    {u : ℤ} (hu : ¬ (p : ℤ) ∣ u) (yV : G ⧸ commutator G)
    (hρ : rhoI p h3 r (lspaceMk p r yV) + 1 = tI p h3 r) :
    letI := ESubCommGroup p h3 r
    IsCyclic (powMonoidHom p :
      ContrF h3 eD hr hpr1_n u yV →* ContrF h3 eD hr hpr1_n u yV).range := by
  let := commutatorQuotientCommGroup G
  let := ESubCommGroup p h3 r
  let := derivedThirdQuotCommGroup h3
  have hp : p.Prime := Fact.out
  let K₀ : Subgroup (ESub p h3 r) :=
    JtildeSubE h3 eD hr u yV ⊔ DInE p h3 r ⊔ nASubE h3 eD hr hpr1_n
  let Q := ESub p h3 r ⧸ K₀
  have hE_pg : IsPGroup p (ESub p h3 r) :=
    (hP.to_subgroup (commutator G)).to_subgroup (ESub p h3 r)
  have hQ_pg : IsPGroup p Q := hE_pg.to_quotient K₀
  -- Step 1: `ModPVec p Q` is a quotient of `Pspace ⧸ range (betaPlus ȳ)`, so `finrank ≤ 1`.
  let R := LinearMap.range (betaPlus p h3 r (lspaceMk p r yV))
  let πQ : Espace p h3 r →ₗ[ZMod p] ModPVec p Q :=
    ModPVec.liftLinear ((ModPVec.mkHom p Q).comp (QuotientGroup.mk' K₀))
  have hπQ_surj : Function.Surjective πQ := fun w => by
    obtain ⟨q, rfl⟩ := ModPVec.mk_surjective p (M := Q) w
    obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective K₀ q
    exact ⟨espaceMk p h3 r e, rfl⟩
  have hker_le : (R.comap (EspaceToPspace p h3 r)) ≤ LinearMap.ker πQ := by
    intro x hx
    rw [Submodule.mem_comap] at hx
    obtain ⟨zL, hzL⟩ := hx
    obtain ⟨z, rfl⟩ := lspaceMk_surjective p r zL
    have hu_ne : (u : ZMod p) ≠ 0 := by
      intro h0; exact hu ((ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp h0)
    let c : ZMod p := (u : ZMod p)⁻¹
    let eJ : ESub p h3 r := pairPowE p h3 eD hr yV (z ^ c.val) ^ u
    have heJ_mem : eJ ∈ JtildeSubE h3 eD hr u yV := ⟨z ^ c.val, rfl⟩
    have heJ_P : EspaceToPspace p h3 r (espaceMk p h3 r eJ) =
        betaPlus p h3 r (lspaceMk p r yV) (lspaceMk p r z) := by
      have h1 : EspaceToPspace p h3 r (espaceMk p h3 r eJ) =
          (u : ZMod p) • EspaceToPspace p h3 r
            (espaceMk p h3 r (pairPowE p h3 eD hr yV (z ^ c.val))) := by
        change EspaceToPspace p h3 r (ModPVec.mk p (_ ^ u)) = _
        rw [ModPVec.mk_zpow, map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod p)]
        rfl
      rw [h1, EspaceToPspace_pairPowE h3 eD hr, lspaceMk_pow r]
      have hcs : c.val • lspaceMk p r z = c • lspaceMk p r z := by
        rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
      rw [hcs, map_smul, smul_smul, mul_inv_cancel₀ hu_ne, one_smul]
    have hdiff_ker : x - espaceMk p h3 r eJ ∈ LinearMap.ker (EspaceToPspace p h3 r) := by
      rw [LinearMap.mem_ker, map_sub, heJ_P, hzL, sub_self]
    obtain ⟨d, hd⟩ := (mem_ker_EspaceToPspace_iff p h3 r _).mp hdiff_ker
    have hx_eq : x = espaceMk p h3 r (d.1 * eJ) := by
      have : espaceMk p h3 r d.1 + espaceMk p h3 r eJ = espaceMk p h3 r (d.1 * eJ) :=
        (ModPVec.mk_mul p d.1 eJ).symm
      rw [← this, hd, sub_add_cancel]
    rw [LinearMap.mem_ker, hx_eq]
    have hπ_mk : πQ (espaceMk p h3 r (d.1 * eJ)) =
        ModPVec.mk p (QuotientGroup.mk' K₀ (d.1 * eJ)) := rfl
    rw [hπ_mk]
    have hmem : d.1 * eJ ∈ K₀ :=
      K₀.mul_mem (Subgroup.mem_sup_left (Subgroup.mem_sup_right d.2))
        (Subgroup.mem_sup_left (Subgroup.mem_sup_left heJ_mem))
    have hq1 : QuotientGroup.mk' K₀ (d.1 * eJ) = 1 :=
      (QuotientGroup.eq_one_iff (d.1 * eJ)).mpr hmem
    rw [hq1, ModPVec.mk_one]
  have hdim_Q : Module.finrank (ZMod p) (ModPVec p Q) ≤ 1 := by
    have hsurj : LinearMap.range πQ = ⊤ := LinearMap.range_eq_top.mpr hπQ_surj
    have hnull := LinearMap.finrank_range_add_finrank_ker πQ
    rw [hsurj, finrank_top] at hnull
    have hle_ker : Module.finrank (ZMod p) (R.comap (EspaceToPspace p h3 r)) ≤
        Module.finrank (ZMod p) (LinearMap.ker πQ) := Submodule.finrank_mono hker_le
    -- `finrank (Espace) - finrank (R.comap EspaceToPspace) = finrank Pspace - finrank R = 1`.
    let qR := (Submodule.mkQ R).comp (EspaceToPspace p h3 r)
    have hqR_surj : Function.Surjective qR :=
      (Submodule.mkQ_surjective R).comp (EspaceToPspace_surjective p h3 r)
    have hqR_ker : LinearMap.ker qR = R.comap (EspaceToPspace p h3 r) := by
      ext v; simp [qR, Submodule.mkQ_apply]
    have hnull2 := LinearMap.finrank_range_add_finrank_ker qR
    rw [LinearMap.range_eq_top.mpr hqR_surj, finrank_top, hqR_ker] at hnull2
    have hquot : Module.finrank (ZMod p) (Pspace p h3 r ⧸ R) = 1 := by
      have hadd := Submodule.finrank_quotient_add_finrank R
      have hP_dim : Module.finrank (ZMod p) (Pspace p h3 r) = tI p h3 r := rfl
      have hR_dim : Module.finrank (ZMod p) R = rhoI p h3 r (lspaceMk p r yV) := rfl
      omega
    omega
  have hQ_cyc : IsCyclic Q := isCyclic_of_finrank_modPVec_le_one hQ_pg hdim_Q
  -- Step 2: `pF` is a homomorphic image of `Q`.
  let F := ContrF h3 eD hr hpr1_n u yV
  let pF := (powMonoidHom p : F →* F).range
  let ψ : ESub p h3 r →* pF :=
    MonoidHom.mk' (fun e => ⟨contrMk h3 eD hr hpr1_n u yV e ^ p, contrMk _ _ _ _ _ _ e, rfl⟩)
      fun e₁ e₂ => Subtype.ext (by
        change contrMk h3 eD hr hpr1_n u yV (e₁ * e₂) ^ p =
          contrMk h3 eD hr hpr1_n u yV e₁ ^ p * contrMk h3 eD hr hpr1_n u yV e₂ ^ p
        rw [map_mul, mul_pow])
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨_, ⟨x, rfl⟩⟩
    obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective _ x
    exact ⟨e, rfl⟩
  have hK₀_ker : K₀ ≤ ψ.ker := by
    intro e he
    rw [MonoidHom.mem_ker]
    refine Subtype.ext ?_
    change contrMk h3 eD hr hpr1_n u yV e ^ p = 1
    rw [← map_pow]
    refine (QuotientGroup.eq_one_iff _).mpr ?_
    have hpow : e ^ p ∈ contrKer h3 eD hr hpr1_n u yV := by
      obtain ⟨jd, hjd, a, ha, rfl⟩ := Subgroup.mem_sup.mp he
      obtain ⟨j, hj, d, hd, rfl⟩ := Subgroup.mem_sup.mp hjd
      rw [mul_pow, mul_pow]
      have hd1 : d ^ p = 1 := congrArg Subtype.val (DInE_pow_p h3 eD r ⟨d, hd⟩)
      rw [hd1, mul_one]
      have hj_p : j ^ p ∈ pJtildeSubE h3 eD hr u yV := ⟨j, hj, rfl⟩
      have ha_p : a ^ p ∈ nASubE h3 eD hr hpr1_n := (nASubE h3 eD hr hpr1_n).pow_mem ha p
      exact (contrKer h3 eD hr hpr1_n u yV).mul_mem (Subgroup.mem_sup_right hj_p)
        (Subgroup.mem_sup_left ha_p)
    exact hpow
  let ψQ : Q →* pF := QuotientGroup.lift K₀ ψ hK₀_ker
  have hψQ_surj : Function.Surjective ψQ := fun z => by
    obtain ⟨e, rfl⟩ := hψ_surj z
    exact ⟨QuotientGroup.mk' K₀ e, rfl⟩
  exact isCyclic_of_surjective ψQ hψQ_surj

/-- **Corank-1 direct-sum splitting and `δ = 2` adjustment (Lemmas 4.1(3), 4.2 & Audit Note 6):**
When `ρ(ȳ) + 1 = t`, `¬ p ∣ u`, and `pF ≠ ⊥`, splits
`F ≃* Multiplicative (ZMod (p^N)) × F₀` with `2 ≤ N`, `F₀` elementary of order
`p^(t + δ - 1)`, `πC mod p = lamC ∘ EspaceToPspace` for a nonzero `lamC` killing
`range (betaPlus ȳ)`, AND when `deltaI = 2`, `πC (contrMk d) = 1` for EVERY
`d : DInE p h3 r`! -/
public theorem corank_split_and_adjust [Finite G] (hP : IsPGroup p G)
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {n : ℤ} (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n)
    {u : ℤ} (hu : ¬ (p : ℤ) ∣ u) (yV : G ⧸ commutator G)
    (hρ : rhoI p h3 r (lspaceMk p r yV) + 1 = tI p h3 r)
    (hpF : letI := ESubCommGroup p h3 r
      (powMonoidHom p : ContrF h3 eD hr hpr1_n u yV →* _).range ≠ ⊥) :
    letI := ESubCommGroup p h3 r
    let F := ContrF h3 eD hr hpr1_n u yV
    ∃ (N : ℕ) (hN2 : 2 ≤ N) (F₀ : Subgroup F)
      (eF : F ≃* Multiplicative (ZMod (p ^ N)) × F₀)
      (lamC : Pspace p h3 r →ₗ[ZMod p] ZMod p),
      (∀ x : F₀, x ^ p = 1) ∧
      Nat.card (powMonoidHom p : F →* F).range = p ^ (N - 1) ∧
      Nat.card F = p ^ (N + tI p h3 r + deltaI p h3 r - 1) ∧
      lamC ≠ 0 ∧ (∀ z, lamC (betaPlus p h3 r (lspaceMk p r yV) z) = 0) ∧
      (∀ x : F, ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (toAdd (eF x).1) =
        lamC (EspaceToPspace p h3 r
          ((espaceEquivContrFModP h3 eD hr hpr1_n u yV).symm (ModPVec.mk p x)))) ∧
      (deltaI p h3 r = 2 → ∀ d : DInE p h3 r,
        (eF (contrMk h3 eD hr hpr1_n u yV d.1)).1 = 1) := by
  classical
  let := commutatorQuotientCommGroup G
  let := ESubCommGroup p h3 r
  let := derivedThirdQuotCommGroup h3
  have hp : p.Prime := Fact.out
  let F := ContrF h3 eD hr hpr1_n u yV
  have hF_pg : IsPGroup p F :=
    ((hP.to_subgroup (commutator G)).to_subgroup (ESub p h3 r)).to_quotient _
  have hcyc : IsCyclic (powMonoidHom p : F →* F).range :=
    isCyclic_pF_of_corank hP h3 eD hr hpr1_n hu yV hρ
  obtain ⟨N, F₀, ⟨eF₀⟩, hN2, hF₀_pow, hpF_card, hF_card_prod⟩ :=
    exists_cyclic_compl_of_pow_p_cyclic hF_pg hcyc hpF
  have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.ne_zero⟩
  have ht1 : 1 ≤ tI p h3 r := by omega
  -- Compute `Nat.card F₀ = p ^ (t + δ - 1)` and `Nat.card F = p ^ (N + t + δ - 1)`.
  have hF_modP : Nat.card (ModPVec p F) = p ^ (tI p h3 r + deltaI p h3 r) := by
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := ModPVec p F)
    rw [Nat.card_zmod, finrank_contrF_modP h3 eD hr hpr1_n u yV] at h1
    exact h1
  have hF_card_eq : Nat.card F = p ^ (N + tI p h3 r + deltaI p h3 r - 1) := by
    have h1 : Nat.card (ModPVec p F) =
        Nat.card (F ⧸ (powMonoidHom p : F →* F).range) := Nat.card_congr Additive.toMul
    have h2 : Nat.card (F ⧸ (powMonoidHom p : F →* F).range) *
        Nat.card (powMonoidHom p : F →* F).range = Nat.card F := by
      rw [← Subgroup.index_eq_card]
      exact Subgroup.index_mul_card _
    rw [← h2, ← h1, hF_modP, hpF_card, ← pow_add]
    congr 1; omega
  -- Define `πC₀ : F →* Multiplicative (ZMod (p ^ N))` and `π0 : F →* F₀`.
  let πC₀ : F →* Multiplicative (ZMod (p ^ N)) := (MonoidHom.fst _ _).comp eF₀.toMonoidHom
  let π0 : F →* F₀ := (MonoidHom.snd _ _).comp eF₀.toMonoidHom
  -- Key property: any `x : F` with `x ^ p = 1` has `cast_p (toAdd (πC₀ x)) = 0`!
  have hcast_of_pow_p : ∀ x : F, x ^ p = 1 →
      ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (toAdd (πC₀ x)) = 0 := fun x hx => by
    have hpx : p • toAdd (πC₀ x) = 0 := by
      have h1 := congrArg (fun z => toAdd (πC₀ z)) hx
      simpa [map_pow, toAdd_pow] using h1
    have hdvd : p ^ (N - 1) ∣ (toAdd (πC₀ x)).val :=
      dvd_val_of_nsmul_eq_zero (by omega) _ hpx
    exact (cast_zmod_p_eq_zero_iff_dvd (by omega) _).mpr
      ((dvd_pow_self p (by omega)).trans hdvd)
  -- Construct `lamC : Pspace →ₗ ZMod p` from `x ↦ cast_p (toAdd (πC₀ x))`!
  let projP : ZMod (p ^ N) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
  let eqv := espaceEquivContrFModP h3 eD hr hpr1_n u yV
  let ηF : ModPVec p F →ₗ[ZMod p] ZMod p :=
    have hker : (powMonoidHom p : F →* F).range ≤
        (MonoidHom.mk' (fun x : F => ofAdd (projP (toAdd (πC₀ x)))) fun x y => by
          rw [map_mul, toAdd_mul, map_add, ofAdd_add]).ker := by
      rintro _ ⟨x, rfl⟩
      rw [MonoidHom.mem_ker, powMonoidHom_apply]
      apply toAdd.injective
      simp only [MonoidHom.mk'_apply, toAdd_ofAdd, toAdd_one, map_pow, toAdd_pow, nsmul_eq_mul,
        ZMod.natCast_self, zero_mul]
    let qφ := QuotientGroup.lift _ (MonoidHom.mk' (fun x : F => ofAdd (projP (toAdd (πC₀ x))))
      fun x y => by rw [map_mul, toAdd_mul, map_add, ofAdd_add]) hker
    { toFun := fun v => toAdd (qφ (Additive.toMul v))
      map_add' := fun u v => by
        change toAdd (qφ (Additive.toMul u * Additive.toMul v)) = _
        rw [map_mul, toAdd_mul]
      map_smul' := fun c v => by
        have hc : c • v = c.val • v := by
          rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
        rw [hc]
        have hpow : Additive.toMul (c.val • v) = Additive.toMul v ^ c.val := rfl
        change toAdd (qφ (Additive.toMul (c.val • v))) = c * toAdd (qφ (Additive.toMul v))
        rw [hpow, map_pow, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val] }
  have hηF_mk : ∀ x : F, ηF (ModPVec.mk p x) = projP (toAdd (πC₀ x)) := fun _ => rfl
  let ηE : Espace p h3 r →ₗ[ZMod p] ZMod p := ηF.comp eqv.toLinearMap
  have hηE_kerD : LinearMap.ker (EspaceToPspace p h3 r) ≤ LinearMap.ker ηE := by
    intro v hv
    obtain ⟨d, hd⟩ := (mem_ker_EspaceToPspace_iff p h3 r v).mp hv
    rw [LinearMap.mem_ker]
    change ηF (eqv v) = 0
    rw [← hd, espaceEquivContrFModP_mk, hηF_mk]
    exact hcast_of_pow_p _ (by
      rw [← map_pow]; exact congrArg _ (congrArg Subtype.val (DInE_pow_p h3 eD r d)))
  -- Descend `ηE` to `lamC : Pspace →ₗ ZMod p` via a section of `EspaceToPspace`.
  obtain ⟨U_E, hU_E⟩ := Submodule.exists_isCompl (LinearMap.ker (EspaceToPspace p h3 r))
  have hsurjP : Function.Surjective (EspaceToPspace p h3 r) := EspaceToPspace_surjective p h3 r
  choose secP hsecP using hsurjP
  let lamC : Pspace p h3 r →ₗ[ZMod p] ZMod p :=
    { toFun := fun w => ηE (secP w)
      map_add' := fun w₁ w₂ => by
        have hdiff : secP (w₁ + w₂) - (secP w₁ + secP w₂) ∈
            LinearMap.ker (EspaceToPspace p h3 r) := by
          rw [LinearMap.mem_ker, map_sub, map_add, hsecP, hsecP, hsecP, sub_self]
        have h0 := LinearMap.mem_ker.mp (hηE_kerD hdiff)
        rw [map_sub, map_add] at h0
        exact sub_eq_zero.mp h0
      map_smul' := fun c w => by
        have hdiff : secP (c • w) - c • secP w ∈ LinearMap.ker (EspaceToPspace p h3 r) := by
          rw [LinearMap.mem_ker, map_sub, map_smul, hsecP, hsecP, sub_self]
        have h0 := LinearMap.mem_ker.mp (hηE_kerD hdiff)
        rw [map_sub, map_smul] at h0
        exact sub_eq_zero.mp h0 }
  have hlamC_comp : ∀ v : Espace p h3 r, lamC (EspaceToPspace p h3 r v) = ηE v := fun v => by
    have hdiff : secP (EspaceToPspace p h3 r v) - v ∈ LinearMap.ker (EspaceToPspace p h3 r) := by
      rw [LinearMap.mem_ker, map_sub, hsecP, sub_self]
    have h0 := LinearMap.mem_ker.mp (hηE_kerD hdiff)
    rw [map_sub] at h0
    exact sub_eq_zero.mp h0
  have hlamC_F : ∀ x : F, projP (toAdd (πC₀ x)) =
      lamC (EspaceToPspace p h3 r (eqv.symm (ModPVec.mk p x))) := fun x => by
    rw [hlamC_comp]; change projP (toAdd (πC₀ x)) = ηF (eqv (eqv.symm (ModPVec.mk p x)))
    rw [eqv.apply_symm_apply, hηF_mk]
  have hlamC_ne : lamC ≠ 0 := by
    intro h0
    let x₁ : F := eF₀.symm (ofAdd 1, 1)
    have h1 := hlamC_F x₁
    rw [h0, LinearMap.zero_apply] at h1
    have hπ : πC₀ x₁ = ofAdd 1 := by
      change (eF₀ (eF₀.symm (ofAdd 1, 1))).1 = ofAdd 1
      rw [eF₀.apply_symm_apply]
    rw [hπ, toAdd_ofAdd, map_one] at h1
    exact one_ne_zero h1
  have hlamC_ker : ∀ z : Lspace p G r, lamC (betaPlus p h3 r (lspaceMk p r yV) z) = 0 := by
    intro z
    obtain ⟨v, rfl⟩ := lspaceMk_surjective p r z
    have hu_ne : (u : ZMod p) ≠ 0 := by
      intro h0; exact hu ((ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp h0)
    let c : ZMod p := (u : ZMod p)⁻¹
    let eJ : ESub p h3 r := pairPowE p h3 eD hr yV (v ^ c.val) ^ u
    have heJ_P : EspaceToPspace p h3 r (espaceMk p h3 r eJ) =
        betaPlus p h3 r (lspaceMk p r yV) (lspaceMk p r v) := by
      have h1 : EspaceToPspace p h3 r (espaceMk p h3 r eJ) =
          (u : ZMod p) • EspaceToPspace p h3 r
            (espaceMk p h3 r (pairPowE p h3 eD hr yV (v ^ c.val))) := by
        change EspaceToPspace p h3 r (ModPVec.mk p (_ ^ u)) = _
        rw [ModPVec.mk_zpow, map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod p)]; rfl
      rw [h1, EspaceToPspace_pairPowE h3 eD hr, lspaceMk_pow r]
      have hcs : c.val • lspaceMk p r v = c • lspaceMk p r v := by
        rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
      rw [hcs, map_smul, smul_smul, mul_inv_cancel₀ hu_ne, one_smul]
    rw [← heJ_P, hlamC_comp]
    change ηF (eqv (espaceMk p h3 r eJ)) = 0
    rw [espaceEquivContrFModP_mk, hηF_mk]
    refine hcast_of_pow_p _ ?_
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.mem_sup_right ⟨eJ, ⟨v ^ c.val, rfl⟩, rfl⟩)
  -- Now adjust `eF₀` when `deltaI p h3 r = 2` (Lemma 4.2 + Audit Note 6)!
  by_cases hδ2 : deltaI p h3 r = 2
  · -- When `δ = 2`, `DInE` injects into `ModPVec p F` via `d ↦ ModPVec.mk p (contrMk d)`.
    let DF : Submodule (ZMod p) (ModPVec p F) :=
      (LinearMap.ker (EspaceToPspace p h3 r)).map eqv.toLinearMap
    have hDF_dim : Module.finrank (ZMod p) DF = 2 := by
      have h1 : Module.finrank (ZMod p) DF =
          Module.finrank (ZMod p) (LinearMap.ker (EspaceToPspace p h3 r)) :=
        LinearEquiv.finrank_map_eq eqv _
      have h2 := LinearMap.finrank_range_add_finrank_ker (EspaceToPspace p h3 r)
      rw [LinearMap.range_eq_top.mpr (EspaceToPspace_surjective p h3 r), finrank_top] at h2
      have h3' := finrank_Espace h3 eD r
      have hP_dim : Module.finrank (ZMod p) (Pspace p h3 r) = tI p h3 r := rfl
      omega
    have hDF_card : Nat.card DF = p ^ 2 := by
      have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := DF)
      rwa [Nat.card_zmod, hDF_dim] at h1
    let mapD : DInE p h3 r → DF := fun d =>
      ⟨ModPVec.mk p (contrMk h3 eD hr hpr1_n u yV d.1),
        ⟨espaceMk p h3 r d.1, (mem_ker_EspaceToPspace_iff p h3 r _).mpr ⟨d, rfl⟩,
          espaceEquivContrFModP_mk h3 eD hr hpr1_n u yV d.1⟩⟩
    have hmapD_surj : Function.Surjective mapD := by
      rintro ⟨v, ⟨w, hw, rfl⟩⟩
      obtain ⟨d, hd⟩ := (mem_ker_EspaceToPspace_iff p h3 r w).mp hw
      refine ⟨d, Subtype.ext ?_⟩
      change ModPVec.mk p (contrMk h3 eD hr hpr1_n u yV d.1) = eqv w
      rw [← hd, espaceEquivContrFModP_mk]
    have hmapD_bij : Function.Bijective mapD := by
      have := Fintype.ofFinite (DInE p h3 r)
      have := Fintype.ofFinite DF
      have hfc : Fintype.card (DInE p h3 r) = Fintype.card DF := by
        simpa [Nat.card_eq_fintype_card] using (card_DInE h3 eD r).trans hDF_card.symm
      exact (Fintype.bijective_iff_surjective_and_card mapD).mpr ⟨hmapD_surj, hfc⟩
    let eD_DF : DInE p h3 r ≃ DF := Equiv.ofBijective mapD hmapD_bij
    -- Define `ψD : DF →ₗ[ZMod p] ZMod p` via `soclePullback` of `πC₀ (contrMk d)`.
    have hd_socle : ∀ d : DInE p h3 r,
        p • toAdd (πC₀ (contrMk h3 eD hr hpr1_n u yV d.1)) = 0 := fun d => by
      have hd1 : d.1 ^ p = 1 := by simpa using congrArg Subtype.val (DInE_pow_p h3 eD r d)
      have h1 : (πC₀ (contrMk h3 eD hr hpr1_n u yV d.1)) ^ p = 1 := by
        rw [← map_pow, ← map_pow, hd1, map_one, map_one]
      simpa [toAdd_pow] using congrArg toAdd h1
    let ψD_hom : DInE p h3 r →* Multiplicative (ZMod (p ^ N)) :=
      (πC₀.comp (contrMk h3 eD hr hpr1_n u yV)).comp (DInE p h3 r).subtype
    have hψD_p : ∀ d : DInE p h3 r, p • toAdd (ψD_hom d) = 0 := hd_socle
    have heD_DF_mul : ∀ d₁ d₂ : DInE p h3 r, eD_DF (d₁ * d₂) = eD_DF d₁ + eD_DF d₂ :=
      fun d₁ d₂ => Subtype.ext (by
        change ModPVec.mk p (contrMk _ _ _ _ _ _ (d₁.1 * d₂.1)) = _
        rw [map_mul, ModPVec.mk_mul]; rfl)
    let ψD_lin : DF →ₗ[ZMod p] ZMod p :=
      { toFun := fun v => soclePullback (p := p) (toAdd (ψD_hom (eD_DF.symm v)))
        map_add' := fun v₁ v₂ => by
          have hsymm : eD_DF.symm (v₁ + v₂) = eD_DF.symm v₁ * eD_DF.symm v₂ :=
            eD_DF.injective (by rw [heD_DF_mul, eD_DF.apply_symm_apply, eD_DF.apply_symm_apply,
              eD_DF.apply_symm_apply])
          rw [hsymm, map_mul, toAdd_mul, soclePullback_add (by omega) _ _
            (hψD_p _) (hψD_p _)]
        map_smul' := fun c v => by
          have hsymm : eD_DF.symm (c • v) = eD_DF.symm v ^ c.val :=
            eD_DF.injective (by
              rw [eD_DF.apply_symm_apply]
              have hpow : ∀ k : ℕ, eD_DF (eD_DF.symm v ^ k) = k • v := fun k => by
                induction k with
                | zero =>
                  rw [pow_zero, zero_smul]
                  exact Subtype.ext (by
                    change ModPVec.mk p (contrMk _ _ _ _ _ _ 1) = 0
                    rw [map_one, ModPVec.mk_one])
                | succ k ih =>
                  rw [pow_succ, heD_DF_mul, ih, eD_DF.apply_symm_apply, succ_nsmul]
              rw [hpow, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val])
          change soclePullback (p := p) (toAdd (ψD_hom (eD_DF.symm (c • v)))) =
            c * soclePullback (p := p) (toAdd (ψD_hom (eD_DF.symm v)))
          rw [hsymm, map_pow, toAdd_pow]
          have hzs : c.val • toAdd (ψD_hom (eD_DF.symm v)) =
              (c.val : ℤ) • toAdd (ψD_hom (eD_DF.symm v)) := (natCast_zsmul _ _).symm
          rw [hzs, soclePullback_zsmul (by omega) _ _ (hψD_p _),
            Int.cast_natCast, ZMod.natCast_zmod_val] }
    obtain ⟨WF, hWF⟩ := Submodule.exists_isCompl DF
    let ψF_lin : ModPVec p F →ₗ[ZMod p] ZMod p :=
      ψD_lin.comp (Submodule.projectionOnto DF WF hWF)
    let ψF : F →* Multiplicative (ZMod (p ^ N)) :=
      MonoidHom.mk' (fun x => ofAdd (mulPow1Hom (p := p) (show 1 ≤ N by omega)
          (ψF_lin (ModPVec.mk p x)))) fun x y => by
        rw [ModPVec.mk_mul, map_add, map_add, ofAdd_add]
    let πC' : F →* Multiplicative (ZMod (p ^ N)) := πC₀ * ψF⁻¹
    let Φ' : F →* Multiplicative (ZMod (p ^ N)) × F₀ := πC'.prod π0
    have hψF_cast : ∀ x : F, projP (toAdd (ψF x)) = 0 := fun x =>
      mulPow1Hom_cast_one hN2 (ψF_lin (ModPVec.mk p x))
    have hπC'_cast : ∀ x : F, projP (toAdd (πC' x)) = projP (toAdd (πC₀ x)) := fun x => by
      change projP (toAdd (πC₀ x * (ψF x)⁻¹)) = _
      rw [toAdd_mul, toAdd_inv, map_add, map_neg, hψF_cast, neg_zero, add_zero]
    have hΦ'_inj : Function.Injective Φ' := (injective_iff_map_eq_one Φ').mpr fun x hx => by
      have h1 : πC' x = 1 := congrArg Prod.fst hx
      have h2 : π0 x = 1 := congrArg Prod.snd hx
      have hcast0 : projP (toAdd (πC₀ x)) = 0 := by
        rw [← hπC'_cast, h1, toAdd_one, map_zero]
      obtain ⟨w, hw⟩ := exists_mul_p_of_cast_eq_zero (by omega) (toAdd (πC₀ x)) hcast0
      have hxp : x ∈ (powMonoidHom p : F →* F).range := by
        refine ⟨eF₀.symm (ofAdd w, 1), eF₀.injective ?_⟩
        rw [powMonoidHom_apply, map_pow, eF₀.apply_symm_apply]
        refine Prod.ext ?_ ?_
        · change (ofAdd w) ^ p = πC₀ x
          apply toAdd.injective
          rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, ← hw]
        · change (1 : F₀) ^ p = π0 x
          rw [one_pow, h2]
      have hmk0 : ModPVec.mk p x = 0 := (ModPVec.mk_eq_zero_iff p x).mpr hxp
      have hψ1 : ψF x = 1 := by
        change ofAdd (mulPow1Hom (p := p) (show 1 ≤ N by omega) (ψF_lin (ModPVec.mk p x))) = 1
        rw [hmk0, map_zero, map_zero, ofAdd_zero]
      have hπ01 : πC₀ x = 1 := by
        have : πC₀ x * (ψF x)⁻¹ = 1 := h1
        rwa [hψ1, inv_one, mul_one] at this
      apply eF₀.injective; rw [map_one]; exact Prod.ext hπ01 h2
    have hΦ'_bij : Function.Bijective Φ' := by
      have := Fintype.ofFinite F
      have := Fintype.ofFinite (Multiplicative (ZMod (p ^ N)) × F₀)
      have hcard_eq : Fintype.card F = Fintype.card (Multiplicative (ZMod (p ^ N)) × F₀) := by
        simpa [Nat.card_eq_fintype_card] using Nat.card_congr eF₀.toEquiv
      exact (Fintype.bijective_iff_injective_and_card Φ').mpr ⟨hΦ'_inj, hcard_eq⟩
    let eF' : F ≃* Multiplicative (ZMod (p ^ N)) × F₀ := MulEquiv.ofBijective Φ' hΦ'_bij
    refine ⟨N, hN2, F₀, eF', lamC, hF₀_pow, hpF_card, hF_card_eq, hlamC_ne, hlamC_ker,
      fun x => (hπC'_cast x).trans (hlamC_F x), fun _ d => ?_⟩
    change πC₀ (contrMk h3 eD hr hpr1_n u yV d.1) *
      (ψF (contrMk h3 eD hr hpr1_n u yV d.1))⁻¹ = 1
    have hψ_eq : ψF (contrMk h3 eD hr hpr1_n u yV d.1) =
        πC₀ (contrMk h3 eD hr hpr1_n u yV d.1) := by
      apply toAdd.injective
      change mulPow1Hom (p := p) (show 1 ≤ N by omega)
          (ψD_lin (Submodule.projectionOnto DF WF hWF (eD_DF d).1)) =
        toAdd (ψD_hom d)
      rw [Submodule.projectionOnto_apply_left hWF (eD_DF d)]
      change mulPow1Hom (p := p) (show 1 ≤ N by omega)
          (soclePullback (p := p) (toAdd (ψD_hom (eD_DF.symm (eD_DF d))))) =
        toAdd (ψD_hom d)
      rw [eD_DF.symm_apply_apply]
      exact mulPow1Hom_soclePullback (by omega) _ (hψD_p d)
    rw [hψ_eq, mul_inv_cancel]
  · exact ⟨N, hN2, F₀, eF₀, lamC, hF₀_pow, hpF_card, hF_card_eq, hlamC_ne, hlamC_ker,
      hlamC_F, fun h => absurd h hδ2⟩

/-- **Symplectic-adapted basis of `S` (Lemma 0.4 simplified, works uniformly at `p = 2`):**
Given an alternating bilinear form `ω : L →ₗ L →ₗ ZMod p` nonzero on `S`, produces
`2 ≤ rS ≤ dim S` and a basis `bS : Fin (dim S) → S` such that `ω (bS 0) (bS 1) = 1`,
`bS k ∈ R_S` for `k ≥ rS`, and `span {bS k | k < rS}` complements the radical `R_S` in `S`
(hence `ω` is nondegenerate on the first `rS` basis vectors). -/
public theorem exists_symplectic_adapted_basis [Finite G] {r : ℕ}
    (S : Submodule (ZMod p) (Lspace p G r)) (n : ℕ) (hdimS : Module.finrank (ZMod p) S = n)
    (ω : Lspace p G r →ₗ[ZMod p] Lspace p G r →ₗ[ZMod p] ZMod p)
    (hω_alt : ∀ u, ω u u = 0)
    (hω_ne : ∃ u ∈ S, ∃ v ∈ S, ω u v ≠ 0) :
    ∃ (rS : ℕ) (_hrS2 : 2 ≤ rS) (hrS_le : rS ≤ n) (bS : Module.Basis (Fin n) (ZMod p) S),
      (∀ h0 : 0 < n, ∀ h1 : 1 < n, ω (bS ⟨0, h0⟩).1 (bS ⟨1, h1⟩).1 = 1) ∧
      (∀ k : Fin n, rS ≤ k.val → ∀ w ∈ S, ω (bS k).1 w = 0) ∧
      (∀ c : Fin rS → ZMod p,
        (∀ w ∈ S,
          ω (∑ k : Fin rS, c k • (bS ⟨k.val, by omega⟩ : S)).1 w = 0) → c = 0) := by
  classical
  have hω_skew : ∀ u v, ω v u = - ω u v := fun u v => by
    have h := hω_alt (u + v)
    rw [map_add ω, LinearMap.add_apply, map_add, map_add, hω_alt, hω_alt,
      zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  obtain ⟨u₀, hu₀, v₀, hv₀, huv₀⟩ := hω_ne
  let s₁ : S := ⟨u₀, hu₀⟩
  let s₂ : S := (ω u₀ v₀)⁻¹ • ⟨v₀, hv₀⟩
  have h12 : ω s₁.1 s₂.1 = 1 := by
    change ω u₀ ((ω u₀ v₀)⁻¹ • v₀) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ huv₀]
  have h21 : ω s₂.1 s₁.1 = -1 := by rw [hω_skew, h12]
  let RS : Submodule (ZMod p) S :=
    { carrier := {u : S | ∀ w : S, ω u.1 w.1 = 0}
      zero_mem' := fun _ => by simp
      add_mem' := fun ha hb w => by simp [ha w, hb w]
      smul_mem' := fun c _ ha w => by simp [ha w] }
  let U₂ : Submodule (ZMod p) S := Submodule.span (ZMod p) {s₁, s₂}
  let U₂p : Submodule (ZMod p) S :=
    { carrier := {u : S | ω s₁.1 u.1 = 0 ∧ ω s₂.1 u.1 = 0}
      zero_mem' := ⟨by simp, by simp⟩
      add_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ => ⟨by simp [ha1, hb1], by simp [ha2, hb2]⟩
      smul_mem' := fun c _ ⟨ha1, ha2⟩ => ⟨by simp [ha1], by simp [ha2]⟩ }
  have hU₂_compl : IsCompl U₂ U₂p := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro u hu1 hu2
      rw [Submodule.mem_span_pair] at hu1
      obtain ⟨a, b, rfl⟩ := hu1
      have h1 : ω s₁.1 (a • s₁ + b • s₂).1 = 0 := hu2.1
      have h2 : ω s₂.1 (a • s₁ + b • s₂).1 = 0 := hu2.2
      simp only [Submodule.coe_add, SetLike.val_smul, map_add, map_smul, smul_eq_mul,
        hω_alt, h12, h21, mul_zero, zero_add, add_zero, mul_one, mul_neg] at h1 h2
      have ha0 : a = 0 := neg_eq_zero.mp h2
      rw [ha0, h1, zero_smul, zero_smul, add_zero]
    · rw [codisjoint_iff, eq_top_iff]; intro u _
      let v : S := u - (ω u.1 s₂.1) • s₁ - (ω s₁.1 u.1) • s₂
      have hv : v ∈ U₂p := by
        constructor
        · change ω s₁.1 (u.1 - (ω u.1 s₂.1) • s₁.1 - (ω s₁.1 u.1) • s₂.1) = 0
          simp only [map_sub, map_smul, smul_eq_mul, hω_alt, h12, mul_zero, sub_zero, mul_one,
            sub_self]
        · change ω s₂.1 (u.1 - (ω u.1 s₂.1) • s₁.1 - (ω s₁.1 u.1) • s₂.1) = 0
          simp only [map_sub, map_smul, smul_eq_mul, hω_alt, h21, mul_zero, sub_zero, mul_neg,
            mul_one, hω_skew s₂.1 u.1]
          ring
      have hu_eq : u = ((ω u.1 s₂.1) • s₁ + (ω s₁.1 u.1) • s₂) + v := by
        dsimp only [v]; abel
      rw [hu_eq]
      exact Submodule.add_mem_sup (Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩) hv
  have hRS_le : RS ≤ U₂p := fun u hu =>
    ⟨by rw [hω_skew, hu s₁, neg_zero], by rw [hω_skew, hu s₂, neg_zero]⟩
  let RS' : Submodule (ZMod p) U₂p := RS.comap U₂p.subtype
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl RS'
  let W : Submodule (ZMod p) S := W'.map U₂p.subtype
  have hW_le : W ≤ U₂p := by rintro _ ⟨w, _, rfl⟩; exact w.2
  -- Build a basis of `U₂` of size 2: `![s₁, s₂]`.
  let v2 : Fin 2 → U₂ := ![⟨s₁, Submodule.subset_span (by simp)⟩,
    ⟨s₂, Submodule.subset_span (by simp)⟩]
  have hv2_li : LinearIndependent (ZMod p) v2 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : c 0 • s₁ + c 1 • s₂ = 0 := by
      have h := congrArg Subtype.val hc
      simpa [Fin.sum_univ_two, v2] using h
    have h1 := congrArg (fun x : S => ω s₁.1 x.1) hc'
    have h2 := congrArg (fun x : S => ω s₂.1 x.1) hc'
    simp only [Submodule.coe_add, SetLike.val_smul, Submodule.coe_zero, map_add, map_smul,
      map_zero, smul_eq_mul, hω_alt, h12, h21, mul_zero, zero_add, add_zero, mul_one,
      mul_neg] at h1 h2
    have h0 : c 0 = 0 := neg_eq_zero.mp h2
    intro i; fin_cases i
    · exact h0
    · exact h1
  have hv2_sp : ⊤ ≤ Submodule.span (ZMod p) (Set.range v2) := by
    rintro ⟨u, hu⟩ _
    rw [Submodule.mem_span_pair] at hu
    obtain ⟨a, b, rfl⟩ := hu
    have heq : (⟨a • s₁ + b • s₂, _⟩ : U₂) = a • v2 0 + b • v2 1 :=
      Subtype.ext rfl
    rw [heq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have : Finite W' := inferInstance
  have : Finite RS' := inferInstance
  have : Module.Free (ZMod p) W' := Module.Free.of_divisionRing (ZMod p) W'
  have : Module.Free (ZMod p) RS' := Module.Free.of_divisionRing (ZMod p) RS'
  have : Module.Finite (ZMod p) W' := Module.Finite.of_finite
  have : Module.Finite (ZMod p) RS' := Module.Finite.of_finite
  let bU₂ : Module.Basis (Fin 2) (ZMod p) U₂ := Module.Basis.mk hv2_li hv2_sp
  let bW' := Module.finBasis (ZMod p) W'
  let bRS' := Module.finBasis (ZMod p) RS'
  let kW := Module.finrank (ZMod p) W'
  let kR := Module.finrank (ZMod p) RS'
  let bU₂p : Module.Basis (Fin kW ⊕ Fin kR) (ZMod p) U₂p :=
    (bW'.prod bRS').map (Submodule.prodEquivOfIsCompl W' RS' hW'.symm)
  let bAll : Module.Basis (Fin 2 ⊕ (Fin kW ⊕ Fin kR)) (ZMod p) S :=
    (bU₂.prod bU₂p).map (Submodule.prodEquivOfIsCompl U₂ U₂p hU₂_compl)
  let rS := 2 + kW
  have hsum_dim : rS + kR = n := by
    have h2 : Module.finrank (ZMod p) S = Fintype.card (Fin 2 ⊕ (Fin kW ⊕ Fin kR)) :=
      Module.finrank_eq_card_basis bAll
    simp only [Fintype.card_sum, Fintype.card_fin] at h2
    omega
  let eIdx : (Fin 2 ⊕ (Fin kW ⊕ Fin kR)) ≃ Fin n :=
    (((Equiv.sumAssoc (Fin 2) (Fin kW) (Fin kR)).symm.trans
      (finSumFinEquiv.sumCongr (Equiv.refl _))).trans finSumFinEquiv).trans
      (finCongr hsum_dim)
  let bS : Module.Basis (Fin n) (ZMod p) S := bAll.reindex eIdx
  have hbAll_inl : ∀ a : Fin 2, bAll (Sum.inl a) = (bU₂ a : S) := fun a => by
    simp [bAll, Module.Basis.map_apply, Module.Basis.prod_apply]
  have hbAll_W : ∀ b : Fin kW, bAll (Sum.inr (Sum.inl b)) = ((bW' b : U₂p) : S) := fun b => by
    simp [bAll, bU₂p, Module.Basis.map_apply, Module.Basis.prod_apply]
  have hbAll_R : ∀ j : Fin kR, bAll (Sum.inr (Sum.inr j)) = ((bRS' j : U₂p) : S) := fun j => by
    simp [bAll, bU₂p, Module.Basis.map_apply, Module.Basis.prod_apply]
  refine ⟨rS, by omega, by omega, bS, ?_, ?_, ?_⟩
  · intro h0 h1
    have hi0 : eIdx.symm ⟨0, h0⟩ = Sum.inl 0 := eIdx.injective (by
      rw [eIdx.apply_symm_apply]; ext; simp [eIdx])
    have hi1 : eIdx.symm ⟨1, h1⟩ = Sum.inl 1 := eIdx.injective (by
      rw [eIdx.apply_symm_apply]; ext; simp [eIdx])
    rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply, hi0, hi1, hbAll_inl, hbAll_inl]
    have h0' : (bU₂ 0 : S) = s₁ := by simp [bU₂, v2]
    have h1' : (bU₂ 1 : S) = s₂ := by simp [bU₂, v2]
    rw [h0', h1']; exact h12
  · intro k hk w hw
    let j : Fin kR := ⟨k.val - rS, by omega⟩
    have hik : eIdx.symm k = Sum.inr (Sum.inr j) := eIdx.injective (by
      rw [eIdx.apply_symm_apply]; ext; simp [eIdx, j]; omega)
    rw [Module.Basis.reindex_apply, hik, hbAll_R]
    exact (bRS' j).2 ⟨w, hw⟩
  · intro c hc
    let x : S := ∑ k : Fin rS, c k • bS ⟨k.val, by omega⟩
    have hx_RS : x ∈ RS := fun w => hc w.1 w.2
    have hx_eq : x = (∑ a : Fin 2, c ⟨a.val, by omega⟩ • (bU₂ a : S)) +
        (∑ b : Fin kW, c ⟨2 + b.val, by omega⟩ • ((bW' b : U₂p) : S)) := by
      dsimp only [x]
      rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun a _ => ?_
        have hia : eIdx.symm ⟨a.val, by omega⟩ = Sum.inl a := eIdx.injective (by
          rw [eIdx.apply_symm_apply]; ext; simp [eIdx])
        change c ⟨a.val, by omega⟩ • bS ⟨a.val, by omega⟩ = _
        rw [Module.Basis.reindex_apply, hia, hbAll_inl]
      · refine Finset.sum_congr rfl fun b _ => ?_
        have hib : eIdx.symm ⟨2 + b.val, by omega⟩ = Sum.inr (Sum.inl b) := eIdx.injective (by
          rw [eIdx.apply_symm_apply]; ext; simp [eIdx])
        change c ⟨2 + b.val, by omega⟩ • bS ⟨2 + b.val, by omega⟩ = _
        rw [Module.Basis.reindex_apply, hib, hbAll_W]
    let x₁ : U₂ := ∑ a : Fin 2, c ⟨a.val, by omega⟩ • bU₂ a
    let x₂ : W' := ∑ b : Fin kW, c ⟨2 + b.val, by omega⟩ • bW' b
    have hx_split : x = (x₁ : S) + ((x₂ : U₂p) : S) := by
      rw [hx_eq]; simp [x₁, x₂]
    have hx₁_zero : x₁ = 0 := by
      have h1 : (x₁ : S) ∈ U₂ := x₁.2
      have h2 : (x₁ : S) ∈ U₂p := by
        have hsub : (x₁ : S) = x - ((x₂ : U₂p) : S) := eq_sub_of_add_eq hx_split.symm
        rw [hsub]
        exact U₂p.sub_mem (hRS_le hx_RS) (x₂ : U₂p).2
      have h0 : (x₁ : S) = 0 := Submodule.disjoint_def.mp hU₂_compl.disjoint _ h1 h2
      exact Subtype.ext h0
    have hx₂_zero : x₂ = 0 := by
      have hx_val : x = ((x₂ : U₂p) : S) := by rw [hx_split, hx₁_zero]; simp
      have hmem : (x₂ : U₂p) ∈ RS' := by
        change ((x₂ : U₂p) : S) ∈ RS; rw [← hx_val]; exact hx_RS
      have h0 : (x₂ : U₂p) = 0 :=
        Submodule.disjoint_def.mp hW'.symm.disjoint _ x₂.2 hmem
      exact Subtype.ext h0
    funext k
    by_cases hk : k.val < 2
    · have h0 := congrArg (fun v => bU₂.repr v ⟨k.val, hk⟩) hx₁_zero
      have hx₁_eq : x₁ = c ⟨0, by omega⟩ • bU₂ 0 + c ⟨1, by omega⟩ • bU₂ 1 := by
        dsimp only [x₁]; rw [Fin.sum_univ_two]; rfl
      rw [hx₁_eq, map_add, map_smul, map_smul, bU₂.repr_self, bU₂.repr_self,
        Finsupp.add_apply,
        Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_apply, Finsupp.single_apply,
        map_zero, Finsupp.zero_apply] at h0
      by_cases hk0 : k.val = 0
      · have hke : k = ⟨0, by omega⟩ := Fin.ext hk0
        have h0' : (⟨k.val, hk⟩ : Fin 2) = 0 := Fin.ext hk0
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        rw [h0'] at h0
        simp only [↓reduceIte, h10, smul_eq_mul, mul_zero, add_zero, mul_one] at h0
        rw [hke]; exact h0
      · have hk1 : k.val = 1 := by omega
        have hke : k = ⟨1, by omega⟩ := Fin.ext hk1
        have h1' : (⟨k.val, hk⟩ : Fin 2) = 1 := Fin.ext hk1
        have h01 : (0 : Fin 2) ≠ 1 := by decide
        rw [h1'] at h0
        simp only [↓reduceIte, h01, smul_eq_mul, mul_zero, zero_add, mul_one] at h0
        rw [hke]; exact h0
    · have h0 := congrArg (fun v => bW'.repr v ⟨k.val - 2, by omega⟩) hx₂_zero
      simp [x₂, map_sum, map_smul, bW'.repr_self, Finsupp.single_apply] at h0
      convert h0 using 2; ext; dsimp only; omega

end CorankStructure

/-! ### 2. Socle decomposition, divisibility `a`, `a = N - 1`, `g`, `Q`, and `Σ` -/

section CorankDecomposition

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- Extract `f k = diag k / p^r` with `diag k = p^r * f k`, `0 < f k`, and `f 0 = u` from
`IsSmithForm`. -/
public lemma smith_div_pr {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q) {r : ℕ} {u : ℤ}
    (he : diag ⟨0, hq_pos⟩ = ((p ^ r : ℕ) : ℤ) * u) :
    let f : Fin q → ℤ := fun k => diag k / ((p ^ r : ℕ) : ℤ)
    (∀ k : Fin q, diag k = ((p ^ r : ℕ) : ℤ) * f k) ∧
    (∀ k : Fin q, 0 < f k) ∧ f ⟨0, hq_pos⟩ = u := by
  have hp : p.Prime := Fact.out
  have hpr_pos : (0 : ℤ) < ((p ^ r : ℕ) : ℤ) := Int.natCast_pos.mpr (pow_pos hp.pos r)
  have hpr_ne : ((p ^ r : ℕ) : ℤ) ≠ 0 := hpr_pos.ne'
  intro f
  have hf_eq : ∀ k : Fin q, diag k = ((p ^ r : ℕ) : ℤ) * f k := fun k => by
    have hd0 : diag ⟨0, hq_pos⟩ ∣ diag k := hsmith.2.1 ⟨0, hq_pos⟩ k (Nat.zero_le k.val)
    have hpr_dvd : ((p ^ r : ℕ) : ℤ) ∣ diag k := (dvd_mul_of_dvd_left (dvd_refl _) u).trans
      (he ▸ hd0)
    exact (Int.mul_ediv_cancel' hpr_dvd).symm
  have hf_pos : ∀ k : Fin q, 0 < f k := fun k => by
    have hdk := hsmith.1 k
    rw [hf_eq k] at hdk
    exact pos_of_mul_pos_right hdk hpr_pos.le
  have hf0 : f ⟨0, hq_pos⟩ = u := by
    dsimp only [f]; rw [he, Int.mul_ediv_cancel_left u hpr_ne]
  exact ⟨hf_eq, hf_pos, hf0⟩

private noncomputable def boxCV1 {r : ℕ} {y : G}
    {S : Submodule (ZMod p) (Lspace p G r)} (cov : ContractionCover p r y S)
    {mW : ℕ} (hm : 0 < mW) (lam1 : YRow cov mW hm) (i : Fin mW) : V1Space p G :=
  letI := commutatorQuotientCommGroup G
  let yV := QuotientGroup.mk' (commutator G) y
  if h : i = ⟨0, hm⟩ then ModPVec.mk p yV
  else ZMod.castHom (dvd_pow_self p (by have := cov.hM2; omega)) (ZMod p)
    (toAdd (lam1 ⟨i, h⟩)) • ModPVec.mk p yV

private noncomputable def boxLinV1 {r : ℕ} {y : G}
    {S : Submodule (ZMod p) (Lspace p G r)} (cov : ContractionCover p r y S)
    {mW : ℕ} (hm : 0 < mW) (i : Fin mW) :
    (Fin (boxDim cov mW) → ZMod p) →ₗ[ZMod p] V1Space p G :=
  letI := commutatorQuotientCommGroup G
  if h : i = ⟨0, hm⟩ then 0
  else
    (∑ a : Fin (sI p G r - 1),
      (LinearMap.proj (R := ZMod p) (φ := fun _ : Fin (boxDim cov mW) => ZMod p)
        (boxIdxEquiv cov hm (Sum.inr (⟨i, h⟩, Sum.inl a)))).smulRight
        (ModPVec.mk p (cov.eS a))) +
    (∑ c : Fin cov.s',
      (LinearMap.proj (R := ZMod p) (φ := fun _ : Fin (boxDim cov mW) => ZMod p)
        (boxIdxEquiv cov hm (Sum.inr (⟨i, h⟩, Sum.inr c)))).smulRight
        (ModPVec.mk p (cov.σ c).1))

private lemma modPVec_withFirst_boxToV [Finite G] {r : ℕ} {y : G}
    {S : Submodule (ZMod p) (Lspace p G r)} (cov : ContractionCover p r y S)
    {mW : ℕ} (hm : 0 < mW)
    (eΩ : OmegaSub p G r ≃* Multiplicative (Fin (sI p G r) → ZMod p))
    (lam1 : YRow cov mW hm) (b : BoxDomain cov mW hm) (i : Fin mW) :
    letI := commutatorQuotientCommGroup G
    ModPVec.mk p (withFirst hm (QuotientGroup.mk' (commutator G) y) (boxToV cov hm lam1 b) i) =
      boxCV1 cov hm lam1 i + boxLinV1 cov hm i (toAdd (boxModP cov hm eΩ b)) := by
  let := commutatorQuotientCommGroup G
  unfold withFirst boxCV1 boxLinV1
  split_ifs with hi
  · simp
  · rw [modPVec_boxToV cov hm eΩ lam1 b ⟨i, hi⟩, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.sum_apply]
    simp only [LinearMap.smulRight_apply, LinearMap.proj_apply, add_assoc]

private noncomputable def boxLinΩ {r : ℕ} {y : G}
    {S : Submodule (ZMod p) (Lspace p G r)} (cov : ContractionCover p r y S)
    {mW : ℕ} (hm : 0 < mW)
    (eΩ : OmegaSub p G r ≃* Multiplicative (Fin (sI p G r) → ZMod p)) :
    letI := commutatorQuotientCommGroup G
    (Fin (boxDim cov mW) → ZMod p) →ₗ[ZMod p] ModPVec p (OmegaSub p G r) :=
  letI := commutatorQuotientCommGroup G
  { toFun := fun x => ModPVec.mk p (eΩ.symm (ofAdd fun a => x (boxIdxEquiv cov hm (Sum.inl a))))
    map_add' := fun x₁ x₂ => by
      have h1 : (ofAdd fun a => (x₁ + x₂) (boxIdxEquiv cov hm (Sum.inl a))) =
          (ofAdd fun a => x₁ (boxIdxEquiv cov hm (Sum.inl a))) *
          (ofAdd fun a => x₂ (boxIdxEquiv cov hm (Sum.inl a))) := by
        rw [← ofAdd_add]; rfl
      rw [h1, map_mul, ModPVec.mk_mul]
    map_smul' := fun c x => by
      have hc : c • x = c.val • x := by
        rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
      rw [hc]
      have h1 : (ofAdd fun a => (c.val • x) (boxIdxEquiv cov hm (Sum.inl a))) =
          (ofAdd fun a => x (boxIdxEquiv cov hm (Sum.inl a))) ^ c.val := by
        apply toAdd.injective; funext a; simp [toAdd_pow]
      rw [h1, map_pow, ModPVec.mk_pow, ← Nat.cast_smul_eq_nsmul (ZMod p),
        ZMod.natCast_zmod_val]
      rfl }

private lemma boxLinΩ_boxModP [Finite G] {r : ℕ} {y : G}
    {S : Submodule (ZMod p) (Lspace p G r)} (cov : ContractionCover p r y S)
    {mW : ℕ} (hm : 0 < mW)
    (eΩ : OmegaSub p G r ≃* Multiplicative (Fin (sI p G r) → ZMod p))
    (b : BoxDomain cov mW hm) :
    letI := commutatorQuotientCommGroup G
    boxLinΩ cov hm eΩ (toAdd (boxModP cov hm eΩ b)) = ModPVec.mk p b.1 := by
  let := commutatorQuotientCommGroup G
  change ModPVec.mk p (eΩ.symm (ofAdd fun a =>
    toAdd (boxModP cov hm eΩ b) (boxIdxEquiv cov hm (Sum.inl a)))) = _
  have h1 : (ofAdd fun a => toAdd (boxModP cov hm eΩ b) (boxIdxEquiv cov hm (Sum.inl a))) =
      eΩ b.1 := by
    apply toAdd.injective; funext a
    simp [boxModP, Equiv.symm_apply_apply]
  rw [h1, eΩ.symm_apply_apply]

private lemma exists_socle_pow [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} (hq : 2 * q ≤ mW) (hq_pos : 0 < q) (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ)
    {y : G} {S : Submodule (ZMod p) (Lspace p G r)}
    (cov : ContractionCover p r y S)
    (eΩ : OmegaSub p G r ≃* Multiplicative (Fin (sI p G r) → ZMod p))
    {N : ℕ} (hN2 : 2 ≤ N)
    (πC : letI := ESubCommGroup p h3 r
      ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) (QuotientGroup.mk' (commutator G) y) →*
        Multiplicative (ZMod (p ^ N))) :
    ∃ fPow : (Fin (boxDim cov mW) → ZMod p) → ZMod p,
      HasPolyDeg 1 fPow ∧
      ∀ (b : BoxDomain cov mW (by omega)) (h : HSub p G r),
        hSubToOmega p G r h = b.1 →
        letI := ESubCommGroup p h3 r
        toAdd (πC (contrMk h3 eD hr hpr1_n (f ⟨0, hq_pos⟩)
          (QuotientGroup.mk' (commutator G) y) (powNHomH h3 eD hr hpr1_n h))) =
          mulPow1Hom (p := p) (show 1 ≤ N by omega)
            (fPow (toAdd (boxModP cov (by omega) eΩ b))) := by
  let := commutatorQuotientCommGroup G
  let := ESubCommGroup p h3 r
  have hm : 0 < mW := by omega
  let yV := QuotientGroup.mk' (commutator G) y
  let cMk := contrMk h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
  let rawPow : HSub p G r →* Multiplicative (ZMod (p ^ N)) :=
    (πC.comp cMk).comp (powNHomH h3 eD hr hpr1_n)
  have hkerPow : (hSubToOmega p G r).ker ≤ rawPow.ker := by
    intro h hh
    have ha : (h : G) ∈ commutator G :=
      (QuotientGroup.eq_one_iff (h : G)).mp (congrArg Subtype.val (MonoidHom.mem_ker.mp hh))
    rw [MonoidHom.mem_ker]
    change πC (cMk (powNHomH h3 eD hr hpr1_n h)) = 1
    have hmem : powNHomH h3 eD hr hpr1_n h ∈ contrKer h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV :=
      Subgroup.mem_sup_left ⟨⟨h.1, ha⟩, Subtype.ext (Subtype.ext rfl)⟩
    have hc1 : cMk (powNHomH h3 eD hr hpr1_n h) = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
    rw [hc1, map_one]
  let qH := QuotientGroup.quotientKerEquivOfSurjective (hSubToOmega p G r)
    (hSubToOmega_surjective p G r)
  let φPow : OmegaSub p G r →* Multiplicative (ZMod (p ^ N)) :=
    (QuotientGroup.lift _ rawPow hkerPow).comp qH.symm.toMonoidHom
  have hφPow_mk : ∀ h : HSub p G r, φPow (hSubToOmega p G r h) = rawPow h := fun h => by
    have hq' : qH.symm (hSubToOmega p G r h) = QuotientGroup.mk' (hSubToOmega p G r).ker h :=
      qH.injective (by rw [qH.apply_symm_apply]; rfl)
    change QuotientGroup.lift _ rawPow hkerPow (qH.symm (hSubToOmega p G r h)) = rawPow h
    rw [hq']; rfl
  have hφPow_p : ∀ ω : OmegaSub p G r, φPow ω ^ p = 1 := fun ω => by
    rw [← map_pow]
    have hωp : ω ^ p = 1 := Subtype.ext (MonoidHom.mem_ker.mp ω.2.2)
    rw [hωp, map_one]
  let Lpow : (Fin (boxDim cov mW) → ZMod p) →ₗ[ZMod p] ZMod p :=
    (socleLinearOfHom (by omega) φPow hφPow_p).comp (boxLinΩ cov hm eΩ)
  refine ⟨Lpow, HasPolyDeg.linear Lpow, fun b h hh => ?_⟩
  have h1 : toAdd (πC (cMk (powNHomH h3 eD hr hpr1_n h))) = toAdd (φPow b.1) := by
    rw [← hh, hφPow_mk]; rfl
  rw [h1]
  have hL : Lpow (toAdd (boxModP cov hm eΩ b)) = soclePullback (p := p) (toAdd (φPow b.1)) := by
    change socleLinearOfHom (by omega) φPow hφPow_p
      (boxLinΩ cov hm eΩ (toAdd (boxModP cov hm eΩ b))) = _
    rw [boxLinΩ_boxModP, socleLinearOfHom_mk]
  rw [hL]
  have hpt : p • toAdd (φPow b.1) = 0 := by
    have h0 := congrArg toAdd (hφPow_p b.1)
    rwa [toAdd_pow, toAdd_one] at h0
  exact (mulPow1Hom_soclePullback (by omega) _ hpt).symm

private lemma exists_socle_pair0 [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} (hq : 2 * q ≤ mW) (hq_pos : 0 < q) (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ)
    {y : G} {S : Submodule (ZMod p) (Lspace p G r)}
    (cov : ContractionCover p r y S)
    (eΩ : OmegaSub p G r ≃* Multiplicative (Fin (sI p G r) → ZMod p))
    (lam1 : YRow cov mW (by omega))
    {N : ℕ} (hN2 : 2 ≤ N)
    (πC : letI := ESubCommGroup p h3 r
      ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) (QuotientGroup.mk' (commutator G) y) →*
        Multiplicative (ZMod (p ^ N))) :
    ∃ fP0 : (Fin (boxDim cov mW) → ZMod p) → ZMod p,
      HasPolyDeg 1 fP0 ∧
      ∀ b : BoxDomain cov mW (by omega),
        letI := commutatorQuotientCommGroup G
        letI := ESubCommGroup p h3 r
        let yV := QuotientGroup.mk' (commutator G) y
        let v := withFirst (by omega) yV (boxToV cov (by omega) lam1 b)
        toAdd (πC (contrMk h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
          (pairPowE p h3 eD hr yV (v ⟨1, by omega⟩) ^ f ⟨0, hq_pos⟩))) =
          mulPow1Hom (p := p) (show 1 ≤ N by omega)
            (fP0 (toAdd (boxModP cov (by omega) eΩ b))) := by
  let := commutatorQuotientCommGroup G
  let := ESubCommGroup p h3 r
  have hm : 0 < mW := by omega
  let yV := QuotientGroup.mk' (commutator G) y
  let cMk := contrMk h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
  let φPair0 : (G ⧸ commutator G) →* Multiplicative (ZMod (p ^ N)) :=
    (πC.comp cMk).comp ((zpowGroupHom (f ⟨0, hq_pos⟩)).comp (pairPowE p h3 eD hr yV))
  have hφPair0_p : ∀ w : G ⧸ commutator G, φPair0 w ^ p = 1 := fun w => by
    change πC (cMk (pairPowE p h3 eD hr yV w ^ f ⟨0, hq_pos⟩)) ^ p = 1
    rw [← map_pow, ← map_pow]
    have hmem : (pairPowE p h3 eD hr yV w ^ f ⟨0, hq_pos⟩) ^ p ∈
        contrKer h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV :=
      Subgroup.mem_sup_right ⟨_, ⟨w, rfl⟩, rfl⟩
    have hc1 : cMk ((pairPowE p h3 eD hr yV w ^ f ⟨0, hq_pos⟩) ^ p) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hmem
    rw [hc1, map_one]
  let LP0 : V1Space p G →ₗ[ZMod p] ZMod p := socleLinearOfHom (by omega) φPair0 hφPair0_p
  refine ⟨fun x =>
      LP0 (boxCV1 cov hm lam1 ⟨1, by omega⟩ + boxLinV1 cov hm ⟨1, by omega⟩ x),
    ((HasPolyDeg.const (LP0 (boxCV1 cov hm lam1 ⟨1, by omega⟩))).mono (Nat.zero_le 1)).add
      (HasPolyDeg.linear (LP0.comp (boxLinV1 cov hm ⟨1, by omega⟩))) |>.imp_eq fun x => by
        simp [map_add],
    fun b => ?_⟩
  dsimp only
  rw [← modPVec_withFirst_boxToV cov hm eΩ lam1 b ⟨1, by omega⟩]
  change toAdd (φPair0 (withFirst hm yV (boxToV cov hm lam1 b) ⟨1, by omega⟩)) = _
  rw [socleLinearOfHom_mk]
  have hpt :
      p • toAdd (φPair0 (withFirst hm yV (boxToV cov hm lam1 b) ⟨1, by omega⟩)) = 0 := by
    have h0 :=
      congrArg toAdd (hφPair0_p (withFirst hm yV (boxToV cov hm lam1 b) ⟨1, by omega⟩))
    rwa [toAdd_pow, toAdd_one] at h0
  exact (mulPow1Hom_soclePullback (by omega) _ hpt).symm

private lemma exists_socle_xrow [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} (hq : 2 * q ≤ mW) (hq_pos : 0 < q) (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i)
    {y : G} {S : Submodule (ZMod p) (Lspace p G r)}
    (cov : ContractionCover p r y S)
    (eΩ : OmegaSub p G r ≃* Multiplicative (Fin (sI p G r) → ZMod p))
    (lam1 : YRow cov mW (by omega))
    {N : ℕ} (hN2 : 2 ≤ N)
    (πC : letI := ESubCommGroup p h3 r
      ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) (QuotientGroup.mk' (commutator G) y) →*
        Multiplicative (ZMod (p ^ N))) :
    ∃ fXrow : (Fin (boxDim cov mW) → ZMod p) → ZMod p,
      HasPolyDeg 2 fXrow ∧
      ∀ (b : BoxDomain cov mW (by omega)) (h : HSub p G r),
        hSubToOmega p G r h = b.1 →
        letI := commutatorQuotientCommGroup G
        letI := commutatorQuotientCommGroup (HSub p G r)
        letI := ESubCommGroup p h3 r
        let yV := QuotientGroup.mk' (commutator G) y
        let v := withFirst (by omega) yV (boxToV cov (by omega) lam1 b)
        toAdd (πC (contrMk h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
          (linPart (bracketHabE h3 eD hr) W.b (habMk p r h) v))) =
          mulPow1Hom (p := p) (show 1 ≤ N by omega)
            (fXrow (toAdd (boxModP cov (by omega) eΩ b))) := by
  let := commutatorQuotientCommGroup G
  let := commutatorQuotientCommGroup (HSub p G r)
  let := ESubCommGroup p h3 r
  have hm : 0 < mW := by omega
  let yV := QuotientGroup.mk' (commutator G) y
  let cMk := contrMk h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
  let qH := QuotientGroup.quotientKerEquivOfSurjective (hSubToOmega p G r)
    (hSubToOmega_surjective p G r)
  have hkerH : ∀ (i : Fin mW) (v : G ⧸ commutator G), (hSubToOmega p G r).ker ≤
      (((πC.comp cMk).comp ((zpowGroupHom (W.b i)).comp
        ((bracketHE h3 eD hr).flip v)))).ker := fun i v h hh => by
    have ha : (h : G) ∈ commutator G :=
      (QuotientGroup.eq_one_iff (h : G)).mp (congrArg Subtype.val (MonoidHom.mem_ker.mp hh))
    rw [MonoidHom.mem_ker]
    have hd : bracketHE h3 eD hr h v ∈ DInE p h3 r := by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
      change pairOf h.1 g ∈ derivedThirdLayer G
      refine Subgroup.mem_subgroupOf.mpr ?_
      rw [coe_pairOf]
      have ha' : h.1 ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ := (commutator_def G) ▸ ha
      exact Subgroup.commutator_mem_commutator ha' (Subgroup.mem_top g)
    obtain ⟨t, ht⟩ := hdiv i
    change πC (cMk (bracketHE h3 eD hr h v ^ W.b i)) = 1
    have hp1 : bracketHE h3 eD hr h v ^ p = 1 :=
      congrArg Subtype.val (DInE_pow_p h3 eD r ⟨_, hd⟩)
    rw [ht, zpow_mul, zpow_natCast, hp1, one_zpow, map_one, map_one]
  let φXrow_fun (i : Fin mW) (ω : OmegaSub p G r) (v : G ⧸ commutator G) :
      Multiplicative (ZMod (p ^ N)) :=
    QuotientGroup.lift _
      ((πC.comp cMk).comp ((zpowGroupHom (W.b i)).comp ((bracketHE h3 eD hr).flip v)))
      (hkerH i v) (qH.symm ω)
  have hφXrow_fun_mk : ∀ (i : Fin mW) (h : HSub p G r) (v : G ⧸ commutator G),
      φXrow_fun i (hSubToOmega p G r h) v = πC (cMk (bracketHE h3 eD hr h v ^ W.b i)) := by
    intro i h v
    have hq' : qH.symm (hSubToOmega p G r h) = QuotientGroup.mk' (hSubToOmega p G r).ker h :=
      qH.injective (by rw [qH.apply_symm_apply]; rfl)
    dsimp only [φXrow_fun]; rw [hq']; rfl
  let φXrow (i : Fin mW) :
      OmegaSub p G r →* (G ⧸ commutator G) →* Multiplicative (ZMod (p ^ N)) :=
    MonoidHom.mk' (fun ω => MonoidHom.mk' (φXrow_fun i ω) fun v₁ v₂ => by
        obtain ⟨h, rfl⟩ := hSubToOmega_surjective p G r ω
        rw [hφXrow_fun_mk, hφXrow_fun_mk, hφXrow_fun_mk, map_mul (bracketHE h3 eD hr h),
          mul_zpow, map_mul cMk, map_mul πC])
      fun ω₁ ω₂ => MonoidHom.ext fun v => by
        obtain ⟨h₁, rfl⟩ := hSubToOmega_surjective p G r ω₁
        obtain ⟨h₂, rfl⟩ := hSubToOmega_surjective p G r ω₂
        change φXrow_fun i (hSubToOmega p G r h₁ * hSubToOmega p G r h₂) v =
          φXrow_fun i (hSubToOmega p G r h₁) v * φXrow_fun i (hSubToOmega p G r h₂) v
        rw [← map_mul (hSubToOmega p G r), hφXrow_fun_mk, hφXrow_fun_mk, hφXrow_fun_mk,
          map_mul (bracketHE h3 eD hr), MonoidHom.mul_apply, mul_zpow, map_mul cMk, map_mul πC]
  have hφXrow_p : ∀ (i : Fin mW) (ω : OmegaSub p G r) (v : G ⧸ commutator G),
      φXrow i ω v ^ p = 1 := fun i ω v => by
    obtain ⟨h, rfl⟩ := hSubToOmega_surjective p G r ω
    change φXrow_fun i (hSubToOmega p G r h) v ^ p = 1
    rw [hφXrow_fun_mk, ← map_pow, ← map_pow]
    have hd := bracketHE_zpow_mem_DInE h3 eD hr h v (hdiv i)
    have hp1 : (bracketHE h3 eD hr h v ^ W.b i) ^ p = 1 :=
      congrArg Subtype.val (DInE_pow_p h3 eD r ⟨_, hd⟩)
    rw [hp1, map_one, map_one]
  let B_xrow (i : Fin mW) :
      ModPVec p (OmegaSub p G r) →ₗ[ZMod p] V1Space p G →ₗ[ZMod p] ZMod p :=
    socleBilinOfHom (by omega) (φXrow i) (hφXrow_p i)
  refine ⟨fun x => ∑ i : Fin mW,
      B_xrow i (boxLinΩ cov hm eΩ x) (boxCV1 cov hm lam1 i + boxLinV1 cov hm i x), ?_, ?_⟩
  · refine HasPolyDeg.sum (d := 2) Finset.univ fun i _ => ?_
    let Bx : (Fin (boxDim cov mW) → ZMod p) →ₗ[ZMod p]
        (Fin (boxDim cov mW) → ZMod p) →ₗ[ZMod p] ZMod p :=
      LinearMap.mk₂ (ZMod p)
        (fun x₁ x₂ => B_xrow i (boxLinΩ cov hm eΩ x₁) (boxLinV1 cov hm i x₂))
        (fun a b c => by simp) (fun c a b => by simp)
        (fun a b c => by simp) (fun c a b => by simp)
    have hfun : (fun x => B_xrow i (boxLinΩ cov hm eΩ x)
        (boxCV1 cov hm lam1 i + boxLinV1 cov hm i x)) =
        fun x => (B_xrow i).flip (boxCV1 cov hm lam1 i) (boxLinΩ cov hm eΩ x) + Bx x x :=
      funext fun x => by simp [Bx, map_add]
    rw [hfun]
    exact ((HasPolyDeg.linear (((B_xrow i).flip (boxCV1 cov hm lam1 i)).comp
      (boxLinΩ cov hm eΩ))).mono (by norm_num)).add (HasPolyDeg.bilin Bx)
  · intro b h hh
    dsimp only
    let v := withFirst hm yV (boxToV cov hm lam1 b)
    change toAdd (πC (cMk (∏ i : Fin mW, bracketHE h3 eD hr h (v i) ^ W.b i))) = _
    rw [map_prod, map_prod, toAdd_prod, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [boxLinΩ_boxModP, ← hh, ← modPVec_withFirst_boxToV cov hm eΩ lam1 b i]
    dsimp only [B_xrow]
    rw [socleBilinOfHom_mk]
    change _ = mulPow1Hom (p := p) (show 1 ≤ N by omega)
      (soclePullback (p := p) (toAdd (φXrow_fun i (hSubToOmega p G r h) (v i))))
    rw [hφXrow_fun_mk]
    refine (mulPow1Hom_soclePullback (by omega) _ ?_).symm
    have h1 : πC (cMk (bracketHE h3 eD hr h (v i) ^ W.b i)) ^ p = 1 := by
      rw [← map_pow, ← map_pow]
      have hp1 : (bracketHE h3 eD hr h (v i) ^ W.b i) ^ p = 1 :=
        congrArg Subtype.val (DInE_pow_p h3 eD r
          ⟨_, bracketHE_zpow_mem_DInE h3 eD hr h (v i) (hdiv i)⟩)
      rw [hp1, map_one, map_one]
    have h0 := congrArg toAdd h1
    rwa [toAdd_pow, toAdd_one] at h0

private lemma exists_socle_cubic [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} (hq : 2 * q ≤ mW) (hq_pos : 0 < q) (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ)
    {y : G} {S : Submodule (ZMod p) (Lspace p G r)}
    (cov : ContractionCover p r y S)
    (eΩ : OmegaSub p G r ≃* Multiplicative (Fin (sI p G r) → ZMod p))
    (lam1 : YRow cov mW (by omega))
    {N : ℕ} (hN2 : 2 ≤ N)
    (πC : letI := ESubCommGroup p h3 r
      ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) (QuotientGroup.mk' (commutator G) y) →*
        Multiplicative (ZMod (p ^ N))) :
    ∃ fCub : (Fin (boxDim cov mW) → ZMod p) → ZMod p,
      HasPolyDeg 3 fCub ∧
      ∀ b : BoxDomain cov mW (by omega),
        letI := commutatorQuotientCommGroup G
        letI := ESubCommGroup p h3 r
        let yV := QuotientGroup.mk' (commutator G) y
        let v := withFirst (by omega) yV (boxToV cov (by omega) lam1 b)
        toAdd (πC (contrMk h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
          (cubicTailDInE p h3 r (fun a b' c => W.c (a.succ, b'.succ, c.succ)) v v v :
            ESub p h3 r))) =
          mulPow1Hom (p := p) (show 1 ≤ N by omega)
            (fCub (toAdd (boxModP cov (by omega) eΩ b))) := by
  let := commutatorQuotientCommGroup G
  let := ESubCommGroup p h3 r
  let := thirdLayerCommGroup h3
  have hm : 0 < mW := by omega
  let yV := QuotientGroup.mk' (commutator G) y
  let cMk := contrMk h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
  let tripToC : thirdLayer (⊤ : Subgroup G) →* Multiplicative (ZMod (p ^ N)) :=
    ((πC.comp cMk).comp (DInE p h3 r).subtype).comp (DInE_equiv_thirdLayer p h3 r).symm.toMonoidHom
  let φTrip : (G ⧸ commutator G) →* (G ⧸ commutator G) →* (G ⧸ commutator G) →*
      Multiplicative (ZMod (p ^ N)) :=
    MonoidHom.mk' (fun u => MonoidHom.mk' (fun v => tripToC.comp (tripleV h3 u v))
      fun v₁ v₂ => MonoidHom.ext fun w => by
        change tripToC (tripleV h3 u (v₁ * v₂) w) =
          tripToC (tripleV h3 u v₁ w) * tripToC (tripleV h3 u v₂ w)
        rw [map_mul (tripleV h3 u), MonoidHom.mul_apply, map_mul tripToC])
      fun u₁ u₂ => MonoidHom.ext fun v => MonoidHom.ext fun w => by
        change tripToC (tripleV h3 (u₁ * u₂) v w) =
          tripToC (tripleV h3 u₁ v w) * tripToC (tripleV h3 u₂ v w)
        rw [map_mul (tripleV h3), MonoidHom.mul_apply, MonoidHom.mul_apply, map_mul tripToC]
  have hφTrip_p : ∀ u v w, φTrip u v w ^ p = 1 := fun u v w => by
    change πC (cMk (((DInE_equiv_thirdLayer p h3 r).symm (tripleV h3 u v w)).1)) ^ p = 1
    rw [← map_pow, ← map_pow]
    have hp1 : (((DInE_equiv_thirdLayer p h3 r).symm (tripleV h3 u v w)).1) ^ p = 1 :=
      congrArg Subtype.val (DInE_pow_p h3 eD r ((DInE_equiv_thirdLayer p h3 r).symm _))
    rw [hp1, map_one, map_one]
  let T_cub :
      V1Space p G →ₗ[ZMod p] V1Space p G →ₗ[ZMod p] V1Space p G →ₗ[ZMod p] ZMod p :=
    socleTrilinOfHom (by omega) φTrip hφTrip_p
  refine ⟨fun x => ∑ a : Fin mW, ∑ b' : Fin mW, ∑ c : Fin mW,
      (W.c (a.succ, b'.succ, c.succ) : ZMod p) *
        T_cub (boxCV1 cov hm lam1 a + boxLinV1 cov hm a x)
          (boxCV1 cov hm lam1 b' + boxLinV1 cov hm b' x)
          (boxCV1 cov hm lam1 c + boxLinV1 cov hm c x),
    HasPolyDeg.sum Finset.univ fun a _ => HasPolyDeg.sum Finset.univ fun b' _ =>
      HasPolyDeg.sum Finset.univ fun c _ =>
        HasPolyDeg.smul _ (hasPolyDeg_trilin_affine' T_cub _ _ _ _ _ _),
    fun b => ?_⟩
  dsimp only
  let v := withFirst hm yV (boxToV cov hm lam1 b)
  have hc_eq : (cubicTailDInE p h3 r
      (fun a b' c => W.c (a.succ, b'.succ, c.succ)) v v v : ESub p h3 r) =
      ∏ a : Fin mW, ∏ b' : Fin mW, ∏ c : Fin mW,
        ((DInE_equiv_thirdLayer p h3 r).symm (tripleV h3 (v a) (v b') (v c))).1 ^
          W.c (a.succ, b'.succ, c.succ) := by
    let rhsD : DInE p h3 r :=
      ∏ a : Fin mW, ∏ b' : Fin mW, ∏ c : Fin mW,
        (DInE_equiv_thirdLayer p h3 r).symm (tripleV h3 (v a) (v b') (v c)) ^
          W.c (a.succ, b'.succ, c.succ)
    have hrhs_coe : (rhsD : ESub p h3 r) =
        ∏ a : Fin mW, ∏ b' : Fin mW, ∏ c : Fin mW,
          ((DInE_equiv_thirdLayer p h3 r).symm (tripleV h3 (v a) (v b') (v c))).1 ^
            W.c (a.succ, b'.succ, c.succ) := by simp [rhsD]
    rw [← hrhs_coe]
    refine congrArg Subtype.val ((DInE_equiv_thirdLayer p h3 r).injective ?_)
    have h1 : (DInE_equiv_thirdLayer p h3 r) (cubicTailDInE p h3 r
        (fun a b' c => W.c (a.succ, b'.succ, c.succ)) v v v) =
        ∏ a : Fin mW, ∏ b' : Fin mW, ∏ c : Fin mW,
          tripleV h3 (v a) (v b') (v c) ^ W.c (a.succ, b'.succ, c.succ) := by
      simp [cubicTailDInE, cubicTail]
    rw [h1]
    dsimp only [rhsD]
    rw [map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun b' _ => ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun c _ => by rw [map_zpow, MulEquiv.apply_symm_apply]
  change toAdd (πC (cMk (cubicTailDInE p h3 r
    (fun a b' c => W.c (a.succ, b'.succ, c.succ)) v v v : ESub p h3 r))) = _
  rw [hc_eq, map_prod, map_prod, toAdd_prod, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_prod, map_prod, toAdd_prod, map_sum]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [map_prod, map_prod, toAdd_prod, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← modPVec_withFirst_boxToV cov hm eΩ lam1 b a,
    ← modPVec_withFirst_boxToV cov hm eΩ lam1 b b',
    ← modPVec_withFirst_boxToV cov hm eΩ lam1 b c]
  dsimp only [T_cub]
  rw [socleTrilinOfHom_mk, map_zpow, map_zpow, toAdd_zpow]
  have h1 : (W.c (a.succ, b'.succ, c.succ) : ZMod p) *
      soclePullback (p := p) (toAdd (φTrip (v a) (v b') (v c))) =
      W.c (a.succ, b'.succ, c.succ) •
        soclePullback (p := p) (toAdd (φTrip (v a) (v b') (v c))) :=
    (zsmul_eq_mul _ _).symm
  rw [h1, map_zsmul]
  congr 1
  change toAdd (φTrip (v a) (v b') (v c)) = _
  have hpt : p • toAdd (φTrip (v a) (v b') (v c)) = 0 := by
    have h0 := congrArg toAdd (hφTrip_p (v a) (v b') (v c))
    rwa [toAdd_pow, toAdd_one] at h0
  exact (mulPow1Hom_soclePullback (by omega) _ hpt).symm

/-- Shared socle polynomial for the terms `T_pow + T_pair0 + T_xrow + T_cubic` inside
`C[p] = p^(N-1) · ZMod (p^N)` (Lemma 4.4(1)–(2) & Audit Note 4):
- Always lands in `C[p]` and factors through `boxModP`;
- Has `HasPolyDeg (if deltaI p h3 r = 2 then 1 else 3)`! -/
public theorem exists_socle_part [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} (hq : 2 * q ≤ mW) (hq_pos : 0 < q) (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i)
    {y : G} {S : Submodule (ZMod p) (Lspace p G r)}
    (cov : ContractionCover p r y S)
    (eΩ : OmegaSub p G r ≃* Multiplicative (Fin (sI p G r) → ZMod p))
    (lam1 : YRow cov mW (by omega))
    {N : ℕ} (hN2 : 2 ≤ N)
    (πC : letI := ESubCommGroup p h3 r
      ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) (QuotientGroup.mk' (commutator G) y) →*
        Multiplicative (ZMod (p ^ N)))
    (hδ2_kill : deltaI p h3 r = 2 → ∀ d : DInE p h3 r,
      πC (contrMk h3 eD hr hpr1_n (f ⟨0, hq_pos⟩)
        (QuotientGroup.mk' (commutator G) y) d.1) = 1) :
    ∃ soc : (Fin (boxDim cov mW) → ZMod p) → ZMod p,
      HasPolyDeg (if deltaI p h3 r = 2 then 1 else 3) soc ∧
      ∀ b : BoxDomain cov mW (by omega),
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
                (v ⟨2 * k.val + 1, by omega⟩)))) := by
  let := commutatorQuotientCommGroup G
  let := commutatorQuotientCommGroup (HSub p G r)
  let := ESubCommGroup p h3 r
  have hm : 0 < mW := by omega
  let yV := QuotientGroup.mk' (commutator G) y
  let cMk := contrMk h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
  obtain ⟨fPow, hfPow_deg, hfPow_eq⟩ :=
    exists_socle_pow h3 eD hr hq hq_pos W hpr1_n f cov eΩ hN2 πC
  obtain ⟨fP0, hfP0_deg, hfP0_eq⟩ :=
    exists_socle_pair0 h3 eD hr hq hq_pos W hpr1_n f cov eΩ lam1 hN2 πC
  obtain ⟨fXrow, hfXrow_deg, hfXrow_eq⟩ :=
    exists_socle_xrow h3 eD hr hq hq_pos W hpr1_n f hdiv cov eΩ lam1 hN2 πC
  obtain ⟨fCub, hfCub_deg, hfCub_eq⟩ :=
    exists_socle_cubic h3 eD hr hq hq_pos W hpr1_n f cov eΩ lam1 hN2 πC
  let soc : (Fin (boxDim cov mW) → ZMod p) → ZMod p :=
    if deltaI p h3 r = 2 then fun x => fPow x + fP0 x
    else fun x => (fPow x + fP0 x) + (fXrow x + fCub x)
  refine ⟨soc, ?_, ?_⟩
  · dsimp only [soc]
    split_ifs
    · exact hfPow_deg.add hfP0_deg
    · exact ((hfPow_deg.add hfP0_deg).mono (by norm_num)).add
        ((hfXrow_deg.mono (by norm_num)).add hfCub_deg)
  · intro b
    dsimp only
    obtain ⟨h, hh⟩ := hSubToOmega_surjective p G r b.1
    let v := withFirst hm yV (boxToV cov hm lam1 b)
    have hev : evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b =
        cMk (sliceValueHabE h3 eD hr hq W hpr1_n f (habMk p r h) v) := by
      unfold evalBox
      rw [← hh]
      exact sliceValueContrF_mk h3 eD hr hq hq_pos W hpr1_n f hdiv yV h (boxToV cov hm lam1 b)
    rw [hev]
    unfold sliceValueHabE slicePoly
    rw [powNHomHab_mk, map_mul cMk, map_mul cMk, map_mul cMk, map_mul πC, map_mul πC, map_mul πC,
      toAdd_mul, toAdd_mul, toAdd_mul]
    have hpair_split : toAdd (πC (cMk (pairPart hq (pairPowE p h3 eD hr) f v v))) =
        toAdd (πC (cMk (pairPowE p h3 eD hr yV (v ⟨1, by omega⟩) ^ f ⟨0, hq_pos⟩))) +
        ∑ k ∈ (Finset.univ : Finset (Fin q)).filter (fun k : Fin q => 0 < k.val),
          (f k : ZMod (p ^ N)) * toAdd (πC (cMk (pairPowE p h3 eD hr
            (v ⟨2 * k.val, by omega⟩) (v ⟨2 * k.val + 1, by omega⟩)))) := by
      change toAdd (πC (cMk (∏ k : Fin q,
        pairPowE p h3 eD hr (v ⟨2 * k.val, by omega⟩)
          (v ⟨2 * k.val + 1, by omega⟩) ^ f k))) = _
      rw [map_prod, map_prod, toAdd_prod]
      have h0mem : (⟨0, hq_pos⟩ : Fin q) ∈ (Finset.univ : Finset (Fin q)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ h0mem]
      refine congrArg₂ (· + ·) ?_ ?_
      · have hv0 : v ⟨2 * 0, by omega⟩ = yV := by simp [v, withFirst]
        have hv1 : (⟨2 * 0 + 1, by omega⟩ : Fin mW) = ⟨1, by omega⟩ := rfl
        rw [hv0, hv1]
      · have herase : Finset.univ.erase (⟨0, hq_pos⟩ : Fin q) =
            Finset.univ.filter (fun k : Fin q => 0 < k.val) := by
          ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter,
            true_and, ne_eq, Fin.ext_iff]
          omega
        rw [herase]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_zpow, map_zpow, toAdd_zpow, zsmul_eq_mul]
    rw [hpair_split]
    have hTxrow_D : linPart (bracketHabE h3 eD hr) W.b (habMk p r h) v ∈ DInE p h3 r := by
      change (∏ i : Fin mW, bracketHE h3 eD hr h (v i) ^ W.b i) ∈ DInE p h3 r
      exact Subgroup.prod_mem _ fun i _ => bracketHE_zpow_mem_DInE h3 eD hr h (v i) (hdiv i)
    dsimp only [soc]
    split_ifs with hδ2
    · have hx0 : toAdd (πC (cMk (linPart (bracketHabE h3 eD hr) W.b (habMk p r h) v))) = 0 := by
        rw [hδ2_kill hδ2 ⟨_, hTxrow_D⟩, toAdd_one]
      have hc0 : toAdd (πC (cMk ((cubicTailDInE p h3 r
          (fun a b c => W.c (a.succ, b.succ, c.succ)) v v v : ESub p h3 r)))) = 0 := by
        rw [hδ2_kill hδ2 _, toAdd_one]
      rw [hx0, hc0, add_zero, add_zero, hfPow_eq b h hh, hfP0_eq b]
      dsimp only [cMk, yV, v]
      rw [← add_assoc, ← map_add]
    · rw [hfPow_eq b h hh, hfXrow_eq b h hh, hfCub_eq b, hfP0_eq b]
      dsimp only [cMk, yV, v]
      rw [← map_add, ← map_add, ← add_assoc, ← map_add]
      have h4 : ∀ a b' c d : ZMod p, a + b' + c + d = a + d + (b' + c) :=
        fun _ _ _ _ => by abel
      rw [h4]

/-- **Box bound for `a = N - 1` (Lemma 4.4(3)):** when every `f k` (`0 < k.val`) is divisible
by `p ^ (N - 1)`, `p ^ (N - 1) * |ℬ| ≤ p ^ (d + 2δ + ε) * |F| * #{evalBox = 1}`. -/
public theorem box_bound_a_eq_N_sub_one [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} (hq : 2 * q ≤ mW) (hq_pos : 0 < q) (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i)
    {y : G} {S : Submodule (ZMod p) (Lspace p G r)}
    (cov : ContractionCover p r y S)
    (lam1 : YRow cov mW (by omega))
    {N : ℕ} (hN2 : 2 ≤ N)
    {F₀ : Subgroup (letI := ESubCommGroup p h3 r
      ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) (QuotientGroup.mk' (commutator G) y))}
    (eF : letI := ESubCommGroup p h3 r
      ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) (QuotientGroup.mk' (commutator G) y) ≃*
        Multiplicative (ZMod (p ^ N)) × F₀)
    (hF₀_pow : ∀ x : F₀, x ^ p = 1)
    (hF_card : letI := ESubCommGroup p h3 r
      Nat.card (ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) (QuotientGroup.mk' (commutator G) y)) =
        p ^ (N + tI p h3 r + deltaI p h3 r - 1))
    (lamC : Pspace p h3 r →ₗ[ZMod p] ZMod p)
    (hlamC_S : ∃ u ∈ S, ∃ v ∈ S, lamC (betaPlus p h3 r u v) ≠ 0)
    (hlamC_F : letI := ESubCommGroup p h3 r
      ∀ x : ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) (QuotientGroup.mk' (commutator G) y),
        ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (toAdd (eF x).1) =
          lamC (EspaceToPspace p h3 r
            ((espaceEquivContrFModP h3 eD hr hpr1_n (f ⟨0, hq_pos⟩)
              (QuotientGroup.mk' (commutator G) y)).symm (ModPVec.mk p x))))
    (hδ2_kill : deltaI p h3 r = 2 → ∀ d : DInE p h3 r,
      (eF (contrMk h3 eD hr hpr1_n (f ⟨0, hq_pos⟩)
        (QuotientGroup.mk' (commutator G) y) d.1)).1 = 1)
    (hhigh : ∀ k : Fin q, 0 < k.val → ((p ^ (N - 1) : ℕ) : ℤ) ∣ f k) :
    letI := ESubCommGroup p h3 r
    let ε := if deltaI p h3 r = 2 then 0 else 1
    p ^ (N - 1) * Nat.card (BoxDomain cov mW (by omega)) ≤
      p ^ (dI p h3 r S + 2 * deltaI p h3 r + ε) *
        Nat.card (ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) (QuotientGroup.mk' (commutator G) y)) *
        Nat.card {b : BoxDomain cov mW (by omega) //
          evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1} := by
  classical
  let := commutatorQuotientCommGroup G
  let := ESubCommGroup p h3 r
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ cov.M) := ⟨pow_ne_zero cov.M hp.ne_zero⟩
  have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.ne_zero⟩
  have hm : 0 < mW := by omega
  let yV := QuotientGroup.mk' (commutator G) y
  let F := ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
  let cMk := contrMk h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
  let πC : F →* Multiplicative (ZMod (p ^ N)) := (MonoidHom.fst _ _).comp eF.toMonoidHom
  obtain ⟨eΩ⟩ := exists_omega_mulEquiv (p := p) (G := G) r
  obtain ⟨hd1, fLin, fQuad, fCub, hfLinS, hsep⟩ :=
    exists_adapted_espace_functionals_corank h3 eD r S lamC hlamC_S
  obtain ⟨hfactor, hwbar0, hdeg1, hdeg2, hdeg3⟩ :=
    evalBox_modP_factor_and_deg h3 eD hr hq hq_pos W hpr1_n f hdiv cov eΩ lam1
  obtain ⟨soc, hsoc_deg, hsoc_eq⟩ :=
    exists_socle_part h3 eD hr hq hq_pos W hpr1_n f hdiv cov eΩ lam1 hN2 πC hδ2_kill
  -- Each high pair `k > 0` has `f k = p^(N-1) * mk`, so it lands in `C[p]` with degree 2!
  let projM : ZMod (p ^ cov.M) →+* ZMod p :=
    ZMod.castHom (dvd_pow_self p (by have := cov.hM2; omega)) (ZMod p)
  let cV1 : Fin mW → V1Space p G := fun i =>
    if h : i = ⟨0, hm⟩ then ModPVec.mk p yV
    else projM (toAdd (lam1 ⟨i, h⟩)) • ModPVec.mk p yV
  let linV1 : Fin mW → (Fin (boxDim cov mW) → ZMod p) →ₗ[ZMod p] V1Space p G := fun i =>
    if h : i = ⟨0, hm⟩ then 0
    else
      (∑ a : Fin (sI p G r - 1),
        (LinearMap.proj (R := ZMod p) (φ := fun _ : Fin (boxDim cov mW) => ZMod p)
          (boxIdxEquiv cov hm (Sum.inr (⟨i, h⟩, Sum.inl a)))).smulRight
          (ModPVec.mk p (cov.eS a))) +
      (∑ c : Fin cov.s',
        (LinearMap.proj (R := ZMod p) (φ := fun _ : Fin (boxDim cov mW) => ZMod p)
          (boxIdxEquiv cov hm (Sum.inr (⟨i, h⟩, Sum.inr c)))).smulRight
          (ModPVec.mk p (cov.σ c).1))
  have hletter_V1 : ∀ (b : BoxDomain cov mW hm) (i : Fin mW),
      ModPVec.mk p (withFirst hm yV (boxToV cov hm lam1 b) i) =
        cV1 i + linV1 i (toAdd (boxModP cov hm eΩ b)) := fun b i => by
    unfold withFirst cV1 linV1
    split_ifs with hi
    · simp
    · rw [modPVec_boxToV cov hm eΩ lam1 b ⟨i, hi⟩, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.sum_apply]
      simp only [LinearMap.smulRight_apply, LinearMap.proj_apply, add_assoc]; rfl
  -- Bilinear `B_C(u, w) = lamC (betaPlus (v1ToLspace u) (v1ToLspace w))`!
  let B_C : V1Space p G →ₗ[ZMod p] V1Space p G →ₗ[ZMod p] ZMod p :=
    LinearMap.mk₂ (ZMod p) (fun u w =>
      lamC (betaPlus p h3 r (v1ToLspace p G r u) (v1ToLspace p G r w)))
      (fun a b c => by simp) (fun c a b => by simp)
      (fun a b c => by simp) (fun c a b => by simp)
  have hBC_eq : ∀ u w : G ⧸ commutator G,
      ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
        (toAdd (πC (cMk (pairPowE p h3 eD hr u w)))) =
        B_C (ModPVec.mk p u) (ModPVec.mk p w) := fun u w => by
    change ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
      (toAdd (eF (cMk (pairPowE p h3 eD hr u w))).1) = _
    rw [hlamC_F, ← espaceEquivContrFModP_mk, LinearEquiv.symm_apply_apply,
      EspaceToPspace_pairPowE h3 eD hr]
    simp [B_C, v1ToLspace_mk]
  let mk : Fin q → ℤ := fun k => f k / ((p ^ (N - 1) : ℕ) : ℤ)
  have hfk_eq : ∀ k : Fin q, 0 < k.val → f k = ((p ^ (N - 1) : ℕ) : ℤ) * mk k :=
    fun k hk => (Int.mul_ediv_cancel' (hhigh k hk)).symm
  let ε := if deltaI p h3 r = 2 then 0 else 1
  let hsoc : (Fin (boxDim cov mW) → ZMod p) → ZMod p := fun x =>
    soc x + ∑ k ∈ (Finset.univ : Finset (Fin q)).filter (fun k : Fin q => 0 < k.val),
      (mk k : ZMod p) * B_C (cV1 ⟨2 * k.val, by omega⟩ + linV1 ⟨2 * k.val, by omega⟩ x)
        (cV1 ⟨2 * k.val + 1, by omega⟩ + linV1 ⟨2 * k.val + 1, by omega⟩ x)
  have hhsoc_eq : ∀ b : BoxDomain cov mW hm,
      toAdd (πC (evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b)) =
        mulPow1Hom (p := p) (show 1 ≤ N by omega)
          (hsoc (toAdd (boxModP cov hm eΩ b))) := fun b => by
    rw [hsoc_eq b]
    dsimp only [hsoc]
    rw [map_add, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_pos : 0 < k.val := (Finset.mem_filter.mp hk).2
    let v := withFirst hm yV (boxToV cov hm lam1 b)
    rw [hfk_eq k hk_pos, Int.cast_mul, Int.cast_natCast, mul_assoc,
      ← mulPow1Hom_cast (p := p) (show 1 ≤ N by omega)]
    congr 1
    have hcast1 : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
        ((mk k : ZMod (p ^ N)) * toAdd (πC (cMk (pairPowE p h3 eD hr
          (v ⟨2 * k.val, by omega⟩) (v ⟨2 * k.val + 1, by omega⟩))))) =
        (mk k : ZMod p) * B_C (ModPVec.mk p (v ⟨2 * k.val, by omega⟩))
          (ModPVec.mk p (v ⟨2 * k.val + 1, by omega⟩)) := by
      rw [map_mul, map_intCast, hBC_eq]
    rw [← hletter_V1 b ⟨2 * k.val, by omega⟩, ← hletter_V1 b ⟨2 * k.val + 1, by omega⟩]
    exact hcast1
  have hhsoc_deg : HasPolyDeg (2 + ε) hsoc := by
    have h1 : HasPolyDeg (2 + ε) soc := hsoc_deg.mono (by dsimp only [ε]; split_ifs <;> omega)
    have h2 : HasPolyDeg (2 + ε) (fun x =>
        ∑ k ∈ (Finset.univ : Finset (Fin q)).filter (fun k : Fin q => 0 < k.val),
          (mk k : ZMod p) * B_C (cV1 ⟨2 * k.val, by omega⟩ + linV1 ⟨2 * k.val, by omega⟩ x)
            (cV1 ⟨2 * k.val + 1, by omega⟩ + linV1 ⟨2 * k.val + 1, by omega⟩ x)) :=
      (HasPolyDeg.sum _ fun k _ => HasPolyDeg.smul _
        (hasPolyDeg_bilin_affine' B_C _ _ _ _)).mono (by omega)
    exact h1.add h2
  have hhsoc_0 : hsoc 0 = 0 := by
    have h1 := hhsoc_eq 1
    rw [evalBox_one h3 eD hr hq hq_pos W hpr1_n f hdiv, map_one, toAdd_one, map_one, toAdd_one]
      at h1
    exact mulPow1Hom_injective (p := p) (show 1 ≤ N by omega)
      (h1.symm.trans (map_zero _).symm)
  -- Pack all equations: `fLin` (deg 1), `fQuad` (deg 2), `fCub` (deg 3), `hsoc` (deg `2 + ε`).
  let wbar := evalBoxModP h3 eD hr hq hq_pos W hpr1_n f cov eΩ lam1
  let ι := ((Fin (tI p h3 r - dI p h3 r S) ⊕ Fin (dI p h3 r S - 1)) ⊕
    Fin (deltaI p h3 r)) ⊕ Unit
  let degs : ι → ℕ := fun i => match i with
    | Sum.inl (Sum.inl (Sum.inl _)) => 1
    | Sum.inl (Sum.inl (Sum.inr _)) => 2
    | Sum.inl (Sum.inr _) => 3
    | Sum.inr () => 2 + ε
  let eqs : ι → (Fin (boxDim cov mW) → ZMod p) → ZMod p := fun i x => match i with
    | Sum.inl (Sum.inl (Sum.inl a)) => fLin a (EspaceToPspace p h3 r (wbar x))
    | Sum.inl (Sum.inl (Sum.inr j)) => fQuad j (EspaceToPspace p h3 r (wbar x))
    | Sum.inl (Sum.inr c) => fCub c (wbar x)
    | Sum.inr () => hsoc x
  have heqs_deg : ∀ i, HasPolyDeg (degs i) (eqs i) := fun i => by
    rcases i with ((a | j) | c) | ⟨⟩
    · exact hdeg1 (fLin a) (hfLinS a)
    · exact hdeg2 (fQuad j)
    · exact hdeg3 (fCub c)
    · exact hhsoc_deg
  have heqs_zero : ∀ i, eqs i 0 = 0 := fun i => by
    rcases i with ((a | j) | c) | ⟨⟩
    · change fLin a (EspaceToPspace p h3 r (wbar 0)) = 0
      dsimp only [wbar]; rw [hwbar0, map_zero, map_zero]
    · change fQuad j (EspaceToPspace p h3 r (wbar 0)) = 0
      dsimp only [wbar]; rw [hwbar0, map_zero, map_zero]
    · change fCub c (wbar 0) = 0; dsimp only [wbar]; rw [hwbar0, map_zero]
    · exact hhsoc_0
  have hsum_deg : (∑ i : ι, degs i) = tI p h3 r + dI p h3 r S + 3 * deltaI p h3 r + ε := by
    have hd_le : dI p h3 r S ≤ tI p h3 r := dI_le_tI h3 r S
    simp only [ι, degs, Fintype.sum_sum_type, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_unit, smul_eq_mul]
    omega
  have hzeros := HasPolyDeg.card_zeros_ge heqs_deg heqs_zero
  rw [hsum_deg] at hzeros
  -- Every common zero `b` satisfies `evalBox b = 1`!
  have himp : ∀ b : BoxDomain cov mW hm,
      (∀ i : ι, eqs i (toAdd (boxModP cov hm eΩ b)) = 0) →
      evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1 := fun b hb => by
    apply eF.injective
    rw [map_one]
    have hC1 : (eF (evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b)).1 = 1 := by
      apply toAdd.injective
      rw [toAdd_one]
      change toAdd (πC (evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b)) = 0
      have hhs : hsoc (toAdd (boxModP cov hm eΩ b)) = 0 := hb (Sum.inr ())
      rw [hhsoc_eq b, hhs, map_zero]
    have hlam0 : lamC (EspaceToPspace p h3 r (wbar (toAdd (boxModP cov hm eΩ b)))) = 0 := by
      dsimp only [wbar]
      rw [← hfactor b, ← hlamC_F, hC1, toAdd_one, map_zero]
    have hwb0 : wbar (toAdd (boxModP cov hm eΩ b)) = 0 :=
      hsep _ hlam0 (fun a => hb (Sum.inl (Sum.inl (Sum.inl a))))
        (fun j => hb (Sum.inl (Sum.inl (Sum.inr j))))
        (fun c => hb (Sum.inl (Sum.inr c)))
    have hmk0 : ModPVec.mk p (evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b) = 0 := by
      have hfb := (hfactor b).trans hwb0
      have h1 := congrArg (espaceEquivContrFModP h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV) hfb
      rw [LinearEquiv.apply_symm_apply, map_zero] at h1
      exact h1
    obtain ⟨z, hz⟩ := (ModPVec.mk_eq_zero_iff p _).mp hmk0
    have hF01 : (eF (evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b)).2 = 1 := by
      have h1 := congrArg (fun t => (eF t).2) hz
      rw [map_pow] at h1
      change (eF z).2 ^ p = (eF (evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b)).2 at h1
      rw [← h1, hF₀_pow]
    exact Prod.ext hC1 hF01
  -- Transfer via `card_pullback_mul`.
  have hpull := card_pullback_mul (boxModP cov hm eΩ) (boxModP_surjective cov hm eΩ)
    (fun z => ∀ i : ι, eqs i (toAdd z) = 0)
  have hcard_X : Nat.card (Multiplicative (Fin (boxDim cov mW) → ZMod p)) =
      p ^ boxDim cov mW := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have hcard_filt : Nat.card {z : Multiplicative (Fin (boxDim cov mW) → ZMod p) //
      ∀ i : ι, eqs i (toAdd z) = 0} =
      (Finset.univ.filter fun x : Fin (boxDim cov mW) → ZMod p =>
        ∀ i : ι, eqs i x = 0).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hc := Fintype.card_congr (Equiv.subtypeEquiv Multiplicative.toAdd
      (p := fun z => ∀ i : ι, eqs i (toAdd z) = 0) (q := fun x => ∀ i : ι, eqs i x = 0)
      fun _ => Iff.rfl)
    simpa [Fintype.card_subtype] using hc
  have hsub_le : Nat.card {b : BoxDomain cov mW hm //
        ∀ i : ι, eqs i (toAdd (boxModP cov hm eΩ b)) = 0} ≤
      Nat.card {b : BoxDomain cov mW hm //
        evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1} :=
    Nat.card_le_card_of_injective (fun b => ⟨b.1, himp b.1 b.2⟩)
      fun a b h => Subtype.ext (congrArg
        (fun z : {b : BoxDomain cov mW hm //
          evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1} => z.1) h)
  have hpow_eq : p ^ (N - 1) * p ^ (tI p h3 r + dI p h3 r S + 3 * deltaI p h3 r + ε) =
      p ^ (dI p h3 r S + 2 * deltaI p h3 r + ε) * Nat.card F := by
    rw [hF_card, ← pow_add, ← pow_add]
    congr 1; omega
  have hpos_X : 0 < p ^ boxDim cov mW := pow_pos hp.pos _
  refine Nat.le_of_mul_le_mul_left ?_ hpos_X
  calc p ^ boxDim cov mW * (p ^ (N - 1) * Nat.card (BoxDomain cov mW hm))
      = p ^ (N - 1) * (p ^ boxDim cov mW * Nat.card (BoxDomain cov mW hm)) := by ring
    _ ≤ p ^ (N - 1) *
          (p ^ (tI p h3 r + dI p h3 r S + 3 * deltaI p h3 r + ε) *
            (Finset.univ.filter fun x : Fin (boxDim cov mW) → ZMod p =>
              ∀ i : ι, eqs i x = 0).card *
            Nat.card (BoxDomain cov mW hm)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hzeros)
    _ = p ^ (N - 1) * p ^ (tI p h3 r + dI p h3 r S + 3 * deltaI p h3 r + ε) *
          (Nat.card (BoxDomain cov mW hm) *
            Nat.card {z : Multiplicative (Fin (boxDim cov mW) → ZMod p) //
              ∀ i : ι, eqs i (toAdd z) = 0}) := by rw [hcard_filt]; ring
    _ = p ^ (dI p h3 r S + 2 * deltaI p h3 r + ε) * Nat.card F *
          (p ^ boxDim cov mW * Nat.card {b : BoxDomain cov mW hm //
            ∀ i : ι, eqs i (toAdd (boxModP cov hm eΩ b)) = 0}) := by
        rw [hpow_eq, ← hpull, hcard_X]
    _ ≤ p ^ (dI p h3 r S + 2 * deltaI p h3 r + ε) * Nat.card F *
          (p ^ boxDim cov mW * Nat.card {b : BoxDomain cov mW hm //
            evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1}) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsub_le)
    _ = _ := by ring

end CorankDecomposition

/-! ### 3. Regular Hensel lifting & Singular carry-free / two-vector lifting (`a < N - 1`) -/

section RegularAndSingular

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

public lemma boxModP_apply_inl [Finite G] {r : ℕ} {y : G}
    {S : Submodule (ZMod p) (Lspace p G r)} (cov : ContractionCover p r y S)
    {mW : ℕ} (hm : 0 < mW)
    (eΩ : OmegaSub p G r ≃* Multiplicative (Fin (sI p G r) → ZMod p))
    (b : BoxDomain cov mW hm) (a : Fin (sI p G r)) :
    toAdd (boxModP cov hm eΩ b) (boxIdxEquiv cov hm (Sum.inl a)) = toAdd (eΩ b.1) a := by
  simp [boxModP]

public lemma boxModP_apply_inr_inl [Finite G] {r : ℕ} {y : G}
    {S : Submodule (ZMod p) (Lspace p G r)} (cov : ContractionCover p r y S)
    {mW : ℕ} (hm : 0 < mW)
    (eΩ : OmegaSub p G r ≃* Multiplicative (Fin (sI p G r) → ZMod p))
    (b : BoxDomain cov mW hm) (i : {i : Fin mW // i ≠ ⟨0, hm⟩}) (a : Fin (sI p G r - 1)) :
    toAdd (boxModP cov hm eΩ b) (boxIdxEquiv cov hm (Sum.inr (i, Sum.inl a))) =
      ZMod.castHom (dvd_pow_self p (by have := cov.hM2; omega)) (ZMod p) (toAdd ((b.2 i).1 a)) := by
  simp [boxModP]

public lemma boxModP_apply_inr_inr [Finite G] {r : ℕ} {y : G}
    {S : Submodule (ZMod p) (Lspace p G r)} (cov : ContractionCover p r y S)
    {mW : ℕ} (hm : 0 < mW)
    (eΩ : OmegaSub p G r ≃* Multiplicative (Fin (sI p G r) → ZMod p))
    (b : BoxDomain cov mW hm) (i : {i : Fin mW // i ≠ ⟨0, hm⟩}) (c : Fin cov.s') :
    toAdd (boxModP cov hm eΩ b) (boxIdxEquiv cov hm (Sum.inr (i, Sum.inr c))) =
      ZMod.castHom (dvd_pow_self p (by have := cov.hM2; omega)) (ZMod p) (toAdd ((b.2 i).2 c)) := by
  simp [boxModP]

public lemma pairPowE_antisymm
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) (u v : G ⧸ commutator G) :
    letI := commutatorQuotientCommGroup G
    letI := ESubCommGroup p h3 r
    pairPowE p h3 eD hr v u = (pairPowE p h3 eD hr u v)⁻¹ := by
  let := commutatorQuotientCommGroup G
  let := ESubCommGroup p h3 r
  have h := pairPowE_self h3 eD hr (u * v)
  rw [map_mul (pairPowE p h3 eD hr), MonoidHom.mul_apply, map_mul, map_mul,
    pairPowE_self h3 eD hr u, pairPowE_self h3 eD hr v, one_mul, mul_one] at h
  exact eq_inv_of_mul_eq_one_right h

/-- **Single-coordinate Hensel lifting (Lemma 5.1):** on any mod-`p` fibre `boxModP⁻¹(x)`
where `cast_p (g b) = 0` and there is a coordinate `(i₁, a₁)` at which shifting by `p * t`
adds `p * (γ * cast_l t)` with `γ` a unit in `ZMod (p ^ l)` (`2 ≤ l ≤ cov.M`), exactly
`1 / p ^ (l - 1)` of the fibre satisfies `g b = 0`! -/
public theorem hensel_fibre_card [Finite G] {r : ℕ} {y : G}
    {S : Submodule (ZMod p) (Lspace p G r)} (cov : ContractionCover p r y S)
    {mW : ℕ} (hm : 0 < mW)
    (eΩ : OmegaSub p G r ≃* Multiplicative (Fin (sI p G r) → ZMod p))
    {l : ℕ} (hl2 : 2 ≤ l) (hlM : l ≤ cov.M)
    (g : BoxDomain cov mW hm → ZMod (p ^ l))
    (x : Fin (boxDim cov mW) → ZMod p)
    (hg_p : ∀ b : BoxDomain cov mW hm, boxModP cov hm eΩ b = ofAdd x →
      ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (g b) = 0)
    (i₁ : {i : Fin mW // i ≠ ⟨0, hm⟩}) (a₁ : Fin (sI p G r - 1))
    (hshift : ∀ b : BoxDomain cov mW hm, boxModP cov hm eΩ b = ofAdd x →
      ∃ γ : ZMod (p ^ l), IsUnit γ ∧ ∀ t : ZMod (p ^ cov.M),
        let b' : BoxDomain cov mW hm :=
          (b.1, fun i => if i = i₁ then
            (fun a => if a = a₁ then (b.2 i).1 a *
                ofAdd (((p : ℕ) : ZMod (p ^ cov.M)) * t) else (b.2 i).1 a,
              (b.2 i).2)
          else b.2 i)
        g b' = g b + ((p : ℕ) : ZMod (p ^ l)) *
          (γ * ZMod.castHom (pow_dvd_pow p hlM) (ZMod (p ^ l)) t)) :
    p ^ (l - 1) * Nat.card {b : BoxDomain cov mW hm //
        boxModP cov hm eΩ b = ofAdd x ∧ g b = 0} =
      Nat.card {b : BoxDomain cov mW hm // boxModP cov hm eΩ b = ofAdd x} := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ cov.M) := ⟨pow_ne_zero cov.M hp.ne_zero⟩
  have : NeZero (p ^ l) := ⟨pow_ne_zero l hp.ne_zero⟩
  have : NeZero (p ^ (l - 1)) := ⟨pow_ne_zero (l - 1) hp.ne_zero⟩
  let Fib := {b : BoxDomain cov mW hm // boxModP cov hm eΩ b = ofAdd x}
  let shift (t : ZMod (p ^ cov.M)) (b : BoxDomain cov mW hm) : BoxDomain cov mW hm :=
    (b.1, fun i => if i = i₁ then
      (fun a => if a = a₁ then (b.2 i).1 a *
          ofAdd (((p : ℕ) : ZMod (p ^ cov.M)) * t) else (b.2 i).1 a,
        (b.2 i).2)
    else b.2 i)
  have hshift_mod : ∀ t b, boxModP cov hm eΩ (shift t b) = boxModP cov hm eΩ b := fun t b => by
    apply toAdd.injective; funext idx
    obtain ⟨s, rfl⟩ := (boxIdxEquiv cov hm).surjective idx
    rcases s with a | ⟨i, a | c⟩
    · rw [boxModP_apply_inl, boxModP_apply_inl]
    · rw [boxModP_apply_inr_inl, boxModP_apply_inr_inl]
      dsimp only [shift]
      by_cases hi : i = i₁
      · simp only [hi, ↓reduceIte]
        by_cases ha : a = a₁
        · simp only [ha, ↓reduceIte]
          rw [toAdd_mul, toAdd_ofAdd, map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul,
            add_zero]
        · simp only [ha, ↓reduceIte]
      · simp only [hi, ↓reduceIte]
    · rw [boxModP_apply_inr_inr, boxModP_apply_inr_inr]
      dsimp only [shift]
      by_cases hi : i = i₁ <;> simp only [hi, ↓reduceIte]
  have hshift_add : ∀ t₁ t₂ b, shift t₁ (shift t₂ b) = shift (t₁ + t₂) b :=
    fun t₁ t₂ b => by
    refine Prod.ext rfl (funext fun i => ?_)
    dsimp only [shift]
    by_cases hi : i = i₁
    · simp only [hi, ↓reduceIte]
      refine Prod.ext (funext fun a => ?_) rfl
      by_cases ha : a = a₁
      · simp only [ha, ↓reduceIte]
        rw [mul_assoc, ← ofAdd_add, ← mul_add, add_comm t₂ t₁]
      · simp only [ha, ↓reduceIte]
    · simp only [hi, ↓reduceIte]
  have hshift_zero : ∀ b, shift 0 b = b := fun b => by
    refine Prod.ext rfl (funext fun i => ?_)
    dsimp only [shift]
    by_cases hi : i = i₁
    · simp only [hi, ↓reduceIte]
      refine Prod.ext (funext fun a => ?_) rfl
      by_cases ha : a = a₁
      · simp only [ha, ↓reduceIte, mul_zero, ofAdd_zero, mul_one]
      · simp only [ha, ↓reduceIte]
    · simp only [hi, ↓reduceIte]
  let shiftF (t : ZMod (p ^ cov.M)) (b : Fib) : Fib :=
    ⟨shift t b.1, (hshift_mod t b.1).trans b.2⟩
  have hshiftF_bij : ∀ t, Function.Bijective (shiftF t) := fun t =>
    Function.bijective_iff_has_inverse.mpr ⟨shiftF (-t),
      fun b => Subtype.ext (by
        change shift (-t) (shift t b.1) = b.1
        rw [hshift_add, neg_add_cancel, hshift_zero]),
      fun b => Subtype.ext (by
        change shift t (shift (-t) b.1) = b.1
        rw [hshift_add, add_neg_cancel, hshift_zero])⟩
  -- For each fixed `b : Fib`, `p ^ (l - 1) * #{t | g (shift t b) = 0} = p ^ cov.M`.
  have hcount_t : ∀ b : Fib,
      p ^ (l - 1) * (Finset.univ.filter fun t : ZMod (p ^ cov.M) => g (shift t b.1) = 0).card =
        p ^ cov.M := fun b => by
    obtain ⟨γ, hγ_unit, hγ_eq⟩ := hshift b.1 b.2
    obtain ⟨w₀, hw₀⟩ := exists_mul_p_of_cast_eq_zero (by omega) (g b.1) (hg_p b.1 b.2)
    let castL : ZMod (p ^ cov.M) →+* ZMod (p ^ l) :=
      ZMod.castHom (pow_dvd_pow p hlM) (ZMod (p ^ l))
    let castL1 : ZMod (p ^ l) →+* ZMod (p ^ (l - 1)) :=
      ZMod.castHom (pow_dvd_pow p (show l - 1 ≤ l by omega)) (ZMod (p ^ (l - 1)))
    let castM1 : ZMod (p ^ cov.M) →+* ZMod (p ^ (l - 1)) :=
      ZMod.castHom (pow_dvd_pow p (show l - 1 ≤ cov.M by omega)) (ZMod (p ^ (l - 1)))
    obtain ⟨uγ, huγ⟩ := hγ_unit
    let u1 : (ZMod (p ^ (l - 1)))ˣ := Units.map castL1.toMonoidHom uγ
    let target : ZMod (p ^ (l - 1)) := - (↑(u1⁻¹) : ZMod (p ^ (l - 1))) * castL1 w₀
    have hiff : ∀ t : ZMod (p ^ cov.M), g (shift t b.1) = 0 ↔ castM1 t = target := fun t => by
      have hgt : g (shift t b.1) = ((p : ℕ) : ZMod (p ^ l)) * (w₀ + γ * castL t) := by
        have h1 : g (shift t b.1) = g b.1 + ((p : ℕ) : ZMod (p ^ l)) * (γ * castL t) := hγ_eq t
        rw [h1, hw₀, ← mul_add]
      rw [hgt, mul_p_eq_zero_iff_cast hl2, map_add, map_mul,
        cast_zmod_pow_comp (show l - 1 ≤ l by omega) hlM]
      have hu1_val : (u1 : ZMod (p ^ (l - 1))) = castL1 γ := by
        change castL1 (uγ : ZMod (p ^ l)) = castL1 γ; rw [huγ]
      constructor
      · intro h0
        have h1 : (u1 : ZMod (p ^ (l - 1))) * castM1 t = - castL1 w₀ := by
          rw [hu1_val]; exact eq_neg_of_add_eq_zero_right h0
        have h2 := congrArg (fun z => (↑(u1⁻¹) : ZMod (p ^ (l - 1))) * z) h1
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at h2
        rw [h2]; dsimp only [target]; ring
      · intro ht
        rw [ht, ← hu1_val]
        dsimp only [target]
        have h1 : (u1 : ZMod (p ^ (l - 1))) *
            (- (↑(u1⁻¹) : ZMod (p ^ (l - 1))) * castL1 w₀) =
            - castL1 w₀ := by
          calc (u1 : ZMod (p ^ (l - 1))) *
                (- (↑(u1⁻¹) : ZMod (p ^ (l - 1))) * castL1 w₀)
              = - (((u1 : ZMod (p ^ (l - 1))) * (↑(u1⁻¹) : ZMod (p ^ (l - 1)))) *
                  castL1 w₀) := by ring
            _ = - castL1 w₀ := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
        rw [h1, add_neg_cancel]
    have hsurj : Function.Surjective (castM1.toAddMonoidHom) :=
      ZMod.ringHom_surjective castM1
    let φM : Multiplicative (ZMod (p ^ cov.M)) →* Multiplicative (ZMod (p ^ (l - 1))) :=
      AddMonoidHom.toMultiplicative castM1.toAddMonoidHom
    have hφM_surj : Function.Surjective φM := fun z => by
      obtain ⟨t, ht⟩ := hsurj (toAdd z)
      exact ⟨ofAdd t, toAdd.injective (by simpa [φM] using ht)⟩
    have hpull := card_pullback_mul φM hφM_surj (fun z => z = ofAdd target)
    have hcard_one : Nat.card {z : Multiplicative (ZMod (p ^ (l - 1))) // z = ofAdd target} = 1 :=
      Nat.card_eq_one_iff_exists.mpr
        ⟨⟨ofAdd target, rfl⟩, fun ⟨_, hz⟩ => Subtype.ext hz⟩
    rw [hcard_one, mul_one, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hpull
    have hfilt : (Finset.univ.filter fun t : ZMod (p ^ cov.M) => g (shift t b.1) = 0).card =
        Nat.card {t : Multiplicative (ZMod (p ^ cov.M)) // φM t = ofAdd target} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hc := Fintype.card_congr (Equiv.subtypeEquiv Multiplicative.ofAdd
        (p := fun t : ZMod (p ^ cov.M) => g (shift t b.1) = 0)
        (q := fun z : Multiplicative (ZMod (p ^ cov.M)) => φM z = ofAdd target)
        fun t => by rw [hiff t]; exact ⟨fun h => congrArg ofAdd h, fun h => ofAdd.injective h⟩)
      simpa [Fintype.card_subtype] using hc
    rw [hfilt, hpull]
  -- Double-count `(t, b) ∈ ZMod (p ^ cov.M) × Fib` with `g (shift t b) = 0`.
  have := Fintype.ofFinite Fib
  let S := (Finset.univ : Finset (ZMod (p ^ cov.M) × Fib)).filter fun p => g (shift p.1 p.2.1) = 0
  have hS1 : S.card = p ^ cov.M *
      Nat.card {b : BoxDomain cov mW hm // boxModP cov hm eΩ b = ofAdd x ∧ g b = 0} := by
    have hsum : S.card = ∑ t : ZMod (p ^ cov.M),
        (Finset.univ.filter fun b : Fib => g (shift t b.1) = 0).card := by
      simp only [S, Finset.card_filter, Fintype.sum_prod_type]
    have hfib : ∀ t : ZMod (p ^ cov.M),
        (Finset.univ.filter fun b : Fib => g (shift t b.1) = 0).card =
        Nat.card {b : BoxDomain cov mW hm // boxModP cov hm eΩ b = ofAdd x ∧ g b = 0} :=
      fun t => by
      have hc := Fintype.card_congr (Equiv.subtypeEquiv
        (Equiv.ofBijective (shiftF t) (hshiftF_bij t))
        (p := fun b : Fib => g (shift t b.1) = 0) (q := fun b : Fib => g b.1 = 0)
        fun _ => Iff.rfl)
      have heq : Nat.card {b : Fib // g b.1 = 0} =
          Nat.card {b : BoxDomain cov mW hm // boxModP cov hm eΩ b = ofAdd x ∧ g b = 0} :=
        Nat.card_congr
          { toFun := fun b => ⟨b.1.1, b.1.2, b.2⟩
            invFun := fun b => ⟨⟨b.1, b.2.1⟩, b.2.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [← heq, Nat.card_eq_fintype_card]
      simpa [Fintype.card_subtype] using hc
    rw [hsum]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  have hS2 : p ^ (l - 1) * S.card = p ^ cov.M * Nat.card Fib := by
    have hsum : S.card = ∑ b : Fib,
        (Finset.univ.filter fun t : ZMod (p ^ cov.M) => g (shift t b.1) = 0).card := by
      simp only [S, Finset.card_filter]
      exact Fintype.sum_prod_type_right _
    rw [hsum, Finset.mul_sum]
    simp_rw [hcount_t, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Nat.card_eq_fintype_card, mul_comm]
  have hpos : 0 < p ^ cov.M := pow_pos hp.pos _
  refine Nat.eq_of_mul_eq_mul_left hpos ?_
  calc p ^ cov.M * (p ^ (l - 1) * Nat.card {b : BoxDomain cov mW hm //
          boxModP cov hm eΩ b = ofAdd x ∧ g b = 0})
      = p ^ (l - 1) * S.card := by rw [hS1]; ring
    _ = p ^ cov.M * Nat.card Fib := hS2

/-- **Two-vector affine bilinear lifting (Lemma 6.4):** when `3 ≤ l ≤ cov.M`, `k₀ ∈ M₀`,
and `g b ≡ 0 (mod p ^ 2)` on the entire mod-`p` fibre `boxModP⁻¹(x)` (where `x` vanishes on
all `M₀` `S_nondeg`-coords), varying the 4 coordinates `(2k₀, 0/1)` and `(2k₀+1, 0/1)` by
multiples of `p` yields `(p ^ 2 - 1) * |fib x| ≤ p ^ l * |{b ∈ fib x | g b = 0}|`! -/
public theorem two_vec_lift_fibre_card [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} (hq : 2 * q ≤ mW) (hq_pos : 0 < q) (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ)
    {y : G} {S : Submodule (ZMod p) (Lspace p G r)}
    (cov : ContractionCover p r y S)
    (eΩ : OmegaSub p G r ≃* Multiplicative (Fin (sI p G r) → ZMod p))
    (lam1 : YRow cov mW (by omega))
    {N a l : ℕ} (hal : a + l = N) (hl3 : 3 ≤ l) (hNM : N ≤ cov.M)
    (πC : letI := ESubCommGroup p h3 r
      ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) (QuotientGroup.mk' (commutator G) y) →*
        Multiplicative (ZMod (p ^ N)))
    (lamC : Pspace p h3 r →ₗ[ZMod p] ZMod p)
    (_hlamC_ker : ∀ z, lamC (betaPlus p h3 r
      (lspaceMk p r (QuotientGroup.mk' (commutator G) y)) z) = 0)
    (hlamC_F : letI := ESubCommGroup p h3 r
      ∀ z : ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) (QuotientGroup.mk' (commutator G) y),
        ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (toAdd (πC z)) =
          lamC (EspaceToPspace p h3 r
            ((espaceEquivContrFModP h3 eD hr hpr1_n (f ⟨0, hq_pos⟩)
              (QuotientGroup.mk' (commutator G) y)).symm (ModPVec.mk p z))))
    (h2s : 2 ≤ sI p G r - 1)
    (h01 : lamC (betaPlus p h3 r (cov.bS ⟨0, by omega⟩).1 (cov.bS ⟨1, by omega⟩).1) = 1)
    (fk' : Fin q → ℤ) (soc : (Fin (boxDim cov mW) → ZMod p) → ZMod p)
    (k₀ : Fin q) (hk₀_pos : 0 < k₀.val) (hk₀_unit : ¬ (p : ℤ) ∣ fk' k₀)
    (x : Fin (boxDim cov mW) → ZMod p)
    (hx_rad : ∀ b : BoxDomain cov mW (by omega), boxModP cov (by omega) eΩ b = ofAdd x →
      letI := commutatorQuotientCommGroup G
      (∀ w ∈ S, lamC (betaPlus p h3 r
        (lspaceMk p r (boxToV cov (by omega) lam1 b
          ⟨⟨2 * k₀.val, by omega⟩, by
            intro h; have := congrArg Fin.val h; dsimp at this; omega⟩))
        w) = 0) ∧
      (∀ w ∈ S, lamC (betaPlus p h3 r
        (lspaceMk p r (boxToV cov (by omega) lam1 b
          ⟨⟨2 * k₀.val + 1, by omega⟩, by
            intro h; have := congrArg Fin.val h; dsimp at this; omega⟩))
        w) = 0))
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
            ZMod.castHom (pow_dvd_pow p (show l ≤ N by omega)) (ZMod (p ^ l))
              (toAdd (πC (contrMk h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
                (pairPowE p h3 eD hr (v ⟨2 * k.val, by omega⟩)
                  (v ⟨2 * k.val + 1, by omega⟩))))))
    (hg_p2 : ∀ b : BoxDomain cov mW (by omega), boxModP cov (by omega) eΩ b = ofAdd x →
      ZMod.castHom (pow_dvd_pow p (show 2 ≤ l by omega)) (ZMod (p ^ 2)) (g b) = 0) :
    (p ^ 2 - 1) * Nat.card {b : BoxDomain cov mW (by omega) //
        boxModP cov (by omega) eΩ b = ofAdd x} ≤
      p ^ l * Nat.card {b : BoxDomain cov mW (by omega) //
        boxModP cov (by omega) eΩ b = ofAdd x ∧ g b = 0} := by
  classical
  let := commutatorQuotientCommGroup G
  let := ESubCommGroup p h3 r
  have hp : p.Prime := Fact.out
  have hm : 0 < mW := by omega
  have hlM : l ≤ cov.M := by omega
  have hl2M : l - 2 ≤ cov.M := by omega
  have : NeZero (p ^ cov.M) := ⟨pow_ne_zero cov.M hp.ne_zero⟩
  have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.ne_zero⟩
  have : NeZero (p ^ l) := ⟨pow_ne_zero l hp.ne_zero⟩
  have : NeZero (p ^ (l - 2)) := ⟨pow_ne_zero (l - 2) hp.ne_zero⟩
  let yV := QuotientGroup.mk' (commutator G) y
  let cMk := contrMk h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
  let γP (u w : G ⧸ commutator G) : ZMod (p ^ l) :=
    ZMod.castHom (pow_dvd_pow p (show l ≤ N by omega)) (ZMod (p ^ l))
      (toAdd (πC (cMk (pairPowE p h3 eD hr u w))))
  have hγP_cast : ∀ u w, ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (γP u w) =
      lamC (betaPlus p h3 r (lspaceMk p r u) (lspaceMk p r w)) := fun u w => by
    dsimp only [γP]
    rw [cast_zmod_pow_one (show 1 ≤ l by omega) (show l ≤ N by omega),
      hlamC_F, ← espaceEquivContrFModP_mk, LinearEquiv.symm_apply_apply,
      EspaceToPspace_pairPowE h3 eD hr]
  have hγP_mul_left : ∀ u₁ u₂ w, γP (u₁ * u₂) w = γP u₁ w + γP u₂ w :=
    fun u₁ u₂ w => by
    dsimp only [γP]
    rw [map_mul (pairPowE p h3 eD hr), MonoidHom.mul_apply, map_mul cMk, map_mul πC, toAdd_mul,
      map_add]
  have hγP_mul_right : ∀ u w₁ w₂, γP u (w₁ * w₂) = γP u w₁ + γP u w₂ :=
    fun u w₁ w₂ => by
    dsimp only [γP]
    rw [map_mul (pairPowE p h3 eD hr u), map_mul cMk, map_mul πC, toAdd_mul, map_add]
  have hγP_pow_left : ∀ u (n : ℕ) w, γP (u ^ n) w = (n : ZMod (p ^ l)) * γP u w :=
    fun u n w => by
    dsimp only [γP]
    rw [map_pow (pairPowE p h3 eD hr), MonoidHom.pow_apply, map_pow cMk, map_pow πC, toAdd_pow,
      map_nsmul, nsmul_eq_mul]
  have hγP_pow_right : ∀ u w (n : ℕ), γP u (w ^ n) = (n : ZMod (p ^ l)) * γP u w :=
    fun u w n => by
    dsimp only [γP]
    rw [map_pow (pairPowE p h3 eD hr u), map_pow cMk, map_pow πC, toAdd_pow, map_nsmul,
      nsmul_eq_mul]
  have hγP_self : ∀ u, γP u u = 0 := fun u => by
    dsimp only [γP]
    rw [pairPowE_self h3 eD hr u, map_one, map_one, toAdd_one, map_zero]
  have hγP_antisymm : ∀ u w, γP w u = - γP u w := fun u w => by
    dsimp only [γP]
    rw [pairPowE_antisymm h3 eD hr u w, map_inv, map_inv, toAdd_inv, map_neg]
  let i₀ : {i : Fin mW // i ≠ ⟨0, hm⟩} :=
    ⟨⟨2 * k₀.val, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp at this; omega⟩
  let i₁ : {i : Fin mW // i ≠ ⟨0, hm⟩} :=
    ⟨⟨2 * k₀.val + 1, by omega⟩, by
      intro h; have := congrArg Fin.val h; dsimp at this; omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by
    intro h; have := congrArg (fun z => z.1.val) h; dsimp [i₀, i₁] at this; omega
  let a₀ : Fin (sI p G r - 1) := ⟨0, by omega⟩
  let a₁ : Fin (sI p G r - 1) := ⟨1, by omega⟩
  have ha₀₁ : a₀ ≠ a₁ := by
    intro h; have := congrArg Fin.val h; dsimp [a₀, a₁] at this; omega
  let RM := ZMod (p ^ cov.M)
  let Z4 := (RM × RM) × (RM × RM)
  let shift4 (z : Z4) (b : BoxDomain cov mW hm) : BoxDomain cov mW hm :=
    (b.1, fun i =>
      if i = i₀ then
        (fun a =>
          if a = a₀ then (b.2 i).1 a * ofAdd (((p : ℕ) : RM) * z.1.1)
          else if a = a₁ then (b.2 i).1 a * ofAdd (((p : ℕ) : RM) * z.1.2)
          else (b.2 i).1 a, (b.2 i).2)
      else if i = i₁ then
        (fun a =>
          if a = a₀ then (b.2 i).1 a * ofAdd (((p : ℕ) : RM) * z.2.1)
          else if a = a₁ then (b.2 i).1 a * ofAdd (((p : ℕ) : RM) * z.2.2)
          else (b.2 i).1 a, (b.2 i).2)
      else b.2 i)
  have hshift4_mod : ∀ z b, boxModP cov hm eΩ (shift4 z b) = boxModP cov hm eΩ b :=
    fun z b => by
    apply toAdd.injective; funext idx
    obtain ⟨s, rfl⟩ := (boxIdxEquiv cov hm).surjective idx
    have hkill : ∀ (u : Multiplicative RM) (t : RM),
        ZMod.castHom (dvd_pow_self p (by have := cov.hM2; omega)) (ZMod p)
          (toAdd (u * ofAdd (((p : ℕ) : RM) * t))) =
        ZMod.castHom (dvd_pow_self p (by have := cov.hM2; omega)) (ZMod p) (toAdd u) :=
      fun u t => by
      rw [toAdd_mul, toAdd_ofAdd, map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul,
        add_zero]
    rcases s with a | ⟨i, a | c⟩
    · rw [boxModP_apply_inl, boxModP_apply_inl]
    · rw [boxModP_apply_inr_inl, boxModP_apply_inr_inl]
      dsimp only [shift4]
      by_cases h0 : i = i₀
      · simp only [h0, ↓reduceIte]
        by_cases ha0 : a = a₀
        · simp only [ha0, ↓reduceIte]; exact hkill _ _
        · simp only [ha0, ↓reduceIte]
          by_cases ha1 : a = a₁
          · simp only [ha1, ↓reduceIte]; exact hkill _ _
          · simp only [ha1, ↓reduceIte]
      · simp only [h0, ↓reduceIte]
        by_cases h1 : i = i₁
        · simp only [h1, ↓reduceIte]
          by_cases ha0 : a = a₀
          · simp only [ha0, ↓reduceIte]; exact hkill _ _
          · simp only [ha0, ↓reduceIte]
            by_cases ha1 : a = a₁
            · simp only [ha1, ↓reduceIte]; exact hkill _ _
            · simp only [ha1, ↓reduceIte]
        · simp only [h1, ↓reduceIte]
    · rw [boxModP_apply_inr_inr, boxModP_apply_inr_inr]
      dsimp only [shift4]
      by_cases h0 : i = i₀
      · simp only [h0, ↓reduceIte]
      · simp only [h0, ↓reduceIte]
        by_cases h1 : i = i₁ <;> simp only [h1, ↓reduceIte]
  have hshift4_add : ∀ z₁ z₂ b, shift4 z₁ (shift4 z₂ b) =
      shift4 ((z₁.1.1 + z₂.1.1, z₁.1.2 + z₂.1.2),
        (z₁.2.1 + z₂.2.1, z₁.2.2 + z₂.2.2)) b :=
    fun z₁ z₂ b => by
      refine Prod.ext rfl (funext fun i => ?_)
      dsimp only [shift4]
      by_cases h0 : i = i₀
      · simp only [h0, ↓reduceIte]
        refine Prod.ext (funext fun a => ?_) rfl
        by_cases ha0 : a = a₀
        · simp only [ha0, ↓reduceIte]
          rw [mul_assoc, ← ofAdd_add, ← mul_add, add_comm z₂.1.1]
        · simp only [ha0, ↓reduceIte]
          by_cases ha1 : a = a₁
          · simp only [ha1, ↓reduceIte]
            rw [mul_assoc, ← ofAdd_add, ← mul_add, add_comm z₂.1.2]
          · simp only [ha1, ↓reduceIte]
      · simp only [h0, ↓reduceIte]
        by_cases h1 : i = i₁
        · simp only [h1, ↓reduceIte]
          refine Prod.ext (funext fun a => ?_) rfl
          by_cases ha0 : a = a₀
          · simp only [ha0, ↓reduceIte]
            rw [mul_assoc, ← ofAdd_add, ← mul_add, add_comm z₂.2.1]
          · simp only [ha0, ↓reduceIte]
            by_cases ha1 : a = a₁
            · simp only [ha1, ↓reduceIte]
              rw [mul_assoc, ← ofAdd_add, ← mul_add, add_comm z₂.2.2]
            · simp only [ha1, ↓reduceIte]
        · simp only [h1, ↓reduceIte]
  have hshift4_zero : ∀ b, shift4 ((0, 0), (0, 0)) b = b := fun b => by
    refine Prod.ext rfl (funext fun i => ?_)
    dsimp only [shift4]
    by_cases h0 : i = i₀
    · simp only [h0, ↓reduceIte]
      refine Prod.ext (funext fun a => ?_) rfl
      by_cases ha0 : a = a₀
      · simp only [ha0, ↓reduceIte, mul_zero, ofAdd_zero, mul_one]
      · simp only [ha0, ↓reduceIte]
        by_cases ha1 : a = a₁
        · simp only [ha1, ↓reduceIte, mul_zero, ofAdd_zero, mul_one]
        · simp only [ha1, ↓reduceIte]
    · simp only [h0, ↓reduceIte]
      by_cases h1 : i = i₁
      · simp only [h1, ↓reduceIte]
        refine Prod.ext (funext fun a => ?_) rfl
        by_cases ha0 : a = a₀
        · simp only [ha0, ↓reduceIte, mul_zero, ofAdd_zero, mul_one]
        · simp only [ha0, ↓reduceIte]
          by_cases ha1 : a = a₁
          · simp only [ha1, ↓reduceIte, mul_zero, ofAdd_zero, mul_one]
          · simp only [ha1, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
  let Fib := {b : BoxDomain cov mW hm // boxModP cov hm eΩ b = ofAdd x}
  let shift4F (z : Z4) (b : Fib) : Fib := ⟨shift4 z b.1, (hshift4_mod z b.1).trans b.2⟩
  have hshift4F_bij : ∀ z, Function.Bijective (shift4F z) := fun z =>
    let nz : Z4 := ((-z.1.1, -z.1.2), (-z.2.1, -z.2.2))
    Function.bijective_iff_has_inverse.mpr ⟨shift4F nz,
      fun b => Subtype.ext (by
        change shift4 nz (shift4 z b.1) = b.1
        rw [hshift4_add]
        simp only [nz, neg_add_cancel]
        exact hshift4_zero b.1),
      fun b => Subtype.ext (by
        change shift4 z (shift4 nz b.1) = b.1
        rw [hshift4_add]
        simp only [nz, add_neg_cancel]
        exact hshift4_zero b.1)⟩
  -- Compute `boxToV` at `shift4 z b`.
  have hboxToV_other : ∀ z b (i : {i : Fin mW // i ≠ ⟨0, hm⟩}),
      i ≠ i₀ → i ≠ i₁ →
      boxToV cov hm lam1 (shift4 z b) i = boxToV cov hm lam1 b i := fun z b i h0 h1 => by
    simp [boxToV, shift4, h0, h1]
  have hboxToV_pair : ∀ z b (i : {i : Fin mW // i ≠ ⟨0, hm⟩}) (t₁ t₂ : RM),
      ((shift4 z b).2 i) =
        (fun a =>
          if a = a₀ then (b.2 i).1 a * ofAdd (((p : ℕ) : RM) * t₁)
          else if a = a₁ then (b.2 i).1 a * ofAdd (((p : ℕ) : RM) * t₂)
          else (b.2 i).1 a, (b.2 i).2) →
      boxToV cov hm lam1 (shift4 z b) i =
        boxToV cov hm lam1 b i *
          cov.eS a₀ ^ (((p : ℕ) : RM) * t₁).val *
          cov.eS a₁ ^ (((p : ℕ) : RM) * t₂).val := by
    intro z b i t₁ t₂ hbi
    change cov.psi (lam1 i, (shift4 z b).2 i) = _
    rw [hbi]
    have hprod : (∏ a : Fin (sI p G r - 1),
        zmodPowHom (cov.eS a) (cov.hV_exp (cov.eS a))
          (if a = a₀ then (b.2 i).1 a * ofAdd (((p : ℕ) : RM) * t₁)
           else if a = a₁ then (b.2 i).1 a * ofAdd (((p : ℕ) : RM) * t₂)
           else (b.2 i).1 a)) =
        (∏ a : Fin (sI p G r - 1),
          zmodPowHom (cov.eS a) (cov.hV_exp (cov.eS a)) ((b.2 i).1 a)) *
          cov.eS a₀ ^ (((p : ℕ) : RM) * t₁).val *
          cov.eS a₁ ^ (((p : ℕ) : RM) * t₂).val := by
      have hfactor : ∀ a : Fin (sI p G r - 1),
          zmodPowHom (cov.eS a) (cov.hV_exp (cov.eS a))
            (if a = a₀ then (b.2 i).1 a * ofAdd (((p : ℕ) : RM) * t₁)
             else if a = a₁ then (b.2 i).1 a * ofAdd (((p : ℕ) : RM) * t₂)
             else (b.2 i).1 a) =
          zmodPowHom (cov.eS a) (cov.hV_exp (cov.eS a)) ((b.2 i).1 a) *
            ((if a = a₀ then cov.eS a₀ ^ (((p : ℕ) : RM) * t₁).val else 1) *
             (if a = a₁ then cov.eS a₁ ^ (((p : ℕ) : RM) * t₂).val else 1)) := fun a => by
        by_cases h0 : a = a₀
        · subst h0
          simp only [↓reduceIte, ha₀₁]
          rw [map_mul, zmodPowHom_ofAdd, mul_one]
        · by_cases h1 : a = a₁
          · subst h1
            simp only [h0, ↓reduceIte]
            rw [map_mul, zmodPowHom_ofAdd, one_mul]
          · simp only [h0, h1, ↓reduceIte, mul_one]
      simp_rw [hfactor, Finset.prod_mul_distrib]
      have hp0 : (∏ a : Fin (sI p G r - 1),
          if a = a₀ then cov.eS a₀ ^ (((p : ℕ) : RM) * t₁).val else 1) =
          cov.eS a₀ ^ (((p : ℕ) : RM) * t₁).val := by simp
      have hp1 : (∏ a : Fin (sI p G r - 1),
          if a = a₁ then cov.eS a₁ ^ (((p : ℕ) : RM) * t₂).val else 1) =
          cov.eS a₁ ^ (((p : ℕ) : RM) * t₂).val := by simp
      rw [hp0, hp1, mul_assoc]
    change zmodPowHom yV (cov.hV_exp yV) (lam1 i) *
      ((∏ a, zmodPowHom (cov.eS a) (cov.hV_exp (cov.eS a))
          (if a = a₀ then (b.2 i).1 a * ofAdd (((p : ℕ) : RM) * t₁)
           else if a = a₁ then (b.2 i).1 a * ofAdd (((p : ℕ) : RM) * t₂)
           else (b.2 i).1 a)) *
        (∏ c, zmodPowHom (cov.σ c).1 (cov.hV_exp (cov.σ c).1) ((b.2 i).2 c))) =
      zmodPowHom yV (cov.hV_exp yV) (lam1 i) *
      ((∏ a, zmodPowHom (cov.eS a) (cov.hV_exp (cov.eS a)) ((b.2 i).1 a)) *
        (∏ c, zmodPowHom (cov.σ c).1 (cov.hV_exp (cov.σ c).1) ((b.2 i).2 c))) *
      cov.eS a₀ ^ (((p : ℕ) : RM) * t₁).val * cov.eS a₁ ^ (((p : ℕ) : RM) * t₂).val
    rw [hprod]; ac_rfl
  -- For each fixed `b : Fib`, count `z : Z4` with `g (shift4 z b) = 0` via
  -- `card_affine_bilin_zmod_pow`!
  have hcount_z : ∀ b : Fib,
      (p ^ 2 - 1) * (p ^ cov.M) ^ 4 ≤
        p ^ l * (Finset.univ.filter fun z : Z4 => g (shift4 z b.1) = 0).card := fun b => by
    let R := ZMod (p ^ (l - 2))
    let castM2 : RM →+* R := ZMod.castHom (pow_dvd_pow p hl2M) R
    let castMl : RM →+* ZMod (p ^ l) := ZMod.castHom (pow_dvd_pow p hlM) (ZMod (p ^ l))
    let castl2 : ZMod (p ^ l) →+* R :=
      ZMod.castHom (pow_dvd_pow p (show l - 2 ≤ l by omega)) R
    let v₀ := boxToV cov hm lam1 b.1 i₀
    let v₁ := boxToV cov hm lam1 b.1 i₁
    obtain ⟨c₀, hc₀⟩ := exists_mulPowHom_two_of_cast_two hl3 (g b.1) (hg_p2 b.1 b.2)
    have hlin_p2 : ∀ (u w : G ⧸ commutator G),
        ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (γP u w) = 0 →
        ZMod.castHom (pow_dvd_pow p (show 2 ≤ l by omega)) (ZMod (p ^ 2))
          ((fk' k₀ : ZMod (p ^ l)) * (((p : ℕ) : ZMod (p ^ l)) * γP u w)) = 0 := by
      intro u w h0
      have hdvd : p ∣ (γP u w).val := (cast_zmod_p_eq_zero_iff_dvd (by omega) _).mp h0
      obtain ⟨m, hm'⟩ := exists_mul_p_of_cast_eq_zero (by omega) (γP u w) h0
      rw [hm', ← mul_assoc, ← mul_assoc]
      have hpp : (((p : ℕ) : ZMod (p ^ l)) * ((p : ℕ) : ZMod (p ^ l))) =
          ((p ^ 2 : ℕ) : ZMod (p ^ l)) := by rw [pow_two, Nat.cast_mul]
      rw [mul_assoc (fk' k₀ : ZMod (p ^ l)), hpp, map_mul, map_mul, map_natCast,
        ZMod.natCast_self, mul_zero, zero_mul]
    have hrad0 := (hx_rad b.1 b.2).1
    have hrad1 := (hx_rad b.1 b.2).2
    have hv1_a0 :
        ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (γP (cov.eS a₀) v₁) = 0 := by
      rw [hγP_cast, cov.heS, betaPlus_antisymm h3 r, map_neg, hrad1 _ (cov.bS a₀).2, neg_zero]
    have hv1_a1 :
        ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (γP (cov.eS a₁) v₁) = 0 := by
      rw [hγP_cast, cov.heS, betaPlus_antisymm h3 r, map_neg, hrad1 _ (cov.bS a₁).2, neg_zero]
    have hv0_a0 :
        ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (γP v₀ (cov.eS a₀)) = 0 := by
      rw [hγP_cast, cov.heS, hrad0 _ (cov.bS a₀).2]
    have hv0_a1 :
        ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (γP v₀ (cov.eS a₁)) = 0 := by
      rw [hγP_cast, cov.heS, hrad0 _ (cov.bS a₁).2]
    obtain ⟨a₁c, ha₁c⟩ := exists_mulPowHom_two_of_cast_two hl3 _ (hlin_p2 _ _ hv1_a0)
    obtain ⟨a₂c, ha₂c⟩ := exists_mulPowHom_two_of_cast_two hl3 _ (hlin_p2 _ _ hv1_a1)
    obtain ⟨b₁c, hb₁c⟩ := exists_mulPowHom_two_of_cast_two hl3 _ (hlin_p2 _ _ hv0_a0)
    obtain ⟨b₂c, hb₂c⟩ := exists_mulPowHom_two_of_cast_two hl3 _ (hlin_p2 _ _ hv0_a1)
    let γ : R := (fk' k₀ : R) * castl2 (γP (cov.eS a₀) (cov.eS a₁))
    have hγ_unit : IsUnit γ := by
      refine isUnit_of_cast_zmod_ne_zero (show 1 ≤ l - 2 by omega) γ ?_
      dsimp only [γ, castl2]
      rw [map_mul, map_intCast,
        cast_zmod_pow_one (show 1 ≤ l - 2 by omega) (show l - 2 ≤ l by omega),
        hγP_cast, cov.heS, cov.heS, h01, mul_one]
      intro h0; exact hk₀_unit ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
    -- Show `g (shift4 z b.1) = mulPowHom (2 + (l - 2) = l) (affine_bilin (castM2 z))`!
    have hmul2 : ∀ (c : R) (t : RM),
        mulPowHom (p := p) (show 2 + (l - 2) = l by omega) c * castMl t =
        mulPowHom (p := p) (show 2 + (l - 2) = l by omega) (c * castM2 t) := fun c t => by
      have ht : castMl t = (t.val : ZMod (p ^ l)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val t, map_natCast]
      have ht2 : castM2 t = (t.val : R) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val t, map_natCast]
      rw [ht, ht2, mul_comm _ (t.val : ZMod (p ^ l)), mul_comm _ (t.val : R),
        ← nsmul_eq_mul, ← nsmul_eq_mul]
      exact (map_nsmul _ t.val c).symm
    have hval_cast : ∀ t : RM, ((((p : ℕ) : RM) * t).val : ZMod (p ^ l)) =
        ((p : ℕ) : ZMod (p ^ l)) * castMl t := fun t => by
      have h1 : ((((p : ℕ) : RM) * t).val : ZMod (p ^ l)) =
          castMl (((p : ℕ) : RM) * t) := by
        conv_rhs => rw [← ZMod.natCast_zmod_val (((p : ℕ) : RM) * t), map_natCast]
      rw [h1, map_mul, map_natCast]
    have hg_shift4 : ∀ z : Z4, g (shift4 z b.1) =
        mulPowHom (p := p) (show 2 + (l - 2) = l by omega)
          (c₀ + a₁c * castM2 z.1.1 + a₂c * castM2 z.1.2 +
            (b₁c - γ * castM2 z.1.2) * castM2 z.2.1 +
            (b₂c + γ * castM2 z.1.1) * castM2 z.2.2) := fun z => by
      have hv0_eq : boxToV cov hm lam1 (shift4 z b.1) i₀ =
          v₀ * cov.eS a₀ ^ (((p : ℕ) : RM) * z.1.1).val *
            cov.eS a₁ ^ (((p : ℕ) : RM) * z.1.2).val :=
        hboxToV_pair z b.1 i₀ z.1.1 z.1.2 (by simp [shift4])
      have hv1_eq : boxToV cov hm lam1 (shift4 z b.1) i₁ =
          v₁ * cov.eS a₀ ^ (((p : ℕ) : RM) * z.2.1).val *
            cov.eS a₁ ^ (((p : ℕ) : RM) * z.2.2).val :=
        hboxToV_pair z b.1 i₁ z.2.1 z.2.2 (by simp [shift4, hi₀₁.symm])
      -- Compare `g (shift4 z b.1)` with `g b.1`: only the `k = k₀` term changes!
      have hdiff : g (shift4 z b.1) - g b.1 =
          (fk' k₀ : ZMod (p ^ l)) *
            (γP (boxToV cov hm lam1 (shift4 z b.1) i₀) (boxToV cov hm lam1 (shift4 z b.1) i₁) -
             γP v₀ v₁) := by
        rw [hg_def (shift4 z b.1), hg_def b.1, hshift4_mod]
        have hsub : ∀ A B C : ZMod (p ^ l), (A + B) - (A + C) = B - C := fun _ _ _ => by ring
        rw [hsub, ← Finset.sum_sub_distrib]
        have hk₀_mem :
            k₀ ∈ (Finset.univ : Finset (Fin q)).filter (fun k : Fin q => 0 < k.val) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀_pos⟩
        rw [Finset.sum_eq_single k₀]
        · have hw0 : ∀ b', withFirst hm yV (boxToV cov hm lam1 b') ⟨2 * k₀.val, by omega⟩ =
              boxToV cov hm lam1 b' i₀ := fun b' => by
            unfold withFirst; split_ifs with h
            · exact absurd h i₀.2
            · rfl
          have hw1 : ∀ b',
              withFirst hm yV (boxToV cov hm lam1 b') ⟨2 * k₀.val + 1, by omega⟩ =
              boxToV cov hm lam1 b' i₁ := fun b' => by
            unfold withFirst; split_ifs with h
            · exact absurd h i₁.2
            · rfl
          rw [hw0, hw1, hw0, hw1, ← mul_sub]
        · intro k hk hne
          have hkp : 0 < k.val := (Finset.mem_filter.mp hk).2
          have h2k_ne0 : (⟨2 * k.val, by omega⟩ : Fin mW) ≠ ⟨0, hm⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have h2k1_ne0 : (⟨2 * k.val + 1, by omega⟩ : Fin mW) ≠ ⟨0, hm⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hi_a : (⟨⟨2 * k.val, by omega⟩, h2k_ne0⟩ :
              {i : Fin mW // i ≠ ⟨0, hm⟩}) ≠ i₀ := by
            intro h; apply hne; ext
            have := congrArg (fun z => z.1.val) h; dsimp [i₀] at this; omega
          have hi_b : (⟨⟨2 * k.val, by omega⟩, h2k_ne0⟩ :
              {i : Fin mW // i ≠ ⟨0, hm⟩}) ≠ i₁ := by
            intro h; have := congrArg (fun z => z.1.val) h; dsimp [i₁] at this; omega
          have hi_c : (⟨⟨2 * k.val + 1, by omega⟩, h2k1_ne0⟩ :
              {i : Fin mW // i ≠ ⟨0, hm⟩}) ≠ i₀ := by
            intro h; have := congrArg (fun z => z.1.val) h; dsimp [i₀] at this; omega
          have hi_d : (⟨⟨2 * k.val + 1, by omega⟩, h2k1_ne0⟩ :
              {i : Fin mW // i ≠ ⟨0, hm⟩}) ≠ i₁ := by
            intro h; apply hne; ext
            have := congrArg (fun z => z.1.val) h; dsimp [i₁] at this; omega
          have heq1 : withFirst hm yV (boxToV cov hm lam1 (shift4 z b.1))
              ⟨2 * k.val, by omega⟩ =
              withFirst hm yV (boxToV cov hm lam1 b.1) ⟨2 * k.val, by omega⟩ := by
            unfold withFirst; split_ifs with h
            · rfl
            · exact hboxToV_other z b.1 ⟨_, h⟩ hi_a hi_b
          have heq2 : withFirst hm yV (boxToV cov hm lam1 (shift4 z b.1))
              ⟨2 * k.val + 1, by omega⟩ =
              withFirst hm yV (boxToV cov hm lam1 b.1) ⟨2 * k.val + 1, by omega⟩ := by
            unfold withFirst; split_ifs with h
            · rfl
            · exact hboxToV_other z b.1 ⟨_, h⟩ hi_c hi_d
          rw [heq1, heq2, sub_self]
        · intro h; exact absurd hk₀_mem h
      have hexp : γP (boxToV cov hm lam1 (shift4 z b.1) i₀)
            (boxToV cov hm lam1 (shift4 z b.1) i₁) - γP v₀ v₁ =
          ((p : ℕ) : ZMod (p ^ l)) * castMl z.1.1 * γP (cov.eS a₀) v₁ +
          ((p : ℕ) : ZMod (p ^ l)) * castMl z.1.2 * γP (cov.eS a₁) v₁ +
          ((p : ℕ) : ZMod (p ^ l)) * castMl z.2.1 * γP v₀ (cov.eS a₀) +
          ((p : ℕ) : ZMod (p ^ l)) * castMl z.2.2 * γP v₀ (cov.eS a₁) +
          ((p ^ 2 : ℕ) : ZMod (p ^ l)) *
            (castMl z.1.1 * castMl z.2.2 - castMl z.1.2 * castMl z.2.1) *
            γP (cov.eS a₀) (cov.eS a₁) := by
        rw [hv0_eq, hv1_eq]
        simp only [hγP_mul_left, hγP_mul_right, hγP_pow_left, hγP_pow_right, hγP_self,
          hγP_antisymm (cov.eS a₀) (cov.eS a₁), hval_cast]
        rw [pow_two, Nat.cast_mul]
        ring
      have hg_eq : g (shift4 z b.1) = g b.1 + (g (shift4 z b.1) - g b.1) :=
        (add_sub_cancel _ _).symm
      rw [hg_eq, hdiff, hexp, hc₀]
      have hcross : (fk' k₀ : ZMod (p ^ l)) * (((p ^ 2 : ℕ) : ZMod (p ^ l)) *
          (castMl z.1.1 * castMl z.2.2 - castMl z.1.2 * castMl z.2.1) *
          γP (cov.eS a₀) (cov.eS a₁)) =
          mulPowHom (p := p) (show 2 + (l - 2) = l by omega)
            (γ * (castM2 z.1.1 * castM2 z.2.2 - castM2 z.1.2 * castM2 z.2.1)) := by
        have h1 : (fk' k₀ : ZMod (p ^ l)) * (((p ^ 2 : ℕ) : ZMod (p ^ l)) *
            (castMl z.1.1 * castMl z.2.2 - castMl z.1.2 * castMl z.2.1) *
            γP (cov.eS a₀) (cov.eS a₁)) =
            (p : ZMod (p ^ l)) ^ 2 * ((fk' k₀ : ZMod (p ^ l)) * γP (cov.eS a₀) (cov.eS a₁) *
              (castMl z.1.1 * castMl z.2.2 - castMl z.1.2 * castMl z.2.1)) := by
          push_cast; ring
        rw [h1, ← mulPowHom_cast (p := p) (show 2 + (l - 2) = l by omega)]
        congr 1
        dsimp only [γ, castl2, castMl, castM2]
        rw [map_mul, map_mul, map_sub, map_mul, map_mul, map_intCast,
          cast_zmod_pow_comp (show l - 2 ≤ l by omega) hlM,
          cast_zmod_pow_comp (show l - 2 ≤ l by omega) hlM,
          cast_zmod_pow_comp (show l - 2 ≤ l by omega) hlM,
          cast_zmod_pow_comp (show l - 2 ≤ l by omega) hlM]
      have hre : (fk' k₀ : ZMod (p ^ l)) *
          (((p : ℕ) : ZMod (p ^ l)) * castMl z.1.1 * γP (cov.eS a₀) v₁ +
           ((p : ℕ) : ZMod (p ^ l)) * castMl z.1.2 * γP (cov.eS a₁) v₁ +
           ((p : ℕ) : ZMod (p ^ l)) * castMl z.2.1 * γP v₀ (cov.eS a₀) +
           ((p : ℕ) : ZMod (p ^ l)) * castMl z.2.2 * γP v₀ (cov.eS a₁) +
           ((p ^ 2 : ℕ) : ZMod (p ^ l)) *
             (castMl z.1.1 * castMl z.2.2 - castMl z.1.2 * castMl z.2.1) *
             γP (cov.eS a₀) (cov.eS a₁)) =
          ((fk' k₀ : ZMod (p ^ l)) * (((p : ℕ) : ZMod (p ^ l)) * γP (cov.eS a₀) v₁)) *
            castMl z.1.1 +
          ((fk' k₀ : ZMod (p ^ l)) * (((p : ℕ) : ZMod (p ^ l)) * γP (cov.eS a₁) v₁)) *
            castMl z.1.2 +
          ((fk' k₀ : ZMod (p ^ l)) * (((p : ℕ) : ZMod (p ^ l)) * γP v₀ (cov.eS a₀))) *
            castMl z.2.1 +
          ((fk' k₀ : ZMod (p ^ l)) * (((p : ℕ) : ZMod (p ^ l)) * γP v₀ (cov.eS a₁))) *
            castMl z.2.2 +
          (fk' k₀ : ZMod (p ^ l)) * (((p ^ 2 : ℕ) : ZMod (p ^ l)) *
            (castMl z.1.1 * castMl z.2.2 - castMl z.1.2 * castMl z.2.1) *
            γP (cov.eS a₀) (cov.eS a₁)) := by ring
      rw [hre, ha₁c, ha₂c, hb₁c, hb₂c, hmul2, hmul2, hmul2, hmul2, hcross]
      rw [← map_add, ← map_add, ← map_add, ← map_add, ← map_add]
      congr 1; ring
    -- Apply `card_affine_bilin_zmod_pow` on `R = ZMod (p ^ (l - 2))` and pull back via `castM2⁴`.
    have hbilin := card_affine_bilin_zmod_pow (p := p) (show 1 ≤ l - 2 by omega)
      c₀ a₁c a₂c b₁c b₂c γ hγ_unit
    let ψ4 : Multiplicative Z4 →* Multiplicative ((R × R) × (R × R)) :=
      MonoidHom.mk' (fun u => ofAdd ((castM2 (toAdd u).1.1, castM2 (toAdd u).1.2),
        (castM2 (toAdd u).2.1, castM2 (toAdd u).2.2))) fun u₁ u₂ => by
        apply toAdd.injective
        rw [toAdd_mul, toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd]
        exact Prod.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))
          (Prod.ext (map_add _ _ _) (map_add _ _ _))
    have hψ4_surj : Function.Surjective ψ4 := fun w => by
      obtain ⟨x₁, hx₁⟩ := ZMod.ringHom_surjective castM2 (toAdd w).1.1
      obtain ⟨x₂, hx₂⟩ := ZMod.ringHom_surjective castM2 (toAdd w).1.2
      obtain ⟨y₁, hy₁⟩ := ZMod.ringHom_surjective castM2 (toAdd w).2.1
      obtain ⟨y₂, hy₂⟩ := ZMod.ringHom_surjective castM2 (toAdd w).2.2
      refine ⟨ofAdd ((x₁, x₂), (y₁, y₂)), toAdd.injective ?_⟩
      simp [ψ4, hx₁, hx₂, hy₁, hy₂]
    let P_R : Multiplicative ((R × R) × (R × R)) → Prop := fun w =>
      c₀ + a₁c * (toAdd w).1.1 + a₂c * (toAdd w).1.2 +
        (b₁c - γ * (toAdd w).1.2) * (toAdd w).2.1 +
        (b₂c + γ * (toAdd w).1.1) * (toAdd w).2.2 = 0
    have hpull := card_pullback_mul ψ4 hψ4_surj P_R
    have hcard_Z4 : Nat.card (Multiplicative Z4) = (p ^ cov.M) ^ 4 := by
      dsimp only [Z4, RM]
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_prod, Nat.card_zmod]
      ring
    have hcard_R4 : Nat.card (Multiplicative ((R × R) × (R × R))) = (p ^ (l - 2)) ^ 4 := by
      dsimp only [R]
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_prod, Nat.card_zmod]
      ring
    let eR4 : ((R × R) × (R × R)) ≃ (R × R × R × R) :=
      { toFun := fun z => (z.1.1, z.1.2, z.2.1, z.2.2)
        invFun := fun q => ((q.1, q.2.1), (q.2.2.1, q.2.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcard_PR : Nat.card {w : Multiplicative ((R × R) × (R × R)) // P_R w} =
        (Finset.univ.filter fun q : R × R × R × R =>
          c₀ + a₁c * q.1 + a₂c * q.2.1 +
            (b₁c - γ * q.2.1) * q.2.2.1 + (b₂c + γ * q.1) * q.2.2.2 = 0).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hc := Fintype.card_congr (Equiv.subtypeEquiv (Multiplicative.toAdd.trans eR4)
        (p := P_R) (q := fun q : R × R × R × R =>
          c₀ + a₁c * q.1 + a₂c * q.2.1 +
            (b₁c - γ * q.2.1) * q.2.2.1 + (b₂c + γ * q.1) * q.2.2.2 = 0)
        fun _ => Iff.rfl)
      simpa [Fintype.card_subtype] using hc
    have hcard_Z4_sol : Nat.card {u : Multiplicative Z4 // P_R (ψ4 u)} =
        (Finset.univ.filter fun z : Z4 => g (shift4 z b.1) = 0).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hc := Fintype.card_congr (Equiv.subtypeEquiv Multiplicative.toAdd
        (p := fun u => P_R (ψ4 u)) (q := fun z : Z4 => g (shift4 z b.1) = 0)
        fun u => by
          rw [hg_shift4 (toAdd u)]
          constructor
          · intro h
            have h0 : c₀ + a₁c * castM2 (toAdd u).1.1 + a₂c * castM2 (toAdd u).1.2 +
                (b₁c - γ * castM2 (toAdd u).1.2) * castM2 (toAdd u).2.1 +
                (b₂c + γ * castM2 (toAdd u).1.1) * castM2 (toAdd u).2.2 = 0 := h
            rw [h0, map_zero]
          · intro h
            exact mulPowHom_injective (p := p) (show 2 + (l - 2) = l by omega)
              (h.trans (map_zero _).symm))
      simpa [Fintype.card_subtype] using hc
    rw [hcard_R4, hcard_Z4, hcard_PR, hcard_Z4_sol] at hpull
    have hexp_eq : (p ^ (l - 2)) ^ 4 = p ^ (3 * (l - 2) - 2) * p ^ l := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have hpos3 : 0 < p ^ (3 * (l - 2) - 2) := pow_pos hp.pos _
    refine Nat.le_of_mul_le_mul_left ?_ hpos3
    calc p ^ (3 * (l - 2) - 2) * ((p ^ 2 - 1) * (p ^ cov.M) ^ 4)
        = (p ^ 2 - 1) * p ^ (3 * (l - 2) - 2) * (p ^ cov.M) ^ 4 := by ring
      _ ≤ (Finset.univ.filter fun q : R × R × R × R =>
            c₀ + a₁c * q.1 + a₂c * q.2.1 +
              (b₁c - γ * q.2.1) * q.2.2.1 + (b₂c + γ * q.1) * q.2.2.2 = 0).card *
          (p ^ cov.M) ^ 4 := Nat.mul_le_mul_right _ hbilin
      _ = (p ^ (l - 2)) ^ 4 * (Finset.univ.filter fun z : Z4 => g (shift4 z b.1) = 0).card := by
          rw [mul_comm, ← hpull]
      _ = p ^ (3 * (l - 2) - 2) *
          (p ^ l * (Finset.univ.filter fun z : Z4 => g (shift4 z b.1) = 0).card) := by
          rw [hexp_eq]; ring
  -- Double-count `(z, b) ∈ Z4 × Fib` with `g (shift4 z b) = 0`.
  have := Fintype.ofFinite Fib
  let S4 := (Finset.univ : Finset (Z4 × Fib)).filter fun u => g (shift4 u.1 u.2.1) = 0
  have hS1 : S4.card = (p ^ cov.M) ^ 4 *
      Nat.card {b : BoxDomain cov mW hm // boxModP cov hm eΩ b = ofAdd x ∧ g b = 0} := by
    have hsum : S4.card = ∑ z : Z4,
        (Finset.univ.filter fun b : Fib => g (shift4 z b.1) = 0).card := by
      simp only [S4, Finset.card_filter, Fintype.sum_prod_type]
    have hfib : ∀ z : Z4,
        (Finset.univ.filter fun b : Fib => g (shift4 z b.1) = 0).card =
        Nat.card {b : BoxDomain cov mW hm // boxModP cov hm eΩ b = ofAdd x ∧ g b = 0} :=
      fun z => by
      have hc := Fintype.card_congr (Equiv.subtypeEquiv
        (Equiv.ofBijective (shift4F z) (hshift4F_bij z))
        (p := fun b : Fib => g (shift4 z b.1) = 0) (q := fun b : Fib => g b.1 = 0)
        fun _ => Iff.rfl)
      have heq : Nat.card {b : Fib // g b.1 = 0} =
          Nat.card {b : BoxDomain cov mW hm // boxModP cov hm eΩ b = ofAdd x ∧ g b = 0} :=
        Nat.card_congr
          { toFun := fun b => ⟨b.1.1, b.1.2, b.2⟩
            invFun := fun b => ⟨⟨b.1, b.2.1⟩, b.2.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [← heq, Nat.card_eq_fintype_card]
      simpa [Fintype.card_subtype] using hc
    rw [hsum]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    congr 1
    dsimp only [Z4, RM]; simp only [Fintype.card_prod, ZMod.card]; ring
  have hS2 : (p ^ 2 - 1) * (p ^ cov.M) ^ 4 * Nat.card Fib ≤ p ^ l * S4.card := by
    have hsum : S4.card = ∑ b : Fib,
        (Finset.univ.filter fun z : Z4 => g (shift4 z b.1) = 0).card := by
      simp only [S4, Finset.card_filter]
      exact Fintype.sum_prod_type_right _
    rw [hsum, Finset.mul_sum]
    calc (p ^ 2 - 1) * (p ^ cov.M) ^ 4 * Nat.card Fib
        = ∑ _b : Fib, (p ^ 2 - 1) * (p ^ cov.M) ^ 4 := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card, mul_comm]
      _ ≤ ∑ b : Fib, p ^ l * (Finset.univ.filter fun z : Z4 => g (shift4 z b.1) = 0).card :=
          Finset.sum_le_sum fun b _ => hcount_z b
  have hposM4 : 0 < (p ^ cov.M) ^ 4 := pow_pos (pow_pos hp.pos _) 4
  refine Nat.le_of_mul_le_mul_left ?_ hposM4
  calc (p ^ cov.M) ^ 4 * ((p ^ 2 - 1) * Nat.card Fib)
      = (p ^ 2 - 1) * (p ^ cov.M) ^ 4 * Nat.card Fib := by ring
    _ ≤ p ^ l * S4.card := hS2
    _ = (p ^ cov.M) ^ 4 * (p ^ l * Nat.card {b : BoxDomain cov mW hm //
          boxModP cov hm eΩ b = ofAdd x ∧ g b = 0}) := by rw [hS1]; ring

end RegularAndSingular

end AmitClass3Rank2
