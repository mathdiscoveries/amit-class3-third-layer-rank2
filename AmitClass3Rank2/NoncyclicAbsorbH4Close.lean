/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.NoncyclicAbsorbH4
public import AmitClass3Rank2.NoncyclicAbsorbH4Irred
public import AmitClass3Rank2.NoncyclicAbsorbH4Jordan
public import AmitClass3Rank2.NoncyclicAbsorbH4L1m1
public import AmitClass3Rank2.NoncyclicAbsorbH4L2
public import AmitClass3Rank2.NoncyclicAbsorbH4Orbits
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Case `h = 4` of Eq. (R13.1) of the appendix: closing the five orbits

`exists_h4NormalForm` puts `Γ(V) ≤ Hom(W, 𝔽_p²)` into one of the five orbit normal forms
`diag`, `jordan`, `irred c₁ c₂`, `l1m1`, `l2`.  Each orbit module gives either
`PartialSplit alg 1` or `β(V, K) = 0`; in the second case `partialSplit_h4_zeroK` gives
`PartialSplit alg 1` directly.  `absorbAlg_density_of_partial_split` then closes Eq. (R13.1) of the appendix
with density `≥ p ^ (-5)`.
-/

public section

namespace AmitClass3Rank2

/-- Orbit dispatch for `h = 4`: in any normal form, either `PartialSplit alg 1` holds or
`β(V, K) = 0`. -/
theorem h4_split_of_normalForm {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W]
    (alg : AbsorbAlg p V W) (hW : Module.finrank (ZMod p) W = 3)
    {o : H4Orbit p} {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p}
    (hn : IsH4NormalForm alg o e w χ) :
    PartialSplit alg 1 ∨ ∀ v, ∀ k ∈ alg.actionKer, alg.β v k = 0 := by
  have : Module.Finite (ZMod p) V := Module.Finite.of_finite
  obtain ⟨hv, he, hc, hw, hsep, htab⟩ := hn
  cases o with
  | diag => exact h4_diag_split alg he hc hw hW hsep htab
  | jordan => exact h4_jordan_split alg he hc hw hW hsep htab
  | irred c₁ c₂ => exact h4_irred_split alg hv he hc hw hW hsep htab
  | l1m1 => exact h4_l1m1_split alg he hc hw hW hsep htab
  | l2 => exact h4_l2_split alg hc hw hW htab

/-- Case `h = 4` of Eq. (R13.1) of the appendix (`dim W = 3`, `conjRank = 4`, `d(χ) ≥ 2` for every `χ ≠ 0`,
all `p ≥ 2`, arbitrary `K`): `PartialSplit alg 1` holds. -/
theorem partialSplit_of_conjRank_four {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W) (hW : Module.finrank (ZMod p) W = 3)
    (hh4 : alg.conjRank = 4)
    (hd2 : ∀ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 → 2 ≤ alg.funcRank χ) :
    PartialSplit alg 1 := by
  obtain ⟨o, e, w, χ, hn⟩ := exists_h4NormalForm alg hW hh4 hd2
  rcases h4_split_of_normalForm alg hW hn with hs | hβK
  · exact hs
  · exact partialSplit_h4_zeroK alg hW hh4 hd2 hβK

/-- Case `h = 4` of Eq. (R13.1) of the appendix: `|X × V^m| ≤ p ^ 5 * #{evalAbsorb = 0}`. -/
theorem absorbAlg_density_of_conjRank_four {p : ℕ} [Fact p.Prime] {V W X : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    [AddCommGroup X] [Module (ZMod p) X] [Finite X]
    (alg : AbsorbAlg p V W) (hW : Module.finrank (ZMod p) W = 3)
    (hh4 : alg.conjRank = 4)
    (hd2 : ∀ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 → 2 ≤ alg.funcRank χ)
    (α : X →ₗ[ZMod p] (ZMod p × ZMod p)) (ι : X →ₗ[ZMod p] W)
    {m : ℕ} (b : Fin m → ZMod p) (c : Fin m → Fin m → Fin m → ZMod p) :
    Nat.card (X × (Fin m → V)) ≤ p ^ 5 *
      Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} :=
  absorbAlg_density_of_partial_split alg (partialSplit_of_conjRank_four alg hW hh4 hd2) α ι b c

end AmitClass3Rank2
