/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.NoncyclicAbsorbH3CoreSetup
public import AmitClass3Rank2.NoncyclicAbsorbH3P2
public import AmitClass3Rank2.NoncyclicAbsorbH3P5
public import AmitClass3Rank2.NoncyclicAbsorbH3PartB
public import AmitClass3Rank2.NoncyclicAbsorbH3Split

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases

/-!
# Case `h = 3` of Eq. (R13.1) of the appendix: assembly across all primes `p ≥ 2`

Assembles `absorbAlg_density_of_conjRank_three`:
- `β(V, K) ≠ 0` → `absorbAlg_density_of_conjRank_three_betaK_ne_zero` (`NoncyclicAbsorbH3PartB`);
- `β(V, K) = 0` with a pencil eigenvector → `partialSplit_of_eigen` (`NoncyclicAbsorbH3Split`);
- `β(V, K) = 0`, regular elliptic pencil:
  - `p = 3` → `partialSplit_of_conjRank_three_p3` (`NoncyclicAbsorbH3Split`),
  - `p = 2` → `cubic_bound_p2` (`NoncyclicAbsorbH3P2`),
  - `p ≥ 5` → `cubic_bound_p5` (`NoncyclicAbsorbH3P5`).
-/

public section

namespace AmitClass3Rank2

open Matrix

/-- **Eq. (R13.1) of the appendix for `h = 3` (all primes `p ≥ 2`, arbitrary `K`, `dim W = 3`, `min d(χ) ≥ 2`):**
`|X × V^m| ≤ p ^ 5 * #{evalAbsorb = 0}`. -/
theorem absorbAlg_density_of_conjRank_three {p : ℕ} [Fact p.Prime] {V W X : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    [AddCommGroup X] [Module (ZMod p) X] [Finite X]
    (alg : AbsorbAlg p V W) (hW : Module.finrank (ZMod p) W = 3)
    (hh3 : alg.conjRank = 3)
    (hd2 : ∀ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 → 2 ≤ alg.funcRank χ)
    (α : X →ₗ[ZMod p] (ZMod p × ZMod p)) (ι : X →ₗ[ZMod p] W)
    {m : ℕ} (b : Fin m → ZMod p) (c : Fin m → Fin m → Fin m → ZMod p) :
    Nat.card (X × (Fin m → V)) ≤ p ^ 5 *
      Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} := by
  have : Module.Finite (ZMod p) V := Module.Finite.of_finite
  by_cases hβK : ∀ v : V, ∀ k ∈ alg.actionKer, alg.β v k = 0
  · obtain ⟨e, he, hc⟩ := exists_compl_ker_of_finrank_range alg.Γ hh3
    by_cases heig : ∃ (χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p) (n : Fin 3 → ZMod p) (μ : ZMod p),
        χ ≠ 0 ∧ n ≠ 0 ∧ h3Pencil alg e χ *ᵥ n = μ • n
    · obtain ⟨χ, n, μ, hχ, hn, hμ⟩ := heig
      refine absorbAlg_density_of_partial_split alg
        (partialSplit_of_eigen alg hβK he hc hχ hn (μ := μ) fun j => ?_) α ι b c
      rw [← h3Pencil_mulVec, hμ]
      rfl
    · push Not at heig
      have hfull : ∀ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 → alg.funcRank χ = 3 :=
        h3_funcRank_eq_three_of_no_eigen alg hW hβK he hc
          (fun χ hχ n hn μ => heig χ n μ hχ hn)
      have hp_prime : p.Prime := Fact.out
      by_cases hp3 : p = 3
      · subst hp3
        exact absorbAlg_density_of_partial_split alg
          (partialSplit_of_conjRank_three_p3 alg hh3 hβK) α ι b c
      let f₁ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p := LinearMap.fst _ _ _
      let f₂ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p := LinearMap.snd _ _ _
      let M₁ := h3Pencil alg e f₁
      let M₂ := h3Pencil alg e f₂
      have hM₁_tr : M₁.trace = 0 := h3Pencil_trace alg e f₁
      have hM₂_tr : M₂.trace = 0 := h3Pencil_trace alg e f₂
      have hno : ∀ s t : ZMod p, ¬(s = 0 ∧ t = 0) →
          ∀ v : Fin 3 → ZMod p, v ≠ 0 → ∀ μ : ZMod p, (s • M₁ + t • M₂) *ᵥ v ≠ μ • v := by
        intro s t hst v hv μ
        have hχ : s • f₁ + t • f₂ ≠ 0 := by
          intro h0; apply hst
          have h1 := LinearMap.congr_fun h0 (1, 0)
          have h2 := LinearMap.congr_fun h0 (0, 1)
          simp [f₁, f₂] at h1 h2
          exact ⟨h1, h2⟩
        rw [← h3Pencil_add_smul alg e f₁ f₂ s t]
        exact heig (s • f₁ + t • f₂) v μ hχ hv
      let d : Fin m → Fin m → Fin m → ZMod p := fun r l s => c r l s - c l r s
      have halt : ∀ r l s, d l r s = -d r l s := fun r l s => by simp [d]
      have hdiag : ∀ r s, d r r s = 0 := fun r s => by simp [d]
      refine absorbAlg_density_of_cubic_bound alg hW hh3 hβK he hc hfull α ι b c ?_
      by_cases hp2 : p = 2
      · subst hp2
        exact cubic_bound_p2 M₁ M₂ hM₁_tr hM₂_tr hno d halt hdiag
      · have hp5 : 5 ≤ p := by
          have h2le := hp_prime.two_le
          have hp4 : p ≠ 4 := fun h4 => by subst h4; exact absurd hp_prime (by decide)
          omega
        have h3ne : (3 : ZMod p) ≠ 0 := by
          intro h0
          have hle := Nat.le_of_dvd (by decide)
            ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0))
          omega
        have hell : ∀ s t : ZMod p, ¬(s = 0 ∧ t = 0) → IsRegElliptic (s • M₁ + t • M₂) :=
          fun s t hst =>
            ⟨by rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hM₁_tr, hM₂_tr,
                smul_zero, smul_zero, add_zero],
              hno s t hst⟩
        have hbound := cubic_bound_p5 hp5 hell
          (h3SymmD_skew d halt) (h3SymmD_diag d halt hdiag) (h3SymmD_cyc d h3ne)
        have hEq : Nat.card {Z : Fin 3 → Fin m → ZMod p //
              (M₁ * h3CubicP (h3SymmD d) Z).trace = 0 ∧
              (M₂ * h3CubicP (h3SymmD d) Z).trace = 0} =
            Nat.card {Z : Fin 3 → Fin m → ZMod p //
              (M₁ * h3CubicP d Z).trace = 0 ∧ (M₂ * h3CubicP d Z).trace = 0} :=
          Nat.card_congr (Equiv.subtypeEquivRight fun Z => by
            rw [trace_mul_h3CubicP_symm_eq d halt hdiag h3ne M₁ hM₁_tr,
              trace_mul_h3CubicP_symm_eq d halt hdiag h3ne M₂ hM₂_tr])
        rwa [← hEq]
  · exact absorbAlg_density_of_conjRank_three_betaK_ne_zero alg hW hh3 hd2 hβK α ι b c

end AmitClass3Rank2
