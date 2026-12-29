/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.NoncyclicAbsorbSetup
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Center
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# `h = 4` orbit normal forms for `Γ(V) ≤ Hom(W, 𝔽_p²)`

For an `AbsorbAlg` with `dim W = 3`, `h = conjRank = 4` and `d(χ) = funcRank χ ≥ 2` for every
`χ ≠ 0`, the range `S = Γ(V)` is a 4-dimensional subspace of `Hom(W, 𝔽_p²)` (dimension 6). This
module proves `exists_h4NormalForm`: a basis `e` of a complement of `ker Γ`, a basis `w` of `W`
and coordinates `χ` on `𝔽_p²` put `Γ` into one of the five tables `H4Orbit.gam`, for every
prime `p`.

The route works with `S` directly. Write `R_d φ = (x ↦ φ x • d)` for the rank-one maps.
* Case A: some `φ ≠ 0` has `R_d φ ∈ S` for all `d`. On `ker φ` the space `S` is a pencil of
  `2 × 2` matrices with an invertible member, and its eigenvalues give `diag`, `jordan` or
  `irred`.
* Case B1: not A, but some `d ≠ 0` and `w ≠ 0` have `R_d φ ∈ S` for all `φ` with `φ w = 0`;
  this gives `l1m1`.
* Case B2: neither. Choose independent `ψ₀, ψ₁` with `R_{dᵢ} ψᵢ ∈ S` for the two coordinate
  vectors `dᵢ`. Evaluation at a nonzero vector in `ker ψ₀ ∩ ker ψ₁` maps `S` onto `𝔽_p²`, giving
  `l2`.
-/

public section

namespace AmitClass3Rank2

/-- The five `GL₂ × GL₃` orbits of `h = 4` ranges `Γ(V) ≤ Hom(W, 𝔽_p²)` with faithful `Γ` and
`d(χ) ≥ 2` for every `χ ≠ 0`. -/
inductive H4Orbit (p : ℕ) where
  | diag
  | jordan
  | irred (c₁ c₂ : ZMod p)
  | l1m1
  | l2

/-- Side condition of an orbit: the irreducible orbit needs `t² + c₂ t + c₁` without roots
(the convention of `k2Act_bijective`). -/
@[expose] def H4Orbit.Valid {p : ℕ} : H4Orbit p → Prop
  | .irred c₁ c₂ => ∀ t : ZMod p, t ^ 2 + c₂ * t + c₁ ≠ 0
  | _ => True

/-- Normal-form table: `H4Orbit.gam o x a j = χ_a(Γ(∑ xᵢ eᵢ)(w_j))`. -/
@[expose] def H4Orbit.gam {p : ℕ} : H4Orbit p → (Fin 4 → ZMod p) → Fin 2 → Fin 3 → ZMod p
  | .diag, x => ![![x 0, 0, x 2], ![0, x 1, x 3]]
  | .jordan, x => ![![x 0, x 1, x 2], ![0, x 0, x 3]]
  | .irred c₁ c₂, x => ![![x 0, x 1, x 2], ![-c₁ * x 1, x 0 - c₂ * x 1, x 3]]
  | .l1m1, x => ![![x 0, 0, x 1], ![x 2, x 3, x 0]]
  | .l2, x => ![![x 0, x 1, x 2], ![x 3, x 0, x 1]]

/-- `(e, w, χ)` puts `Γ` in the normal form `o`: `e` spans a complement of `K = ker Γ`, `w` is
a basis of `W`, `χ` separates `𝔽_p²`, and `Γ` has table `o.gam`. -/
@[expose] def IsH4NormalForm {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    (alg : AbsorbAlg p V W) (o : H4Orbit p) (e : Fin 4 → V) (w : Fin 3 → W)
    (χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p) : Prop :=
  o.Valid ∧ LinearIndependent (ZMod p) e ∧
    IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer ∧
    LinearIndependent (ZMod p) w ∧
    (∀ d : ZMod p × ZMod p, (∀ a, χ a d = 0) → d = 0) ∧
    ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, o.gam x a j * y j

section H4OrbitsHelpers

private theorem set_pair_eq_range_h4o {α : Type*} (a b : α) :
    ({a, b} : Set α) = Set.range ![a, b] := by
  ext x; constructor
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp

private theorem finrank_range_add_ker_h4o {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) :
    Module.finrank K (LinearMap.range f) + Module.finrank K (LinearMap.ker f) =
      Module.finrank K V := by
  rw [← LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange f)]
  exact Submodule.finrank_quotient_add_finrank (LinearMap.ker f)

private theorem finrank_linearMap_eq_h4o {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W] :
    Module.finrank K (V →ₗ[K] W) = Module.finrank K V * Module.finrank K W := by
  let b := Module.finBasis K V
  let e : (V →ₗ[K] W) ≃ₗ[K] (Fin (Module.finrank K V) → W) :=
    { toFun := fun f i => f (b i)
      invFun := fun g => b.constr K g
      left_inv := fun f => b.ext fun i => by simp
      right_inv := fun g => funext fun i => by simp
      map_add' := fun _ _ => funext fun _ => rfl
      map_smul' := fun _ _ => funext fun _ => rfl }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
/-- Any singular linear subspace `M ≤ (U →ₗ D)` between 2-dim spaces (every `A ∈ M` has
`ker A ≠ ⊥`) admits either a common left kernel `χ ≠ 0` or a common right kernel `u ≠ 0`
(all primes `p ≥ 2`). -/
private theorem singular_2x2_subspace_common_ker_h4o {p : ℕ} [Fact p.Prime] {U D : Type*}
    [AddCommGroup U] [Module (ZMod p) U] [Finite U]
    [AddCommGroup D] [Module (ZMod p) D] [Finite D]
    (hU : Module.finrank (ZMod p) U = 2) (hD : Module.finrank (ZMod p) D = 2)
    (M : Submodule (ZMod p) (U →ₗ[ZMod p] D))
    (hsing : ∀ f ∈ M, ¬ Function.Injective f) :
    (∃ χ : D →ₗ[ZMod p] ZMod p, χ ≠ 0 ∧ ∀ f ∈ M, ∀ u : U, χ (f u) = 0) ∨
    (∃ u : U, u ≠ 0 ∧ ∀ f ∈ M, f u = 0) := by
  by_cases hM0 : ∀ f ∈ M, f = 0
  · right
    have hne : ∃ u : U, u ≠ 0 := by
      let bU := (Module.finBasis (ZMod p) U).reindex (finCongr hU)
      exact ⟨bU 0, bU.ne_zero 0⟩
    obtain ⟨u, hu⟩ := hne
    exact ⟨u, hu, fun f hf => by rw [hM0 f hf]; rfl⟩
  · push Not at hM0
    obtain ⟨f₀, hf₀M, hf₀_ne⟩ := hM0
    -- `f₀ ≠ 0` and not injective, so `dim ker f₀ = 1` and `dim range f₀ = 1`.
    have hker_pos : 1 ≤ Module.finrank (ZMod p) (LinearMap.ker f₀) := by
      by_contra h0
      have hk0 : LinearMap.ker f₀ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      exact hsing f₀ hf₀M (LinearMap.ker_eq_bot.mp hk0)
    have hrg_pos : 1 ≤ Module.finrank (ZMod p) (LinearMap.range f₀) := by
      by_contra h0
      have hr0 : LinearMap.range f₀ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      apply hf₀_ne; ext u
      exact (Submodule.mem_bot _).mp (hr0 ▸ LinearMap.mem_range_self f₀ u)
    have hrk := finrank_range_add_ker_h4o f₀
    rw [hU] at hrk
    have hker1 : Module.finrank (ZMod p) (LinearMap.ker f₀) = 1 := by omega
    have hrg1 : Module.finrank (ZMod p) (LinearMap.range f₀) = 1 := by omega
    let bK := (Module.finBasis (ZMod p) (LinearMap.ker f₀)).reindex (finCongr hker1)
    let u₀ : U := (bK 0).1
    have hu₀_ne : u₀ ≠ 0 := fun h => bK.ne_zero 0 (Subtype.ext h)
    have hf₀_u₀ : f₀ u₀ = 0 := LinearMap.mem_ker.mp (bK 0).2
    -- Pick `u₁` with `f₀ u₁ ≠ 0` so `(u₀, u₁)` spans `U` and `d₀ = f₀ u₁` spans `range f₀`.
    have hex_u1 : ∃ u₁ : U, f₀ u₁ ≠ 0 := by
      by_contra hall; push Not at hall; exact hf₀_ne (LinearMap.ext hall)
    obtain ⟨u₁, hu₁⟩ := hex_u1
    let d₀ : D := f₀ u₁
    have hU_span : ∀ u : U, ∃ a b : ZMod p, u = a • u₀ + b • u₁ := fun u => by
      -- Since `dim range f₀ = 1` and `d₀ = f₀ u₁ ≠ 0`, `f₀ u = b • d₀`.
      have hsub : Submodule.span (ZMod p) ({d₀} : Set D) = LinearMap.range f₀ := by
        refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
        · rw [Submodule.span_singleton_le_iff_mem]; exact ⟨u₁, rfl⟩
        · rw [finrank_span_singleton hu₁, hrg1]
      have hmem : f₀ u ∈ Submodule.span (ZMod p) ({d₀} : Set D) :=
        hsub ▸ LinearMap.mem_range_self f₀ u
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hmem
      have hker_mem : u - b • u₁ ∈ LinearMap.ker f₀ := by
        rw [LinearMap.mem_ker, map_sub, map_smul, hb, sub_self]
      have ha : u - b • u₁ = (bK.repr ⟨u - b • u₁, hker_mem⟩ 0) • u₀ := by
        simpa using congrArg Subtype.val (bK.sum_repr ⟨u - b • u₁, hker_mem⟩).symm
      exact ⟨bK.repr ⟨u - b • u₁, hker_mem⟩ 0, b, by rw [← ha]; abel⟩
    by_cases hright : ∀ g ∈ M, g u₀ = 0
    · exact Or.inr ⟨u₀, hu₀_ne, hright⟩
    · push Not at hright
      obtain ⟨g₀, hg₀M, hg₀_u0⟩ := hright
      -- Show every `f ∈ M` lands in `span {d₀}`!
      have hall_range : ∀ f ∈ M, ∀ u : U, f u ∈ Submodule.span (ZMod p) ({d₀} : Set D) := by
        -- First show `g₀ u₀ ∈ span {d₀}`!
        have hg₀_in : g₀ u₀ ∈ Submodule.span (ZMod p) ({d₀} : Set D) := by
          by_contra hnot
          -- Then `d₀ = f₀ u₁` and `g₀ u₀` are independent, so `g₀ u₁ = r • d₀ + s • g₀ u₀`.
          have hspanD : Submodule.span (ZMod p) ({d₀, g₀ u₀} : Set D) = ⊤ := by
            refine Submodule.eq_top_of_finrank_eq ?_
            have hind : LinearIndependent (ZMod p) ![d₀, g₀ u₀] := by
              rw [Fintype.linearIndependent_iff]
              intro c hc
              have hc' : c 0 • d₀ + c 1 • g₀ u₀ = 0 := by simpa [Fin.sum_univ_two] using hc
              have hc1 : c 1 = 0 := by
                by_contra h1
                apply hnot
                rw [Submodule.mem_span_singleton]
                refine ⟨-(c 1)⁻¹ * c 0, ?_⟩
                have h2 : c 1 • g₀ u₀ = (-c 0) • d₀ := by
                  rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hc'
                have h3 := congrArg ((c 1)⁻¹ • ·) h2
                rw [smul_smul, smul_smul, inv_mul_cancel₀ h1, one_smul] at h3
                simpa [neg_mul] using h3.symm
              have hc0 : c 0 = 0 := by
                rw [hc1, zero_smul, add_zero] at hc'
                exact (smul_eq_zero.mp hc').resolve_right hu₁
              intro i; fin_cases i <;> assumption
            have hrg2 : Submodule.span (ZMod p) ({d₀, g₀ u₀} : Set D) =
                Submodule.span (ZMod p) (Set.range ![d₀, g₀ u₀]) :=
              congrArg (Submodule.span (ZMod p)) (set_pair_eq_range_h4o d₀ (g₀ u₀))
            rw [hrg2, finrank_span_eq_card hind, Fintype.card_fin, hD]
          have hmem1 : g₀ u₁ ∈ Submodule.span (ZMod p) ({d₀, g₀ u₀} : Set D) :=
            hspanD ▸ Submodule.mem_top
          obtain ⟨r, s, hrs⟩ := Submodule.mem_span_pair.mp hmem1
          -- Put `h = g₀ + (1 - r) • f₀ ∈ M`! Its matrix on `(u₀, u₁)` has `det ≠ 0`!
          let h : U →ₗ[ZMod p] D := g₀ + (1 - r) • f₀
          have hhM : h ∈ M := M.add_mem hg₀M (M.smul_mem (1 - r) hf₀M)
          have h_inj : Function.Injective h := by
            rw [injective_iff_map_eq_zero]
            intro u hu
            obtain ⟨a, b, rfl⟩ := hU_span u
            have heval : h (a • u₀ + b • u₁) =
                b • d₀ + (a + b * s) • g₀ u₀ := by
              dsimp only [h]
              simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
                hf₀_u₀, smul_zero, add_zero]
              rw [← hrs]
              have h1 : b * r + b * (1 - r) = b := by ring
              calc a • g₀ u₀ + b • (r • d₀ + s • g₀ u₀ + (1 - r) • d₀)
                  = ((b * r) • d₀ + (b * (1 - r)) • d₀) + (a • g₀ u₀ + (b * s) • g₀ u₀) := by
                      simp only [smul_add, smul_smul]; abel
                _ = b • d₀ + (a + b * s) • g₀ u₀ := by rw [← add_smul, h1, ← add_smul]
            rw [heval] at hu
            have hb0 : b = 0 := by
              by_contra hb
              apply hnot
              rw [Submodule.mem_span_singleton]
              have h1 : (a + b * s) • g₀ u₀ = (-b) • d₀ := by
                rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hu
              by_cases hab : a + b * s = 0
              · rw [hab, zero_smul, neg_smul] at h1
                have h2 : b • d₀ = 0 := neg_eq_zero.mp h1.symm
                exact absurd ((smul_eq_zero.mp h2).resolve_right hu₁) hb
              · refine ⟨(a + b * s)⁻¹ * (-b), ?_⟩
                have h2 := congrArg ((a + b * s)⁻¹ • ·) h1
                rw [smul_smul, smul_smul, inv_mul_cancel₀ hab, one_smul] at h2
                exact h2.symm
            rw [hb0, zero_mul, add_zero, zero_smul, zero_add] at hu
            have ha0 : a = 0 := (smul_eq_zero.mp hu).resolve_right hg₀_u0
            rw [ha0, hb0, zero_smul, zero_smul, add_zero]
          exact hsing h hhM h_inj
        -- Now for any `f ∈ M`, first show `f u₀ ∈ span {d₀}`, then `f u₁ ∈ span {d₀}`.
        have h_u0_in : ∀ f ∈ M, f u₀ ∈ Submodule.span (ZMod p) ({d₀} : Set D) := by
          intro f hfM
          by_contra hnot
          have hspanD : Submodule.span (ZMod p) ({d₀, f u₀} : Set D) = ⊤ := by
            refine Submodule.eq_top_of_finrank_eq ?_
            have hind : LinearIndependent (ZMod p) ![d₀, f u₀] := by
              rw [Fintype.linearIndependent_iff]; intro c hc
              have hc' : c 0 • d₀ + c 1 • f u₀ = 0 := by simpa [Fin.sum_univ_two] using hc
              have hc1 : c 1 = 0 := by
                by_contra h1; apply hnot; rw [Submodule.mem_span_singleton]
                refine ⟨-(c 1)⁻¹ * c 0, ?_⟩
                have h2 : c 1 • f u₀ = (-c 0) • d₀ := by
                  rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hc'
                have h3 := congrArg ((c 1)⁻¹ • ·) h2
                rw [smul_smul, smul_smul, inv_mul_cancel₀ h1, one_smul] at h3
                simpa [neg_mul] using h3.symm
              have hc0 : c 0 = 0 := by
                rw [hc1, zero_smul, add_zero] at hc'
                exact (smul_eq_zero.mp hc').resolve_right hu₁
              intro i; fin_cases i <;> assumption
            have hrg2 : Submodule.span (ZMod p) ({d₀, f u₀} : Set D) =
                Submodule.span (ZMod p) (Set.range ![d₀, f u₀]) :=
              congrArg (Submodule.span (ZMod p)) (set_pair_eq_range_h4o d₀ (f u₀))
            rw [hrg2, finrank_span_eq_card hind, Fintype.card_fin, hD]
          obtain ⟨r, s, hrs⟩ := Submodule.mem_span_pair.mp (hspanD ▸ Submodule.mem_top : f u₁ ∈ _)
          let h : U →ₗ[ZMod p] D := f + (1 - r) • f₀
          have hhM : h ∈ M := M.add_mem hfM (M.smul_mem (1 - r) hf₀M)
          have hf_u0_ne : f u₀ ≠ 0 := fun hz => hnot (hz ▸ Submodule.zero_mem _)
          have h_inj : Function.Injective h := by
            rw [injective_iff_map_eq_zero]; intro u hu
            obtain ⟨a, b, rfl⟩ := hU_span u
            have heval : h (a • u₀ + b • u₁) = b • d₀ + (a + b * s) • f u₀ := by
              dsimp only [h]
              simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
                hf₀_u₀, smul_zero, add_zero]
              rw [← hrs]
              have h1 : b * r + b * (1 - r) = b := by ring
              calc a • f u₀ + b • (r • d₀ + s • f u₀ + (1 - r) • d₀)
                  = ((b * r) • d₀ + (b * (1 - r)) • d₀) + (a • f u₀ + (b * s) • f u₀) := by
                      simp only [smul_add, smul_smul]; abel
                _ = b • d₀ + (a + b * s) • f u₀ := by rw [← add_smul, h1, ← add_smul]
            rw [heval] at hu
            have hb0 : b = 0 := by
              by_contra hb; apply hnot; rw [Submodule.mem_span_singleton]
              have h1 : (a + b * s) • f u₀ = (-b) • d₀ := by
                rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hu
              by_cases hab : a + b * s = 0
              · rw [hab, zero_smul, neg_smul] at h1
                have h2 : b • d₀ = 0 := neg_eq_zero.mp h1.symm
                exact absurd ((smul_eq_zero.mp h2).resolve_right hu₁) hb
              · refine ⟨(a + b * s)⁻¹ * (-b), ?_⟩
                have h2 := congrArg ((a + b * s)⁻¹ • ·) h1
                rw [smul_smul, smul_smul, inv_mul_cancel₀ hab, one_smul] at h2
                exact h2.symm
            rw [hb0, zero_mul, add_zero, zero_smul, zero_add] at hu
            have ha0 : a = 0 := (smul_eq_zero.mp hu).resolve_right hf_u0_ne
            rw [ha0, hb0, zero_smul, zero_smul, add_zero]
          exact hsing h hhM h_inj
        intro f hfM u
        obtain ⟨a, b, rfl⟩ := hU_span u
        rw [map_add, map_smul, map_smul]
        refine Submodule.add_mem _ (Submodule.smul_mem _ _ (h_u0_in f hfM))
          (Submodule.smul_mem _ _ ?_)
        -- Show `f u₁ ∈ span {d₀}` using `g₀ u₀ = c₀ • d₀` (`c₀ ≠ 0`)!
        obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_singleton.mp hg₀_in
        have hc₀_ne : c₀ ≠ 0 := fun hz => hg₀_u0 (by rw [← hc₀, hz, zero_smul])
        by_contra hnot
        have hf_u1_ne : f u₁ ≠ 0 := fun hz => hnot (hz ▸ Submodule.zero_mem _)
        obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp (h_u0_in f hfM)
        -- Put `h = f + (1 - c₁ * c₀⁻¹) • g₀`? Wait: if `c₁ ≠ 0` then `f` itself is already
        -- injective (`f u₀ = c₁ • d₀`, `f u₁ ∉ span {d₀}`)!
        -- Better: pick `r` so `c₁ + r * c₀ ≠ 0` AND `h = f + r • g₀` maps `u₁` outside `span {d₀}`!
        -- Check `g₀ u₁`: if `g₀ u₁ ∉ span {d₀}`, then `g₀` itself is ALREADY injective (`g₀ u₀ = c₀
        -- d₀`)!
        have hg₀_u1_in : g₀ u₁ ∈ Submodule.span (ZMod p) ({d₀} : Set D) := by
          by_contra hng
          apply hsing g₀ hg₀M
          rw [injective_iff_map_eq_zero]; intro v hv
          obtain ⟨x, y, rfl⟩ := hU_span v
          rw [map_add, map_smul, map_smul, ← hc₀, smul_smul] at hv
          have hy0 : y = 0 := by
            by_contra hy; apply hng; rw [Submodule.mem_span_singleton]
            refine ⟨-(y⁻¹ * (x * c₀)), ?_⟩
            have h1 : y • g₀ u₁ = -(x * c₀) • d₀ := by
              rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hv
            have h2 := congrArg (y⁻¹ • ·) h1
            rw [smul_smul, smul_smul, inv_mul_cancel₀ hy, one_smul] at h2
            simpa [neg_mul] using h2.symm
          rw [hy0, zero_smul, add_zero] at hv
          have hx0 : x = 0 :=
            (mul_eq_zero.mp ((smul_eq_zero.mp hv).resolve_right hu₁)).resolve_right hc₀_ne
          rw [hx0, hy0, zero_smul, zero_smul, add_zero]
        obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp hg₀_u1_in
        -- Now pick `t ∈ ZMod p` with `c₁ + t * c₀ ≠ 0` (e.g. `t = (1 - c₁) * c₀⁻¹`).
        let t : ZMod p := (1 - c₁) * c₀⁻¹
        let h : U →ₗ[ZMod p] D := f + t • g₀
        have hhM : h ∈ M := M.add_mem hfM (M.smul_mem t hg₀M)
        have hh_u0 : h u₀ = d₀ := by
          dsimp only [h, t]
          rw [LinearMap.add_apply, LinearMap.smul_apply, ← hc₁, ← hc₀, smul_smul, ← add_smul,
            mul_assoc, inv_mul_cancel₀ hc₀_ne, mul_one, add_sub_cancel, one_smul]
        have hh_u1_not : h u₁ ∉ Submodule.span (ZMod p) ({d₀} : Set D) := by
          intro hm
          have hsub : h u₁ - (t * c₂) • d₀ ∈ Submodule.span (ZMod p) ({d₀} : Set D) :=
            Submodule.sub_mem _ hm (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
          have heq : h u₁ - (t * c₂) • d₀ = f u₁ := by
            dsimp only [h]; rw [LinearMap.add_apply, LinearMap.smul_apply, ← hc₂, smul_smul,
              add_sub_cancel_right]
          exact hnot (heq ▸ hsub)
        apply hsing h hhM
        rw [injective_iff_map_eq_zero]; intro v hv
        obtain ⟨x, y, rfl⟩ := hU_span v
        rw [map_add, map_smul, map_smul, hh_u0] at hv
        have hy0 : y = 0 := by
          by_contra hy; apply hh_u1_not; rw [Submodule.mem_span_singleton]
          refine ⟨-(y⁻¹ * x), ?_⟩
          have h1 : y • h u₁ = (-x) • d₀ := by
            rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hv
          have h2 := congrArg (y⁻¹ • ·) h1
          rw [smul_smul, smul_smul, inv_mul_cancel₀ hy, one_smul] at h2
          simpa [neg_mul] using h2.symm
        rw [hy0, zero_smul, add_zero] at hv
        have hx0 : x = 0 := (smul_eq_zero.mp hv).resolve_right hu₁
        rw [hx0, hy0, zero_smul, zero_smul, add_zero]
      -- Pick a nonzero `χ : D →ₗ ZMod p` vanishing on `span {d₀}`!
      let S : Submodule (ZMod p) D := Submodule.span (ZMod p) ({d₀} : Set D)
      have hS1 : Module.finrank (ZMod p) S = 1 := finrank_span_singleton hu₁
      have hq1 : Module.finrank (ZMod p) (D ⧸ S) = 1 := by
        have h := Submodule.finrank_quotient_add_finrank S
        rw [hD, hS1] at h; omega
      let bQ := (Module.finBasis (ZMod p) (D ⧸ S)).reindex (finCongr hq1)
      let χ : D →ₗ[ZMod p] ZMod p := (bQ.coord 0).comp (Submodule.mkQ S)
      have hχ_ne : χ ≠ 0 := by
        intro h0
        obtain ⟨d, hd⟩ := Submodule.Quotient.mk_surjective S (bQ 0)
        have h1 : χ d = 0 := LinearMap.congr_fun h0 d
        change bQ.coord 0 (Submodule.Quotient.mk d) = 0 at h1
        rw [hd, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same] at h1
        exact one_ne_zero h1
      left
      refine ⟨χ, hχ_ne, fun f hfM u => ?_⟩
      change bQ.coord 0 (Submodule.Quotient.mk (f u)) = 0
      rw [(Submodule.Quotient.mk_eq_zero S).mpr (hall_range f hfM u), map_zero]

end H4OrbitsHelpers

section H4OrbitsTable

/-- The table is linear in the coefficient vector. -/
private theorem h4o_gam_linear {p : ℕ} (o : H4Orbit p) (x : Fin 4 → ZMod p) (a : Fin 2)
    (j : Fin 3) : o.gam x a j = ∑ i, x i * o.gam (Pi.single i 1) a j := by
  cases o <;> fin_cases a <;> fin_cases j <;>
    simp [H4Orbit.gam, Fin.sum_univ_four, Pi.single_apply] <;> ring

/-- The table determines the coefficient vector. -/
private theorem h4o_gam_inj {p : ℕ} (o : H4Orbit p) (x : Fin 4 → ZMod p)
    (h : ∀ a j, o.gam x a j = 0) : x = 0 := by
  have h00 := h 0 0; have h01 := h 0 1; have h02 := h 0 2
  have h10 := h 1 0; have h11 := h 1 1; have h12 := h 1 2
  clear h
  funext i
  cases o <;> simp [H4Orbit.gam] at h00 h01 h02 h10 h11 h12 <;> fin_cases i <;> simp_all

/-- The table separates the vectors `y`. -/
private theorem h4o_gam_faith {p : ℕ} (o : H4Orbit p) (y : Fin 3 → ZMod p)
    (h : ∀ x a, ∑ j, o.gam x a j * y j = 0) : y = 0 := by
  have h' : ∀ x a, o.gam x a 0 * y 0 + o.gam x a 1 * y 1 + o.gam x a 2 * y 2 = 0 :=
    fun x a => by rw [← Fin.sum_univ_three (fun j => o.gam x a j * y j)]; exact h x a
  clear h
  funext j
  cases o with
  | diag =>
    have h0 := h' ![1, 0, 0, 0] 0; have h1 := h' ![0, 1, 0, 0] 1
    have h2 := h' ![0, 0, 1, 0] 0
    simp [H4Orbit.gam] at h0 h1 h2
    fin_cases j <;> simp [h0, h1, h2]
  | jordan =>
    have h0 := h' ![1, 0, 0, 0] 0; have h1 := h' ![1, 0, 0, 0] 1
    have h2 := h' ![0, 0, 1, 0] 0
    simp [H4Orbit.gam] at h0 h1 h2
    fin_cases j <;> simp [h0, h1, h2]
  | irred c₁ c₂ =>
    have h0 := h' ![1, 0, 0, 0] 0; have h1 := h' ![1, 0, 0, 0] 1
    have h2 := h' ![0, 0, 1, 0] 0
    simp [H4Orbit.gam] at h0 h1 h2
    fin_cases j <;> simp [h0, h1, h2]
  | l1m1 =>
    have h0 := h' ![1, 0, 0, 0] 0; have h1 := h' ![0, 0, 0, 1] 1
    have h2 := h' ![0, 1, 0, 0] 0
    simp [H4Orbit.gam] at h0 h1 h2
    fin_cases j <;> simp [h0, h1, h2]
  | l2 =>
    have h0 := h' ![1, 0, 0, 0] 0; have h1 := h' ![1, 0, 0, 0] 1
    have h2 := h' ![0, 0, 1, 0] 0
    simp [H4Orbit.gam] at h0 h1 h2
    fin_cases j <;> simp [h0, h1, h2]

end H4OrbitsTable

section H4OrbitsFinish

variable {p : ℕ} {W : Type*} [AddCommGroup W] [Module (ZMod p) W]

/-- The rank-one map `R_d φ = (x ↦ φ x • d)`. -/
private def h4oR (d : ZMod p × ZMod p) :
    Module.Dual (ZMod p) W →ₗ[ZMod p] (W →ₗ[ZMod p] (ZMod p × ZMod p)) where
  toFun φ := φ.smulRight d
  map_add' φ ψ := by ext x <;> simp [add_mul]
  map_smul' c φ := by ext x <;> simp [mul_assoc]

private theorem h4oR_apply (d : ZMod p × ZMod p) (φ : Module.Dual (ZMod p) W) (x : W) :
    h4oR d φ x = φ x • d := rfl

/-- The `S`-level normal form: maps `f i ∈ S`, vectors `w` and a basis `d` of `𝔽_p²` with
`f i (w j) = ∑ₐ gam(eᵢ)ₐⱼ • d a`. -/
private def H4oCore (S : Submodule (ZMod p) (W →ₗ[ZMod p] (ZMod p × ZMod p))) : Prop :=
  ∃ (o : H4Orbit p) (f : Fin 4 → W →ₗ[ZMod p] (ZMod p × ZMod p)) (w : Fin 3 → W)
    (d : Fin 2 → ZMod p × ZMod p), o.Valid ∧ (∀ i, f i ∈ S) ∧
      LinearIndependent (ZMod p) d ∧ ∀ i j, f i (w j) = ∑ a, o.gam (Pi.single i 1) a j • d a

/-- An `S`-level normal form of `S = Γ(V)` lifts to a normal form of `Γ`. -/
private theorem h4o_finish [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V] [Finite W]
    (alg : AbsorbAlg p V W) (hh4 : alg.conjRank = 4)
    (hcore : H4oCore (LinearMap.range alg.Γ)) :
    ∃ (o : H4Orbit p) (e : Fin 4 → V) (w : Fin 3 → W)
      (χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p), IsH4NormalForm alg o e w χ := by
  unfold H4oCore at hcore
  obtain ⟨o, f, w, d, ho, hf, hd, hfw⟩ := hcore
  choose e he using hf
  have hcard : Fintype.card (Fin 2) = Module.finrank (ZMod p) (ZMod p × ZMod p) := by
    rw [Module.finrank_prod, Module.finrank_self, Fintype.card_fin]
  let b := basisOfLinearIndependentOfCardEqFinrank hd hcard
  have hb : ∀ a, b a = d a := fun a => by simp [b]
  have hcoord : ∀ a a', b.coord a (d a') = if a' = a then 1 else 0 := by
    intro a a'
    rw [← hb a', Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have hΓ : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p),
      alg.Γ (∑ i, x i • e i) (∑ j, y j • w j) = ∑ i, ∑ j, (x i * y j) • f i (w j) := by
    intro x y
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, he,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  have key : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      b.coord a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, o.gam x a j * y j := by
    intro x y a
    rw [hΓ]
    simp only [hfw, map_sum, map_smul, hcoord, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Fintype.sum_ite_eq']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h4o_gam_linear o x a j, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hw : LinearIndependent (ZMod p) w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := h4o_gam_faith o g fun x a => by
      rw [← key x g a, hg, map_zero, map_zero]
    exact fun j => congrFun h0 j
  have hzero : ∀ x : Fin 4 → ZMod p, alg.Γ (∑ i, x i • e i) = 0 → x = 0 := by
    intro x hx
    refine h4o_gam_inj o x fun a j => ?_
    have h1 := key x (Pi.single j 1) a
    rw [hx, LinearMap.zero_apply, map_zero] at h1
    simpa [Pi.single_apply] using h1.symm
  have he_ind : LinearIndependent (ZMod p) e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := hzero g (by rw [hg, map_zero])
    exact fun i => congrFun h0 i
  have hdisj : Disjoint (Submodule.span (ZMod p) (Set.range e)) alg.actionKer := by
    rw [Submodule.disjoint_def]
    intro v hv hk
    obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).mp hv
    rw [AbsorbAlg.actionKer, LinearMap.mem_ker] at hk
    rw [hzero x hk]
    simp
  have hspan : Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range e)) = 4 := by
    rw [finrank_span_eq_card he_ind, Fintype.card_fin]
  have hrk := finrank_range_add_ker_h4o alg.Γ
  have hconj : Module.finrank (ZMod p) (LinearMap.range alg.Γ) = 4 := hh4
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span (ZMod p) (Set.range e)) alg.actionKer
  rw [hdisj.eq_bot] at hsup
  simp only [finrank_bot, add_zero] at hsup
  have hK : Module.finrank (ZMod p) alg.actionKer =
      Module.finrank (ZMod p) (LinearMap.ker alg.Γ) := rfl
  have htop : Submodule.span (ZMod p) (Set.range e) ⊔ alg.actionKer = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by omega)
  refine ⟨o, e, w, fun a => b.coord a, ?_⟩
  unfold IsH4NormalForm
  exact ⟨ho, he_ind, ⟨hdisj, codisjoint_iff.mpr htop⟩, hw,
    fun v hv => b.forall_coord_eq_zero_iff.mp hv, key⟩

end H4OrbitsFinish

section H4OrbitsDim

variable {p : ℕ} {W : Type*} [AddCommGroup W] [Module (ZMod p) W]

private theorem h4o_finrank_D [Fact p.Prime] :
    Module.finrank (ZMod p) (ZMod p × ZMod p) = 2 := by
  rw [Module.finrank_prod, Module.finrank_self]

private theorem h4o_finrank_hom [Fact p.Prime] [Finite W]
    (hW : Module.finrank (ZMod p) W = 3) :
    Module.finrank (ZMod p) (W →ₗ[ZMod p] (ZMod p × ZMod p)) = 6 := by
  rw [finrank_linearMap_eq_h4o, hW, h4o_finrank_D]

private theorem h4o_finrank_ker_functional [Fact p.Prime] {X : Type*} [AddCommGroup X]
    [Module (ZMod p) X] [Module.Finite (ZMod p) X] (φ : X →ₗ[ZMod p] ZMod p) (hφ : φ ≠ 0) :
    Module.finrank (ZMod p) (LinearMap.ker φ) + 1 = Module.finrank (ZMod p) X := by
  have hr : LinearMap.range φ = ⊤ := by
    obtain ⟨x, hx⟩ : ∃ x, φ x ≠ 0 := by
      by_contra h; push Not at h; exact hφ (LinearMap.ext h)
    refine eq_top_iff.mpr fun c _ => ⟨(c / φ x) • x, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ c hx]
  have h := finrank_range_add_ker_h4o φ
  rw [hr, finrank_top, Module.finrank_self] at h
  omega

private theorem h4oR_inj [Fact p.Prime] (d : ZMod p × ZMod p) (hd : d ≠ 0) :
    Function.Injective (h4oR (W := W) d) := by
  intro φ ψ h
  refine LinearMap.ext fun x => ?_
  have hx : φ x • d = ψ x • d := by
    rw [← h4oR_apply, ← h4oR_apply, h]
  have h0 : (φ x - ψ x) • d = 0 := by rw [sub_smul, hx, sub_self]
  rcases smul_eq_zero.mp h0 with h1 | h1
  · exact sub_eq_zero.mp h1
  · exact absurd h1 hd

private theorem h4oR_add_smul (a b : ZMod p) (d₀ d₁ : ZMod p × ZMod p)
    (φ : Module.Dual (ZMod p) W) :
    h4oR (a • d₀ + b • d₁) φ = a • h4oR d₀ φ + b • h4oR d₁ φ :=
  LinearMap.ext fun x => by
    simp only [h4oR_apply, LinearMap.add_apply, LinearMap.smul_apply]
    module

private theorem h4o_pair_span [Fact p.Prime] (e₀ e₁ : ZMod p × ZMod p)
    (he : LinearIndependent (ZMod p) ![e₀, e₁]) (d : ZMod p × ZMod p) :
    ∃ a b : ZMod p, a • e₀ + b • e₁ = d := by
  have htop : Submodule.span (ZMod p) {e₀, e₁} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [set_pair_eq_range_h4o, finrank_span_eq_card he, Fintype.card_fin, h4o_finrank_D]
  have hmem : d ∈ Submodule.span (ZMod p) {e₀, e₁} := by rw [htop]; exact Submodule.mem_top
  exact Submodule.mem_span_pair.mp hmem

private theorem h4o_exists_ker [Fact p.Prime] {X Y : Type*} [AddCommGroup X] [Module (ZMod p) X]
    [Module.Finite (ZMod p) X] [AddCommGroup Y] [Module (ZMod p) Y] [Module.Finite (ZMod p) Y]
    (L : X →ₗ[ZMod p] Y) (h : Module.finrank (ZMod p) Y < Module.finrank (ZMod p) X) :
    ∃ x, x ≠ 0 ∧ L x = 0 := by
  have hrk := finrank_range_add_ker_h4o L
  have hle := Submodule.finrank_le (LinearMap.range L)
  have hne : LinearMap.ker L ≠ ⊥ := by
    intro h0; rw [h0, finrank_bot] at hrk; omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨x, hx0, LinearMap.mem_ker.mp hx⟩

private theorem h4o_common_ker [Fact p.Prime] [Finite W] (hW : Module.finrank (ZMod p) W = 3)
    (γ₁ γ₂ : Module.Dual (ZMod p) W) : ∃ w, w ≠ 0 ∧ γ₁ w = 0 ∧ γ₂ w = 0 := by
  obtain ⟨w, hw, h0⟩ := h4o_exists_ker (γ₁.prod γ₂) (by rw [h4o_finrank_D, hW]; omega)
  exact ⟨w, hw, congrArg Prod.fst h0, congrArg Prod.snd h0⟩

private theorem h4o_vanish (φ : Module.Dual (ZMod p) W) (w₂ : W) (hw₂ : φ w₂ = 1)
    {Z : Type*} [AddCommGroup Z] [Module (ZMod p) Z] (g : W →ₗ[ZMod p] Z)
    (hg : ∀ u, φ u = 0 → g u = 0) (x : W) : g x = φ x • g w₂ := by
  have h := hg (x - φ x • w₂) (by rw [map_sub, map_smul, hw₂, smul_eq_mul, mul_one, sub_self])
  rwa [map_sub, map_smul, sub_eq_zero] at h

private theorem h4o_exists_dual_ne [Fact p.Prime] [Finite W] (w : W) (hw : w ≠ 0) :
    ∃ θ : Module.Dual (ZMod p) W, θ w ≠ 0 := by
  by_contra h; push Not at h
  exact hw ((Module.forall_dual_apply_eq_zero_iff (ZMod p) w).mp h)

private theorem h4o_ann_eq_span [Fact p.Prime] [Finite W] (hW : Module.finrank (ZMod p) W = 3)
    (w : W) (hw : w ≠ 0) (γ₁ γ₂ : Module.Dual (ZMod p) W)
    (hγ : LinearIndependent (ZMod p) ![γ₁, γ₂]) (h₁ : γ₁ w = 0) (h₂ : γ₂ w = 0)
    (φ : Module.Dual (ZMod p) W) (hφ : φ w = 0) : ∃ a b : ZMod p, a • γ₁ + b • γ₂ = φ := by
  have hev0 : Module.Dual.eval (ZMod p) W w ≠ 0 := by
    intro h0
    obtain ⟨θ, hθ⟩ := h4o_exists_dual_ne (p := p) w hw
    apply hθ
    have := LinearMap.congr_fun h0 θ
    rwa [Module.Dual.eval_apply] at this
  have hk := h4o_finrank_ker_functional _ hev0
  rw [Subspace.dual_finrank_eq, hW] at hk
  have hle : Submodule.span (ZMod p) {γ₁, γ₂} ≤ LinearMap.ker (Module.Dual.eval (ZMod p) W w) := by
    rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, Module.Dual.eval_apply]; exact h₁
    · rw [SetLike.mem_coe, LinearMap.mem_ker, Module.Dual.eval_apply]; exact h₂
  have hspan : Module.finrank (ZMod p) (Submodule.span (ZMod p) {γ₁, γ₂}) = 2 := by
    rw [set_pair_eq_range_h4o, finrank_span_eq_card hγ, Fintype.card_fin]
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have hφk : φ ∈ LinearMap.ker (Module.Dual.eval (ZMod p) W w) := by
    rw [LinearMap.mem_ker, Module.Dual.eval_apply]; exact hφ
  rw [← heq] at hφk
  exact Submodule.mem_span_pair.mp hφk

private theorem h4o_combo_vanish [Fact p.Prime] (γ₁ γ₂ : Module.Dual (ZMod p) W)
    (hγ : LinearIndependent (ZMod p) ![γ₁, γ₂]) (w : W) :
    ∃ φ : Module.Dual (ZMod p) W, φ ≠ 0 ∧ φ w = 0 ∧ ∃ a b : ZMod p, a • γ₁ + b • γ₂ = φ := by
  by_cases h₁ : γ₁ w = 0
  · exact ⟨γ₁, by simpa using hγ.ne_zero 0, h₁, 1, 0, by simp⟩
  · refine ⟨γ₂ w • γ₁ - γ₁ w • γ₂, ?_, ?_, γ₂ w, -γ₁ w, by module⟩
    · intro h0
      have := LinearIndependent.pair_iff.mp hγ (γ₂ w) (-γ₁ w)
        (by rw [← h0]; module)
      exact h₁ (neg_eq_zero.mp this.2)
    · simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; ring

private theorem h4o_H9 [Fact p.Prime] (S : Submodule (ZMod p) (W →ₗ[ZMod p] (ZMod p × ZMod p)))
    (e₀ e₁ : ZMod p × ZMod p) (he : LinearIndependent (ZMod p) ![e₀, e₁])
    (φ : Module.Dual (ZMod p) W) (h₀ : h4oR e₀ φ ∈ S) (h₁ : h4oR e₁ φ ∈ S)
    (d : ZMod p × ZMod p) : h4oR d φ ∈ S := by
  obtain ⟨a, b, rfl⟩ := h4o_pair_span e₀ e₁ he d
  rw [h4oR_add_smul]
  exact S.add_mem (S.smul_mem a h₀) (S.smul_mem b h₁)

private theorem h4o_N1 [Fact p.Prime] [Finite W] (hW : Module.finrank (ZMod p) W = 3)
    (S : Submodule (ZMod p) (W →ₗ[ZMod p] (ZMod p × ZMod p))) (d : ZMod p × ZMod p)
    (γ₁ γ₂ : Module.Dual (ZMod p) W) (hγ : LinearIndependent (ZMod p) ![γ₁, γ₂])
    (h₁ : h4oR d γ₁ ∈ S) (h₂ : h4oR d γ₂ ∈ S) :
    ∃ w : W, w ≠ 0 ∧ ∀ φ : Module.Dual (ZMod p) W, φ w = 0 → h4oR d φ ∈ S := by
  obtain ⟨w, hw, hw₁, hw₂⟩ := h4o_common_ker hW γ₁ γ₂
  refine ⟨w, hw, fun φ hφ => ?_⟩
  obtain ⟨a, b, rfl⟩ := h4o_ann_eq_span hW w hw γ₁ γ₂ hγ hw₁ hw₂ φ hφ
  rw [map_add, map_smul, map_smul]
  exact S.add_mem (S.smul_mem a h₁) (S.smul_mem b h₂)

private theorem h4o_inter_bound [Fact p.Prime] [Finite W] (hW : Module.finrank (ZMod p) W = 3)
    (S : Submodule (ZMod p) (W →ₗ[ZMod p] (ZMod p × ZMod p))) (d : ZMod p × ZMod p)
    (hd : d ≠ 0) (Y : Submodule (ZMod p) (W →ₗ[ZMod p] (ZMod p × ZMod p))) (hSY : S ≤ Y)
    (hRY : ∀ φ, h4oR d φ ∈ Y) :
    Module.finrank (ZMod p) S + 3 ≤
      Module.finrank (ZMod p) (S.comap (h4oR d)) + Module.finrank (ZMod p) Y := by
  have hinj := h4oR_inj (W := W) d hd
  have hRg : Module.finrank (ZMod p) (LinearMap.range (h4oR (W := W) d)) = 3 := by
    rw [LinearMap.finrank_range_of_inj hinj, Subspace.dual_finrank_eq, hW]
  have hmc : Module.finrank (ZMod p) ((S.comap (h4oR d)).map (h4oR d)) =
      Module.finrank (ZMod p) (S.comap (h4oR d)) :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj (S.comap (h4oR d)))).symm
  have hint : (S.comap (h4oR d)).map (h4oR d) = S ⊓ LinearMap.range (h4oR (W := W) d) := by
    rw [Submodule.map_comap_eq, inf_comm]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq S (LinearMap.range (h4oR (W := W) d))
  have hle : S ⊔ LinearMap.range (h4oR (W := W) d) ≤ Y :=
    sup_le hSY (by rintro _ ⟨φ, rfl⟩; exact hRY φ)
  have hY := Submodule.finrank_mono hle
  rw [← hint, hmc, hRg] at hsup
  omega

private theorem h4o_I1 [Fact p.Prime] [Finite W] (hW : Module.finrank (ZMod p) W = 3)
    (S : Submodule (ZMod p) (W →ₗ[ZMod p] (ZMod p × ZMod p)))
    (hS : Module.finrank (ZMod p) S = 4) (d : ZMod p × ZMod p) (hd : d ≠ 0) :
    ∃ ψ : Module.Dual (ZMod p) W, ψ ≠ 0 ∧ h4oR d ψ ∈ S := by
  have hb := h4o_inter_bound hW S d hd ⊤ le_top fun _ => Submodule.mem_top
  rw [finrank_top, h4o_finrank_hom hW, hS] at hb
  have hne : S.comap (h4oR d) ≠ ⊥ := by
    intro h0; rw [h0, finrank_bot] at hb; omega
  obtain ⟨ψ, hψ, hψ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨ψ, hψ0, hψ⟩

private theorem h4o_two_of_finrank [Fact p.Prime] [Finite W]
    (T : Submodule (ZMod p) (Module.Dual (ZMod p) W)) (hT : 2 ≤ Module.finrank (ZMod p) T) :
    ∃ γ₁ γ₂ : Module.Dual (ZMod p) W,
      LinearIndependent (ZMod p) ![γ₁, γ₂] ∧ γ₁ ∈ T ∧ γ₂ ∈ T := by
  have hne : T ≠ ⊥ := by
    intro h0; rw [h0, finrank_bot] at hT; omega
  obtain ⟨x₀, hx₀T, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let x : T := ⟨x₀, hx₀T⟩
  have hx : x ≠ 0 := fun h => hx₀ (congrArg Subtype.val h)
  obtain ⟨y, hxy⟩ :=
    exists_linearIndependent_pair_of_one_lt_finrank (R := ZMod p) (M := T) (by omega) hx
  refine ⟨x, y, LinearIndependent.pair_iff.mpr fun s t hst => ?_, x.2, y.2⟩
  apply LinearIndependent.pair_iff.mp hxy s t
  exact Subtype.ext (by
    rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, Submodule.coe_zero]
    exact hst)

private theorem h4o_two_of_line [Fact p.Prime] [Finite W] (hW : Module.finrank (ZMod p) W = 3)
    (S : Submodule (ZMod p) (W →ₗ[ZMod p] (ZMod p × ZMod p)))
    (hS : Module.finrank (ZMod p) S = 4) (d : ZMod p × ZMod p) (hd : d ≠ 0)
    (χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p) (hχ : χ ≠ 0) (hχd : χ d = 0) (w : W)
    (hw : w ≠ 0) (hSχ : ∀ f ∈ S, χ (f w) = 0) :
    ∃ γ₁ γ₂ : Module.Dual (ZMod p) W, LinearIndependent (ZMod p) ![γ₁, γ₂] ∧
      h4oR d γ₁ ∈ S ∧ h4oR d γ₂ ∈ S := by
  let Φ : (W →ₗ[ZMod p] (ZMod p × ZMod p)) →ₗ[ZMod p] ZMod p :=
    { toFun := fun f => χ (f w)
      map_add' := fun f g => by simp
      map_smul' := fun c f => by simp }
  have hΦ0 : Φ ≠ 0 := by
    obtain ⟨d', hd'⟩ : ∃ d', χ d' ≠ 0 := by
      by_contra h; push Not at h; exact hχ (LinearMap.ext h)
    obtain ⟨θ, hθ⟩ := h4o_exists_dual_ne (p := p) w hw
    intro h0
    have h1 := LinearMap.congr_fun h0 (h4oR d' θ)
    change χ (θ w • d') = 0 at h1
    rw [map_smul, smul_eq_mul] at h1
    exact mul_ne_zero hθ hd' h1
  have hk := h4o_finrank_ker_functional Φ hΦ0
  rw [h4o_finrank_hom hW] at hk
  have hb := h4o_inter_bound hW S d hd (LinearMap.ker Φ)
    (fun f hf => LinearMap.mem_ker.mpr (hSχ f hf))
    (fun φ => LinearMap.mem_ker.mpr (by
      change χ (φ w • d) = 0
      rw [map_smul, hχd, smul_zero]))
  rw [hS] at hb
  obtain ⟨γ₁, γ₂, hγ, h₁, h₂⟩ := h4o_two_of_finrank (S.comap (h4oR d)) (by omega)
  exact ⟨γ₁, γ₂, hγ, h₁, h₂⟩

end H4OrbitsDim

section H4OrbitsRankOne

variable {p : ℕ} {W : Type*} [AddCommGroup W] [Module (ZMod p) W]

private theorem h4o_dual_triple [Fact p.Prime] [Finite W] (hW : Module.finrank (ZMod p) W = 3)
    (ρ : Fin 3 → Module.Dual (ZMod p) W) (hρ : LinearIndependent (ZMod p) ρ) :
    ∃ w : Fin 3 → W, ∀ k j, ρ k (w j) = if k = j then 1 else 0 := by
  have hcard : Fintype.card (Fin 3) =
      Module.finrank (ZMod p) (Module.Dual (ZMod p) W) := by
    rw [Subspace.dual_finrank_eq, hW, Fintype.card_fin]
  let b := basisOfLinearIndependentOfCardEqFinrank hρ hcard
  have hb : ∀ k, b k = ρ k := fun k => by simp [b]
  refine ⟨fun j => (Module.evalEquiv (ZMod p) W).symm (b.dualBasis j), fun k j => ?_⟩
  rw [← hb k, Module.apply_evalEquiv_symm_apply, Module.Basis.dualBasis_apply_self]

private theorem h4o_l2_finish [Fact p.Prime] [Finite W] (hW : Module.finrank (ZMod p) W = 3)
    (S : Submodule (ZMod p) (W →ₗ[ZMod p] (ZMod p × ZMod p)))
    (ρ₀ ρ₁ ρ₂ : Module.Dual (ZMod p) W) (hρ : LinearIndependent (ZMod p) ![ρ₀, ρ₁, ρ₂])
    (d₀ d₁ : ZMod p × ZMod p) (hd : LinearIndependent (ZMod p) ![d₀, d₁])
    (h₀ : h4oR d₀ ρ₀ + h4oR d₁ ρ₁ ∈ S) (h₁ : h4oR d₀ ρ₁ + h4oR d₁ ρ₂ ∈ S)
    (h₂ : h4oR d₀ ρ₂ ∈ S) (h₃ : h4oR d₁ ρ₀ ∈ S) : H4oCore S := by
  obtain ⟨w, hw⟩ := h4o_dual_triple hW _ hρ
  have hw0 : ∀ j, ρ₀ (w j) = if (0 : Fin 3) = j then 1 else 0 := hw 0
  have hw1 : ∀ j, ρ₁ (w j) = if (1 : Fin 3) = j then 1 else 0 := hw 1
  have hw2 : ∀ j, ρ₂ (w j) = if (2 : Fin 3) = j then 1 else 0 := hw 2
  refine ⟨.l2, ![h4oR d₀ ρ₀ + h4oR d₁ ρ₁, h4oR d₀ ρ₁ + h4oR d₁ ρ₂, h4oR d₀ ρ₂, h4oR d₁ ρ₀],
    w, ![d₀, d₁], trivial, fun i => ?_, hd, fun i j => ?_⟩
  · fin_cases i
    exacts [h₀, h₁, h₂, h₃]
  · fin_cases i <;> fin_cases j <;>
      simp [H4Orbit.gam, Fin.sum_univ_two, h4oR_apply, hw0, hw1, hw2]

private theorem h4o_l1m1_finish [Fact p.Prime] [Finite W] (hW : Module.finrank (ZMod p) W = 3)
    (S : Submodule (ZMod p) (W →ₗ[ZMod p] (ZMod p × ZMod p)))
    (ρ₀ ρ₁ ρ₂ : Module.Dual (ZMod p) W) (hρ : LinearIndependent (ZMod p) ![ρ₀, ρ₁, ρ₂])
    (d₀ d₁ : ZMod p × ZMod p) (hd : LinearIndependent (ZMod p) ![d₀, d₁])
    (h₀ : h4oR d₀ ρ₀ + h4oR d₁ ρ₂ ∈ S) (h₁ : h4oR d₀ ρ₂ ∈ S)
    (h₂ : h4oR d₁ ρ₀ ∈ S) (h₃ : h4oR d₁ ρ₁ ∈ S) : H4oCore S := by
  obtain ⟨w, hw⟩ := h4o_dual_triple hW _ hρ
  have hw0 : ∀ j, ρ₀ (w j) = if (0 : Fin 3) = j then 1 else 0 := hw 0
  have hw1 : ∀ j, ρ₁ (w j) = if (1 : Fin 3) = j then 1 else 0 := hw 1
  have hw2 : ∀ j, ρ₂ (w j) = if (2 : Fin 3) = j then 1 else 0 := hw 2
  refine ⟨.l1m1, ![h4oR d₀ ρ₀ + h4oR d₁ ρ₂, h4oR d₀ ρ₂, h4oR d₁ ρ₀, h4oR d₁ ρ₁],
    w, ![d₀, d₁], trivial, fun i => ?_, hd, fun i j => ?_⟩
  · fin_cases i
    exacts [h₀, h₁, h₂, h₃]
  · fin_cases i <;> fin_cases j <;>
      simp [H4Orbit.gam, Fin.sum_univ_two, h4oR_apply, hw0, hw1, hw2]

private theorem h4o_triple_indep_last [Fact p.Prime] (a b c : Module.Dual (ZMod p) W) (w : W)
    (hab : LinearIndependent (ZMod p) ![a, b]) (ha : a w = 0) (hb : b w = 0) (hc : c w ≠ 0) :
    LinearIndependent (ZMod p) ![a, b, c] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg' : g 0 • a + g 1 • b + g 2 • c = 0 := by
    simpa [Fin.sum_univ_three] using hg
  have h2 : g 2 = 0 := by
    have := LinearMap.congr_fun hg' w
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, ha, hb,
      zero_add, add_zero, smul_eq_mul, mul_zero] at this
    exact (mul_eq_zero.mp this).resolve_right hc
  rw [h2, zero_smul, add_zero] at hg'
  have h01 := LinearIndependent.pair_iff.mp hab _ _ hg'
  intro i
  fin_cases i
  exacts [h01.1, h01.2, h2]

private theorem h4o_triple_indep_mid [Fact p.Prime] (a c b : Module.Dual (ZMod p) W) (w : W)
    (hab : LinearIndependent (ZMod p) ![a, b]) (ha : a w = 0) (hb : b w = 0) (hc : c w ≠ 0) :
    LinearIndependent (ZMod p) ![a, c, b] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg' : g 0 • a + g 1 • c + g 2 • b = 0 := by
    simpa [Fin.sum_univ_three] using hg
  have h1 : g 1 = 0 := by
    have := LinearMap.congr_fun hg' w
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, ha, hb,
      zero_add, add_zero, smul_eq_mul, mul_zero] at this
    exact (mul_eq_zero.mp this).resolve_right hc
  rw [h1, zero_smul, add_zero] at hg'
  have h02 := LinearIndependent.pair_iff.mp hab _ _ hg'
  intro i
  fin_cases i
  exacts [h02.1, h1, h02.2]

private theorem h4o_pair_indep [Fact p.Prime] (γ ψ : Module.Dual (ZMod p) W) (w : W)
    (hγ : γ w ≠ 0) (hψw : ψ w = 0) (hψ : ψ ≠ 0) : LinearIndependent (ZMod p) ![γ, ψ] := by
  refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
  have hs : s = 0 := by
    have := LinearMap.congr_fun hst w
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, hψw,
      add_zero, smul_eq_mul, mul_zero] at this
    exact (mul_eq_zero.mp this).resolve_right hγ
  refine ⟨hs, ?_⟩
  rw [hs, zero_smul, zero_add] at hst
  exact (smul_eq_zero.mp hst).resolve_right hψ

private theorem h4o_eval_onto_or [Fact p.Prime] [Finite W]
    (S : Submodule (ZMod p) (W →ₗ[ZMod p] (ZMod p × ZMod p))) (w : W) :
    (∀ d, ∃ f ∈ S, f w = d) ∨
      ∃ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 ∧ ∀ f ∈ S, χ (f w) = 0 := by
  let E : (W →ₗ[ZMod p] (ZMod p × ZMod p)) →ₗ[ZMod p] (ZMod p × ZMod p) :=
    { toFun := fun f => f w
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  by_cases h : S.map E = ⊤
  · left
    intro d
    have hd : d ∈ S.map E := by rw [h]; exact Submodule.mem_top
    obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hd
    exact ⟨f, hf, rfl⟩
  · right
    obtain ⟨χ, hχ, hmap⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr h) inferInstance
    refine ⟨χ, hχ, fun f hf => ?_⟩
    have hm : χ (E f) ∈ (S.map E).map χ :=
      Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hf)
    rw [hmap, Submodule.mem_bot] at hm
    exact hm

private theorem h4o_line_B1 [Fact p.Prime] [Finite W] (hW : Module.finrank (ZMod p) W = 3)
    (S : Submodule (ZMod p) (W →ₗ[ZMod p] (ZMod p × ZMod p)))
    (hS : Module.finrank (ZMod p) S = 4) (χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p)
    (hχ : χ ≠ 0) (w : W) (hw : w ≠ 0) (hSχ : ∀ f ∈ S, χ (f w) = 0) :
    ∃ (d : ZMod p × ZMod p) (w' : W), d ≠ 0 ∧ w' ≠ 0 ∧
      ∀ φ : Module.Dual (ZMod p) W, φ w' = 0 → h4oR d φ ∈ S := by
  obtain ⟨d, hd, hχd⟩ := h4o_exists_ker (X := ZMod p × ZMod p) (Y := ZMod p) χ
    (by rw [Module.finrank_self, h4o_finrank_D]; omega)
  obtain ⟨γ₁, γ₂, hγ, h₁, h₂⟩ := h4o_two_of_line hW S hS d hd χ hχ hχd w hw hSχ
  obtain ⟨w', hw', hw'S⟩ := h4o_N1 hW S d γ₁ γ₂ hγ h₁ h₂
  exact ⟨d, w', hd, hw', hw'S⟩

end H4OrbitsRankOne

section H4OrbitsCaseB

variable {p : ℕ} {W : Type*} [AddCommGroup W] [Module (ZMod p) W]

/-- Case B2: no rank-one line of `S` has a codimension-one family of columns. -/
private theorem h4o_caseB2 [Fact p.Prime] [Finite W] (hW : Module.finrank (ZMod p) W = 3)
    (S : Submodule (ZMod p) (W →ₗ[ZMod p] (ZMod p × ZMod p)))
    (hS : Module.finrank (ZMod p) S = 4)
    (hA : ¬ ∃ φ : Module.Dual (ZMod p) W, φ ≠ 0 ∧ ∀ d, h4oR d φ ∈ S)
    (hB1 : ¬ ∃ (d : ZMod p × ZMod p) (w' : W), d ≠ 0 ∧ w' ≠ 0 ∧
      ∀ φ : Module.Dual (ZMod p) W, φ w' = 0 → h4oR d φ ∈ S) : H4oCore S := by
  obtain ⟨d₀, hd₀⟩ : ∃ d₀ : ZMod p × ZMod p, d₀ = (1, 0) := ⟨_, rfl⟩
  obtain ⟨d₁, hd₁⟩ : ∃ d₁ : ZMod p × ZMod p, d₁ = (0, 1) := ⟨_, rfl⟩
  have hd : LinearIndependent (ZMod p) ![d₀, d₁] := by
    refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
    rw [hd₀, hd₁] at hst
    have h1 := congrArg Prod.fst hst
    have h2 := congrArg Prod.snd hst
    simp at h1 h2
    exact ⟨h1, h2⟩
  have hd₀0 : d₀ ≠ 0 := by simpa using hd.ne_zero 0
  have hd₁0 : d₁ ≠ 0 := by simpa using hd.ne_zero 1
  obtain ⟨ψ₀, hψ₀0, hψ₀S⟩ := h4o_I1 hW S hS d₀ hd₀0
  obtain ⟨ψ₁, hψ₁0, hψ₁S⟩ := h4o_I1 hW S hS d₁ hd₁0
  have hψ : LinearIndependent (ZMod p) ![ψ₀, ψ₁] := by
    refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
    by_contra hne
    have hs : s ≠ 0 := by
      intro hs0
      rw [hs0, zero_smul, zero_add] at hst
      rcases smul_eq_zero.mp hst with ht | ht
      · exact hne ⟨hs0, ht⟩
      · exact hψ₁0 ht
    have heq : ψ₀ = (-s⁻¹ * t) • ψ₁ := by
      have h1 : s • ψ₀ = -(t • ψ₁) := eq_neg_of_add_eq_zero_left hst
      calc ψ₀ = s⁻¹ • (s • ψ₀) := by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
        _ = (-s⁻¹ * t) • ψ₁ := by rw [h1]; module
    apply hA
    refine ⟨ψ₀, hψ₀0, fun d => h4o_H9 S d₀ d₁ hd ψ₀ hψ₀S ?_ d⟩
    rw [heq, map_smul]
    exact S.smul_mem _ hψ₁S
  obtain ⟨w, hw, hw₀, hw₁⟩ := h4o_common_ker hW ψ₀ ψ₁
  rcases h4o_eval_onto_or S w with hon | ⟨χ, hχ, hSχ⟩
  swap
  · exact absurd (h4o_line_B1 hW S hS χ hχ w hw hSχ) hB1
  obtain ⟨f₀, hf₀S, hf₀w⟩ := hon d₁
  obtain ⟨f₁, hf₁S, hf₁w⟩ := hon d₀
  have hf₀1 : (f₀ w).1 = 0 := by rw [hf₀w, hd₁]
  have hf₀2 : (f₀ w).2 = 1 := by rw [hf₀w, hd₁]
  have hf₁1 : (f₁ w).1 = 1 := by rw [hf₁w, hd₀]
  have hf₁2 : (f₁ w).2 = 0 := by rw [hf₁w, hd₀]
  obtain ⟨s₀, t₀, hst₀⟩ := h4o_ann_eq_span hW w hw ψ₀ ψ₁ hψ hw₀ hw₁
    ((LinearMap.fst (ZMod p) (ZMod p) (ZMod p)).comp f₀) hf₀1
  obtain ⟨s₁, t₁, hst₁⟩ := h4o_ann_eq_span hW w hw ψ₀ ψ₁ hψ hw₀ hw₁
    ((LinearMap.snd (ZMod p) (ZMod p) (ZMod p)).comp f₁) hf₁2
  obtain ⟨s₂, t₂, hst₂⟩ := h4o_ann_eq_span hW w hw ψ₀ ψ₁ hψ hw₀ hw₁
    ((LinearMap.snd (ZMod p) (ZMod p) (ZMod p)).comp f₀ -
      (LinearMap.fst (ZMod p) (ZMod p) (ZMod p)).comp f₁)
    (by simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, hf₀2, hf₁1, sub_self])
  have e1 : ∀ x, s₀ * ψ₀ x + t₀ * ψ₁ x = (f₀ x).1 := fun x => by
    simpa only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.fst_apply, smul_eq_mul] using LinearMap.congr_fun hst₀ x
  have e2 : ∀ x, s₁ * ψ₀ x + t₁ * ψ₁ x = (f₁ x).2 := fun x => by
    simpa only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.snd_apply, smul_eq_mul] using LinearMap.congr_fun hst₁ x
  have e3 : ∀ x, s₂ * ψ₀ x + t₂ * ψ₁ x = (f₀ x).2 - (f₁ x).1 := fun x => by
    simpa only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.sub_apply, smul_eq_mul]
      using LinearMap.congr_fun hst₂ x
  obtain ⟨γ, hγdef⟩ : ∃ γ : Module.Dual (ZMod p) W,
      γ = (LinearMap.fst (ZMod p) (ZMod p) (ZMod p)).comp f₁ + s₂ • ψ₀ := ⟨_, rfl⟩
  have eγ : ∀ x, γ x = (f₁ x).1 + s₂ * ψ₀ x := fun x => by
    simp only [hγdef, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.fst_apply, smul_eq_mul]
  have hγw : γ w = 1 := by rw [eγ, hf₁1, hw₀, mul_zero, add_zero]
  have hγ0 : γ w ≠ 0 := by rw [hγw]; exact one_ne_zero
  have hF₀ : f₀ - s₀ • h4oR d₀ ψ₀ - t₂ • h4oR d₁ ψ₁ = h4oR d₀ (t₀ • ψ₁) + h4oR d₁ γ := by
    refine LinearMap.ext fun x => Prod.ext ?_ ?_
    · simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, h4oR_apply,
        hd₀, hd₁, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      linear_combination -e1 x
    · simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, h4oR_apply,
        hd₀, hd₁, Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul, eγ]
      linear_combination -e3 x
  have hF₁ : f₁ - t₁ • h4oR d₁ ψ₁ + s₂ • h4oR d₀ ψ₀ = h4oR d₀ γ + h4oR d₁ (s₁ • ψ₀) := by
    refine LinearMap.ext fun x => Prod.ext ?_ ?_
    · simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, h4oR_apply,
        hd₀, hd₁, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul, eγ]
      ring
    · simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, h4oR_apply,
        hd₀, hd₁, Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      linear_combination -e2 x
  have hM₀ : h4oR d₀ (t₀ • ψ₁) + h4oR d₁ γ ∈ S := by
    rw [← hF₀]
    exact S.sub_mem (S.sub_mem hf₀S (S.smul_mem _ hψ₀S)) (S.smul_mem _ hψ₁S)
  have hM₁ : h4oR d₀ γ + h4oR d₁ (s₁ • ψ₀) ∈ S := by
    rw [← hF₁]
    exact S.add_mem (S.sub_mem hf₁S (S.smul_mem _ hψ₁S)) (S.smul_mem _ hψ₀S)
  have ht₀ : t₀ ≠ 0 := by
    intro h0
    rw [h0, zero_smul, map_zero, zero_add] at hM₀
    obtain ⟨w', hw', hw'S⟩ :=
      h4o_N1 hW S d₁ γ ψ₁ (h4o_pair_indep γ ψ₁ w hγ0 hw₁ hψ₁0) hM₀ hψ₁S
    exact hB1 ⟨d₁, w', hd₁0, hw', hw'S⟩
  have hs₁ : s₁ ≠ 0 := by
    intro h0
    rw [h0, zero_smul, map_zero, add_zero] at hM₁
    obtain ⟨w', hw', hw'S⟩ :=
      h4o_N1 hW S d₀ γ ψ₀ (h4o_pair_indep γ ψ₀ w hγ0 hw₀ hψ₀0) hM₁ hψ₀S
    exact hB1 ⟨d₀, w', hd₀0, hw', hw'S⟩
  have hLI2 : LinearIndependent (ZMod p) ![t₀ • ψ₁, s₁ • ψ₀] := by
    refine LinearIndependent.pair_iff.mpr fun u v huv => ?_
    have h := LinearIndependent.pair_iff.mp hψ (v * s₁) (u * t₀) (by rw [← huv]; module)
    exact ⟨(mul_eq_zero.mp h.2).resolve_right ht₀, (mul_eq_zero.mp h.1).resolve_right hs₁⟩
  have hρ : LinearIndependent (ZMod p) ![t₀ • ψ₁, γ, s₁ • ψ₀] :=
    h4o_triple_indep_mid _ _ _ w hLI2 (by rw [LinearMap.smul_apply, hw₁, smul_zero])
      (by rw [LinearMap.smul_apply, hw₀, smul_zero]) hγ0
  exact h4o_l2_finish hW S _ _ _ hρ d₀ d₁ hd hM₀ hM₁
    (by rw [map_smul]; exact S.smul_mem _ hψ₀S) (by rw [map_smul]; exact S.smul_mem _ hψ₁S)

private theorem h4o_decomp [Fact p.Prime] (d₀ d₁ : ZMod p × ZMod p)
    (hd : LinearIndependent (ZMod p) ![d₀, d₁]) (f : W →ₗ[ZMod p] (ZMod p × ZMod p)) :
    ∃ c₀ c₁ : Module.Dual (ZMod p) W, f = h4oR d₀ c₀ + h4oR d₁ c₁ := by
  have hcard : Fintype.card (Fin 2) = Module.finrank (ZMod p) (ZMod p × ZMod p) := by
    rw [h4o_finrank_D, Fintype.card_fin]
  let b := basisOfLinearIndependentOfCardEqFinrank hd hcard
  have hb0 : b 0 = d₀ := by simp [b]
  have hb1 : b 1 = d₁ := by simp [b]
  refine ⟨(b.coord 0).comp f, (b.coord 1).comp f, LinearMap.ext fun x => ?_⟩
  have h := b.sum_repr (f x)
  rw [Fin.sum_univ_two, hb0, hb1] at h
  simp only [LinearMap.add_apply, h4oR_apply, LinearMap.comp_apply, Module.Basis.coord_apply]
  exact h.symm

private theorem h4o_ann_partner [Fact p.Prime] [Finite W] (hW : Module.finrank (ZMod p) W = 3)
    (w : W) (hw : w ≠ 0) (α : Module.Dual (ZMod p) W) (hα0 : α ≠ 0) (hαw : α w = 0) :
    ∃ ρ : Module.Dual (ZMod p) W, ρ w = 0 ∧ LinearIndependent (ZMod p) ![α, ρ] := by
  have hev0 : Module.Dual.eval (ZMod p) W w ≠ 0 := by
    intro h0
    obtain ⟨θ, hθ⟩ := h4o_exists_dual_ne (p := p) w hw
    apply hθ
    have := LinearMap.congr_fun h0 θ
    rwa [Module.Dual.eval_apply] at this
  have hk := h4o_finrank_ker_functional _ hev0
  rw [Subspace.dual_finrank_eq, hW] at hk
  have hαk : α ∈ LinearMap.ker (Module.Dual.eval (ZMod p) W w) := by
    rw [LinearMap.mem_ker, Module.Dual.eval_apply]; exact hαw
  have hx : (⟨α, hαk⟩ : LinearMap.ker (Module.Dual.eval (ZMod p) W w)) ≠ 0 := by
    intro h0; exact hα0 (congrArg Subtype.val h0)
  obtain ⟨y, hxy⟩ := exists_linearIndependent_pair_of_one_lt_finrank
    (R := ZMod p) (M := LinearMap.ker (Module.Dual.eval (ZMod p) W w)) (by omega) hx
  have hyw : (y : Module.Dual (ZMod p) W) w = 0 := by
    have := y.2
    rwa [LinearMap.mem_ker, Module.Dual.eval_apply] at this
  refine ⟨y, hyw, LinearIndependent.pair_iff.mpr fun s t hst => ?_⟩
  apply LinearIndependent.pair_iff.mp hxy s t
  exact Subtype.ext (by
    rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, Submodule.coe_zero]
    exact hst)

/-- Case B1: a rank-one line `R_{d₁}` of `S` has a codimension-one family of columns. -/
private theorem h4o_caseB1 [Fact p.Prime] [Finite W] (hW : Module.finrank (ZMod p) W = 3)
    (S : Submodule (ZMod p) (W →ₗ[ZMod p] (ZMod p × ZMod p)))
    (hS : Module.finrank (ZMod p) S = 4)
    (hA : ¬ ∃ φ : Module.Dual (ZMod p) W, φ ≠ 0 ∧ ∀ d, h4oR d φ ∈ S)
    (d₁ : ZMod p × ZMod p) (w₂ : W) (hd₁0 : d₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (hB1 : ∀ φ : Module.Dual (ZMod p) W, φ w₂ = 0 → h4oR d₁ φ ∈ S) : H4oCore S := by
  obtain ⟨d₀, hd'⟩ := exists_linearIndependent_pair_of_one_lt_finrank
    (R := ZMod p) (M := ZMod p × ZMod p) (by rw [h4o_finrank_D]; omega) hd₁0
  have hd : LinearIndependent (ZMod p) ![d₀, d₁] := LinearIndependent.pair_symm_iff.mp hd'
  have hd₀0 : d₀ ≠ 0 := by simpa using hd.ne_zero 0
  have hA' : ∀ φ : Module.Dual (ZMod p) W, φ ≠ 0 → h4oR d₀ φ ∈ S → h4oR d₁ φ ∈ S → False :=
    fun φ hφ h₀ h₁ => hA ⟨φ, hφ, h4o_H9 S d₀ d₁ hd φ h₀ h₁⟩
  obtain ⟨ψ, hψ0, hψS⟩ := h4o_I1 hW S hS d₀ hd₀0
  have hψw : ψ w₂ ≠ 0 := fun h0 => hA' ψ hψ0 hψS (hB1 ψ h0)
  obtain ⟨ψ', hψ'⟩ : ∃ ψ' : Module.Dual (ZMod p) W, ψ' = (ψ w₂)⁻¹ • ψ := ⟨_, rfl⟩
  have hψ'w : ψ' w₂ = 1 := by
    rw [hψ', LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hψw]
  have hψ'S : h4oR d₀ ψ' ∈ S := by
    rw [hψ', map_smul]; exact S.smul_mem _ hψS
  have hψ'0 : ψ' ≠ 0 := by
    intro h0; rw [h0, LinearMap.zero_apply] at hψ'w; exact zero_ne_one hψ'w
  rcases h4o_eval_onto_or S w₂ with hon | ⟨χ, hχ, hSχ⟩
  swap
  · have hχd₀ : χ d₀ = 0 := by
      have := hSχ _ hψ'S
      rwa [h4oR_apply, hψ'w, one_smul] at this
    obtain ⟨γ₁, γ₂, hγ, h₁, h₂⟩ := h4o_two_of_line hW S hS d₀ hd₀0 χ hχ hχd₀ w₂ hw₂ hSχ
    obtain ⟨φ, hφ0, hφw, a, b, hab⟩ := h4o_combo_vanish γ₁ γ₂ hγ w₂
    refine (hA' φ hφ0 ?_ (hB1 φ hφw)).elim
    rw [← hab, map_add, map_smul, map_smul]
    exact S.add_mem (S.smul_mem a h₁) (S.smul_mem b h₂)
  obtain ⟨f₅, hf₅S, hf₅w⟩ := hon d₁
  obtain ⟨c₀, c₁, hc⟩ := h4o_decomp d₀ d₁ hd f₅
  have hcw : c₀ w₂ = 0 ∧ c₁ w₂ - 1 = 0 := by
    apply LinearIndependent.pair_iff.mp hd
    have h := LinearMap.congr_fun hc w₂
    rw [hf₅w, LinearMap.add_apply, h4oR_apply, h4oR_apply] at h
    calc c₀ w₂ • d₀ + (c₁ w₂ - 1) • d₁ = (c₀ w₂ • d₀ + c₁ w₂ • d₁) - d₁ := by module
      _ = 0 := by rw [← h, sub_self]
  have hc₁w : (c₁ - ψ') w₂ = 0 := by
    rw [LinearMap.sub_apply, hψ'w]; exact hcw.2
  have hF : h4oR d₀ c₀ + h4oR d₁ ψ' ∈ S := by
    have hmem := S.sub_mem hf₅S (hB1 _ hc₁w)
    have heq : f₅ - h4oR d₁ (c₁ - ψ') = h4oR d₀ c₀ + h4oR d₁ ψ' := by
      rw [hc, map_sub]; abel
    rwa [heq] at hmem
  have hc₀0 : c₀ ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_add] at hF
    exact hA' ψ' hψ'0 hψ'S hF
  obtain ⟨ρ, hρw, hρ⟩ := h4o_ann_partner hW w₂ hw₂ c₀ hc₀0 hcw.1
  have hρ3 : LinearIndependent (ZMod p) ![c₀, ρ, ψ'] :=
    h4o_triple_indep_last c₀ ρ ψ' w₂ hρ hcw.1 hρw (by rw [hψ'w]; exact one_ne_zero)
  exact h4o_l1m1_finish hW S c₀ ρ ψ' hρ3 d₀ d₁ hd hF hψ'S (hB1 _ hcw.1) (hB1 _ hρw)

end H4OrbitsCaseB

section H4OrbitsCaseA

variable {p : ℕ} {W : Type*} [AddCommGroup W] [Module (ZMod p) W]

/-- Table `diag` from a pencil `g₀, g₁` on `ker φ` and the full line `R_• φ ≤ S`. -/
private theorem h4o_tab_diag [Fact p.Prime]
    (S : Submodule (ZMod p) (W →ₗ[ZMod p] (ZMod p × ZMod p)))
    (φ : Module.Dual (ZMod p) W) (w₂ : W) (hw₂ : φ w₂ = 1) (hφ : ∀ d, h4oR d φ ∈ S)
    (g₀ g₁ : W →ₗ[ZMod p] (ZMod p × ZMod p)) (hg₀ : g₀ ∈ S) (hg₁ : g₁ ∈ S)
    (x₀ x₁ : W) (hx₀ : φ x₀ = 0) (hx₁ : φ x₁ = 0) (D₀ D₁ : ZMod p × ZMod p)
    (hD : LinearIndependent (ZMod p) ![D₀, D₁])
    (v00 : g₀ x₀ = D₀) (v01 : g₀ x₁ = 0) (v10 : g₁ x₀ = 0) (v11 : g₁ x₁ = D₁) :
    H4oCore S := by
  refine ⟨.diag, ![g₀ - h4oR (g₀ w₂) φ, g₁ - h4oR (g₁ w₂) φ, h4oR D₀ φ, h4oR D₁ φ],
    ![x₀, x₁, w₂], ![D₀, D₁], trivial, fun i => ?_, hD, fun i j => ?_⟩
  · fin_cases i
    exacts [S.sub_mem hg₀ (hφ _), S.sub_mem hg₁ (hφ _), hφ _, hφ _]
  · fin_cases i <;> fin_cases j <;>
      simp [H4Orbit.gam, Fin.sum_univ_two, h4oR_apply, hx₀, hx₁, hw₂, v00, v01, v10, v11]

/-- Table `jordan`. -/
private theorem h4o_tab_jordan [Fact p.Prime]
    (S : Submodule (ZMod p) (W →ₗ[ZMod p] (ZMod p × ZMod p)))
    (φ : Module.Dual (ZMod p) W) (w₂ : W) (hw₂ : φ w₂ = 1) (hφ : ∀ d, h4oR d φ ∈ S)
    (g₀ g₁ : W →ₗ[ZMod p] (ZMod p × ZMod p)) (hg₀ : g₀ ∈ S) (hg₁ : g₁ ∈ S)
    (x₀ x₁ : W) (hx₀ : φ x₀ = 0) (hx₁ : φ x₁ = 0) (D₀ D₁ : ZMod p × ZMod p)
    (hD : LinearIndependent (ZMod p) ![D₀, D₁])
    (v00 : g₀ x₀ = D₀) (v01 : g₀ x₁ = D₁) (v10 : g₁ x₀ = 0) (v11 : g₁ x₁ = D₀) :
    H4oCore S := by
  refine ⟨.jordan, ![g₀ - h4oR (g₀ w₂) φ, g₁ - h4oR (g₁ w₂) φ, h4oR D₀ φ, h4oR D₁ φ],
    ![x₀, x₁, w₂], ![D₀, D₁], trivial, fun i => ?_, hD, fun i j => ?_⟩
  · fin_cases i
    exacts [S.sub_mem hg₀ (hφ _), S.sub_mem hg₁ (hφ _), hφ _, hφ _]
  · fin_cases i <;> fin_cases j <;>
      simp [H4Orbit.gam, Fin.sum_univ_two, h4oR_apply, hx₀, hx₁, hw₂, v00, v01, v10, v11]

/-- Table `irred c₁ c₂`. -/
private theorem h4o_tab_irred [Fact p.Prime]
    (S : Submodule (ZMod p) (W →ₗ[ZMod p] (ZMod p × ZMod p)))
    (φ : Module.Dual (ZMod p) W) (w₂ : W) (hw₂ : φ w₂ = 1) (hφ : ∀ d, h4oR d φ ∈ S)
    (g₀ g₁ : W →ₗ[ZMod p] (ZMod p × ZMod p)) (hg₀ : g₀ ∈ S) (hg₁ : g₁ ∈ S)
    (x₀ x₁ : W) (hx₀ : φ x₀ = 0) (hx₁ : φ x₁ = 0) (D₀ D₁ : ZMod p × ZMod p)
    (hD : LinearIndependent (ZMod p) ![D₀, D₁]) (c₁ c₂ : ZMod p)
    (ho : ∀ t : ZMod p, t ^ 2 + c₂ * t + c₁ ≠ 0)
    (v00 : g₀ x₀ = D₀) (v01 : g₀ x₁ = D₁) (v10 : g₁ x₀ = (-c₁) • D₁)
    (v11 : g₁ x₁ = D₀ + (-c₂) • D₁) : H4oCore S := by
  refine ⟨.irred c₁ c₂, ![g₀ - h4oR (g₀ w₂) φ, g₁ - h4oR (g₁ w₂) φ, h4oR D₀ φ, h4oR D₁ φ],
    ![x₀, x₁, w₂], ![D₀, D₁], ho, fun i => ?_, hD, fun i j => ?_⟩
  · fin_cases i
    exacts [S.sub_mem hg₀ (hφ _), S.sub_mem hg₁ (hφ _), hφ _, hφ _]
  · fin_cases i <;> fin_cases j <;>
      simp [H4Orbit.gam, Fin.sum_univ_two, h4oR_apply, hx₀, hx₁, hw₂, v00, v01, v10, v11]

private theorem h4o_shear_indep [Fact p.Prime] (e₀ e₁ : ZMod p × ZMod p)
    (he : LinearIndependent (ZMod p) ![e₀, e₁]) (c : ZMod p) :
    LinearIndependent (ZMod p) ![e₀ - c • e₁, e₁] := by
  refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.mp he s (t - s * c) (by rw [← hst]; module)
  rw [h1, zero_mul, sub_zero] at h2
  exact ⟨h1, h2⟩

private theorem h4o_diag_indep [Fact p.Prime] (e₀ e₁ : ZMod p × ZMod p)
    (he : LinearIndependent (ZMod p) ![e₀, e₁]) (l m : ZMod p) (hlm : l ≠ m) :
    LinearIndependent (ZMod p) ![(l - m) • (e₀ - m • e₁), (m - l) • (e₀ - l • e₁)] := by
  have hlm' : l - m ≠ 0 := sub_ne_zero.mpr hlm
  refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.mp he ((s - t) * (l - m))
    ((t * l - s * m) * (l - m)) (by rw [← hst]; module)
  have h1' : s - t = 0 := (mul_eq_zero.mp h1).resolve_right hlm'
  have h2' : t * l - s * m = 0 := (mul_eq_zero.mp h2).resolve_right hlm'
  have ht : t * (l - m) = 0 := by linear_combination h2' + m * h1'
  have ht0 : t = 0 := (mul_eq_zero.mp ht).resolve_right hlm'
  exact ⟨by linear_combination h1' + ht0, ht0⟩

/-- The pencil `A₀, A₁` on `ker φ` with `A₀ u₀ = e₀`, `A₀ u₁ = e₁`, `A₁ u₁ = e₀`,
`A₁ u₀ = α e₀ + β e₁`: the roots of `t² - α t - β` decide `diag`, `jordan` or `irred`. -/
private theorem h4o_pencil [Fact p.Prime]
    (S : Submodule (ZMod p) (W →ₗ[ZMod p] (ZMod p × ZMod p)))
    (φ : Module.Dual (ZMod p) W) (w₂ : W) (hw₂ : φ w₂ = 1) (hφ : ∀ d, h4oR d φ ∈ S)
    (A₀ A₁ : W →ₗ[ZMod p] (ZMod p × ZMod p)) (hA₀ : A₀ ∈ S) (hA₁ : A₁ ∈ S)
    (u₀ u₁ : W) (hu₀ : φ u₀ = 0) (hu₁ : φ u₁ = 0) (e₀ e₁ : ZMod p × ZMod p)
    (he : LinearIndependent (ZMod p) ![e₀, e₁]) (α β : ZMod p)
    (h00 : A₀ u₀ = e₀) (h01 : A₀ u₁ = e₁) (h11 : A₁ u₁ = e₀)
    (h10 : A₁ u₀ = α • e₀ + β • e₁) : H4oCore S := by
  have hx : ∀ c : ZMod p, φ (u₀ - c • u₁) = 0 := fun c => by
    rw [map_sub, map_smul, hu₀, hu₁, smul_zero, sub_zero]
  by_cases hroot : ∃ l : ZMod p, l ^ 2 - α * l - β = 0
  · obtain ⟨l, hl⟩ := hroot
    obtain ⟨m, hm⟩ : ∃ m : ZMod p, m = α - l := ⟨_, rfl⟩
    have hα : α = l + m := by rw [hm]; ring
    have hβ : β = -(l * m) := by rw [hm]; linear_combination -hl
    have h10' : A₁ u₀ = (l + m) • e₀ - (l * m) • e₁ := by rw [h10, hα, hβ]; module
    by_cases hlm : l = m
    · rw [← hlm] at h10'
      refine h4o_tab_jordan S φ w₂ hw₂ hφ A₀ (A₁ - l • A₀) hA₀ (S.sub_mem hA₁ (S.smul_mem _ hA₀))
        (u₀ - l • u₁) u₁ (hx l) hu₁ (e₀ - l • e₁) e₁ (h4o_shear_indep e₀ e₁ he l)
        (by rw [map_sub, map_smul, h00, h01]) h01 ?_
        (by rw [LinearMap.sub_apply, LinearMap.smul_apply, h11, h01])
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, h00, h01, h10',
        h11]
      module
    · refine h4o_tab_diag S φ w₂ hw₂ hφ (A₁ - m • A₀) (A₁ - l • A₀)
        (S.sub_mem hA₁ (S.smul_mem _ hA₀)) (S.sub_mem hA₁ (S.smul_mem _ hA₀))
        (u₀ - m • u₁) (u₀ - l • u₁) (hx m) (hx l) ((l - m) • (e₀ - m • e₁))
        ((m - l) • (e₀ - l • e₁)) (h4o_diag_indep e₀ e₁ he l m hlm) ?_ ?_ ?_ ?_ <;>
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, h00, h01,
          h10', h11] <;>
        module
  · refine h4o_tab_irred S φ w₂ hw₂ hφ A₀ A₁ hA₀ hA₁ (u₀ - α • u₁) u₁ (hx α) hu₁
      (e₀ - α • e₁) e₁ (h4o_shear_indep e₀ e₁ he α) (-β) (-α)
      (fun t ht => hroot ⟨t, by linear_combination ht⟩) ?_ ?_ ?_ ?_ <;>
      simp only [map_sub, map_smul, h00, h01, h10, h11] <;>
      module

/-- Case A: some `φ ≠ 0` has `R_d φ ∈ S` for every `d`. -/
private theorem h4o_caseA [Fact p.Prime] [Finite W] (hW : Module.finrank (ZMod p) W = 3)
    (S : Submodule (ZMod p) (W →ₗ[ZMod p] (ZMod p × ZMod p)))
    (hS : Module.finrank (ZMod p) S = 4)
    (hfaith : ∀ x : W, (∀ f ∈ S, f x = 0) → x = 0)
    (hd2' : ∀ (χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p) (θ : Module.Dual (ZMod p) W),
      χ ≠ 0 → ¬ ∀ f ∈ S, ∃ c : ZMod p, ∀ x, χ (f x) = c * θ x)
    (φ : Module.Dual (ZMod p) W) (hφ0 : φ ≠ 0) (hφ : ∀ d, h4oR d φ ∈ S) : H4oCore S := by
  obtain ⟨x₀, hx₀⟩ : ∃ x, φ x ≠ 0 := by
    by_contra h; push Not at h; exact hφ0 (LinearMap.ext h)
  obtain ⟨w₂, hw₂def⟩ : ∃ w₂ : W, w₂ = (φ x₀)⁻¹ • x₀ := ⟨_, rfl⟩
  have hw₂ : φ w₂ = 1 := by rw [hw₂def, map_smul, smul_eq_mul, inv_mul_cancel₀ hx₀]
  have hU : Module.finrank (ZMod p) (LinearMap.ker φ) = 2 := by
    have := h4o_finrank_ker_functional φ hφ0; omega
  let res : (W →ₗ[ZMod p] (ZMod p × ZMod p)) →ₗ[ZMod p]
      (LinearMap.ker φ →ₗ[ZMod p] (ZMod p × ZMod p)) :=
    { toFun := fun f => f.comp (LinearMap.ker φ).subtype
      map_add' := fun _ _ => LinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
  have hvan : ∀ (χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p) (f : W →ₗ[ZMod p] (ZMod p × ZMod p)),
      (∀ u : LinearMap.ker φ, χ (f u) = 0) → ∀ x, χ (f x) = χ (f w₂) * φ x := by
    intro χ f hf x
    have := h4o_vanish φ w₂ hw₂ (χ.comp f) (fun u hu => hf ⟨u, LinearMap.mem_ker.mpr hu⟩) x
    simp only [LinearMap.comp_apply, smul_eq_mul] at this
    exact this.trans (mul_comm _ _)
  obtain ⟨A₀, hA₀S, hinj⟩ : ∃ A₀ ∈ S, Function.Injective (res A₀) := by
    by_contra hcon
    push Not at hcon
    rcases singular_2x2_subspace_common_ker_h4o hU h4o_finrank_D (S.map res)
        (by rintro _ ⟨f, hf, rfl⟩; exact hcon f hf) with ⟨χ, hχ, hχS⟩ | ⟨u, hu, huS⟩
    · exact hd2' χ φ hχ fun f hf =>
        ⟨χ (f w₂), hvan χ f (hχS _ (Submodule.mem_map_of_mem hf))⟩
    · exact hu (Submodule.coe_eq_zero.mp
        (hfaith _ fun f hf => huS _ (Submodule.mem_map_of_mem hf)))
  obtain ⟨A₁, hA₁S, hA₁⟩ : ∃ A₁ ∈ S, ∀ c : ZMod p, res A₁ ≠ c • res A₀ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨Rφ, hRφ⟩ : ∃ Rφ : (ZMod p × ZMod p) →ₗ[ZMod p] (W →ₗ[ZMod p] (ZMod p × ZMod p)),
        ∀ d x, Rφ d x = φ x • d := ⟨LinearMap.smulRightₗ φ, fun _ _ => rfl⟩
    have hle : S ≤ Submodule.span (ZMod p) {A₀} ⊔ LinearMap.range Rφ := by
      intro f hf
      obtain ⟨c, hc⟩ := hcon f hf
      have hg : ∀ x, (f - c • A₀) x = φ x • (f - c • A₀) w₂ :=
        h4o_vanish φ w₂ hw₂ (f - c • A₀) fun u hu => by
          have := LinearMap.congr_fun hc ⟨u, LinearMap.mem_ker.mpr hu⟩
          rw [LinearMap.sub_apply, LinearMap.smul_apply]
          exact sub_eq_zero.mpr this
      have hfeq : f = c • A₀ + Rφ ((f - c • A₀) w₂) := by
        refine LinearMap.ext fun x => ?_
        have h1 := hg x
        simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, hRφ] at h1 ⊢
        rw [← h1]
        abel
      rw [hfeq]
      exact Submodule.add_mem_sup
        (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self A₀))
        (LinearMap.mem_range_self _ _)
    have h1 : Module.finrank (ZMod p) (Submodule.span (ZMod p) {A₀}) ≤ 1 := by
      simpa using finrank_span_le_card ({A₀} : Set (W →ₗ[ZMod p] (ZMod p × ZMod p)))
    have h2 : Module.finrank (ZMod p) (LinearMap.range Rφ) ≤ 2 := by
      have := LinearMap.finrank_range_le Rφ
      rwa [h4o_finrank_D] at this
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span (ZMod p) {A₀})
      (LinearMap.range Rφ)
    have h4 := Submodule.finrank_mono hle
    omega
  obtain ⟨eqv, heqv⟩ : ∃ eqv : LinearMap.ker φ ≃ₗ[ZMod p] (ZMod p × ZMod p),
      ∀ z, eqv z = A₀ z :=
    ⟨LinearMap.linearEquivOfInjective (res A₀) hinj (by rw [hU, h4o_finrank_D]),
      fun _ => rfl⟩
  have hA₀eq : ∀ y, A₀ (eqv.symm y) = y := fun y => by
    rw [← heqv, LinearEquiv.apply_symm_apply]
  obtain ⟨E, hE⟩ : ∃ E : (ZMod p × ZMod p) →ₗ[ZMod p] (ZMod p × ZMod p),
      ∀ y, E y = A₁ (eqv.symm y) := ⟨(res A₁).comp eqv.symm.toLinearMap, fun _ => rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, LinearIndependent (ZMod p) ![v, E v] := by
    by_contra hcon
    push Not at hcon
    obtain ⟨a, ha⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent hcon
    apply hA₁ a
    refine LinearMap.ext fun u => ?_
    have h1 := LinearMap.congr_fun ha (eqv u)
    rw [hE, LinearEquiv.symm_apply_apply, LinearMap.smul_apply, Module.End.one_apply,
      heqv] at h1
    exact h1
  have hv' : LinearIndependent (ZMod p) ![E v, v] := LinearIndependent.pair_symm_iff.mp hv
  obtain ⟨α, β, hab⟩ := h4o_pair_span (E v) v hv' (E (E v))
  exact h4o_pencil S φ w₂ hw₂ hφ A₀ A₁ hA₀S hA₁S (eqv.symm (E v)) (eqv.symm v)
    (LinearMap.mem_ker.mp (eqv.symm (E v)).2) (LinearMap.mem_ker.mp (eqv.symm v).2) (E v) v
    hv' α β (hA₀eq _) (hA₀eq _) (hE v).symm ((hE (E v)).symm.trans hab.symm)

/-- Every `4`-dimensional faithful `S ≤ Hom(W, 𝔽_p²)` with `d(χ) ≥ 2` has an `S`-level normal
form. -/
private theorem h4o_core [Fact p.Prime] [Finite W] (hW : Module.finrank (ZMod p) W = 3)
    (S : Submodule (ZMod p) (W →ₗ[ZMod p] (ZMod p × ZMod p)))
    (hS : Module.finrank (ZMod p) S = 4)
    (hfaith : ∀ x : W, (∀ f ∈ S, f x = 0) → x = 0)
    (hd2' : ∀ (χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p) (θ : Module.Dual (ZMod p) W),
      χ ≠ 0 → ¬ ∀ f ∈ S, ∃ c : ZMod p, ∀ x, χ (f x) = c * θ x) : H4oCore S := by
  by_cases hA : ∃ φ : Module.Dual (ZMod p) W, φ ≠ 0 ∧ ∀ d, h4oR d φ ∈ S
  · obtain ⟨φ, hφ0, hφ⟩ := hA
    exact h4o_caseA hW S hS hfaith hd2' φ hφ0 hφ
  by_cases hB : ∃ (d : ZMod p × ZMod p) (w' : W), d ≠ 0 ∧ w' ≠ 0 ∧
      ∀ φ : Module.Dual (ZMod p) W, φ w' = 0 → h4oR d φ ∈ S
  · obtain ⟨d, w', hd, hw', hB⟩ := hB
    exact h4o_caseB1 hW S hS hA d w' hd hw' hB
  exact h4o_caseB2 hW S hS hA hB

end H4OrbitsCaseA

/-- **`h = 4` normal forms.** An `AbsorbAlg` with `dim W = 3`, `h = 4` and `d(χ) ≥ 2` for every
`χ ≠ 0` has bases `(e, w, χ)` putting `Γ` into one of the five tables `H4Orbit.gam`. -/
theorem exists_h4NormalForm {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W) (hW : Module.finrank (ZMod p) W = 3)
    (hh4 : alg.conjRank = 4)
    (hd2 : ∀ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 → 2 ≤ alg.funcRank χ) :
    ∃ (o : H4Orbit p) (e : Fin 4 → V) (w : Fin 3 → W)
      (χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p), IsH4NormalForm alg o e w χ := by
  refine h4o_finish alg hh4 (h4o_core hW (LinearMap.range alg.Γ) hh4 ?_ ?_)
  · intro x hx
    have hmem : x ∈ ⨅ v : V, LinearMap.ker (alg.Γ v) :=
      (Submodule.mem_iInf _).mpr fun v =>
        LinearMap.mem_ker.mpr (hx _ (LinearMap.mem_range_self alg.Γ v))
    rw [alg.Γ_faith] at hmem
    exact (Submodule.mem_bot _).mp hmem
  · intro χ θ hχ hall
    have hle : LinearMap.range
        ((LinearMap.llcomp (ZMod p) W (ZMod p × ZMod p) (ZMod p) χ).comp alg.Γ) ≤
        Submodule.span (ZMod p) ({θ} : Set (W →ₗ[ZMod p] ZMod p)) := by
      rintro _ ⟨v, rfl⟩
      obtain ⟨c, hc⟩ := hall _ (LinearMap.mem_range_self alg.Γ v)
      refine Submodule.mem_span_singleton.mpr ⟨c, LinearMap.ext fun x => ?_⟩
      rw [LinearMap.smul_apply, smul_eq_mul]
      exact (hc x).symm
    have h1 := Submodule.finrank_mono hle
    have h2 : Module.finrank (ZMod p)
        (Submodule.span (ZMod p) ({θ} : Set (W →ₗ[ZMod p] ZMod p))) ≤ 1 := by
      simpa using finrank_span_le_card ({θ} : Set (W →ₗ[ZMod p] ZMod p))
    have h3 : 2 ≤ Module.finrank (ZMod p) (LinearMap.range
        ((LinearMap.llcomp (ZMod p) W (ZMod p × ZMod p) (ZMod p) χ).comp alg.Γ)) := hd2 χ hχ
    omega

end AmitClass3Rank2
