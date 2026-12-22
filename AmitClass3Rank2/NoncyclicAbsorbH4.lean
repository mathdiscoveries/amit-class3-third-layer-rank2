/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.NoncyclicAbsorbN8
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Branch 1B: Theorems N12 & N13 (`h = 4`, `(w_eff, mW) = (3, 3)`, all `p ≥ 2`, arbitrary `K`)

Closes `h = alg.conjRank = 4` with `dim W = 3` and `∀ χ ≠ 0, 2 ≤ alg.funcRank χ` for every prime
`p ≥ 2`, every arity `m ≥ 0`, and arbitrary `K = ker Γ`, entirely in pure-kernel Lean 4 (zero
`native_decide`, with a finite decision in the binary irreducible case).
1. Orbit-free all-prime (`p ≥ 2`) `β(V, K) = 0` closure `partialSplit_h4_zeroK` (including the
   self-contained `p = 2` `inv_t` refinement via `T₀' = span(e₁' + e₂', t_nil)`).
2. Elementary all-prime (`p ≥ 2`) 5-orbit Kronecker classification (`h4_L2`, `h4_diag`,
   `h4_L1_M1`, `h4_jordan`, `h4_irred`).
3. Arbitrary-`K` closure for all 5 orbits across all odd `p ≥ 3` (Theorem N12) and `p = 2`
   (constructing `PartialSplit alg 1` for `κ = 1`). In the irreducible case at `p = 2`,
   `irred_norm_onto` in `NoncyclicAbsorbH4Irred.lean` proves solvability of the norm
   equation by exhaustive finite decision over `ZMod 2` with kernel-checked `decide +revert`.
-/

public section

namespace AmitClass3Rank2

open Multiplicative

section FinrankHelpersH4

private theorem set_pair_eq_range {α : Type*} (a b : α) :
    ({a, b} : Set α) = Set.range ![a, b] := by
  ext x; constructor
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp

private theorem set_triple_eq_range {α : Type*} (a b c : α) :
    ({a, b, c} : Set α) = Set.range ![a, b, c] := by
  ext x; constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp

private theorem set_quad_eq_range {α : Type*} (a b c d : α) :
    ({a, b, c, d} : Set α) = Set.range ![a, b, c, d] := by
  ext x; constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp

private theorem eq_zero_of_disjoint_mem {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {A B : Submodule K V} (hd : Disjoint A B) {x : V} (ha : x ∈ A) (hb : x ∈ B) : x = 0 := by
  have h : x ∈ A ⊓ B := ⟨ha, hb⟩
  rw [hd.eq_bot] at h
  exact (Submodule.mem_bot _).mp h

private theorem finrank_range_add_ker_h4 {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) :
    Module.finrank K (LinearMap.range f) + Module.finrank K (LinearMap.ker f) =
      Module.finrank K V := by
  rw [← LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange f)]
  exact Submodule.finrank_quotient_add_finrank (LinearMap.ker f)

private theorem finrank_sup_eq_add_of_disjoint_h4 {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (A B : Submodule K V) (hd : Disjoint A B) :
    Module.finrank K (A ⊔ B : Submodule K V) = Module.finrank K A + Module.finrank K B := by
  let f : A × B →ₗ[K] (A ⊔ B : Submodule K V) :=
    { toFun := fun ab => ⟨ab.1.1 + ab.2.1, Submodule.add_mem_sup ab.1.2 ab.2.2⟩
      map_add' := fun _ _ => Subtype.ext (by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel)
      map_smul' := fun _ _ => Subtype.ext (by simp [smul_add]) }
  have hbij : Function.Bijective f := by
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨a, b⟩ hab
      have h0 : a.1 + b.1 = 0 := congrArg Subtype.val hab
      have ha_eq : a.1 = -b.1 := eq_neg_of_add_eq_zero_left h0
      have hmem : a.1 ∈ A ⊓ B := ⟨a.2, ha_eq ▸ B.neg_mem b.2⟩
      rw [hd.eq_bot] at hmem
      have ha0 : a.1 = 0 := (Submodule.mem_bot _).mp hmem
      have hb0 : b.1 = 0 := by rw [ha0, zero_add] at h0; exact h0
      exact Prod.ext (Subtype.ext ha0) (Subtype.ext hb0)
    · rintro ⟨_, hv⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective f hbij), Module.finrank_prod]

private theorem finrank_linearMap_eq_h4 {K V W : Type*} [Field K]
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
private theorem singular_2x2_subspace_common_ker {p : ℕ} [Fact p.Prime] {U D : Type*}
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
    have hrk := finrank_range_add_ker_h4 f₀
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
              congrArg (Submodule.span (ZMod p)) (set_pair_eq_range d₀ (g₀ u₀))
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
              congrArg (Submodule.span (ZMod p)) (set_pair_eq_range d₀ (f u₀))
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

end FinrankHelpersH4

/-! ### 1. Orbit-free all-prime (`p ≥ 2`) `β(V, K) = 0` closure (Step 1 of Theorem N12 + `p = 2`) -/

section Step1ZeroK

/-- Given 6 scalars `(c01, c02, c03, c12, c13, c23)` with `c01 ≠ 0` satisfying the Plücker
Pfaffian `c01 * c23 - c02 * c13 + c03 * c12 = 0` and vanishing under an alternating bilinear map
`β` on basis vectors `(b0, b1, b2, b3)`, constructs two independent vectors `(t1, t2)` with
`β t1 t2 = 0`. -/
private theorem exists_iso_plane_of_pfaffian_c01 {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    (β : V →ₗ[ZMod p] V →ₗ[ZMod p] W) (hβ_self : ∀ v, β v v = 0)
    (b0 b1 b2 b3 : V)
    (hind : ∀ x0 x1 x2 x3 : ZMod p,
      x0 • b0 + x1 • b1 + x2 • b2 + x3 • b3 = 0 → x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0)
    (c01 c02 c03 c12 c13 c23 : ZMod p) (hc01 : c01 ≠ 0)
    (hpf : c01 * c23 - c02 * c13 + c03 * c12 = 0)
    (hker : c01 • β b0 b1 + c02 • β b0 b2 + c03 • β b0 b3 +
      c12 • β b1 b2 + c13 • β b1 b3 + c23 • β b2 b3 = 0) :
    ∃ (t1 t2 : V), (∀ x y : ZMod p, x • t1 + y • t2 = 0 → x = 0 ∧ y = 0) ∧
      β t1 t2 = 0 ∧ t1 ∈ Submodule.span (ZMod p) ({b0, b1, b2, b3} : Set V) ∧
      t2 ∈ Submodule.span (ZMod p) ({b0, b1, b2, b3} : Set V) := by
  have hskew : ∀ u v : V, β u v = -β v u := fun u v => by
    have h := hβ_self (u + v)
    rw [map_add β, LinearMap.add_apply, map_add, map_add, hβ_self, hβ_self,
      zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  let a : ZMod p := -c12 * c01⁻¹
  let b : ZMod p := -c13 * c01⁻¹
  let c : ZMod p := c02 * c01⁻¹
  let d : ZMod p := c03 * c01⁻¹
  let t1 : V := b0 + a • b2 + b • b3
  let t2 : V := b1 + c • b2 + d • b3
  refine ⟨t1, t2, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have hlin : x • b0 + y • b1 + (x * a + y * c) • b2 + (x * b + y * d) • b3 = 0 := by
      calc x • b0 + y • b1 + (x * a + y * c) • b2 + (x * b + y * d) • b3
          = x • (b0 + a • b2 + b • b3) + y • (b1 + c • b2 + d • b3) := by
              simp only [smul_add, smul_smul, add_smul]; abel
        _ = 0 := hxy
    obtain ⟨hx, hy, _, _⟩ := hind x y (x * a + y * c) (x * b + y * d) hlin
    exact ⟨hx, hy⟩
  · have hmul : c01 • β t1 t2 = 0 := by
      have hadbc : c01 * (a * d - b * c) = c23 := by
        dsimp only [a, b, c, d]
        have h1 : c01 * (-c12 * c01⁻¹ * (c03 * c01⁻¹) - -c13 * c01⁻¹ * (c02 * c01⁻¹)) =
            (c02 * c13 - c03 * c12) * c01⁻¹ := by
          have : c01 * c01⁻¹ = 1 := mul_inv_cancel₀ hc01
          linear_combination (c02 * c13 - c03 * c12) * c01⁻¹ * this
        have h2 : c02 * c13 - c03 * c12 = c01 * c23 := by linear_combination -hpf
        rw [h1, h2, mul_right_comm, mul_inv_cancel₀ hc01, one_mul]
      have hβ21 : β b2 b1 = -β b1 b2 := hskew b2 b1
      have hβ31 : β b3 b1 = -β b1 b3 := hskew b3 b1
      have hβ32 : β b3 b2 = -β b2 b3 := hskew b3 b2
      have hexp : β t1 t2 = β b0 b1 + c • β b0 b2 + d • β b0 b3 +
          (-a) • β b1 b2 + (-b) • β b1 b3 + (a * d - b * c) • β b2 b3 := by
        dsimp only [t1, t2]
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
          hβ_self, smul_zero, add_zero, hβ21, hβ31, hβ32, smul_add, smul_neg, neg_smul,
          sub_smul, smul_smul, mul_comm d a, mul_comm c b]
        abel
      rw [hexp]
      have hc02 : c01 * c = c02 := by dsimp only [c]; rw [mul_comm, inv_mul_cancel_right₀ hc01]
      have hc03 : c01 * d = c03 := by dsimp only [d]; rw [mul_comm, inv_mul_cancel_right₀ hc01]
      have hc12 : c01 * (-a) = c12 := by
        dsimp only [a]; rw [neg_mul, neg_neg, mul_comm, inv_mul_cancel_right₀ hc01]
      have hc13 : c01 * (-b) = c13 := by
        dsimp only [b]; rw [neg_mul, neg_neg, mul_comm, inv_mul_cancel_right₀ hc01]
      simp only [smul_add, smul_smul, hc02, hc03, hc12, hc13, hadbc]
      exact hker
    exact (smul_eq_zero.mp hmul).resolve_left hc01
  · refine Submodule.add_mem _ (Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_))
      (Submodule.smul_mem _ _ ?_) <;> exact Submodule.subset_span (by simp)
  · refine Submodule.add_mem _ (Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_))
      (Submodule.smul_mem _ _ ?_) <;> exact Submodule.subset_span (by simp)

/-- Plücker Pfaffian existence of an isotropic 2-plane `T₀ ≤ V₀` (`β(T₀, T₀) = 0`) whenever
`dim V₀ = 4` and `dim W = 3` (all primes `p ≥ 2`). -/
private theorem exists_iso_plane_dim4 {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (β : V →ₗ[ZMod p] V →ₗ[ZMod p] W) (hβ_self : ∀ v, β v v = 0)
    (V₀ : Submodule (ZMod p) V) (hV₀ : Module.finrank (ZMod p) V₀ = 4)
    (hW : Module.finrank (ZMod p) W = 3) :
    ∃ (t1 t2 : V), t1 ∈ V₀ ∧ t2 ∈ V₀ ∧
      (∀ x y : ZMod p, x • t1 + y • t2 = 0 → x = 0 ∧ y = 0) ∧ β t1 t2 = 0 := by
  classical
  let b := (Module.finBasis (ZMod p) V₀).reindex (finCongr hV₀)
  let e0 : V := (b 0).1
  let e1 : V := (b 1).1
  let e2 : V := (b 2).1
  let e3 : V := (b 3).1
  have hskew : ∀ u v : V, β u v = -β v u := fun u v => by
    have h := hβ_self (u + v)
    rw [map_add β, LinearMap.add_apply, map_add, map_add, hβ_self, hβ_self,
      zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hind : ∀ x0 x1 x2 x3 : ZMod p,
      x0 • e0 + x1 • e1 + x2 • e2 + x3 • e3 = 0 → x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 := by
    intro x0 x1 x2 x3 h
    have h' : ∑ i : Fin 4, (![x0, x1, x2, x3] i) • b i = 0 := by
      apply Subtype.ext
      simpa [Fin.sum_univ_four, e0, e1, e2, e3, add_assoc] using h
    have hlin := Fintype.linearIndependent_iff.mp b.linearIndependent ![x0, x1, x2, x3] h'
    exact ⟨hlin 0, hlin 1, hlin 2, hlin 3⟩
  let L : (Fin 6 → ZMod p) →ₗ[ZMod p] W :=
    { toFun := fun ω => ω 0 • β e0 e1 + ω 1 • β e0 e2 + ω 2 • β e0 e3 +
        ω 3 • β e1 e2 + ω 4 • β e1 e3 + ω 5 • β e2 e3
      map_add' := fun _ _ => by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun _ _ => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, smul_add] }
  have hker_ge : 3 ≤ Module.finrank (ZMod p) (LinearMap.ker L) := by
    have h1 := finrank_range_add_ker_h4 L
    have h2 : Module.finrank (ZMod p) (LinearMap.range L) ≤ 3 :=
      (Submodule.finrank_le (LinearMap.range L)).trans_eq hW
    have h6 : Module.finrank (ZMod p) (Fin 6 → ZMod p) = 6 := by simp
    omega
  -- Apply `card_zeros_system_ne_ge` to the Pfaffian quadratic on `ker L`.
  let K := LinearMap.ker L
  let proj : Fin 6 → K →ₗ[ZMod p] ZMod p := fun i => (LinearMap.proj i).comp K.subtype
  let pf : Multiplicative K → ZMod p := fun ω =>
    proj 0 (toAdd ω) * proj 5 (toAdd ω) - proj 1 (toAdd ω) * proj 4 (toAdd ω) +
      proj 2 (toAdd ω) * proj 3 (toAdd ω)
  have hpf_poly : IsPolyMap p 2 pf := by
    have h05 := IsPolyMap.mul (isPolyMap_linearMap (proj 0)) (isPolyMap_linearMap (proj 5))
    have h14 := IsPolyMap.mul (isPolyMap_linearMap (proj 1)) (isPolyMap_linearMap (proj 4))
    have h23 := IsPolyMap.mul (isPolyMap_linearMap (proj 2)) (isPolyMap_linearMap (proj 3))
    have hneg : IsPolyMap p 2 (fun ω : Multiplicative K =>
        (-1 : ZMod p) * (proj 1 (toAdd ω) * proj 4 (toAdd ω))) := by
      simpa using IsPolyMap.mul (IsPolyMap.const (m := p) (-1 : ZMod p)) h14
    have hsub : IsPolyMap p 2 (fun ω : Multiplicative K =>
        proj 0 (toAdd ω) * proj 5 (toAdd ω) - proj 1 (toAdd ω) * proj 4 (toAdd ω)) := by
      convert IsPolyMap.add h05 hneg using 1
      funext ω; ring
    exact IsPolyMap.add hsub h23
  have hcnt := card_zeros_system_ne_ge (p := p) (H := Multiplicative K)
    isPGroup_multiplicative_zmod (ι := Unit) (f := fun _ => pf) (k := fun _ => 2)
    (fun _ => hpf_poly) (u := fun _ => 1) (d := 0) (r := 0) (IsPolyMap.const 1)
    (Nat.zero_le _) (1 : Multiplicative K) (fun _ => by simp [pf]) one_ne_zero
  have hcardK : p ^ 3 ≤ Nat.card (Multiplicative K) := by
    rw [Nat.card_congr toAdd, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hker_ge
  have htwo_le :
      2 ≤ Nat.card {h : Multiplicative K // (∀ _ : Unit, pf h = 0) ∧ (1 : ZMod p) ≠ 0} := by
    have h1 : p ^ 3 ≤ p ^ 2 *
        Nat.card {h : Multiplicative K // (∀ _ : Unit, pf h = 0) ∧ (1 : ZMod p) ≠ 0} := by
      simpa using hcardK.trans hcnt
    have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
    have h2 : p ^ 2 * p ≤ p ^ 2 *
        Nat.card {h : Multiplicative K // (∀ _ : Unit, pf h = 0) ∧ (1 : ZMod p) ≠ 0} := by
      simpa [pow_succ] using h1
    exact hp.trans (Nat.le_of_mul_le_mul_left h2 (pow_pos (Fact.out : p.Prime).pos 2))
  have hex_ne : ∃ ω : K, ω ≠ 0 ∧ pf (ofAdd ω) = 0 := by
    by_contra hall; push Not at hall
    have hle1 : Nat.card {h : Multiplicative K // (∀ _ : Unit, pf h = 0) ∧ (1 : ZMod p) ≠ 0} ≤
        1 := by
      have : Fintype {h : Multiplicative K // (∀ _ : Unit, pf h = 0) ∧ (1 : ZMod p) ≠ 0} :=
        Fintype.ofFinite _
      have : Subsingleton {h : Multiplicative K // (∀ _ : Unit, pf h = 0) ∧ (1 : ZMod p) ≠ 0} :=
        ⟨fun a b => Subtype.ext (by
          have ha : toAdd a.1 = 0 := by
            by_contra hne; exact hall (toAdd a.1) hne (by simpa using a.2.1 ())
          have hb : toAdd b.1 = 0 := by
            by_contra hne; exact hall (toAdd b.1) hne (by simpa using b.2.1 ())
          exact toAdd.injective (ha.trans hb.symm))⟩
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
    omega
  obtain ⟨⟨ω, hωL⟩, hω_ne, hω_pf⟩ := hex_ne
  have hω_ker : ω 0 • β e0 e1 + ω 1 • β e0 e2 + ω 2 • β e0 e3 +
      ω 3 • β e1 e2 + ω 4 • β e1 e3 + ω 5 • β e2 e3 = 0 := LinearMap.mem_ker.mp hωL
  have hpf_eq : ω 0 * ω 5 - ω 1 * ω 4 + ω 2 * ω 3 = 0 := hω_pf
  have hspan_le : ∀ s : Set V, s ⊆ ({e0, e1, e2, e3} : Set V) →
      Submodule.span (ZMod p) s ≤ V₀ := fun s hs => by
    rw [Submodule.span_le]
    intro v hv
    rcases hs hv with rfl | rfl | rfl | rfl
    · exact (b 0).2
    · exact (b 1).2
    · exact (b 2).2
    · exact (b 3).2
  -- Case split on which of `ω 0, ..., ω 5` is nonzero!
  by_cases h0 : ω 0 ≠ 0
  · obtain ⟨t1, t2, hi, hβ0, ht1, ht2⟩ :=
      exists_iso_plane_of_pfaffian_c01 β hβ_self e0 e1 e2 e3 hind
        (ω 0) (ω 1) (ω 2) (ω 3) (ω 4) (ω 5) h0 hpf_eq hω_ker
    exact ⟨t1, t2, hspan_le _ Set.Subset.rfl ht1, hspan_le _ Set.Subset.rfl ht2, hi, hβ0⟩
  · by_cases h1 : ω 1 ≠ 0
    · obtain ⟨t1, t2, hi, hβ0, ht1, ht2⟩ :=
        exists_iso_plane_of_pfaffian_c01 β hβ_self e0 e2 e1 e3
          (fun x0 x2 x1 x3 h => by
            obtain ⟨a, b, c, d⟩ := hind x0 x1 x2 x3 (by rw [← h]; abel)
            exact ⟨a, c, b, d⟩)
          (ω 1) (ω 0) (ω 2) (-ω 3) (ω 5) (ω 4) h1 (by linear_combination -hpf_eq)
          (by rw [hskew e2 e1, smul_neg, neg_smul, neg_neg]; rw [← hω_ker]; abel)
      exact ⟨t1, t2, hspan_le _ (by intro x hx; simp only [Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx ⊢; tauto) ht1,
        hspan_le _ (by intro x hx; simp only [Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx ⊢; tauto) ht2, hi, hβ0⟩
    · by_cases h2 : ω 2 ≠ 0
      · obtain ⟨t1, t2, hi, hβ0, ht1, ht2⟩ :=
          exists_iso_plane_of_pfaffian_c01 β hβ_self e0 e3 e2 e1
            (fun x0 x3 x2 x1 h => by
              obtain ⟨a, b, c, d⟩ := hind x0 x1 x2 x3 (by rw [← h]; abel)
              exact ⟨a, d, c, b⟩)
            (ω 2) (ω 1) (ω 0) (-ω 5) (-ω 4) (-ω 3) h2 (by linear_combination -hpf_eq)
            (by
              rw [hskew e3 e2, hskew e3 e1, hskew e2 e1]
              simp only [smul_neg, neg_smul, neg_neg]; rw [← hω_ker]; abel)
        exact ⟨t1, t2, hspan_le _ (by intro x hx; simp only [Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx ⊢; tauto) ht1,
          hspan_le _ (by intro x hx; simp only [Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx ⊢; tauto) ht2, hi, hβ0⟩
      · by_cases h3 : ω 3 ≠ 0
        · obtain ⟨t1, t2, hi, hβ0, ht1, ht2⟩ :=
            exists_iso_plane_of_pfaffian_c01 β hβ_self e1 e2 e0 e3
              (fun x1 x2 x0 x3 h => by
                obtain ⟨a, b, c, d⟩ := hind x0 x1 x2 x3 (by rw [← h]; abel)
                exact ⟨b, c, a, d⟩)
              (ω 3) (-ω 0) (ω 4) (-ω 1) (ω 5) (ω 2) h3 (by linear_combination hpf_eq)
              (by
                rw [hskew e1 e0, hskew e2 e0]
                simp only [smul_neg, neg_smul, neg_neg]; rw [← hω_ker]; abel)
          exact ⟨t1, t2, hspan_le _ (by intro x hx; simp only [Set.mem_insert_iff,
              Set.mem_singleton_iff] at hx ⊢; tauto) ht1,
            hspan_le _ (by intro x hx; simp only [Set.mem_insert_iff,
              Set.mem_singleton_iff] at hx ⊢; tauto) ht2, hi, hβ0⟩
        · by_cases h4 : ω 4 ≠ 0
          · obtain ⟨t1, t2, hi, hβ0, ht1, ht2⟩ :=
              exists_iso_plane_of_pfaffian_c01 β hβ_self e1 e3 e0 e2
                (fun x1 x3 x0 x2 h => by
                  obtain ⟨a, b, c, d⟩ := hind x0 x1 x2 x3 (by rw [← h]; abel)
                  exact ⟨b, d, a, c⟩)
                (ω 4) (-ω 0) (ω 3) (-ω 2) (-ω 5) (ω 1) h4 (by linear_combination -hpf_eq)
                (by
                  rw [hskew e1 e0, hskew e3 e0, hskew e3 e2]
                  simp only [smul_neg, neg_smul, neg_neg]; rw [← hω_ker]; abel)
            exact ⟨t1, t2, hspan_le _ (by intro x hx; simp only [Set.mem_insert_iff,
                Set.mem_singleton_iff] at hx ⊢; tauto) ht1,
              hspan_le _ (by intro x hx; simp only [Set.mem_insert_iff,
                Set.mem_singleton_iff] at hx ⊢; tauto) ht2, hi, hβ0⟩
          · have h5 : ω 5 ≠ 0 := by
              intro h5; apply hω_ne; apply Subtype.ext; funext i
              fin_cases i
              · exact not_not.mp h0
              · exact not_not.mp h1
              · exact not_not.mp h2
              · exact not_not.mp h3
              · exact not_not.mp h4
              · exact h5
            obtain ⟨t1, t2, hi, hβ0, ht1, ht2⟩ :=
              exists_iso_plane_of_pfaffian_c01 β hβ_self e2 e3 e0 e1
                (fun x2 x3 x0 x1 h => by
                  obtain ⟨a, b, c, d⟩ := hind x0 x1 x2 x3 (by rw [← h]; abel)
                  exact ⟨c, d, a, b⟩)
                (ω 5) (-ω 1) (-ω 3) (-ω 2) (-ω 4) (ω 0) h5 (by linear_combination hpf_eq)
                (by
                  rw [hskew e2 e0, hskew e2 e1, hskew e3 e0, hskew e3 e1]
                  simp only [smul_neg, neg_smul, neg_neg]; rw [← hω_ker]; abel)
            exact ⟨t1, t2, hspan_le _ (by intro x hx; simp only [Set.mem_insert_iff,
                Set.mem_singleton_iff] at hx ⊢; tauto) ht1,
              hspan_le _ (by intro x hx; simp only [Set.mem_insert_iff,
                Set.mem_singleton_iff] at hx ⊢; tauto) ht2, hi, hβ0⟩

/-- Helper: given a direct sum `V₀ = span(u, v) ⊕ T₀` (`T₀ = span(t₁, t₂)`, `β(T₀, T₀) = 0`)
where `t ↦ alg.Γ u (alg.β u t)` is surjective `T₀ → 𝔽_p²`, builds `PartialSplit alg 1` on `V`
(using `β(V, K) = 0`). -/
private theorem partialSplit_of_det_u_on_T0 {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W) (hβK : ∀ v : V, ∀ k ∈ alg.actionKer, alg.β v k = 0)
    (V₀ : Submodule (ZMod p) V) (hV₀_compl : IsCompl V₀ alg.actionKer)
    (u v t1 t2 : V) (hu : u ∈ V₀) (hv : v ∈ V₀) (ht1 : t1 ∈ V₀) (ht2 : t2 ∈ V₀)
    (hind : ∀ a b c d : ZMod p,
      a • u + b • v + c • t1 + d • t2 = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)
    (hV₀_dim : Module.finrank (ZMod p) V₀ = 4)
    (hβT : alg.β t1 t2 = 0)
    (hsurj : ∀ d : ZMod p × ZMod p, ∃ c1 c2 : ZMod p,
      alg.Γ u (alg.β u (c1 • t1 + c2 • t2)) = d) :
    PartialSplit alg 1 := by
  obtain ⟨c1, c2, hc⟩ := hsurj (-alg.Γ u (alg.β u v))
  let v' : V := v + c1 • t1 + c2 • t2
  have hkill_u : alg.Γ u (alg.β u v') = 0 := by
    dsimp only [v']
    rw [add_assoc, map_add, map_add, hc, add_neg_cancel]
  let T₀ : Submodule (ZMod p) V := Submodule.span (ZMod p) ({t1, t2} : Set V)
  let S₀ : Submodule (ZMod p) V :=
    Submodule.span (ZMod p) ({u, v'} : Set V) ⊔ alg.actionKer
  have hind' : ∀ a b c d : ZMod p,
      a • u + b • v' + c • t1 + d • t2 = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
    intro a b c d h
    have h1 : a • u + b • v + (b * c1 + c) • t1 + (b * c2 + d) • t2 = 0 := by
      dsimp only [v'] at h
      calc a • u + b • v + (b * c1 + c) • t1 + (b * c2 + d) • t2
          = a • u + b • (v + c1 • t1 + c2 • t2) + c • t1 + d • t2 := by
              simp only [smul_add, smul_smul, add_smul]; abel
        _ = 0 := h
    obtain ⟨ha, hb, htc, htd⟩ := hind a b (b * c1 + c) (b * c2 + d) h1
    rw [hb, zero_mul, zero_add] at htc htd
    exact ⟨ha, hb, htc, htd⟩
  have hV₀_eq : Submodule.span (ZMod p) ({u, v', t1, t2} : Set V) = V₀ := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]; rintro x (rfl | rfl | rfl | rfl)
      · exact hu
      · exact V₀.add_mem (V₀.add_mem hv (V₀.smul_mem _ ht1)) (V₀.smul_mem _ ht2)
      · exact ht1
      · exact ht2
    · have hli : LinearIndependent (ZMod p) ![u, v', t1, t2] := by
        rw [Fintype.linearIndependent_iff]; intro q hq
        have hq' : q 0 • u + q 1 • v' + q 2 • t1 + q 3 • t2 = 0 := by
          simpa [Fin.sum_univ_four, add_assoc] using hq
        obtain ⟨h0, h1, h2, h3⟩ := hind' _ _ _ _ hq'
        intro i; fin_cases i <;> assumption
      have hsr : ({u, v', t1, t2} : Set V) = Set.range ![u, v', t1, t2] :=
        set_quad_eq_range u v' t1 t2
      rw [hsr, finrank_span_eq_card hli, Fintype.card_fin, hV₀_dim]
  have hcompl : IsCompl T₀ S₀ := by
    constructor
    · rw [Submodule.disjoint_def]; intro x hxT hxS
      obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hxT
      obtain ⟨s, hs, k, hk, hsk⟩ := Submodule.mem_sup.mp hxS
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hs
      have hdiff_V0 : (a • u + b • v' - (c • t1 + d • t2)) ∈ V₀ :=
        V₀.sub_mem (V₀.add_mem (V₀.smul_mem _ hu)
          (V₀.smul_mem _ (V₀.add_mem (V₀.add_mem hv (V₀.smul_mem _ ht1)) (V₀.smul_mem _ ht2))))
          (V₀.add_mem (V₀.smul_mem _ ht1) (V₀.smul_mem _ ht2))
      have hdiff_K : (a • u + b • v' - (c • t1 + d • t2)) ∈ alg.actionKer := by
        have heq : a • u + b • v' - (c • t1 + d • t2) = -k := by
          have : a • u + b • v' + k = c • t1 + d • t2 := hsk
          calc a • u + b • v' - (c • t1 + d • t2)
              = a • u + b • v' - (a • u + b • v' + k) := by rw [this]
            _ = -k := by abel
        rw [heq]; exact alg.actionKer.neg_mem hk
      have h0 : a • u + b • v' - (c • t1 + d • t2) = 0 :=
        eq_zero_of_disjoint_mem hV₀_compl.disjoint hdiff_V0 hdiff_K
      have hlin : a • u + b • v' + (-c) • t1 + (-d) • t2 = 0 := by
        calc a • u + b • v' + (-c) • t1 + (-d) • t2
            = a • u + b • v' - (c • t1 + d • t2) := by simp only [neg_smul]; abel
          _ = 0 := h0
      obtain ⟨_, _, hc0, hd0⟩ := hind' a b (-c) (-d) hlin
      rw [neg_eq_zero.mp hc0, neg_eq_zero.mp hd0, zero_smul, zero_smul, add_zero]
    · rw [codisjoint_iff, eq_top_iff]; intro x _
      have hx : x ∈ V₀ ⊔ alg.actionKer := by rw [hV₀_compl.codisjoint.eq_top]; trivial
      obtain ⟨v0, hv0, k, hk, rfl⟩ := Submodule.mem_sup.mp hx
      rw [← hV₀_eq] at hv0
      have hv0_sup : v0 ∈ T₀ ⊔ Submodule.span (ZMod p) ({u, v'} : Set V) := by
        have hle : Submodule.span (ZMod p) ({u, v', t1, t2} : Set V) ≤
            T₀ ⊔ Submodule.span (ZMod p) ({u, v'} : Set V) := by
          rw [Submodule.span_le]; rintro y (rfl | rfl | rfl | rfl)
          · exact Submodule.mem_sup_right (Submodule.subset_span (by simp))
          · exact Submodule.mem_sup_right (Submodule.subset_span (by simp))
          · exact Submodule.mem_sup_left (Submodule.subset_span (by simp))
          · exact Submodule.mem_sup_left (Submodule.subset_span (by simp))
        exact hle hv0
      obtain ⟨t, ht, s, hs, rfl⟩ := Submodule.mem_sup.mp hv0_sup
      rw [add_assoc]
      exact Submodule.add_mem_sup ht (Submodule.add_mem_sup hs hk)
  -- Pick nonzero `χ` killing `d_v := alg.Γ v' (alg.β u v')`.
  let dv : ZMod p × ZMod p := alg.Γ v' (alg.β u v')
  let χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p :=
    if dv = 0 then LinearMap.fst (ZMod p) (ZMod p) (ZMod p)
    else dv.2 • LinearMap.fst (ZMod p) (ZMod p) (ZMod p) -
      dv.1 • LinearMap.snd (ZMod p) (ZMod p) (ZMod p)
  have hχ_ne : χ ≠ 0 := by
    dsimp only [χ]; split_ifs with h0
    · intro h; exact one_ne_zero (LinearMap.congr_fun h (1, 0))
    · intro h
      have h1 : dv.2 = 0 := by simpa using LinearMap.congr_fun h (1, 0)
      have h2 : dv.1 = 0 := by
        have := LinearMap.congr_fun h (0, 1)
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.fst_apply,
          LinearMap.snd_apply, smul_eq_mul, mul_zero, mul_one, zero_sub, LinearMap.zero_apply,
          neg_eq_zero] at this
        exact this
      exact h0 (Prod.ext h2 h1)
  have hχ_dv : χ dv = 0 := by
    dsimp only [χ]; split_ifs with h0
    · rw [h0, map_zero]
    · simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, smul_eq_mul]; ring
  refine ⟨T₀, S₀, hcompl, ?_, Or.inr (Or.inl ⟨rfl, χ, hχ_ne, ?_⟩)⟩
  · intro a ha b hb c _
    obtain ⟨a1, a2, rfl⟩ := Submodule.mem_span_pair.mp ha
    obtain ⟨b1, b2, rfl⟩ := Submodule.mem_span_pair.mp hb
    have hβ0 : alg.β (a1 • t1 + a2 • t2) (b1 • t1 + b2 • t2) = 0 := by
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        alg.β_self, hβT, alg.β_skew t2 t1, neg_zero, smul_zero, add_zero]
    rw [hβ0, map_zero]
  · intro a ha b hb c hc
    obtain ⟨sa, hsa, ka, hka, rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨sb, hsb, kb, hkb, rfl⟩ := Submodule.mem_sup.mp hb
    obtain ⟨sc, hsc, kc, hkc, rfl⟩ := Submodule.mem_sup.mp hc
    obtain ⟨a1, a2, rfl⟩ := Submodule.mem_span_pair.mp hsa
    obtain ⟨b1, b2, rfl⟩ := Submodule.mem_span_pair.mp hsb
    obtain ⟨c1', c2', rfl⟩ := Submodule.mem_span_pair.mp hsc
    have hβ_ab : alg.β (a1 • u + a2 • v' + ka) (b1 • u + b2 • v' + kb) =
        (a1 * b2 - a2 * b1) • alg.β u v' := by
      have hka0 : alg.β ka (b1 • u + b2 • v') = 0 := by
        rw [alg.β_skew, hβK _ _ hka, neg_zero]
      rw [map_add alg.β, LinearMap.add_apply, map_add (alg.β (a1 • u + a2 • v')),
        map_add (alg.β ka), hβK _ _ hkb, hβK _ _ hkb, hka0, add_zero, add_zero, add_zero]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        alg.β_self, alg.β_skew v' u, smul_neg, smul_zero, add_zero, zero_add,
        smul_smul, sub_smul, mul_comm b1 a2, mul_comm b2 a1]
      abel
    rw [hβ_ab, map_smul, map_add alg.Γ, LinearMap.add_apply, LinearMap.mem_ker.mp hkc,
      LinearMap.zero_apply, add_zero, map_add alg.Γ, LinearMap.add_apply, map_smul alg.Γ,
      map_smul alg.Γ, LinearMap.smul_apply, LinearMap.smul_apply, hkill_u, smul_zero,
      zero_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    change (a1 * b2 - a2 * b1) * (c2' * χ dv) = 0
    rw [hχ_dv, mul_zero, mul_zero]

/-- Helper: given a 3-dim subspace `H ≤ V₀` with `χ(Γ(H)(β(H, H))) = 0` (`χ ≠ 0`) and `β(V, K) = 0`,
builds `PartialSplit alg 1` on `V` (`1 + 3` split). -/
private theorem partialSplit_of_hyperplane_chi {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W) (hβK : ∀ v : V, ∀ k ∈ alg.actionKer, alg.β v k = 0)
    (V₀ : Submodule (ZMod p) V) (hV₀_compl : IsCompl V₀ alg.actionKer)
    (H : Submodule (ZMod p) V) (hH_le : H ≤ V₀)
    (hH_dim : Module.finrank (ZMod p) H = 3) (hV₀_dim : Module.finrank (ZMod p) V₀ = 4)
    (χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p) (hχ : χ ≠ 0)
    (hkill : ∀ a ∈ H, ∀ b ∈ H, ∀ c ∈ H, χ (alg.Γ c (alg.β a b)) = 0) :
    PartialSplit alg 1 := by
  let S₀ : Submodule (ZMod p) V := H ⊔ alg.actionKer
  obtain ⟨T₀, hcompl'⟩ := Submodule.exists_isCompl S₀
  have hcompl : IsCompl T₀ S₀ := hcompl'.symm
  have hT_dim : Module.finrank (ZMod p) T₀ = 1 := by
    have h1 := finrank_sup_eq_add_of_disjoint_h4 T₀ S₀ hcompl.disjoint
    rw [hcompl.codisjoint.eq_top, finrank_top] at h1
    have h2 := finrank_sup_eq_add_of_disjoint_h4 V₀ alg.actionKer hV₀_compl.disjoint
    rw [hV₀_compl.codisjoint.eq_top, finrank_top, hV₀_dim] at h2
    have hdisjHK : Disjoint H alg.actionKer := hV₀_compl.disjoint.mono_left hH_le
    have h3 := finrank_sup_eq_add_of_disjoint_h4 H alg.actionKer hdisjHK
    rw [hH_dim] at h3
    change Module.finrank (ZMod p) S₀ = 3 + Module.finrank (ZMod p) alg.actionKer at h3
    omega
  refine ⟨T₀, S₀, hcompl, ?_, Or.inr (Or.inl ⟨rfl, χ, hχ, ?_⟩)⟩
  · intro a ha b hb c _
    let bT := (Module.finBasis (ZMod p) T₀).reindex (finCongr hT_dim)
    have ha' : a = (bT.repr ⟨a, ha⟩ 0) • (bT 0).1 := by
      simpa using congrArg Subtype.val (bT.sum_repr ⟨a, ha⟩).symm
    have hb' : b = (bT.repr ⟨b, hb⟩ 0) • (bT 0).1 := by
      simpa using congrArg Subtype.val (bT.sum_repr ⟨b, hb⟩).symm
    rw [ha', hb', map_smul alg.β, LinearMap.smul_apply, map_smul (alg.β _), alg.β_self,
      smul_zero, smul_zero, map_zero]
  · intro a ha b hb c hc
    obtain ⟨ha0, haH, ka, hka, rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨hb0, hbH, kb, hkb, rfl⟩ := Submodule.mem_sup.mp hb
    obtain ⟨hc0, hcH, kc, hkc, rfl⟩ := Submodule.mem_sup.mp hc
    have hβ_ab : alg.β (ha0 + ka) (hb0 + kb) = alg.β ha0 hb0 := by
      rw [map_add alg.β, LinearMap.add_apply, map_add, map_add, hβK _ _ hkb, hβK _ _ hkb,
        alg.β_skew ka hb0, hβK _ _ hka, neg_zero, add_zero, add_zero, add_zero]
    rw [hβ_ab, map_add alg.Γ, LinearMap.add_apply, LinearMap.mem_ker.mp hkc,
      LinearMap.zero_apply, add_zero]
    exact hkill ha0 haH hb0 hbH hc0 hcH

/-- Helper: an independent pair `t₁, t₂` spans a plane. -/
private theorem h4_T₀_dim {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] (t1 t2 : V)
    (ht_ind : ∀ c d : ZMod p, c • t1 + d • t2 = 0 → c = 0 ∧ d = 0) :
    Module.finrank (ZMod p) (Submodule.span (ZMod p) ({t1, t2} : Set V)) = 2 := by
  have hli : LinearIndependent (ZMod p) ![t1, t2] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h' : c 0 • t1 + c 1 • t2 = 0 := by simpa [Fin.sum_univ_two] using hc
    obtain ⟨h0, h1⟩ := ht_ind _ _ h'
    intro i; fin_cases i <;> assumption
  rw [set_pair_eq_range t1 t2, finrank_span_eq_card hli, Fintype.card_fin]

/-- Helper: the `h = 4` frame `V₀ = span(e₁, e₂, t₁, t₂)` with `β(t₁, t₂) = 0`. -/
private theorem h4_setup {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W) (hW : Module.finrank (ZMod p) W = 3)
    (hh4 : alg.conjRank = 4) :
    ∃ (V₀ : Submodule (ZMod p) V) (e1 e2 t1 t2 : V), IsCompl V₀ alg.actionKer ∧
      Module.finrank (ZMod p) V₀ = 4 ∧ e1 ∈ V₀ ∧ e2 ∈ V₀ ∧ t1 ∈ V₀ ∧ t2 ∈ V₀ ∧
      alg.β t1 t2 = 0 ∧ ∀ a b c d : ZMod p,
        a • e1 + b • e2 + c • t1 + d • t2 = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  classical
  obtain ⟨V₀, hV₀_compl'⟩ := Submodule.exists_isCompl alg.actionKer
  have hV₀_compl : IsCompl V₀ alg.actionKer := hV₀_compl'.symm
  have hV₀_dim : Module.finrank (ZMod p) V₀ = 4 := by
    have h1 := finrank_range_add_ker_h4 alg.Γ
    have h2 := finrank_sup_eq_add_of_disjoint_h4 V₀ alg.actionKer hV₀_compl.disjoint
    rw [hV₀_compl.codisjoint.eq_top, finrank_top] at h2
    change alg.conjRank + Module.finrank (ZMod p) alg.actionKer = Module.finrank (ZMod p) V at h1
    omega
  obtain ⟨t1, t2, ht1V, ht2V, ht_ind, hβt12⟩ :=
    exists_iso_plane_dim4 alg.β alg.β_self V₀ hV₀_dim hW
  let T₀ : Submodule (ZMod p) V := Submodule.span (ZMod p) ({t1, t2} : Set V)
  have hT₀_le : T₀ ≤ V₀ := by
    rw [Submodule.span_le]; rintro x (rfl | rfl) <;> assumption
  have hT₀_dim : Module.finrank (ZMod p) T₀ = 2 := h4_T₀_dim t1 t2 ht_ind
  -- Extend `T₀` to a complement `E₀ = span(e₁, e₂)` inside `V₀`.
  obtain ⟨E_sub, hE_compl'⟩ := Submodule.exists_isCompl (T₀.comap V₀.subtype)
  let E₀ : Submodule (ZMod p) V := E_sub.map V₀.subtype
  have hE₀_le : E₀ ≤ V₀ := by rintro _ ⟨v, _, rfl⟩; exact v.2
  have hE₀_dim : Module.finrank (ZMod p) E₀ = 2 := by
    have h1 := finrank_sup_eq_add_of_disjoint_h4 (T₀.comap V₀.subtype) E_sub hE_compl'.disjoint
    rw [hE_compl'.codisjoint.eq_top, finrank_top, hV₀_dim] at h1
    have hTc : Module.finrank (ZMod p) (T₀.comap V₀.subtype) = 2 := by
      let e : T₀ ≃ₗ[ZMod p] T₀.comap V₀.subtype :=
        { toFun := fun t => ⟨⟨t.1, hT₀_le t.2⟩, t.2⟩
          invFun := fun t => ⟨t.1.1, t.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      rw [← LinearEquiv.finrank_eq e, hT₀_dim]
    have hEc : Module.finrank (ZMod p) E₀ = Module.finrank (ZMod p) E_sub := by
      let e : E_sub ≃ₗ[ZMod p] E₀ :=
        { toFun := fun x => ⟨x.1.1, Submodule.mem_map_of_mem x.2⟩
          invFun := fun y => ⟨⟨y.1, hE₀_le y.2⟩, by
            obtain ⟨z, hz, hzy⟩ := Submodule.mem_map.mp y.2
            convert hz using 1; exact Subtype.ext hzy.symm⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact (LinearEquiv.finrank_eq e).symm
    omega
  let bE := (Module.finBasis (ZMod p) E₀).reindex (finCongr hE₀_dim)
  let e1 : V := (bE 0).1
  let e2 : V := (bE 1).1
  have he1V : e1 ∈ V₀ := hE₀_le (bE 0).2
  have he2V : e2 ∈ V₀ := hE₀_le (bE 1).2
  have h4_ind : ∀ a b c d : ZMod p,
      a • e1 + b • e2 + c • t1 + d • t2 = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
    intro a b c d h
    have hE_mem : a • e1 + b • e2 ∈ E₀ :=
      E₀.add_mem (E₀.smul_mem a (bE 0).2) (E₀.smul_mem b (bE 1).2)
    have hT_mem : c • t1 + d • t2 ∈ T₀ :=
      T₀.add_mem (T₀.smul_mem c (Submodule.subset_span (by simp)))
        (T₀.smul_mem d (Submodule.subset_span (by simp)))
    have hdisj : Disjoint T₀ E₀ := by
      rw [Submodule.disjoint_def]; intro x hxT hxE
      obtain ⟨y, hyE, rfl⟩ := Submodule.mem_map.mp hxE
      have hm : y ∈ T₀.comap V₀.subtype ⊓ E_sub := ⟨hxT, hyE⟩
      rw [hE_compl'.disjoint.eq_bot] at hm
      exact congrArg Subtype.val ((Submodule.mem_bot _).mp hm)
    have hneg : a • e1 + b • e2 = -(c • t1 + d • t2) := by
      have h' : (a • e1 + b • e2) + (c • t1 + d • t2) = 0 := by rw [← h]; abel
      exact eq_neg_of_add_eq_zero_left h'
    have hE0 : a • e1 + b • e2 = 0 :=
      eq_zero_of_disjoint_mem hdisj (hneg ▸ T₀.neg_mem hT_mem) hE_mem
    have hT0 : c • t1 + d • t2 = 0 := by rw [hE0] at hneg; exact neg_eq_zero.mp hneg.symm
    obtain ⟨hc, hd⟩ := ht_ind c d hT0
    have hE_eq : a • bE 0 + b • bE 1 = 0 := Subtype.ext hE0
    have hli := Fintype.linearIndependent_iff.mp bE.linearIndependent ![a, b]
      (by simpa [Fin.sum_univ_two] using hE_eq)
    exact ⟨hli 0, hli 1, hc, hd⟩
  exact ⟨V₀, e1, e2, t1, t2, hV₀_compl, hV₀_dim, he1V, he2V, ht1V, ht2V, hβt12, h4_ind⟩

/-- Helper: `β(V₀, V₀)` spans `W` because `β(V, K) = 0`. -/
private theorem h4_βV0_span {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W)
    (hβK : ∀ v : V, ∀ k ∈ alg.actionKer, alg.β v k = 0)
    (V₀ : Submodule (ZMod p) V) (hV₀_compl : IsCompl V₀ alg.actionKer) :
    Submodule.span (ZMod p) {w : W | ∃ a ∈ V₀, ∃ b ∈ V₀, alg.β a b = w} = ⊤ := by
  rw [← alg.β_span]; refine le_antisymm ?_ ?_
  · exact Submodule.span_mono fun w ⟨a, _, b, _, h⟩ => ⟨a, b, h⟩
  · rw [Submodule.span_le]; rintro w ⟨a, b, rfl⟩
    have ha : a ∈ V₀ ⊔ alg.actionKer := by rw [hV₀_compl.codisjoint.eq_top]; trivial
    have hb : b ∈ V₀ ⊔ alg.actionKer := by rw [hV₀_compl.codisjoint.eq_top]; trivial
    obtain ⟨a0, ha0, ka, hka, rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨b0, hb0, kb, hkb, rfl⟩ := Submodule.mem_sup.mp hb
    have heq : alg.β (a0 + ka) (b0 + kb) = alg.β a0 b0 := by
      rw [map_add alg.β, LinearMap.add_apply, map_add, map_add, hβK _ _ hkb, hβK _ _ hkb,
        alg.β_skew ka b0, hβK _ _ hka, neg_zero, add_zero, add_zero, add_zero]
    rw [heq]; exact Submodule.subset_span ⟨a0, ha0, b0, hb0, rfl⟩

/-- Helper: every `v ∈ V₀` has coordinates in the frame `(e₁, e₂, t₁, t₂)`. -/
private theorem h4_span4 {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    (V₀ : Submodule (ZMod p) V) (hV₀_dim : Module.finrank (ZMod p) V₀ = 4) (e1 e2 t1 t2 : V)
    (he1V : e1 ∈ V₀) (he2V : e2 ∈ V₀) (ht1V : t1 ∈ V₀) (ht2V : t2 ∈ V₀)
    (h4_ind : ∀ a b c d : ZMod p,
      a • e1 + b • e2 + c • t1 + d • t2 = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) :
    ∀ v ∈ V₀, ∃ a b c d : ZMod p, v = a • e1 + b • e2 + c • t1 + d • t2 := by
  have hspan_eq : Submodule.span (ZMod p) ({e1, e2, t1, t2} : Set V) = V₀ := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]; rintro x (rfl | rfl | rfl | rfl) <;> assumption
    · have hli : LinearIndependent (ZMod p) ![e1, e2, t1, t2] := by
        rw [Fintype.linearIndependent_iff]; intro q hq
        obtain ⟨a, b, c, d⟩ := h4_ind (q 0) (q 1) (q 2) (q 3)
          (by simpa [Fin.sum_univ_four, add_assoc] using hq)
        intro i; fin_cases i <;> assumption
      have hsr : ({e1, e2, t1, t2} : Set V) = Set.range ![e1, e2, t1, t2] :=
        set_quad_eq_range e1 e2 t1 t2
      rw [hsr, finrank_span_eq_card hli, Fintype.card_fin, hV₀_dim]
  intro v hv
  rw [← hspan_eq] at hv
  have hsub : Submodule.span (ZMod p) ({e1, e2, t1, t2} : Set V) =
      Submodule.span (ZMod p) ({e1, e2} : Set V) ⊔
        Submodule.span (ZMod p) ({t1, t2} : Set V) := by
    rw [← Submodule.span_union]; congr 1; ext x; simp; tauto
  rw [hsub] at hv
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hy
  exact ⟨a, b, c, d, by abel⟩

/-- Helper: `β(x e₁ + y e₂, c t₁ + d t₂)` lies in `U = β(span(e₁, e₂), T₀)`. -/
private theorem h4_e_T_mem {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W) (e1 e2 t1 t2 : V) (x y c d : ZMod p) :
    alg.β (x • e1 + y • e2) (c • t1 + d • t2) ∈
      Submodule.span (ZMod p) ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W) := by
  let U : Submodule (ZMod p) W :=
    Submodule.span (ZMod p) ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W)
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply]
  refine U.add_mem (U.smul_mem _ (U.add_mem (U.smul_mem _ ?_) (U.smul_mem _ ?_)))
    (U.smul_mem _ (U.add_mem (U.smul_mem _ ?_) (U.smul_mem _ ?_))) <;>
    exact Submodule.subset_span (by simp)

/-- Helper: a frame `(v₁, s₁, v₂, s₂)` of `V₀` with `β(v₁, s₁) = β(v₂, s₂) = 0` gives the
explicit full 2-split `T' = span(v₁, s₁)`, `S' = span(v₂, s₂) ⊔ K`. -/
private theorem h4_full_split {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W)
    (hβK : ∀ v : V, ∀ k ∈ alg.actionKer, alg.β v k = 0)
    (V₀ : Submodule (ZMod p) V) (hV₀_compl : IsCompl V₀ alg.actionKer)
    (hV₀_dim : Module.finrank (ZMod p) V₀ = 4) (v1 s1 v2 s2 : V)
    (hv1V : v1 ∈ V₀) (hs1V : s1 ∈ V₀) (hv2V : v2 ∈ V₀) (hs2V : s2 ∈ V₀)
    (h4_ind_vs : ∀ r1 r2 r3 r4 : ZMod p,
      r1 • v1 + r2 • s1 + r3 • v2 + r4 • s2 = 0 → r1 = 0 ∧ r2 = 0 ∧ r3 = 0 ∧ r4 = 0)
    (hβv1 : alg.β v1 s1 = 0) (hβv2 : alg.β v2 s2 = 0) : PartialSplit alg 1 := by
  classical
  let T' : Submodule (ZMod p) V := Submodule.span (ZMod p) ({v1, s1} : Set V)
  let S' : Submodule (ZMod p) V :=
    Submodule.span (ZMod p) ({v2, s2} : Set V) ⊔ alg.actionKer
  have hV₀_eq_vs : Submodule.span (ZMod p) ({v1, s1, v2, s2} : Set V) = V₀ := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]; rintro x (rfl | rfl | rfl | rfl) <;> assumption
    · have hli : LinearIndependent (ZMod p) ![v1, s1, v2, s2] := by
        rw [Fintype.linearIndependent_iff]; intro q hq
        obtain ⟨r1, r2, r3, r4⟩ := h4_ind_vs _ _ _ _
          (by simpa [Fin.sum_univ_four, add_assoc] using hq)
        intro i; fin_cases i <;> assumption
      have hsr : ({v1, s1, v2, s2} : Set V) = Set.range ![v1, s1, v2, s2] :=
        set_quad_eq_range v1 s1 v2 s2
      rw [hsr, finrank_span_eq_card hli, Fintype.card_fin, hV₀_dim]
  have hcompl : IsCompl T' S' := by
    constructor
    · rw [Submodule.disjoint_def]; intro x hxT hxS
      obtain ⟨r1, r2, rfl⟩ := Submodule.mem_span_pair.mp hxT
      obtain ⟨s, hs, k, hk, hsk⟩ := Submodule.mem_sup.mp hxS
      obtain ⟨r3, r4, rfl⟩ := Submodule.mem_span_pair.mp hs
      have h0 : r1 • v1 + r2 • s1 - (r3 • v2 + r4 • s2) = 0 := by
        have hmV : r1 • v1 + r2 • s1 - (r3 • v2 + r4 • s2) ∈ V₀ :=
          V₀.sub_mem (V₀.add_mem (V₀.smul_mem _ hv1V) (V₀.smul_mem _ hs1V))
            (V₀.add_mem (V₀.smul_mem _ hv2V) (V₀.smul_mem _ hs2V))
        have hmK : r1 • v1 + r2 • s1 - (r3 • v2 + r4 • s2) ∈ alg.actionKer := by
          have heq : r1 • v1 + r2 • s1 - (r3 • v2 + r4 • s2) = k := by
            have : r3 • v2 + r4 • s2 + k = r1 • v1 + r2 • s1 := hsk
            rw [← this]; abel
          rw [heq]; exact hk
        exact eq_zero_of_disjoint_mem hV₀_compl.disjoint hmV hmK
      obtain ⟨hr1, hr2, _, _⟩ := h4_ind_vs r1 r2 (-r3) (-r4) (by
        calc r1 • v1 + r2 • s1 + (-r3) • v2 + (-r4) • s2
            = r1 • v1 + r2 • s1 - (r3 • v2 + r4 • s2) := by simp only [neg_smul]; abel
          _ = 0 := h0)
      rw [hr1, hr2, zero_smul, zero_smul, add_zero]
    · rw [codisjoint_iff, eq_top_iff]; intro x _
      obtain ⟨v0, hv0, k, hk, rfl⟩ := Submodule.mem_sup.mp
        (by rw [hV₀_compl.codisjoint.eq_top]; trivial : x ∈ V₀ ⊔ alg.actionKer)
      rw [← hV₀_eq_vs] at hv0
      have hsub : Submodule.span (ZMod p) ({v1, s1, v2, s2} : Set V) ≤
          T' ⊔ Submodule.span (ZMod p) ({v2, s2} : Set V) := by
        rw [Submodule.span_le]; rintro y (rfl | rfl | rfl | rfl)
        · exact Submodule.mem_sup_left (Submodule.subset_span (by simp))
        · exact Submodule.mem_sup_left (Submodule.subset_span (by simp))
        · exact Submodule.mem_sup_right (Submodule.subset_span (by simp))
        · exact Submodule.mem_sup_right (Submodule.subset_span (by simp))
      obtain ⟨t, ht, s, hs, rfl⟩ := Submodule.mem_sup.mp (hsub hv0)
      rw [add_assoc]; exact Submodule.add_mem_sup ht (Submodule.add_mem_sup hs hk)
  let χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p := LinearMap.fst (ZMod p) (ZMod p) (ZMod p)
  refine ⟨T', S', hcompl, ?_, Or.inr (Or.inl ⟨rfl, χ,
    fun h0 => one_ne_zero (LinearMap.congr_fun h0 (1, 0)), ?_⟩)⟩
  · intro a ha b hb c _
    obtain ⟨r1, r2, rfl⟩ := Submodule.mem_span_pair.mp ha
    obtain ⟨q1, q2, rfl⟩ := Submodule.mem_span_pair.mp hb
    have h0 : alg.β (r1 • v1 + r2 • s1) (q1 • v1 + q2 • s1) = 0 := by
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        alg.β_self, hβv1, alg.β_skew s1 v1, neg_zero, smul_zero, add_zero]
    rw [h0, map_zero]
  · intro a ha b hb c _
    obtain ⟨sa, hsa, ka, hka, rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨sb, hsb, kb, hkb, rfl⟩ := Submodule.mem_sup.mp hb
    obtain ⟨r1, r2, rfl⟩ := Submodule.mem_span_pair.mp hsa
    obtain ⟨q1, q2, rfl⟩ := Submodule.mem_span_pair.mp hsb
    have h0 : alg.β (r1 • v2 + r2 • s2 + ka) (q1 • v2 + q2 • s2 + kb) = 0 := by
      rw [map_add alg.β, LinearMap.add_apply, map_add (alg.β (r1 • v2 + r2 • s2)),
        map_add (alg.β ka), hβK _ _ hkb, hβK _ _ hkb, alg.β_skew ka, hβK _ _ hka, neg_zero,
        add_zero, add_zero, add_zero]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        alg.β_self, hβv2, alg.β_skew s2 v2, neg_zero, smul_zero, add_zero]
    rw [h0, map_zero, map_zero]

/-- Helper (subcase 1): `β(e₁, e₂) ∈ U` gives the full 2-split `T₀ ⊕ span(e₁', e₂')`. -/
private theorem h4_beta12_in_U {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W)
    (hβK : ∀ v : V, ∀ k ∈ alg.actionKer, alg.β v k = 0)
    (V₀ : Submodule (ZMod p) V) (hV₀_compl : IsCompl V₀ alg.actionKer)
    (hV₀_dim : Module.finrank (ZMod p) V₀ = 4) (e1 e2 t1 t2 : V)
    (he1V : e1 ∈ V₀) (he2V : e2 ∈ V₀) (ht1V : t1 ∈ V₀) (ht2V : t2 ∈ V₀)
    (hβt12 : alg.β t1 t2 = 0)
    (h4_ind : ∀ a b c d : ZMod p,
      a • e1 + b • e2 + c • t1 + d • t2 = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)
    (h12_mem : alg.β e1 e2 ∈
      Submodule.span (ZMod p) ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W)) :
    PartialSplit alg 1 := by
  classical
  let U : Submodule (ZMod p) W :=
    Submodule.span (ZMod p) ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W)
  replace h12_mem : alg.β e1 e2 ∈ U := h12_mem
  -- Write `-β e1 e2 = β e1 tb + β ta e2` for `ta, tb ∈ T₀`.
  have hU_eq : U = Submodule.span (ZMod p) ({alg.β e1 t1, alg.β e1 t2} : Set W) ⊔
      Submodule.span (ZMod p) ({alg.β e2 t1, alg.β e2 t2} : Set W) := by
    dsimp only [U]; rw [← Submodule.span_union]; congr 1; ext x; simp; tauto
  have hneg_mem : -alg.β e1 e2 ∈ U := U.neg_mem h12_mem
  rw [hU_eq] at hneg_mem
  obtain ⟨w1, hw1, w2, hw2, hw12⟩ := Submodule.mem_sup.mp hneg_mem
  obtain ⟨b1, b2, rfl⟩ := Submodule.mem_span_pair.mp hw1
  obtain ⟨a1, a2, rfl⟩ := Submodule.mem_span_pair.mp hw2
  let ta : V := (-a1) • t1 + (-a2) • t2
  let tb : V := b1 • t1 + b2 • t2
  let e1' : V := e1 + ta
  let e2' : V := e2 + tb
  have hβ12' : alg.β e1' e2' = 0 := by
    have hβ_tatb : alg.β ta tb = 0 := by
      dsimp only [ta, tb]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        alg.β_self, hβt12, alg.β_skew t2 t1, neg_zero, smul_zero, add_zero]
    have hβ_e1tb : alg.β e1 tb = b1 • alg.β e1 t1 + b2 • alg.β e1 t2 := by
      dsimp only [tb]; simp only [map_add, map_smul]
    have hβ_tae2 : alg.β ta e2 = a1 • alg.β e2 t1 + a2 • alg.β e2 t2 := by
      dsimp only [ta]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        alg.β_skew t1 e2, alg.β_skew t2 e2, smul_neg, neg_smul, map_neg,
        LinearMap.neg_apply, neg_neg]
    dsimp only [e1', e2']
    rw [map_add alg.β, LinearMap.add_apply, map_add (alg.β e1), map_add (alg.β ta),
      hβ_tatb, add_zero, hβ_e1tb, hβ_tae2]
    calc alg.β e1 e2 + (b1 • alg.β e1 t1 + b2 • alg.β e1 t2) +
          (a1 • alg.β e2 t1 + a2 • alg.β e2 t2)
        = alg.β e1 e2 + ((b1 • alg.β e1 t1 + b2 • alg.β e1 t2) +
          (a1 • alg.β e2 t1 + a2 • alg.β e2 t2)) := by abel
      _ = alg.β e1 e2 + (-alg.β e1 e2) := by rw [hw12]
      _ = 0 := add_neg_cancel _
  have hind' : ∀ a b c d : ZMod p,
      a • e1' + b • e2' + c • t1 + d • t2 = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
    intro a b c d h
    have h1 : a • e1 + b • e2 + (a * (-a1) + b * b1 + c) • t1 +
        (a * (-a2) + b * b2 + d) • t2 = 0 := by
      dsimp only [e1', e2', ta, tb] at h
      calc a • e1 + b • e2 + (a * (-a1) + b * b1 + c) • t1 +
            (a * (-a2) + b * b2 + d) • t2
          = a • (e1 + ((-a1) • t1 + (-a2) • t2)) + b • (e2 + (b1 • t1 + b2 • t2)) +
            c • t1 + d • t2 := by simp only [smul_add, smul_smul, add_smul]; abel
        _ = 0 := h
    obtain ⟨ha, hb, hc, hd⟩ := h4_ind _ _ _ _ h1
    rw [ha, hb, zero_mul, zero_mul, add_zero, zero_add] at hc hd
    exact ⟨ha, hb, hc, hd⟩
  have he1'_V0 : e1' ∈ V₀ :=
    V₀.add_mem he1V (V₀.add_mem (V₀.smul_mem _ ht1V) (V₀.smul_mem _ ht2V))
  have he2'_V0 : e2' ∈ V₀ :=
    V₀.add_mem he2V (V₀.add_mem (V₀.smul_mem _ ht1V) (V₀.smul_mem _ ht2V))
  exact h4_full_split alg hβK V₀ hV₀_compl hV₀_dim t1 t2 e1' e2' ht1V ht2V he1'_V0 he2'_V0
    (fun r1 r2 r3 r4 h => by
      obtain ⟨h3, h4, h1, h2⟩ := hind' r3 r4 r1 r2 (by
        rw [show r3 • e1' + r4 • e2' + r1 • t1 + r2 • t2 =
          r1 • t1 + r2 • t2 + r3 • e1' + r4 • e2' by abel]
        exact h)
      exact ⟨h1, h2, h3, h4⟩) hβt12 hβ12'

/-- Helper: `U ⊔ span(β(e₁, e₂)) = W`. -/
private theorem h4_U_sup_top {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W) (V₀ : Submodule (ZMod p) V) (e1 e2 t1 t2 : V)
    (hβt12 : alg.β t1 t2 = 0)
    (hβV0_span : Submodule.span (ZMod p) {w : W | ∃ a ∈ V₀, ∃ b ∈ V₀, alg.β a b = w} = ⊤)
    (hV₀_span4 : ∀ v ∈ V₀, ∃ a b c d : ZMod p, v = a • e1 + b • e2 + c • t1 + d • t2) :
    Submodule.span (ZMod p) ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W) ⊔
      Submodule.span (ZMod p) ({alg.β e1 e2} : Set W) = ⊤ := by
  let U : Submodule (ZMod p) W :=
    Submodule.span (ZMod p) ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W)
  have hβ_e_T_mem : ∀ x y c d : ZMod p, alg.β (x • e1 + y • e2) (c • t1 + d • t2) ∈ U :=
    h4_e_T_mem alg e1 e2 t1 t2
  rw [eq_top_iff, ← hβV0_span, Submodule.span_le]
  rintro w ⟨a, ha, b, hb, rfl⟩
  obtain ⟨a1, a2, a3, a4, rfl⟩ := hV₀_span4 a ha
  obtain ⟨b1, b2, b3, b4, rfl⟩ := hV₀_span4 b hb
  have hexp : alg.β (a1 • e1 + a2 • e2 + a3 • t1 + a4 • t2)
      (b1 • e1 + b2 • e2 + b3 • t1 + b4 • t2) =
      (a1 * b2 - a2 * b1) • alg.β e1 e2 +
      alg.β (a1 • e1 + a2 • e2) (b3 • t1 + b4 • t2) -
      alg.β (b1 • e1 + b2 • e2) (a3 • t1 + a4 • t2) := by
    have h1 : a1 • e1 + a2 • e2 + a3 • t1 + a4 • t2 =
        (a1 • e1 + a2 • e2) + (a3 • t1 + a4 • t2) := by abel
    have h2 : b1 • e1 + b2 • e2 + b3 • t1 + b4 • t2 =
        (b1 • e1 + b2 • e2) + (b3 • t1 + b4 • t2) := by abel
    rw [h1, h2, map_add alg.β, LinearMap.add_apply, map_add (alg.β (a1 • e1 + a2 • e2)),
      map_add (alg.β (a3 • t1 + a4 • t2))]
    have hTT : alg.β (a3 • t1 + a4 • t2) (b3 • t1 + b4 • t2) = 0 := by
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        alg.β_self, hβt12, alg.β_skew t2 t1, neg_zero, smul_zero, add_zero]
    have hEE : alg.β (a1 • e1 + a2 • e2) (b1 • e1 + b2 • e2) =
        (a1 * b2 - a2 * b1) • alg.β e1 e2 := by
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        alg.β_self, alg.β_skew e2 e1, smul_neg, smul_zero, add_zero, zero_add,
        smul_smul, sub_smul, mul_comm b1 a2, mul_comm b2 a1]; abel
    rw [hTT, add_zero, hEE, alg.β_skew (a3 • t1 + a4 • t2)]
    abel
  rw [hexp, add_sub_assoc]
  exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.smul_mem _ _
      (Submodule.subset_span rfl)))
    (Submodule.mem_sup_left (U.sub_mem (hβ_e_T_mem a1 a2 b3 b4) (hβ_e_T_mem b1 b2 a3 a4)))

/-- Helper: no nonzero `t ∈ T₀` is killed by both `β(e₁, ·)` and `β(e₂, ·)`. -/
private theorem h4_no_shared_t {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W) (V₀ : Submodule (ZMod p) V)
    (hV₀_compl : IsCompl V₀ alg.actionKer) (e1 e2 t1 t2 : V) (ht1V : t1 ∈ V₀) (ht2V : t2 ∈ V₀)
    (hβt12 : alg.β t1 t2 = 0)
    (h4_ind : ∀ a b c d : ZMod p,
      a • e1 + b • e2 + c • t1 + d • t2 = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)
    (hβV0_span : Submodule.span (ZMod p) {w : W | ∃ a ∈ V₀, ∃ b ∈ V₀, alg.β a b = w} = ⊤)
    (hV₀_span4 : ∀ v ∈ V₀, ∃ a b c d : ZMod p, v = a • e1 + b • e2 + c • t1 + d • t2) :
    ∀ c d : ZMod p, (c ≠ 0 ∨ d ≠ 0) →
      alg.β e1 (c • t1 + d • t2) ≠ 0 ∨ alg.β e2 (c • t1 + d • t2) ≠ 0 := by
  have hΓ_injV0 : ∀ v ∈ V₀, alg.Γ v = 0 → v = 0 := fun v hv h0 =>
    eq_zero_of_disjoint_mem hV₀_compl.disjoint hv (LinearMap.mem_ker.mpr h0)
  intro c d hcd
  by_contra h0; push Not at h0
  let t := c • t1 + d • t2
  have ht_V0 : t ∈ V₀ := V₀.add_mem (V₀.smul_mem _ ht1V) (V₀.smul_mem _ ht2V)
  have ht_ne : t ≠ 0 := fun hz => by
    obtain ⟨_, _, hc0, hd0⟩ := h4_ind 0 0 c d (by simpa [t] using hz)
    exact hcd.elim (· hc0) (· hd0)
  have hβ_Vt : ∀ v ∈ V₀, alg.β v t = 0 := fun v hv => by
    obtain ⟨a, b, r, s, rfl⟩ := hV₀_span4 v hv
    have hT : alg.β (r • t1 + s • t2) t = 0 := by
      dsimp only [t]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        alg.β_self, hβt12, alg.β_skew t2 t1, neg_zero, smul_zero, add_zero]
    have h1 : a • e1 + b • e2 + r • t1 + s • t2 = (a • e1 + b • e2) + (r • t1 + s • t2) := by
      abel
    rw [h1, map_add alg.β, LinearMap.add_apply, hT, add_zero, map_add alg.β,
      LinearMap.add_apply, map_smul alg.β, map_smul alg.β, LinearMap.smul_apply,
      LinearMap.smul_apply, h0.1, h0.2, smul_zero, smul_zero, add_zero]
  have hΓt0 : alg.Γ t = 0 := by
    apply LinearMap.ext; intro w
    have hw : w ∈ Submodule.span (ZMod p) {w : W | ∃ a ∈ V₀, ∃ b ∈ V₀, alg.β a b = w} := by
      rw [hβV0_span]; trivial
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by simp [hx, hy])
      (fun r x _ hx => by simp [hx]) hw
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have hjac := alg.Γ_jacobi a b t
    rw [hβ_Vt b hb, alg.β_skew t a, hβ_Vt a ha, neg_zero, map_zero, map_zero,
      add_zero, add_zero] at hjac
    exact hjac
  exact ht_ne (hΓ_injV0 t ht_V0 hΓt0)

/-- Helper: if `β(x e₁ + y e₂, T₀)` is not all of the plane `U`, the map
`(c, d) ↦ β(x e₁ + y e₂, c t₁ + d t₂)` has a nonzero kernel vector. -/
private theorem h4_ker_of_not_surj {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W) (e1 e2 t1 t2 : V) (U : Submodule (ZMod p) W)
    (hmem : ∀ x y c d : ZMod p, alg.β (x • e1 + y • e2) (c • t1 + d • t2) ∈ U)
    (hU_dim : Module.finrank (ZMod p) U = 2) (x y : ZMod p)
    (hns : ¬ ∀ w ∈ U, ∃ c1 c2 : ZMod p, alg.β (x • e1 + y • e2) (c1 • t1 + c2 • t2) = w) :
    ∃ c d : ZMod p, (c ≠ 0 ∨ d ≠ 0) ∧ alg.β (x • e1 + y • e2) (c • t1 + d • t2) = 0 := by
  let v := x • e1 + y • e2
  let f : (ZMod p × ZMod p) →ₗ[ZMod p] U :=
    { toFun := fun cd => ⟨alg.β v (cd.1 • t1 + cd.2 • t2), hmem x y cd.1 cd.2⟩
      map_add' := fun _ _ => Subtype.ext (by
        simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, add_smul, map_add]
        abel)
      map_smul' := fun _ _ => Subtype.ext (by
        simp only [Submodule.coe_smul_of_tower, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          RingHom.id_apply, mul_smul, smul_add, map_add, map_smul]) }
  have hnsurj : ¬ Function.Surjective f := fun hs => hns fun w hw => by
    obtain ⟨⟨c1, c2⟩, hc⟩ := hs ⟨w, hw⟩
    exact ⟨c1, c2, congrArg Subtype.val hc⟩
  have hninj : ¬ Function.Injective f := fun hi => hnsurj
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_prod, Module.finrank_self, hU_dim])).mp hi)
  obtain ⟨⟨c, d⟩, hk, hne⟩ :=
    (Submodule.ne_bot_iff _).mp fun h => hninj (LinearMap.ker_eq_bot.mp h)
  refine ⟨c, d, ?_, congrArg Subtype.val (LinearMap.mem_ker.mp hk)⟩
  by_contra h0; push Not at h0
  exact hne (Prod.ext h0.1 h0.2)

/-- Helper: some `x e₁ + y e₂` maps `T₀` onto `U` (else `β(E₀, T₀)` is a singular
`2 × 2` subspace: a common left kernel kills `U`, a common right kernel contradicts
`h4_no_shared_t`). -/
private theorem h4_not_all_singular {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W) (e1 e2 t1 t2 : V)
    (hT₀_dim : Module.finrank (ZMod p) (Submodule.span (ZMod p) ({t1, t2} : Set V)) = 2)
    (hU_dim : Module.finrank (ZMod p)
      (Submodule.span (ZMod p) ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W)) = 2)
    (hno_shared_t : ∀ c d : ZMod p, (c ≠ 0 ∨ d ≠ 0) →
      alg.β e1 (c • t1 + d • t2) ≠ 0 ∨ alg.β e2 (c • t1 + d • t2) ≠ 0) :
    ∃ x y : ZMod p, ∀ w ∈
      Submodule.span (ZMod p) ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W),
      ∃ c1 c2 : ZMod p, alg.β (x • e1 + y • e2) (c1 • t1 + c2 • t2) = w := by
  classical
  let T₀ : Submodule (ZMod p) V := Submodule.span (ZMod p) ({t1, t2} : Set V)
  let U : Submodule (ZMod p) W :=
    Submodule.span (ZMod p) ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W)
  let E₀ : Submodule (ZMod p) V := Submodule.span (ZMod p) ({e1, e2} : Set V)
  replace hT₀_dim : Module.finrank (ZMod p) T₀ = 2 := hT₀_dim
  replace hU_dim : Module.finrank (ZMod p) U = 2 := hU_dim
  have hβ_e_T_mem : ∀ x y c d : ZMod p, alg.β (x • e1 + y • e2) (c • t1 + d • t2) ∈ U :=
    h4_e_T_mem alg e1 e2 t1 t2
  by_contra hall
  let Bmap : E₀ →ₗ[ZMod p] (T₀ →ₗ[ZMod p] U) :=
    { toFun := fun v =>
        { toFun := fun t => ⟨alg.β v.1 t.1, by
            obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.mp v.2
            obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.mp t.2
            rw [← hxy, ← hcd]; exact hβ_e_T_mem x y c d⟩
          map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
      map_add' := fun _ _ => LinearMap.ext fun _ => Subtype.ext (by
        simp [map_add])
      map_smul' := fun _ _ => LinearMap.ext fun _ => Subtype.ext (by
        simp [map_smul]) }
  have hsing : ∀ f ∈ LinearMap.range Bmap, ¬ Function.Injective f := by
    rintro _ ⟨v, rfl⟩ hinj
    obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.mp v.2
    have hsurj : Function.Surjective (Bmap v) :=
      LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [hT₀_dim, hU_dim]) |>.mp hinj
    refine hall ⟨x, y, fun w hw => ?_⟩
    obtain ⟨t, ht⟩ := hsurj ⟨w, hw⟩
    obtain ⟨c1, c2, hcd⟩ := Submodule.mem_span_pair.mp t.2
    exact ⟨c1, c2, by rw [hxy, hcd]; exact congrArg Subtype.val ht⟩
  have hE1 : e1 ∈ E₀ := Submodule.subset_span (by simp)
  have hE2 : e2 ∈ E₀ := Submodule.subset_span (by simp)
  rcases singular_2x2_subspace_common_ker hT₀_dim hU_dim (LinearMap.range Bmap) hsing with
    ⟨χU, hχU_ne, hχU_kill⟩ | ⟨t, ht_ne, ht_kill⟩
  · -- Common left kernel `χU` kills `Bmap v t` for all `v ∈ E₀, t ∈ T₀`, hence all of `U`.
    apply hχU_ne; ext u
    have hgen : ∀ w ∈ ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W),
        ∃ hw : w ∈ U, χU ⟨w, hw⟩ = 0 := by
      rintro w (rfl | rfl | rfl | rfl)
      · exact ⟨by simpa using hβ_e_T_mem 1 0 1 0,
          hχU_kill (Bmap ⟨e1, hE1⟩) ⟨⟨e1, hE1⟩, rfl⟩ ⟨t1, Submodule.subset_span (by simp)⟩⟩
      · exact ⟨by simpa using hβ_e_T_mem 1 0 0 1,
          hχU_kill (Bmap ⟨e1, hE1⟩) ⟨⟨e1, hE1⟩, rfl⟩ ⟨t2, Submodule.subset_span (by simp)⟩⟩
      · exact ⟨by simpa using hβ_e_T_mem 0 1 1 0,
          hχU_kill (Bmap ⟨e2, hE2⟩) ⟨⟨e2, hE2⟩, rfl⟩ ⟨t1, Submodule.subset_span (by simp)⟩⟩
      · exact ⟨by simpa using hβ_e_T_mem 0 1 0 1,
          hχU_kill (Bmap ⟨e2, hE2⟩) ⟨⟨e2, hE2⟩, rfl⟩ ⟨t2, Submodule.subset_span (by simp)⟩⟩
    have hkill_all : ∀ w (hw : w ∈ U), χU ⟨w, hw⟩ = 0 := by
      intro w hw
      refine Submodule.span_induction (p := fun w hw => χU ⟨w, hw⟩ = 0) ?_ ?_ ?_ ?_ hw
      · intro x hx; obtain ⟨_, h0⟩ := hgen x hx; exact h0
      · exact map_zero χU
      · intro x y hx hy h1 h2
        change χU (⟨x, hx⟩ + ⟨y, hy⟩) = 0; rw [map_add, h1, h2, add_zero]
      · intro r x hx h1
        change χU (r • ⟨x, hx⟩) = 0; rw [map_smul, h1, smul_zero]
    exact hkill_all u.1 u.2
  · -- Common right kernel `t ∈ T₀ \ {0}` contradicts `hno_shared_t`!
    obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.mp t.2
    have hne : c ≠ 0 ∨ d ≠ 0 := by
      by_contra h0; push Not at h0
      apply ht_ne; apply Subtype.ext; rw [← hcd, h0.1, h0.2, zero_smul, zero_smul, add_zero]; rfl
    have h1 : alg.β e1 (c • t1 + d • t2) = 0 := by
      rw [hcd]; exact congrArg Subtype.val (ht_kill (Bmap ⟨e1, hE1⟩) ⟨⟨e1, hE1⟩, rfl⟩)
    have h2 : alg.β e2 (c • t1 + d • t2) = 0 := by
      rw [hcd]; exact congrArg Subtype.val (ht_kill (Bmap ⟨e2, hE2⟩) ⟨⟨e2, hE2⟩, rfl⟩)
    exact (hno_shared_t c d hne).elim (· h1) (· h2)

/-- Helper: if `P x₀ y₀` with `(x₀, y₀) ≠ 0` and no two independent points both satisfy
`P`, then two independent points both fail `P`. -/
private theorem h4_two_lines {p : ℕ} [Fact p.Prime] (P : ZMod p → ZMod p → Prop)
    (x0 y0 : ZMod p) (hx0y0_ne : x0 ≠ 0 ∨ y0 ≠ 0) (hB0 : P x0 y0)
    (htwo_e : ∀ x1 y1 x2 y2 : ZMod p, x1 * y2 - x2 * y1 ≠ 0 → P x1 y1 → ¬ P x2 y2) :
    ∃ a1 b1 a2 b2 : ZMod p, a1 * b2 - a2 * b1 ≠ 0 ∧ ¬ P a1 b1 ∧ ¬ P a2 b2 := by
  by_cases h1 : x0 * 0 - 1 * y0 ≠ 0 ∧ x0 * 1 - 0 * y0 ≠ 0
  · exact ⟨1, 0, 0, 1, by simp, htwo_e x0 y0 1 0 h1.1 hB0, htwo_e x0 y0 0 1 h1.2 hB0⟩
  · by_cases h2 : x0 * 0 - 1 * y0 ≠ 0 ∧ x0 * 1 - 1 * y0 ≠ 0
    · exact ⟨1, 0, 1, 1, by simp, htwo_e x0 y0 1 0 h2.1 hB0, htwo_e x0 y0 1 1 h2.2 hB0⟩
    · by_cases h3 : x0 * 1 - 0 * y0 ≠ 0 ∧ x0 * 1 - 1 * y0 ≠ 0
      · exact ⟨0, 1, 1, 1, by simp, htwo_e x0 y0 0 1 h3.1 hB0, htwo_e x0 y0 1 1 h3.2 hB0⟩
      · exfalso
        push Not at h1 h2 h3
        by_cases hy : y0 = 0
        · have hx : x0 ≠ 0 := hx0y0_ne.resolve_right (not_not.mpr hy)
          have hne1 : x0 * 1 - 0 * y0 ≠ 0 := by simpa [hy] using hx
          have hne2 : x0 * 1 - 1 * y0 ≠ 0 := by simpa [hy] using hx
          exact hne2 (h3 hne1)
        · have hne0 : x0 * 0 - 1 * y0 ≠ 0 := by simpa using neg_ne_zero.mpr hy
          have hx0 : x0 = 0 := by simpa using h1 hne0
          have hne2 : x0 * 1 - 1 * y0 ≠ 0 := by simpa [hx0] using neg_ne_zero.mpr hy
          exact hne2 (h2 hne0)

/-- Helper (no two independent onto directions): two independent singular directions
`v₁, v₂ ∈ span(e₁, e₂)` with kernel vectors `s₁, s₂ ∈ T₀` give a full 2-split. -/
private theorem h4_single_nonroot {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W)
    (hβK : ∀ v : V, ∀ k ∈ alg.actionKer, alg.β v k = 0)
    (V₀ : Submodule (ZMod p) V) (hV₀_compl : IsCompl V₀ alg.actionKer)
    (hV₀_dim : Module.finrank (ZMod p) V₀ = 4) (e1 e2 t1 t2 : V)
    (he1V : e1 ∈ V₀) (he2V : e2 ∈ V₀) (ht1V : t1 ∈ V₀) (ht2V : t2 ∈ V₀)
    (h4_ind : ∀ a b c d : ZMod p,
      a • e1 + b • e2 + c • t1 + d • t2 = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)
    (hU_dim : Module.finrank (ZMod p)
      (Submodule.span (ZMod p) ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W)) = 2)
    (hno_shared_t : ∀ c d : ZMod p, (c ≠ 0 ∨ d ≠ 0) →
      alg.β e1 (c • t1 + d • t2) ≠ 0 ∨ alg.β e2 (c • t1 + d • t2) ≠ 0)
    (x0 y0 : ZMod p)
    (hB0 : ∀ w ∈ Submodule.span (ZMod p)
        ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W),
      ∃ c1 c2 : ZMod p, alg.β (x0 • e1 + y0 • e2) (c1 • t1 + c2 • t2) = w)
    (htwo_e : ∀ x1 y1 x2 y2 : ZMod p, x1 * y2 - x2 * y1 ≠ 0 →
      (∀ w ∈ Submodule.span (ZMod p) ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W),
        ∃ c1 c2 : ZMod p, alg.β (x1 • e1 + y1 • e2) (c1 • t1 + c2 • t2) = w) →
      ¬ (∀ w ∈ Submodule.span (ZMod p)
          ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W),
        ∃ c1 c2 : ZMod p, alg.β (x2 • e1 + y2 • e2) (c1 • t1 + c2 • t2) = w)) :
    PartialSplit alg 1 := by
  classical
  let U : Submodule (ZMod p) W :=
    Submodule.span (ZMod p) ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W)
  replace hU_dim : Module.finrank (ZMod p) U = 2 := hU_dim
  have hx0y0_ne : x0 ≠ 0 ∨ y0 ≠ 0 := by
    by_contra h0; push Not at h0
    have hbot : U = ⊥ := by
      rw [eq_bot_iff]; intro w hw
      obtain ⟨c1, c2, hc⟩ := hB0 w hw
      rw [h0.1, h0.2, zero_smul, zero_smul, add_zero, map_zero, LinearMap.zero_apply] at hc
      rw [Submodule.mem_bot, ← hc]
    rw [hbot] at hU_dim; simp at hU_dim
  obtain ⟨a1, b1, a2, b2, hdet_ab, hsing1, hsing2⟩ :=
    h4_two_lines (fun x y => ∀ w ∈ U, ∃ c1 c2 : ZMod p,
      alg.β (x • e1 + y • e2) (c1 • t1 + c2 • t2) = w) x0 y0 hx0y0_ne hB0 htwo_e
  let v1 : V := a1 • e1 + b1 • e2
  let v2 : V := a2 • e1 + b2 • e2
  have hβ_e_T_mem : ∀ x y c d : ZMod p, alg.β (x • e1 + y • e2) (c • t1 + d • t2) ∈ U :=
    h4_e_T_mem alg e1 e2 t1 t2
  obtain ⟨c1, d1, hcd1, hβv1⟩ :=
    h4_ker_of_not_surj alg e1 e2 t1 t2 U hβ_e_T_mem hU_dim a1 b1 hsing1
  obtain ⟨c2, d2, hcd2, hβv2⟩ :=
    h4_ker_of_not_surj alg e1 e2 t1 t2 U hβ_e_T_mem hU_dim a2 b2 hsing2
  let s1 : V := c1 • t1 + d1 • t2
  let s2 : V := c2 • t1 + d2 • t2
  have hdet_cd : c1 * d2 - c2 * d1 ≠ 0 := by
    intro h0
    -- Then `s1` and `s2` are proportional, so `s1` is killed by BOTH `v1` and `v2`, hence by
    -- both `e1` and `e2`, contradicting `hno_shared_t`!
    have hβ_v2_s1 : alg.β v2 s1 = 0 := by
      by_cases hc2 : c2 ≠ 0
      · have hs : c2 • s1 = c1 • s2 := by
          dsimp only [s1, s2]; simp only [smul_add, smul_smul]
          have heq : c2 * d1 = c1 * d2 := by linear_combination -h0
          rw [mul_comm c2 c1, heq]
        have h1 : c2 • alg.β v2 s1 = 0 := by
          rw [← map_smul, hs, map_smul, hβv2, smul_zero]
        exact (smul_eq_zero.mp h1).resolve_left hc2
      · have hd2 : d2 ≠ 0 := hcd2.resolve_left hc2
        have hs : d2 • s1 = d1 • s2 := by
          dsimp only [s1, s2]; simp only [smul_add, smul_smul]
          have heq : d2 * c1 = d1 * c2 := by linear_combination h0
          rw [heq, mul_comm d2 d1]
        have h1 : d2 • alg.β v2 s1 = 0 := by
          rw [← map_smul, hs, map_smul, hβv2, smul_zero]
        exact (smul_eq_zero.mp h1).resolve_left hd2
    have hβ_e1 : alg.β e1 s1 = 0 := by
      have h1 : (a1 * b2 - a2 * b1) • alg.β e1 s1 =
          b2 • alg.β v1 s1 - b1 • alg.β v2 s1 := by
        dsimp only [v1, v2]
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
          smul_add, smul_smul, sub_smul, mul_comm b2 a1, mul_comm b1 a2, mul_comm b2 b1]
        abel
      rw [hβv1, hβ_v2_s1, smul_zero, smul_zero, sub_self] at h1
      exact (smul_eq_zero.mp h1).resolve_left hdet_ab
    have hβ_e2 : alg.β e2 s1 = 0 := by
      have h1 : (a1 * b2 - a2 * b1) • alg.β e2 s1 =
          a1 • alg.β v2 s1 - a2 • alg.β v1 s1 := by
        dsimp only [v1, v2]
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
          smul_add, smul_smul, sub_smul, mul_comm a2 a1]
        abel
      rw [hβv1, hβ_v2_s1, smul_zero, smul_zero, sub_self] at h1
      exact (smul_eq_zero.mp h1).resolve_left hdet_ab
    exact (hno_shared_t c1 d1 hcd1).elim (· hβ_e1) (· hβ_e2)
  -- Full 2-split: `T' = span(v1, s1)` and `S' = span(v2, s2) ⊔ K`!
  let T' : Submodule (ZMod p) V := Submodule.span (ZMod p) ({v1, s1} : Set V)
  let S' : Submodule (ZMod p) V := Submodule.span (ZMod p) ({v2, s2} : Set V) ⊔ alg.actionKer
  have h4_ind_vs : ∀ r1 r2 r3 r4 : ZMod p,
      r1 • v1 + r2 • s1 + r3 • v2 + r4 • s2 = 0 → r1 = 0 ∧ r2 = 0 ∧ r3 = 0 ∧ r4 = 0 := by
    intro r1 r2 r3 r4 h
    have h1 : (r1 * a1 + r3 * a2) • e1 + (r1 * b1 + r3 * b2) • e2 +
        (r2 * c1 + r4 * c2) • t1 + (r2 * d1 + r4 * d2) • t2 = 0 := by
      dsimp only [v1, v2, s1, s2] at h
      calc (r1 * a1 + r3 * a2) • e1 + (r1 * b1 + r3 * b2) • e2 +
            (r2 * c1 + r4 * c2) • t1 + (r2 * d1 + r4 * d2) • t2
          = r1 • (a1 • e1 + b1 • e2) + r2 • (c1 • t1 + d1 • t2) +
            r3 • (a2 • e1 + b2 • e2) + r4 • (c2 • t1 + d2 • t2) := by
              simp only [smul_add, smul_smul, add_smul]; abel
        _ = 0 := h
    obtain ⟨ha, hb, hc, hd⟩ := h4_ind _ _ _ _ h1
    have hr1 : r1 = 0 := (mul_eq_zero.mp (by linear_combination b2 * ha - a2 * hb :
      (a1 * b2 - a2 * b1) * r1 = 0)).resolve_left hdet_ab
    have hr3 : r3 = 0 := (mul_eq_zero.mp (by linear_combination a1 * hb - b1 * ha :
      (a1 * b2 - a2 * b1) * r3 = 0)).resolve_left hdet_ab
    have hr2 : r2 = 0 := (mul_eq_zero.mp (by linear_combination d2 * hc - c2 * hd :
      (c1 * d2 - c2 * d1) * r2 = 0)).resolve_left hdet_cd
    have hr4 : r4 = 0 := (mul_eq_zero.mp (by linear_combination c1 * hd - d1 * hc :
      (c1 * d2 - c2 * d1) * r4 = 0)).resolve_left hdet_cd
    exact ⟨hr1, hr2, hr3, hr4⟩
  exact h4_full_split alg hβK V₀ hV₀_compl hV₀_dim v1 s1 v2 s2
    (V₀.add_mem (V₀.smul_mem _ he1V) (V₀.smul_mem _ he2V))
    (V₀.add_mem (V₀.smul_mem _ ht1V) (V₀.smul_mem _ ht2V))
    (V₀.add_mem (V₀.smul_mem _ he1V) (V₀.smul_mem _ he2V))
    (V₀.add_mem (V₀.smul_mem _ ht1V) (V₀.smul_mem _ ht2V)) h4_ind_vs hβv1 hβv2

/-- Helper: a vector `u = f + c₁ t₁ + c₂ t₂` with `Γ(u)|_U` onto, where `β(f, T₀) = U`,
closes `PartialSplit` via `partialSplit_of_det_u_on_T0`. -/
private theorem h4_close_det_u {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W)
    (hβK : ∀ v : V, ∀ k ∈ alg.actionKer, alg.β v k = 0)
    (V₀ : Submodule (ZMod p) V) (hV₀_compl : IsCompl V₀ alg.actionKer)
    (hV₀_dim : Module.finrank (ZMod p) V₀ = 4) (f g t1 t2 : V)
    (hf : f ∈ V₀) (hg : g ∈ V₀) (ht1V : t1 ∈ V₀) (ht2V : t2 ∈ V₀)
    (hβt12 : alg.β t1 t2 = 0)
    (hind : ∀ a b c d : ZMod p,
      a • f + b • g + c • t1 + d • t2 = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)
    (U : Submodule (ZMod p) W)
    (hS : ∀ w ∈ U, ∃ c1 c2 : ZMod p, alg.β f (c1 • t1 + c2 • t2) = w) (c1 c2 : ZMod p)
    (hsu : Function.Surjective (fun w : U => alg.Γ (f + c1 • t1 + c2 • t2) w.1)) :
    PartialSplit alg 1 := by
  let u := f + c1 • t1 + c2 • t2
  refine partialSplit_of_det_u_on_T0 alg hβK V₀ hV₀_compl u g t1 t2
    (V₀.add_mem (V₀.add_mem hf (V₀.smul_mem _ ht1V)) (V₀.smul_mem _ ht2V))
    hg ht1V ht2V ?_ hV₀_dim hβt12 ?_
  · intro a b r s h
    have h1 : a • f + b • g + (a * c1 + r) • t1 + (a * c2 + s) • t2 = 0 := by
      dsimp only [u] at h
      calc a • f + b • g + (a * c1 + r) • t1 + (a * c2 + s) • t2
          = a • (f + c1 • t1 + c2 • t2) + b • g + r • t1 + s • t2 := by
              simp only [smul_add, smul_smul, add_smul]; abel
        _ = 0 := h
    obtain ⟨ha, hb, hr, hs⟩ := hind _ _ _ _ h1
    rw [ha, zero_mul, zero_add] at hr hs
    exact ⟨ha, hb, hr, hs⟩
  · intro d
    obtain ⟨⟨w, hw⟩, hwu⟩ := hsu d
    obtain ⟨r1, r2, hr⟩ := hS w hw
    refine ⟨r1, r2, ?_⟩
    have hβ_u : alg.β u (r1 • t1 + r2 • t2) = w := by
      dsimp only [u]
      have hT0 : alg.β (c1 • t1 + c2 • t2) (r1 • t1 + r2 • t2) = 0 := by
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
          alg.β_self, hβt12, alg.β_skew t2 t1, neg_zero, smul_zero, add_zero]
      rw [add_assoc, map_add alg.β, LinearMap.add_apply, hT0, add_zero]
      exact hr
    rw [hβ_u]; exact hwu

/-- Helper (`W₃` branch): no `u ∈ (e₁' + T₀) ∪ (e₂' + T₀) ∪ T₀` has `Γ(u)|_U` onto. -/
private theorem h4_W3 {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W)
    (hβK : ∀ v : V, ∀ k ∈ alg.actionKer, alg.β v k = 0)
    (V₀ : Submodule (ZMod p) V) (hV₀_compl : IsCompl V₀ alg.actionKer)
    (hV₀_dim : Module.finrank (ZMod p) V₀ = 4) (e1 e2 t1 t2 : V)
    (ht1V : t1 ∈ V₀) (ht2V : t2 ∈ V₀) (hβt12 : alg.β t1 t2 = 0)
    (x1 y1 x2 y2 : ZMod p) (he1'_V0 : x1 • e1 + y1 • e2 ∈ V₀)
    (he2'_V0 : x2 • e1 + y2 • e2 ∈ V₀)
    (h4_ind' : ∀ a b c d : ZMod p,
      a • (x1 • e1 + y1 • e2) + b • (x2 • e1 + y2 • e2) + c • t1 + d • t2 = 0 →
        a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)
    (hU_dim : Module.finrank (ZMod p)
      (Submodule.span (ZMod p) ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W)) = 2)
    (hdet_u1 : ∀ c1 c2 : ZMod p, ¬ Function.Surjective
      (fun w : ↥(Submodule.span (ZMod p)
          ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W)) =>
        alg.Γ (x1 • e1 + y1 • e2 + c1 • t1 + c2 • t2) w.1))
    (hdet_u2 : ∀ c1 c2 : ZMod p, ¬ Function.Surjective
      (fun w : ↥(Submodule.span (ZMod p)
          ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W)) =>
        alg.Γ (x2 • e1 + y2 • e2 + c1 • t1 + c2 • t2) w.1))
    (hT_sing : ∀ t ∈ Submodule.span (ZMod p) ({t1, t2} : Set V),
      ¬ Function.Surjective (fun w : ↥(Submodule.span (ZMod p)
          ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W)) =>
        alg.Γ t w.1)) :
    PartialSplit alg 1 := by
  classical
  let T₀ : Submodule (ZMod p) V := Submodule.span (ZMod p) ({t1, t2} : Set V)
  let U : Submodule (ZMod p) W :=
    Submodule.span (ZMod p) ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W)
  let e1' : V := x1 • e1 + y1 • e2
  let e2' : V := x2 • e1 + y2 • e2
  have hβ_e_T_mem : ∀ x y c d : ZMod p, alg.β (x • e1 + y • e2) (c • t1 + d • t2) ∈ U :=
    h4_e_T_mem alg e1 e2 t1 t2
  replace he1'_V0 : e1' ∈ V₀ := he1'_V0
  replace he2'_V0 : e2' ∈ V₀ := he2'_V0
  replace h4_ind' : ∀ a b c d : ZMod p,
      a • e1' + b • e2' + c • t1 + d • t2 = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := h4_ind'
  replace hU_dim : Module.finrank (ZMod p) U = 2 := hU_dim
  replace hdet_u1 : ∀ c1 c2 : ZMod p,
      ¬ Function.Surjective (fun w : U => alg.Γ (e1' + c1 • t1 + c2 • t2) w.1) := hdet_u1
  replace hdet_u2 : ∀ c1 c2 : ZMod p,
      ¬ Function.Surjective (fun w : U => alg.Γ (e2' + c1 • t1 + c2 • t2) w.1) := hdet_u2
  replace hT_sing : ∀ t ∈ T₀, ¬ Function.Surjective (fun w : U => alg.Γ t w.1) := hT_sing
  let W3_1 : Submodule (ZMod p) V := Submodule.span (ZMod p) ({e1', t1, t2} : Set V)
  let W3_2 : Submodule (ZMod p) V := Submodule.span (ZMod p) ({e2', t1, t2} : Set V)
  have hW3_1_le : W3_1 ≤ V₀ := by
    rw [Submodule.span_le]; rintro x (rfl | rfl | rfl) <;> assumption
  have hW3_2_le : W3_2 ≤ V₀ := by
    rw [Submodule.span_le]; rintro x (rfl | rfl | rfl) <;> assumption
  have hW3_1_dim : Module.finrank (ZMod p) W3_1 = 3 := by
    have hli : LinearIndependent (ZMod p) ![e1', t1, t2] := by
      rw [Fintype.linearIndependent_iff]; intro q hq
      obtain ⟨a, _, c, d⟩ := h4_ind' (q 0) 0 (q 1) (q 2)
        (by simpa [Fin.sum_univ_three, add_assoc] using hq)
      intro i; fin_cases i <;> assumption
    have hsr : ({e1', t1, t2} : Set V) = Set.range ![e1', t1, t2] :=
      set_triple_eq_range e1' t1 t2
    show Module.finrank (ZMod p) ↥(Submodule.span (ZMod p) ({e1', t1, t2} : Set V)) = 3
    rw [hsr, finrank_span_eq_card hli, Fintype.card_fin]
  have hW3_2_dim : Module.finrank (ZMod p) W3_2 = 3 := by
    have hli : LinearIndependent (ZMod p) ![e2', t1, t2] := by
      rw [Fintype.linearIndependent_iff]; intro q hq
      obtain ⟨_, b, c, d⟩ := h4_ind' 0 (q 0) (q 1) (q 2)
        (by simpa [Fin.sum_univ_three, add_assoc] using hq)
      intro i; fin_cases i <;> assumption
    have hsr : ({e2', t1, t2} : Set V) = Set.range ![e2', t1, t2] :=
      set_triple_eq_range e2' t1 t2
    show Module.finrank (ZMod p) ↥(Submodule.span (ZMod p) ({e2', t1, t2} : Set V)) = 3
    rw [hsr, finrank_span_eq_card hli, Fintype.card_fin]
  let resU : V →ₗ[ZMod p] (U →ₗ[ZMod p] (ZMod p × ZMod p)) :=
    { toFun := fun v => (alg.Γ v).comp U.subtype
      map_add' := fun _ _ => LinearMap.ext fun _ => by simp
      map_smul' := fun _ _ => LinearMap.ext fun _ => by simp }
  have hD_dim : Module.finrank (ZMod p) (ZMod p × ZMod p) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have hsing_W3 : ∀ (e_i : V)
      (hdet_ui : ∀ c1 c2 : ZMod p,
        ¬ Function.Surjective (fun w : U => alg.Γ (e_i + c1 • t1 + c2 • t2) w.1)),
      ∀ f ∈ (Submodule.span (ZMod p) ({e_i, t1, t2} : Set V)).map resU,
        ¬ Function.Injective f := by
    intro e_i hdet_ui f hf hinj
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hf
    have hsub : Submodule.span (ZMod p) ({e_i, t1, t2} : Set V) =
        Submodule.span (ZMod p) ({e_i} : Set V) ⊔ T₀ := by
      rw [← Submodule.span_union]; congr 1
    rw [hsub] at hv
    obtain ⟨x, hx, t, ht, rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hsurj : Function.Surjective (resU (r • e_i + t)) :=
      LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [hU_dim, hD_dim]) |>.mp hinj
    by_cases hr : r = 0
    · rw [hr, zero_smul, zero_add] at hsurj
      exact hT_sing t ht hsurj
    · obtain ⟨c1, c2, hcd⟩ := Submodule.mem_span_pair.mp ht
      have hsurj' : Function.Surjective
          (fun w : U => alg.Γ (e_i + (r⁻¹ * c1) • t1 + (r⁻¹ * c2) • t2) w.1) := by
        intro d
        obtain ⟨w, hw⟩ := hsurj (r • d)
        refine ⟨w, ?_⟩
        have heq : r • (e_i + (r⁻¹ * c1) • t1 + (r⁻¹ * c2) • t2) = r • e_i + t := by
          rw [← hcd]; simp only [smul_add, smul_smul, mul_inv_cancel_left₀ hr]; abel
        have h1 : r • alg.Γ (e_i + (r⁻¹ * c1) • t1 + (r⁻¹ * c2) • t2) w.1 =
            r • d := by
          rw [← LinearMap.smul_apply, ← map_smul alg.Γ, heq]; exact hw
        exact smul_right_injective (ZMod p × ZMod p) hr h1
      exact hdet_ui (r⁻¹ * c1) (r⁻¹ * c2) hsurj'
  have hβ_W3_in_U : ∀ (x y : ZMod p) (a b : V),
      a ∈ Submodule.span (ZMod p) ({x • e1 + y • e2, t1, t2} : Set V) →
      b ∈ Submodule.span (ZMod p) ({x • e1 + y • e2, t1, t2} : Set V) →
      alg.β a b ∈ U := by
    intro x y a b ha hb
    have hsub : Submodule.span (ZMod p) ({x • e1 + y • e2, t1, t2} : Set V) =
        Submodule.span (ZMod p) ({x • e1 + y • e2} : Set V) ⊔ T₀ := by
      rw [← Submodule.span_union]; congr 1
    rw [hsub] at ha hb
    obtain ⟨_, ha1, ta, hta, rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨_, hb1, tb, htb, rfl⟩ := Submodule.mem_sup.mp hb
    obtain ⟨ra, rfl⟩ := Submodule.mem_span_singleton.mp ha1
    obtain ⟨rb, rfl⟩ := Submodule.mem_span_singleton.mp hb1
    obtain ⟨a1, a2, rfl⟩ := Submodule.mem_span_pair.mp hta
    obtain ⟨b1, b2, rfl⟩ := Submodule.mem_span_pair.mp htb
    have hTT : alg.β (a1 • t1 + a2 • t2) (b1 • t1 + b2 • t2) = 0 := by
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        alg.β_self, hβt12, alg.β_skew t2 t1, neg_zero, smul_zero, add_zero]
    rw [map_add alg.β, LinearMap.add_apply, map_add (alg.β (ra • (x • e1 + y • e2))),
      map_add (alg.β (a1 • t1 + a2 • t2)), hTT, add_zero]
    have hEE : alg.β (ra • (x • e1 + y • e2)) (rb • (x • e1 + y • e2)) = 0 := by
      rw [map_smul alg.β, LinearMap.smul_apply, map_smul, alg.β_self, smul_zero, smul_zero]
    rw [hEE, zero_add, map_smul alg.β, LinearMap.smul_apply, alg.β_skew (a1 • t1 + a2 • t2),
      map_smul]
    exact U.add_mem (U.smul_mem _ (hβ_e_T_mem x y b1 b2))
      (U.neg_mem (U.smul_mem _ (hβ_e_T_mem x y a1 a2)))
  rcases singular_2x2_subspace_common_ker hU_dim hD_dim (W3_1.map resU)
      (hsing_W3 e1' hdet_u1) with ⟨χ, hχ, hkill1⟩ | ⟨w1, hw1_ne, hw1_kill⟩
  · exact partialSplit_of_hyperplane_chi alg hβK V₀ hV₀_compl W3_1 hW3_1_le hW3_1_dim
      hV₀_dim χ hχ fun a ha b hb c hc =>
        hkill1 (resU c) (Submodule.mem_map_of_mem hc) ⟨alg.β a b, hβ_W3_in_U x1 y1 a b ha hb⟩
  · rcases singular_2x2_subspace_common_ker hU_dim hD_dim (W3_2.map resU)
        (hsing_W3 e2' hdet_u2) with ⟨χ, hχ, hkill2⟩ | ⟨w2, hw2_ne, hw2_kill⟩
    · exact partialSplit_of_hyperplane_chi alg hβK V₀ hV₀_compl W3_2 hW3_2_le hW3_2_dim
        hV₀_dim χ hχ fun a ha b hb c hc =>
          hkill2 (resU c) (Submodule.mem_map_of_mem hc)
            ⟨alg.β a b, hβ_W3_in_U x2 y2 a b ha hb⟩
    · -- Both have common right kernels `w1, w2 ∈ U \ {0}`!
      by_cases hdep : ∃ c : ZMod p, w2 = c • w1
      · -- Dependent -> `w1` is killed by BOTH `W3_1` and `W3_2`, hence by all `V`,
        -- contradicting `alg.Γ_faith`!
        exfalso
        obtain ⟨c, hc⟩ := hdep
        have hc_ne : c ≠ 0 := fun h0 => hw2_ne (by rw [hc, h0, zero_smul])
        have hkill_V : ∀ v : V, alg.Γ v w1.1 = 0 := fun v => by
          obtain ⟨v0, hv0, k, hk, rfl⟩ := Submodule.mem_sup.mp
            (by rw [hV₀_compl.codisjoint.eq_top]; trivial : v ∈ V₀ ⊔ alg.actionKer)
          rw [map_add alg.Γ, LinearMap.add_apply, LinearMap.mem_ker.mp hk,
            LinearMap.zero_apply, add_zero]
          have hv0_sup : v0 ∈ W3_1 ⊔ W3_2 := by
            have htop : W3_1 ⊔ W3_2 = V₀ := by
              refine Submodule.eq_of_le_of_finrank_eq (sup_le hW3_1_le hW3_2_le) ?_
              have hge : Submodule.span (ZMod p) ({e1', e2', t1, t2} : Set V) ≤
                  W3_1 ⊔ W3_2 := by
                rw [Submodule.span_le]; rintro y (rfl | rfl | rfl | rfl)
                · exact Submodule.mem_sup_left (Submodule.subset_span (by simp))
                · exact Submodule.mem_sup_right (Submodule.subset_span (by simp))
                · exact Submodule.mem_sup_left (Submodule.subset_span (by simp))
                · exact Submodule.mem_sup_left (Submodule.subset_span (by simp))
              have hli : LinearIndependent (ZMod p) ![e1', e2', t1, t2] := by
                rw [Fintype.linearIndependent_iff]; intro q hq
                obtain ⟨a, b, r, s⟩ := h4_ind' _ _ _ _
                  (by simpa [Fin.sum_univ_four, add_assoc] using hq)
                intro i; fin_cases i <;> assumption
              have hsr : ({e1', e2', t1, t2} : Set V) = Set.range ![e1', e2', t1, t2] :=
                set_quad_eq_range e1' e2' t1 t2
              have h4 : 4 ≤ Module.finrank (ZMod p) ↥(W3_1 ⊔ W3_2) := by
                have := Submodule.finrank_mono hge
                rwa [hsr, finrank_span_eq_card hli, Fintype.card_fin] at this
              have hle := Submodule.finrank_mono (sup_le hW3_1_le hW3_2_le)
              omega
            rwa [htop]
          obtain ⟨v1, hv1, v2, hv2, rfl⟩ := Submodule.mem_sup.mp hv0_sup
          rw [map_add alg.Γ, LinearMap.add_apply]
          have h1 : alg.Γ v1 w1.1 = 0 := hw1_kill (resU v1) (Submodule.mem_map_of_mem hv1)
          have h2 : alg.Γ v2 w1.1 = 0 := by
            have h := hw2_kill (resU v2) (Submodule.mem_map_of_mem hv2)
            change alg.Γ v2 w2.1 = 0 at h
            rw [hc, Submodule.coe_smul_of_tower, map_smul] at h
            exact (smul_eq_zero.mp h).resolve_left hc_ne
          rw [h1, h2, add_zero]
        have hmem : w1.1 ∈ (⨅ v : V, LinearMap.ker (alg.Γ v)) := by
          rw [Submodule.mem_iInf]; intro v; exact LinearMap.mem_ker.mpr (hkill_V v)
        rw [alg.Γ_faith] at hmem
        exact hw1_ne (Subtype.ext ((Submodule.mem_bot _).mp hmem))
      · -- Independent `w1, w2` span `U`, so `Γ(T₀)(U) = 0`!
        -- Hence `Γ(W3_1)(U) = Γ(e1')(U) = span(Γ(e1')(w2))` has dim ≤ 1!
        have hU_span12 : Submodule.span (ZMod p) ({w1, w2} : Set U) = ⊤ := by
          refine Submodule.eq_top_of_finrank_eq ?_
          have hli : LinearIndependent (ZMod p) ![w1, w2] := by
            rw [Fintype.linearIndependent_iff]; intro q hq
            have h' : q 0 • w1 + q 1 • w2 = 0 := by simpa [Fin.sum_univ_two] using hq
            have hq1 : q 1 = 0 := by
              by_contra h1; apply hdep
              refine ⟨-(q 1)⁻¹ * q 0, ?_⟩
              have h2 : q 1 • w2 = (-q 0) • w1 := by
                rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h'
              have h3 := congrArg ((q 1)⁻¹ • ·) h2
              rw [smul_smul, smul_smul, inv_mul_cancel₀ h1, one_smul] at h3
              simpa [neg_mul] using h3
            have hq0 : q 0 = 0 := by
              rw [hq1, zero_smul, add_zero] at h'
              exact (smul_eq_zero.mp h').resolve_right hw1_ne
            intro i; fin_cases i <;> assumption
          have hsr : ({w1, w2} : Set U) = Set.range ![w1, w2] :=
            set_pair_eq_range w1 w2
          rw [hsr, finrank_span_eq_card hli, Fintype.card_fin, hU_dim]
        have hΓT_U : ∀ t ∈ T₀, ∀ u : U, alg.Γ t u.1 = 0 := fun t ht u => by
          have ht1_in : t ∈ W3_1 := by
            obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp ht
            exact W3_1.add_mem (W3_1.smul_mem _ (Submodule.subset_span (by simp)))
              (W3_1.smul_mem _ (Submodule.subset_span (by simp)))
          have ht2_in : t ∈ W3_2 := by
            obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp ht
            exact W3_2.add_mem (W3_2.smul_mem _ (Submodule.subset_span (by simp)))
              (W3_2.smul_mem _ (Submodule.subset_span (by simp)))
          obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp
            (hU_span12 ▸ Submodule.mem_top : u ∈ _)
          rw [← hab, Submodule.coe_add, Submodule.coe_smul_of_tower,
            Submodule.coe_smul_of_tower, map_add, map_smul, map_smul]
          have h1 : alg.Γ t w1.1 = 0 := hw1_kill (resU t) (Submodule.mem_map_of_mem ht1_in)
          have h2 : alg.Γ t w2.1 = 0 := hw2_kill (resU t) (Submodule.mem_map_of_mem ht2_in)
          rw [h1, h2, smul_zero, smul_zero, add_zero]
        -- Pick nonzero `χ` killing `d0 := alg.Γ e1' w2.1`.
        let d0 : ZMod p × ZMod p := alg.Γ e1' w2.1
        let χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p :=
          if d0 = 0 then LinearMap.fst (ZMod p) (ZMod p) (ZMod p)
          else d0.2 • LinearMap.fst (ZMod p) (ZMod p) (ZMod p) -
            d0.1 • LinearMap.snd (ZMod p) (ZMod p) (ZMod p)
        have hχ_ne : χ ≠ 0 := by
          dsimp only [χ]; split_ifs with h0
          · intro h; exact one_ne_zero (LinearMap.congr_fun h (1, 0))
          · intro h
            have h1 : d0.2 = 0 := by simpa using LinearMap.congr_fun h (1, 0)
            have h2 : d0.1 = 0 := by
              have := LinearMap.congr_fun h (0, 1)
              simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.fst_apply,
                LinearMap.snd_apply, smul_eq_mul, mul_zero, mul_one, zero_sub,
                LinearMap.zero_apply, neg_eq_zero] at this
              exact this
            exact h0 (Prod.ext h2 h1)
        have hχ_d0 : χ d0 = 0 := by
          dsimp only [χ]; split_ifs with h0
          · rw [h0, map_zero]
          · simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.fst_apply,
              LinearMap.snd_apply, smul_eq_mul]; ring
        refine partialSplit_of_hyperplane_chi alg hβK V₀ hV₀_compl W3_1 hW3_1_le hW3_1_dim
          hV₀_dim χ hχ_ne fun a ha b hb c hc => ?_
        have hsub : W3_1 = Submodule.span (ZMod p) ({e1'} : Set V) ⊔ T₀ := by
          dsimp only [W3_1]; rw [← Submodule.span_union]; congr 1
        rw [hsub] at hc
        obtain ⟨_, hx, t, ht, rfl⟩ := Submodule.mem_sup.mp hc
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
        let u : U := ⟨alg.β a b, hβ_W3_in_U x1 y1 a b ha hb⟩
        rw [map_add alg.Γ, LinearMap.add_apply, hΓT_U t ht u, add_zero, map_smul alg.Γ,
          LinearMap.smul_apply, map_smul, smul_eq_mul]
        obtain ⟨c1, c2, hc12⟩ := Submodule.mem_span_pair.mp
          (hU_span12 ▸ Submodule.mem_top : u ∈ _)
        have h1 : alg.Γ e1' w1.1 = 0 :=
          hw1_kill (resU e1') (Submodule.mem_map_of_mem (Submodule.subset_span (by simp)))
        change r * χ (alg.Γ e1' u.1) = 0
        rw [← hc12, Submodule.coe_add, Submodule.coe_smul_of_tower,
          Submodule.coe_smul_of_tower, map_add, map_smul, map_smul, h1, smul_zero,
          zero_add, map_smul, smul_eq_mul]
        change r * (c2 * χ d0) = 0
        rw [hχ_d0, mul_zero, mul_zero]

/-- Helper: a `2 × 2` endomorphism with zero trace and determinant squares to zero. -/
private theorem h4_nilp2 {p : ℕ} [Fact p.Prime] {U : Type*} [AddCommGroup U]
    [Module (ZMod p) U] (bU : Module.Basis (Fin 2) (ZMod p) U) (N : U →ₗ[ZMod p] U)
    (htr : bU.repr (N (bU 0)) 0 + bU.repr (N (bU 1)) 1 = 0)
    (hdet : bU.repr (N (bU 0)) 0 * bU.repr (N (bU 1)) 1 -
      bU.repr (N (bU 1)) 0 * bU.repr (N (bU 0)) 1 = 0) (u : U) : N (N u) = 0 := by
  have hNu : ∀ (v : U) (i : Fin 2), bU.repr (N v) i =
      bU.repr (N (bU 0)) i * bU.repr v 0 + bU.repr (N (bU 1)) i * bU.repr v 1 := by
    intro v i
    have hv : v = bU.repr v 0 • bU 0 + bU.repr v 1 • bU 1 := by
      have h := bU.sum_repr v
      rw [Fin.sum_univ_two] at h
      exact h.symm
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have e0 : bU.repr (N (bU 0)) 0 * (bU.repr (N (bU 0)) 0 * bU.repr u 0 +
      bU.repr (N (bU 1)) 0 * bU.repr u 1) + bU.repr (N (bU 1)) 0 *
      (bU.repr (N (bU 0)) 1 * bU.repr u 0 + bU.repr (N (bU 1)) 1 * bU.repr u 1) = 0 := by
    linear_combination (bU.repr (N (bU 0)) 0 * bU.repr u 0 +
      bU.repr (N (bU 1)) 0 * bU.repr u 1) * htr - bU.repr u 0 * hdet
  have e1 : bU.repr (N (bU 0)) 1 * (bU.repr (N (bU 0)) 0 * bU.repr u 0 +
      bU.repr (N (bU 1)) 0 * bU.repr u 1) + bU.repr (N (bU 1)) 1 *
      (bU.repr (N (bU 0)) 1 * bU.repr u 0 + bU.repr (N (bU 1)) 1 * bU.repr u 1) = 0 := by
    linear_combination (bU.repr (N (bU 0)) 1 * bU.repr u 0 +
      bU.repr (N (bU 1)) 1 * bU.repr u 1) * htr - bU.repr u 1 * hdet
  apply bU.repr.injective
  ext i
  rw [hNu (N u) i, hNu u 0, hNu u 1, bU.repr.map_zero, Finsupp.zero_apply]
  fin_cases i
  · exact e0
  · exact e1

/-- Helper: a linear functional vanishing on a basis `a, b, c, d` of the 4-dimensional
subspace `V₀` vanishes on all of `V₀`. -/
private theorem h4_vanish4 {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (V₀ : Submodule K V) (hV₀_dim : Module.finrank K V₀ = 4)
    (a b c d : V) (ha : a ∈ V₀) (hb : b ∈ V₀) (hc : c ∈ V₀) (hd : d ∈ V₀)
    (hind : ∀ q0 q1 q2 q3 : K, q0 • a + q1 • b + q2 • c + q3 • d = 0 →
      q0 = 0 ∧ q1 = 0 ∧ q2 = 0 ∧ q3 = 0)
    (L : V →ₗ[K] K) (hLa : L a = 0) (hLb : L b = 0) (hLc : L c = 0) (hLd : L d = 0) :
    ∀ v ∈ V₀, L v = 0 := by
  have hli : LinearIndependent K ![a, b, c, d] := by
    rw [Fintype.linearIndependent_iff]
    intro q hq
    obtain ⟨h0, h1, h2, h3⟩ := hind (q 0) (q 1) (q 2) (q 3)
      (by simpa [Fin.sum_univ_four] using hq)
    intro i
    fin_cases i <;> assumption
  have hV0 : Submodule.span K ({a, b, c, d} : Set V) = V₀ := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le, Set.insert_subset_iff, Set.insert_subset_iff,
        Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨ha, hb, hc, hd⟩
    · rw [set_quad_eq_range a b c d, finrank_span_eq_card hli, Fintype.card_fin, hV₀_dim]
  have hle : Submodule.span K ({a, b, c, d} : Set V) ≤ LinearMap.ker L := by
    rw [Submodule.span_le, Set.insert_subset_iff, Set.insert_subset_iff,
      Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨LinearMap.mem_ker.mpr hLa, LinearMap.mem_ker.mpr hLb,
      LinearMap.mem_ker.mpr hLc, LinearMap.mem_ker.mpr hLd⟩
  intro v hv
  rw [← hV0] at hv
  exact LinearMap.mem_ker.mp (hle hv)

/-- Helper (`inv_t` branch, closing step): if `u = f₁ + s t_inv + r₁ f₃ + r₂ t_nil` has
`α(u) = 1` and `χ(Γ(u, w₃)) ≠ 0`, then `c ↦ Γ(u, β(u, c₁ f₃ + c₂ t_nil))` is onto. -/
private theorem h4_inv_close {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W)
    (hβK : ∀ v : V, ∀ k ∈ alg.actionKer, alg.β v k = 0)
    (V₀ : Submodule (ZMod p) V) (hV₀_compl : IsCompl V₀ alg.actionKer)
    (hV₀_dim : Module.finrank (ZMod p) V₀ = 4)
    (Ψ : (ZMod p × ZMod p) ≃ₗ[ZMod p] (ZMod p × ZMod p))
    (f1 f3 t_nil t_inv : V) (hf1 : f1 ∈ V₀) (hf3 : f3 ∈ V₀) (hn : t_nil ∈ V₀)
    (hi : t_inv ∈ V₀)
    (hind : ∀ q0 q1 q2 q3 : ZMod p, q0 • f1 + q1 • f3 + q2 • t_nil + q3 • t_inv = 0 →
      q0 = 0 ∧ q1 = 0 ∧ q2 = 0 ∧ q3 = 0)
    (u1 w3 : W) (lam0 : ZMod p) (hβ1n : alg.β f1 t_nil = u1)
    (hβin : alg.β t_inv t_nil = 0) (hβ3n : alg.β f3 t_nil = 0)
    (hβ13 : alg.β f1 f3 = w3) (hβi3 : alg.β t_inv f3 = lam0 • u1)
    (hχu1 : ∀ v : V, (Ψ (alg.Γ v u1)).2 = 0) (s r1 r2 : ZMod p)
    (hαu : (Ψ (alg.Γ f1 u1)).1 + s * (Ψ (alg.Γ t_inv u1)).1 + r1 * (Ψ (alg.Γ f3 u1)).1 +
      r2 * (Ψ (alg.Γ t_nil u1)).1 = 1)
    (hγu : (Ψ (alg.Γ f1 w3)).2 + s * (Ψ (alg.Γ t_inv w3)).2 + r1 * (Ψ (alg.Γ f3 w3)).2 +
      r2 * (Ψ (alg.Γ t_nil w3)).2 ≠ 0) :
    PartialSplit alg 1 := by
  obtain ⟨u, hu⟩ : ∃ u : V, u = f1 + s • t_inv + r1 • f3 + r2 • t_nil := ⟨_, rfl⟩
  have hu_V : u ∈ V₀ := by
    rw [hu]
    exact V₀.add_mem (V₀.add_mem (V₀.add_mem hf1 (V₀.smul_mem _ hi)) (V₀.smul_mem _ hf3))
      (V₀.smul_mem _ hn)
  have hαu' : (Ψ (alg.Γ u u1)).1 = 1 := by
    rw [hu]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Prod.fst_add,
      Prod.smul_fst, smul_eq_mul]
    linear_combination hαu
  have hγu' : (Ψ (alg.Γ u w3)).2 ≠ 0 := by
    rw [hu]
    simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Prod.snd_add,
      Prod.smul_snd, smul_eq_mul] using hγu
  have hv_ind : ∀ a b c d : ZMod p,
      a • u + b • t_inv + c • f3 + d • t_nil = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
    intro a b c d h
    have h' : a • f1 + (a * r1 + c) • f3 + (a * r2 + d) • t_nil + (a * s + b) • t_inv =
        0 := by
      rw [← h, hu]
      simp only [smul_add, smul_smul, add_smul]
      abel
    obtain ⟨h0, h1, h2, h3⟩ := hind _ _ _ _ h'
    subst h0
    exact ⟨rfl, by simpa using h3, by simpa using h1, by simpa using h2⟩
  have hβun : alg.β u t_nil = u1 := by
    rw [hu]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hβ1n, hβin, hβ3n,
      alg.β_self, smul_zero, add_zero]
  have hβu3 : alg.β u f3 = w3 + (s * lam0) • u1 := by
    rw [hu]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hβ13, hβi3,
      alg.β_self, alg.β_skew t_nil f3, hβ3n, neg_zero, smul_zero, add_zero, smul_smul]
  refine partialSplit_of_det_u_on_T0 alg hβK V₀ hV₀_compl u t_inv f3 t_nil hu_V hi hf3 hn
    hv_ind hV₀_dim hβ3n ?_
  intro d
  have hΓu1 : Ψ (alg.Γ u u1) = (1, 0) := Prod.ext hαu' (hχu1 u)
  obtain ⟨g0, g1, hg⟩ : ∃ g0 g1 : ZMod p, Ψ (alg.Γ u w3) = (g0, g1) := ⟨_, _, rfl⟩
  have hg1 : g1 ≠ 0 := by rw [hg] at hγu'; exact hγu'
  obtain ⟨d0, d1, hd⟩ : ∃ d0 d1 : ZMod p, Ψ d = (d0, d1) := ⟨_, _, rfl⟩
  have hinv : g1⁻¹ * g1 = 1 := inv_mul_cancel₀ hg1
  refine ⟨d1 * g1⁻¹, d0 - d1 * g1⁻¹ * (g0 + s * lam0), Ψ.injective ?_⟩
  rw [hd]
  simp only [map_add, map_smul, hβu3, hβun, smul_add, smul_smul, hΓu1, hg, Prod.smul_mk,
    Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
  exact ⟨by ring, by linear_combination d1 * hinv⟩

/-- Helper (`inv_t` branch, stage 4): try three choices of `(s, r₁, r₂)` in
`h4_inv_close`; if all three fail, `χ = (Ψ ·).2` has `funcRank χ ≤ 1`, against `hd2`. -/
private theorem h4_inv_t4 {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W)
    (hd2 : ∀ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 → 2 ≤ alg.funcRank χ)
    (hβK : ∀ v : V, ∀ k ∈ alg.actionKer, alg.β v k = 0)
    (V₀ : Submodule (ZMod p) V) (hV₀_compl : IsCompl V₀ alg.actionKer)
    (hV₀_dim : Module.finrank (ZMod p) V₀ = 4)
    (Ψ : (ZMod p × ZMod p) ≃ₗ[ZMod p] (ZMod p × ZMod p))
    (f1 f3 t_nil t_inv : V) (hf1 : f1 ∈ V₀) (hf3 : f3 ∈ V₀) (hn : t_nil ∈ V₀)
    (hi : t_inv ∈ V₀)
    (hind : ∀ q0 q1 q2 q3 : ZMod p, q0 • f1 + q1 • f3 + q2 • t_nil + q3 • t_inv = 0 →
      q0 = 0 ∧ q1 = 0 ∧ q2 = 0 ∧ q3 = 0)
    (u1 u2 w3 : W) (lam0 : ZMod p) (hβ1n : alg.β f1 t_nil = u1)
    (hβin : alg.β t_inv t_nil = 0) (hβ3n : alg.β f3 t_nil = 0)
    (hβ13 : alg.β f1 f3 = w3) (hβi3 : alg.β t_inv f3 = lam0 • u1)
    (hW : Submodule.span (ZMod p) ({u1, u2, w3} : Set W) = ⊤)
    (h2eq0 : (2 : ZMod p) = 0) (hχu1 : ∀ v : V, (Ψ (alg.Γ v u1)).2 = 0) (A1 A3 : ZMod p)
    (hαf1 : (Ψ (alg.Γ f1 u1)).1 = A1) (hαf3 : (Ψ (alg.Γ f3 u1)).1 = A3)
    (hαi : (Ψ (alg.Γ t_inv u1)).1 = 1) (hαn : (Ψ (alg.Γ t_nil u1)).1 = 0)
    (hχi : (Ψ (alg.Γ t_inv u2)).2 = 1) (hχn : (Ψ (alg.Γ t_nil u2)).2 = 0)
    (hχ1 : (Ψ (alg.Γ f1 u2)).2 = 1 - A1) (hχ3 : (Ψ (alg.Γ f3 u2)).2 = -A3) :
    PartialSplit alg 1 := by
  obtain ⟨G1, hG1⟩ : ∃ g : ZMod p, (Ψ (alg.Γ f1 w3)).2 = g := ⟨_, rfl⟩
  obtain ⟨G3, hG3⟩ : ∃ g : ZMod p, (Ψ (alg.Γ f3 w3)).2 = g := ⟨_, rfl⟩
  obtain ⟨Gn, hGn⟩ : ∃ g : ZMod p, (Ψ (alg.Γ t_nil w3)).2 = g := ⟨_, rfl⟩
  obtain ⟨Gi, hGi⟩ : ∃ g : ZMod p, (Ψ (alg.Γ t_inv w3)).2 = g := ⟨_, rfl⟩
  have hcl : ∀ s r1 r2 : ZMod p, A1 + s + r1 * A3 = 1 →
      G1 + s * Gi + r1 * G3 + r2 * Gn ≠ 0 → PartialSplit alg 1 := fun s r1 r2 hα hγ =>
    h4_inv_close alg hβK V₀ hV₀_compl hV₀_dim Ψ f1 f3 t_nil t_inv hf1 hf3 hn hi hind u1 w3
      lam0 hβ1n hβin hβ3n hβ13 hβi3 hχu1 s r1 r2
      (by rw [hαf1, hαi, hαf3, hαn]; linear_combination hα)
      (by rw [hG1, hGi, hG3, hGn]; exact hγ)
  by_cases hc1 : G1 + (1 - A1) * Gi + 0 * G3 + 0 * Gn = 0
  swap
  · exact hcl (1 - A1) 0 0 (by ring) hc1
  by_cases hc2 : G1 + (1 - A1) * Gi + 0 * G3 + 1 * Gn = 0
  swap
  · exact hcl (1 - A1) 0 1 (by ring) hc2
  by_cases hc3 : G1 + (1 - A1 - A3) * Gi + 1 * G3 + 0 * Gn = 0
  swap
  · exact hcl (1 - A1 - A3) 1 0 (by ring) hc3
  exfalso
  have hGn0 : Gn = 0 := by linear_combination hc2 - hc1
  let χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p :=
    (LinearMap.snd (ZMod p) (ZMod p) (ZMod p)).comp Ψ.toLinearMap
  have hχ_ne : χ ≠ 0 := fun h0 => by
    have h := LinearMap.congr_fun h0 (Ψ.symm (0, 1))
    change (Ψ (Ψ.symm (0, 1))).2 = 0 at h
    rw [Ψ.apply_symm_apply] at h
    exact one_ne_zero h
  have hker : ∀ v : V, (Ψ (alg.Γ v u2)).2 = 0 → (Ψ (alg.Γ v w3)).2 = 0 →
      v ∈ alg.funcKer χ := by
    intro v h2 h3
    rw [alg.mem_funcKer_iff]
    intro w
    have hle : Submodule.span (ZMod p) ({u1, u2, w3} : Set W) ≤
        LinearMap.ker (χ.comp (alg.Γ v)) := by
      rw [Submodule.span_le, Set.insert_subset_iff, Set.insert_subset_iff,
      Set.singleton_subset_iff]
      exact ⟨LinearMap.mem_ker.mpr (hχu1 v), LinearMap.mem_ker.mpr h2,
        LinearMap.mem_ker.mpr h3⟩
    rw [hW] at hle
    exact LinearMap.mem_ker.mp (hle Submodule.mem_top)
  obtain ⟨v₀, hv₀⟩ : ∃ v : V, v = f1 + (1 - A1) • t_inv := ⟨_, rfl⟩
  obtain ⟨dc, hdc⟩ : ∃ v : V, v = f3 + (-A3) • t_inv := ⟨_, rfl⟩
  have hv₀K : v₀ ∈ alg.funcKer χ := by
    refine hker v₀ ?_ ?_
    · rw [hv₀]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Prod.snd_add,
        Prod.smul_snd, smul_eq_mul, hχ1, hχi]
      linear_combination (1 - A1) * h2eq0
    · rw [hv₀]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Prod.snd_add,
        Prod.smul_snd, smul_eq_mul, hG1, hGi]
      linear_combination hc1
  have hdcK : dc ∈ alg.funcKer χ := by
    refine hker dc ?_ ?_
    · rw [hdc]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Prod.snd_add,
        Prod.smul_snd, smul_eq_mul, hχ3, hχi]
      linear_combination (-A3) * h2eq0
    · rw [hdc]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Prod.snd_add,
        Prod.smul_snd, smul_eq_mul, hG3, hGi]
      linear_combination hc3 - hc1
  have hv₀V : v₀ ∈ V₀ := by rw [hv₀]; exact V₀.add_mem hf1 (V₀.smul_mem _ hi)
  have hdcV : dc ∈ V₀ := by rw [hdc]; exact V₀.add_mem hf3 (V₀.smul_mem _ hi)
  obtain ⟨Hγ, hHγ⟩ : ∃ H : Submodule (ZMod p) V,
      H = Submodule.span (ZMod p) ({v₀, t_nil, dc} : Set V) := ⟨_, rfl⟩
  have hHγ_le_ker : Hγ ≤ alg.funcKer χ := by
    rw [hHγ, Submodule.span_le, Set.insert_subset_iff, Set.insert_subset_iff,
      Set.singleton_subset_iff]
    exact ⟨hv₀K, hker t_nil hχn (hGn.trans hGn0), hdcK⟩
  have hHγ_le_V0 : Hγ ≤ V₀ := by
    rw [hHγ, Submodule.span_le, Set.insert_subset_iff, Set.insert_subset_iff,
      Set.singleton_subset_iff]
    exact ⟨hv₀V, hn, hdcV⟩
  have hli : LinearIndependent (ZMod p) ![v₀, t_nil, dc] := by
    rw [Fintype.linearIndependent_iff]
    intro q hq
    have h' : q 0 • v₀ + q 1 • t_nil + q 2 • dc = 0 := by
      simpa [Fin.sum_univ_three] using hq
    have h'' : q 0 • f1 + q 2 • f3 + q 1 • t_nil +
        (q 0 * (1 - A1) + q 2 * -A3) • t_inv = 0 := by
      rw [← h', hv₀, hdc]
      simp only [smul_add, smul_smul, add_smul]
      abel
    obtain ⟨h0, h2, h1, -⟩ := hind _ _ _ _ h''
    intro i
    fin_cases i <;> assumption
  have hHγ_dim : Module.finrank (ZMod p) Hγ = 3 := by
    rw [hHγ, set_triple_eq_range v₀ t_nil dc, finrank_span_eq_card hli, Fintype.card_fin]
  have hK_le_ker : alg.actionKer ≤ alg.funcKer χ := fun k hk => by
    rw [alg.mem_funcKer_iff]
    intro w
    rw [LinearMap.mem_ker.mp hk, LinearMap.zero_apply, map_zero]
  have hge : 3 + Module.finrank (ZMod p) alg.actionKer ≤
      Module.finrank (ZMod p) (alg.funcKer χ) := by
    rw [← hHγ_dim, ← finrank_sup_eq_add_of_disjoint_h4 Hγ alg.actionKer
      (hV₀_compl.disjoint.mono_left hHγ_le_V0)]
    exact Submodule.finrank_mono (sup_le hHγ_le_ker hK_le_ker)
  have htot := finrank_range_add_ker_h4
    ((LinearMap.llcomp (ZMod p) W (ZMod p × ZMod p) (ZMod p) χ).comp alg.Γ)
  change alg.funcRank χ + Module.finrank (ZMod p) (alg.funcKer χ) =
    Module.finrank (ZMod p) V at htot
  have hVdim := finrank_sup_eq_add_of_disjoint_h4 V₀ alg.actionKer hV₀_compl.disjoint
  rw [hV₀_compl.codisjoint.eq_top, finrank_top, hV₀_dim] at hVdim
  have h2 := hd2 χ hχ_ne
  omega

/-- Helper (`inv_t` branch, stage 3): from the frame `u₁, u₂` and the triangular shape of
`Γ(f₁)`, `Γ(f₂)` on `U`, put `f₃ = f₁ + f₂` and hand off to `h4_inv_t4`. -/
private theorem h4_inv_t3 {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W)
    (hd2 : ∀ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 → 2 ≤ alg.funcRank χ)
    (hβK : ∀ v : V, ∀ k ∈ alg.actionKer, alg.β v k = 0)
    (V₀ : Submodule (ZMod p) V) (hV₀_compl : IsCompl V₀ alg.actionKer)
    (hV₀_dim : Module.finrank (ZMod p) V₀ = 4) (e1 e2 t1 t2 f1 f2 t_nil t_inv : V)
    (x1 y1 x2 y2 : ZMod p) (hf1e : f1 = x1 • e1 + y1 • e2) (hf2e : f2 = x2 • e1 + y2 • e2)
    (hdet_xy : x1 * y2 - x2 * y1 ≠ 0) (hf1 : f1 ∈ V₀) (hf2 : f2 ∈ V₀) (hn : t_nil ∈ V₀)
    (hi : t_inv ∈ V₀)
    (h4_ind' : ∀ a b c d : ZMod p,
      a • f1 + b • f2 + c • t1 + d • t2 = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)
    (ht_nil : t_nil ∈ Submodule.span (ZMod p) ({t1, t2} : Set V))
    (ht_inv : t_inv ∈ Submodule.span (ZMod p) ({t1, t2} : Set V))
    (hT₀_basis_ni : ∀ a b : ZMod p, a • t_nil + b • t_inv = 0 → a = 0 ∧ b = 0)
    (U : Submodule (ZMod p) W)
    (hU_sup_top : U ⊔ Submodule.span (ZMod p) ({alg.β e1 e2} : Set W) = ⊤)
    (u1 u2 : W) (hU_span : ∀ w ∈ U, ∃ a b : ZMod p, w = a • u1 + b • u2)
    (hβ1n : alg.β f1 t_nil = u1) (hβ2n : alg.β f2 t_nil = u1)
    (hβni : alg.β t_nil t_inv = 0) (hβ1i : alg.β f1 t_inv = u2)
    (hβ2i_mem : alg.β f2 t_inv ∈ U) (h2eq0 : (2 : ZMod p) = 0)
    (Ψ : (ZMod p × ZMod p) ≃ₗ[ZMod p] (ZMod p × ZMod p))
    (hi1 : Ψ (alg.Γ t_inv u1) = (1, 0)) (hi2 : Ψ (alg.Γ t_inv u2) = (0, 1))
    (hn1 : Ψ (alg.Γ t_nil u1) = 0) (hn2 : Ψ (alg.Γ t_nil u2) = (1, 0))
    (hup1 : (Ψ (alg.Γ f1 u1)).2 = 0 ∧ (Ψ (alg.Γ f1 u1)).1 + (Ψ (alg.Γ f1 u2)).2 = 1)
    (hup2 : (Ψ (alg.Γ f2 u1)).2 = 0 ∧ (Ψ (alg.Γ f2 u1)).1 + (Ψ (alg.Γ f2 u2)).2 = 1) :
    PartialSplit alg 1 := by
  have hind4 : ∀ q0 q1 q2 q3 : ZMod p, q0 • f1 + q1 • f2 + q2 • t_nil + q3 • t_inv = 0 →
      q0 = 0 ∧ q1 = 0 ∧ q2 = 0 ∧ q3 = 0 := by
    intro q0 q1 q2 q3 h
    obtain ⟨r1, s1, hrs1⟩ := Submodule.mem_span_pair.mp ht_nil
    obtain ⟨r2, s2, hrs2⟩ := Submodule.mem_span_pair.mp ht_inv
    have hT : q2 • t_nil + q3 • t_inv =
        (q2 * r1 + q3 * r2) • t1 + (q2 * s1 + q3 * s2) • t2 := by
      rw [← hrs1, ← hrs2]
      simp only [smul_add, smul_smul, add_smul]
      abel
    have h' : q0 • f1 + q1 • f2 + (q2 * r1 + q3 * r2) • t1 +
        (q2 * s1 + q3 * s2) • t2 = 0 := by
      rw [← h, add_assoc _ (q2 • t_nil) (q3 • t_inv), hT]
      abel
    obtain ⟨h0, h1, hc, hd⟩ := h4_ind' _ _ _ _ h'
    obtain ⟨h2, h3⟩ := hT₀_basis_ni q2 q3
      (by rw [hT, hc, hd, zero_smul, zero_smul, add_zero])
    exact ⟨h0, h1, h2, h3⟩
  have hχu1 : ∀ v : V, (Ψ (alg.Γ v u1)).2 = 0 := by
    intro v
    have hv : v ∈ V₀ ⊔ alg.actionKer := by rw [hV₀_compl.codisjoint.eq_top]; trivial
    obtain ⟨v0, hv0, k, hk, rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add alg.Γ, LinearMap.add_apply, LinearMap.mem_ker.mp hk, LinearMap.zero_apply,
      add_zero]
    exact h4_vanish4 V₀ hV₀_dim f1 f2 t_nil t_inv hf1 hf2 hn hi hind4
      ((LinearMap.snd (ZMod p) (ZMod p) (ZMod p)).comp (Ψ.toLinearMap.comp (alg.Γ.flip u1)))
      hup1.1 hup2.1 (congrArg Prod.snd hn1) (congrArg Prod.snd hi1) v0 hv0
  have hβ3n : alg.β (f1 + f2) t_nil = 0 := by
    rw [map_add alg.β, LinearMap.add_apply, hβ1n, hβ2n, ← two_smul (ZMod p) u1, h2eq0,
      zero_smul]
  have hjac := alg.Γ_jacobi (f1 + f2) t_nil t_inv
  simp only [hβ3n, hβni, map_zero, zero_add] at hjac
  obtain ⟨a, b, hab⟩ := hU_span _ hβ2i_mem
  have hraw : alg.β t_inv (f1 + f2) = -u2 + -(a • u1 + b • u2) := by
    rw [map_add (alg.β t_inv), alg.β_skew t_inv f1, alg.β_skew t_inv f2, hβ1i, hab]
  have h1 : (Ψ (alg.Γ t_nil (alg.β t_inv (f1 + f2)))).1 = 0 := by
    rw [hjac, map_zero, Prod.fst_zero]
  rw [hraw] at h1
  simp only [map_add, map_neg, map_smul, hn1, hn2, smul_zero, zero_add, Prod.fst_add,
    Prod.fst_neg, Prod.smul_fst, smul_eq_mul] at h1
  have hb : b = -1 := by linear_combination -h1
  have hβi3 : alg.β t_inv (f1 + f2) = (-a) • u1 := by
    rw [hraw, hb]
    simp only [neg_smul, one_smul]
    abel
  have hβ12 : alg.β f1 f2 = (x1 * y2 - x2 * y1) • alg.β e1 e2 := by
    rw [hf1e, hf2e]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, alg.β_self,
      smul_zero, add_zero, zero_add, alg.β_skew e2 e1, smul_neg, smul_smul]
    rw [← neg_smul, ← add_smul]
    congr 1
    ring
  have hW : Submodule.span (ZMod p) ({u1, u2, alg.β f1 f2} : Set W) = ⊤ := by
    rw [eq_top_iff, ← hU_sup_top, sup_le_iff]
    constructor
    · intro w hw
      obtain ⟨a', b', rfl⟩ := hU_span w hw
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      have h : alg.β e1 e2 = (x1 * y2 - x2 * y1)⁻¹ • alg.β f1 f2 := by
        rw [hβ12, smul_smul, inv_mul_cancel₀ hdet_xy, one_smul]
      rw [h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have hβ13 : alg.β f1 (f1 + f2) = alg.β f1 f2 := by
    rw [map_add (alg.β f1), alg.β_self, zero_add]
  have hβin : alg.β t_inv t_nil = 0 := by
    rw [alg.β_skew t_inv t_nil, hβni, neg_zero]
  have hind3 : ∀ q0 q1 q2 q3 : ZMod p,
      q0 • f1 + q1 • (f1 + f2) + q2 • t_nil + q3 • t_inv = 0 →
      q0 = 0 ∧ q1 = 0 ∧ q2 = 0 ∧ q3 = 0 := by
    intro q0 q1 q2 q3 h
    rw [smul_add, ← add_assoc (q0 • f1), ← add_smul] at h
    obtain ⟨h0, h1, h2, h3⟩ := hind4 _ _ _ _ h
    rw [h1, add_zero] at h0
    exact ⟨h0, h1, h2, h3⟩
  have hχ3 : (Ψ (alg.Γ (f1 + f2) u2)).2 = -(Ψ (alg.Γ (f1 + f2) u1)).1 := by
    simp only [map_add, LinearMap.add_apply, Prod.fst_add, Prod.snd_add]
    linear_combination hup1.2 + hup2.2 + h2eq0
  exact h4_inv_t4 alg hd2 hβK V₀ hV₀_compl hV₀_dim Ψ f1 (f1 + f2) t_nil t_inv hf1
    (V₀.add_mem hf1 hf2) hn hi hind3 u1 u2 (alg.β f1 f2) (-a) hβ1n hβin hβ3n hβ13 hβi3 hW
    h2eq0 hχu1 _ _ rfl rfl (congrArg Prod.fst hi1) (congrArg Prod.fst hn1)
    (congrArg Prod.snd hi2) (congrArg Prod.snd hn2) (by linear_combination hup1.2) hχ3

/-- Helper (`inv_t` branch, stage 2): with `Γ(t_inv)|_U` onto and `N = Φ ∘ Γ(t_nil)|_U`
nilpotent, build the frame `u₁ = β(e₁', t_nil)`, `u₂ = β(e₁', t_inv)` and close. -/
private theorem h4_inv_t2 {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W)
    (hd2 : ∀ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 → 2 ≤ alg.funcRank χ)
    (hβK : ∀ v : V, ∀ k ∈ alg.actionKer, alg.β v k = 0)
    (V₀ : Submodule (ZMod p) V) (hV₀_compl : IsCompl V₀ alg.actionKer)
    (hV₀_dim : Module.finrank (ZMod p) V₀ = 4) (e1 e2 t1 t2 : V)
    (ht1V : t1 ∈ V₀) (ht2V : t2 ∈ V₀) (hβt12 : alg.β t1 t2 = 0)
    (hU_sup_top : Submodule.span (ZMod p)
        ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W) ⊔
      Submodule.span (ZMod p) ({alg.β e1 e2} : Set W) = ⊤)
    (x1 y1 x2 y2 : ZMod p) (he1'_V0 : x1 • e1 + y1 • e2 ∈ V₀)
    (he2'_V0 : x2 • e1 + y2 • e2 ∈ V₀)
    (h4_ind' : ∀ a b c d : ZMod p,
      a • (x1 • e1 + y1 • e2) + b • (x2 • e1 + y2 • e2) + c • t1 + d • t2 = 0 →
        a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)
    (hU_dim : Module.finrank (ZMod p)
      (Submodule.span (ZMod p) ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W)) = 2)
    (hdet_xy : x1 * y2 - x2 * y1 ≠ 0)
    (hB1_surj : ∀ w ∈ Submodule.span (ZMod p)
        ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W),
      ∃ c1 c2 : ZMod p, alg.β (x1 • e1 + y1 • e2) (c1 • t1 + c2 • t2) = w)
    (hB2_surj : ∀ w ∈ Submodule.span (ZMod p)
        ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W),
      ∃ c1 c2 : ZMod p, alg.β (x2 • e1 + y2 • e2) (c1 • t1 + c2 • t2) = w)
    (hdet_u1 : ∀ c1 c2 : ZMod p, ¬ Function.Surjective
      (fun w : ↥(Submodule.span (ZMod p)
          ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W)) =>
        alg.Γ (x1 • e1 + y1 • e2 + c1 • t1 + c2 • t2) w.1))
    (hdet_u2 : ∀ c1 c2 : ZMod p, ¬ Function.Surjective
      (fun w : ↥(Submodule.span (ZMod p)
          ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W)) =>
        alg.Γ (x2 • e1 + y2 • e2 + c1 • t1 + c2 • t2) w.1))
    (t_inv : V) (ht_invT : t_inv ∈ Submodule.span (ZMod p) ({t1, t2} : Set V))
    (Φ : (ZMod p × ZMod p) ≃ₗ[ZMod p] ↥(Submodule.span (ZMod p)
        ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W)))
    (hΦ_inv : ∀ u : ↥(Submodule.span (ZMod p)
        ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W)),
      Φ (alg.Γ t_inv u.1) = u)
    (h2eq0 : (2 : ZMod p) = 0) (hp2 : p = 2) (t_nil : V)
    (ht_nilT : t_nil ∈ Submodule.span (ZMod p) ({t1, t2} : Set V))
    (hT₀_basis_ni : ∀ a b : ZMod p, a • t_nil + b • t_inv = 0 → a = 0 ∧ b = 0)
    (hT₀_span_ni : ∀ t ∈ Submodule.span (ZMod p) ({t1, t2} : Set V),
      ∃ a b : ZMod p, t = a • t_nil + b • t_inv)
    (hN_sq : ∀ u : ↥(Submodule.span (ZMod p)
        ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W)),
      Φ (alg.Γ t_nil (Φ (alg.Γ t_nil u.1)).1) = 0) :
    PartialSplit alg 1 := by
  classical
  let T₀ : Submodule (ZMod p) V := Submodule.span (ZMod p) ({t1, t2} : Set V)
  let U : Submodule (ZMod p) W :=
    Submodule.span (ZMod p) ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W)
  let e1' : V := x1 • e1 + y1 • e2
  let e2' : V := x2 • e1 + y2 • e2
  have hβ_e_T_mem : ∀ x y c d : ZMod p, alg.β (x • e1 + y • e2) (c • t1 + d • t2) ∈ U :=
    h4_e_T_mem alg e1 e2 t1 t2
  replace he1'_V0 : e1' ∈ V₀ := he1'_V0
  replace he2'_V0 : e2' ∈ V₀ := he2'_V0
  replace h4_ind' : ∀ a b c d : ZMod p,
      a • e1' + b • e2' + c • t1 + d • t2 = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := h4_ind'
  replace hU_dim : Module.finrank (ZMod p) U = 2 := hU_dim
  replace hdet_u1 : ∀ c1 c2 : ZMod p,
      ¬ Function.Surjective (fun w : U => alg.Γ (e1' + c1 • t1 + c2 • t2) w.1) := hdet_u1
  replace hdet_u2 : ∀ c1 c2 : ZMod p,
      ¬ Function.Surjective (fun w : U => alg.Γ (e2' + c1 • t1 + c2 • t2) w.1) := hdet_u2
  have hT₀_le : T₀ ≤ V₀ := by
    rw [Submodule.span_le]; rintro x (rfl | rfl) <;> assumption
  replace hU_sup_top : U ⊔ Submodule.span (ZMod p) ({alg.β e1 e2} : Set W) = ⊤ := hU_sup_top
  replace hB1_surj : ∀ w ∈ U,
      ∃ c1 c2 : ZMod p, alg.β (x1 • e1 + y1 • e2) (c1 • t1 + c2 • t2) = w := hB1_surj
  replace hB2_surj : ∀ w ∈ U,
      ∃ c1 c2 : ZMod p, alg.β (x2 • e1 + y2 • e2) (c1 • t1 + c2 • t2) = w := hB2_surj
  replace ht_invT : t_inv ∈ T₀ := ht_invT
  replace ht_nilT : t_nil ∈ T₀ := ht_nilT
  replace hT₀_span_ni : ∀ t ∈ T₀, ∃ a b : ZMod p, t = a • t_nil + b • t_inv := hT₀_span_ni
  -- For any `v`, `M_U v : U →ₗ U` is `Φ ∘ Γ(v)|_U`, and `M_U (e_i' + t)` is singular for all `t ∈
  -- T₀`.
  let MU : V →ₗ[ZMod p] (U →ₗ[ZMod p] U) :=
    { toFun := fun v => Φ.toLinearMap.comp ((alg.Γ v).comp U.subtype)
      map_add' := fun _ _ => LinearMap.ext fun _ => by simp
      map_smul' := fun _ _ => LinearMap.ext fun _ => by simp }
  have hMU_tinv : MU t_inv = LinearMap.id := LinearMap.ext fun u => hΦ_inv u
  have hMU_sing : ∀ (e_i : V)
      (hdet_ui : ∀ c1 c2 : ZMod p,
        ¬ Function.Surjective (fun w : U => alg.Γ (e_i + c1 • t1 + c2 • t2) w.1))
      (t : V), t ∈ T₀ → ¬ Function.Surjective (MU (e_i + t)) := by
    intro e_i hdet_ui t ht hsu
    obtain ⟨c1, c2, rfl⟩ := Submodule.mem_span_pair.mp ht
    apply hdet_ui c1 c2
    intro d
    obtain ⟨u, hu⟩ := hsu (Φ d)
    exact ⟨u, Φ.injective (by simpa [MU, add_assoc] using hu)⟩
  let N : U →ₗ[ZMod p] U := MU t_nil
  replace hN_sq : ∀ u : U, N (N u) = 0 := hN_sq
  have hβ_ni : alg.β t_nil t_inv = 0 := by
    obtain ⟨r1, s1, h1⟩ := Submodule.mem_span_pair.mp ht_nilT
    obtain ⟨r2, s2, h2⟩ := Submodule.mem_span_pair.mp ht_invT
    rw [← h1, ← h2]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      alg.β_self, hβt12, alg.β_skew t2 t1, neg_zero, smul_zero, add_zero]
  -- Jacobi on `(v, t_nil, t_inv)`: `Φ(Γ(t_nil)(β(v, t_inv))) = β(v, t_nil)` when in `U`.
  have hjacN : ∀ (v : V) (h : alg.β v t_nil ∈ U),
      Φ (alg.Γ t_nil (alg.β v t_inv)) = ⟨alg.β v t_nil, h⟩ := by
    intro v h
    have hjac := alg.Γ_jacobi v t_nil t_inv
    rw [hβ_ni, map_zero, add_zero, alg.β_skew t_inv v, map_neg] at hjac
    have heq : alg.Γ t_inv (alg.β v t_nil) = alg.Γ t_nil (alg.β v t_inv) := by
      rw [← sub_eq_zero, sub_eq_add_neg]; exact hjac
    rw [← heq]; exact hΦ_inv ⟨alg.β v t_nil, h⟩
  have hβ1_tnil_ne : alg.β e1' t_nil ≠ 0 := by
    intro h0
    -- Then `β(e1', T₀) = span(β(e1', t_inv))` has dim ≤ 1, contradicting `hB1_surj`!
    have hle1 : ∀ w ∈ U, ∃ c : ZMod p, w = c • alg.β e1' t_inv := fun w hw => by
      obtain ⟨c1, c2, hcw⟩ := hB1_surj w hw
      have hmem : c1 • t1 + c2 • t2 ∈ T₀ :=
        T₀.add_mem (T₀.smul_mem _ (Submodule.subset_span (by simp)))
          (T₀.smul_mem _ (Submodule.subset_span (by simp)))
      obtain ⟨a, b, hab⟩ := hT₀_span_ni _ hmem
      rw [hab, map_add, map_smul, map_smul, h0, smul_zero, zero_add] at hcw
      exact ⟨b, hcw.symm⟩
    have hU_le : Module.finrank (ZMod p) U ≤ 1 := by
      have hsp : U ≤ Submodule.span (ZMod p) ({alg.β e1' t_inv} : Set W) := by
        intro w hw; obtain ⟨c, rfl⟩ := hle1 w hw
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      exact (Submodule.finrank_mono hsp).trans
        ((finrank_span_le_card ({alg.β e1' t_inv} : Set W)).trans (by simp))
    omega
  have hβ2_tnil_ne : alg.β e2' t_nil ≠ 0 := by
    intro h0
    have hle1 : ∀ w ∈ U, ∃ c : ZMod p, w = c • alg.β e2' t_inv := fun w hw => by
      obtain ⟨c1, c2, hcw⟩ := hB2_surj w hw
      have hmem : c1 • t1 + c2 • t2 ∈ T₀ :=
        T₀.add_mem (T₀.smul_mem _ (Submodule.subset_span (by simp)))
          (T₀.smul_mem _ (Submodule.subset_span (by simp)))
      obtain ⟨a, b, hab⟩ := hT₀_span_ni _ hmem
      rw [hab, map_add, map_smul, map_smul, h0, smul_zero, zero_add] at hcw
      exact ⟨b, hcw.symm⟩
    have hU_le : Module.finrank (ZMod p) U ≤ 1 := by
      have hsp : U ≤ Submodule.span (ZMod p) ({alg.β e2' t_inv} : Set W) := by
        intro w hw; obtain ⟨c, rfl⟩ := hle1 w hw
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      exact (Submodule.finrank_mono hsp).trans
        ((finrank_span_le_card ({alg.β e2' t_inv} : Set W)).trans (by simp))
    omega
  have hm_e1_nil : alg.β e1' t_nil ∈ U := by
    obtain ⟨r, s, hrs⟩ := Submodule.mem_span_pair.mp ht_nilT
    rw [← hrs]; exact hβ_e_T_mem x1 y1 r s
  let u_1 : U := ⟨alg.β e1' t_nil, hm_e1_nil⟩
  let u_2 : U := ⟨alg.β e1' t_inv, by
    obtain ⟨r, s, hrs⟩ := Submodule.mem_span_pair.mp ht_invT
    rw [← hrs]; exact hβ_e_T_mem x1 y1 r s⟩
  have hNu2 : N u_2 = u_1 := hjacN e1' hm_e1_nil
  have hNu1 : N u_1 = 0 := by rw [← hNu2]; exact hN_sq u_2
  have hu_1_ne : u_1 ≠ 0 := fun h => hβ1_tnil_ne (congrArg Subtype.val h)
  have hu_12_ind : ∀ a b : ZMod p, a • u_1 + b • u_2 = 0 → a = 0 ∧ b = 0 := by
    intro a b h
    have hN := congrArg N h
    rw [map_add, map_smul, map_smul, hNu1, hNu2, smul_zero, zero_add, map_zero] at hN
    have hb0 : b = 0 := (smul_eq_zero.mp hN).resolve_right hu_1_ne
    rw [hb0, zero_smul, add_zero] at h
    exact ⟨(smul_eq_zero.mp h).resolve_right hu_1_ne, hb0⟩
  have hu_12_span : ∀ u : U, ∃ a b : ZMod p, u = a • u_1 + b • u_2 := by
    have hsp : Submodule.span (ZMod p) ({u_1, u_2} : Set U) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      have hli : LinearIndependent (ZMod p) ![u_1, u_2] := by
        rw [Fintype.linearIndependent_iff]; intro q hq
        obtain ⟨a, b⟩ := hu_12_ind (q 0) (q 1) (by simpa [Fin.sum_univ_two] using hq)
        intro i; fin_cases i <;> assumption
      have hsr : ({u_1, u_2} : Set U) = Set.range ![u_1, u_2] :=
        set_pair_eq_range u_1 u_2
      rw [hsr, finrank_span_eq_card hli, Fintype.card_fin, hU_dim]
    intro u
    obtain ⟨a, b, rfl⟩ :=
      Submodule.mem_span_pair.mp (hsp ▸ Submodule.mem_top : u ∈ _)
    exact ⟨a, b, rfl⟩
  -- For any `u : U`, `N u` is a multiple of `u_1`! Since `p = 2`, `β(e2', t_nil) = u_1` too!
  have hβ2_tnil_eq : alg.β e2' t_nil = u_1.1 := by
    have hm2 : alg.β e2' t_inv ∈ U := by
      obtain ⟨r, s, hrs⟩ := Submodule.mem_span_pair.mp ht_invT
      rw [← hrs]; exact hβ_e_T_mem x2 y2 r s
    have hm1 : alg.β e2' t_nil ∈ U := by
      obtain ⟨r, s, hrs⟩ := Submodule.mem_span_pair.mp ht_nilT
      rw [← hrs]; exact hβ_e_T_mem x2 y2 r s
    have h1 := (hjacN e2' hm1).symm
    obtain ⟨a, b, hab⟩ := hu_12_span ⟨alg.β e2' t_inv, hm2⟩
    have hNval : N ⟨alg.β e2' t_inv, hm2⟩ = b • u_1 := by
      rw [hab, map_add, map_smul, map_smul, hNu1, hNu2, smul_zero, zero_add]
    have h2 : alg.β e2' t_nil = b • u_1.1 := congrArg Subtype.val (h1.trans hNval)
    have hb_ne : b ≠ 0 := fun h0 => hβ2_tnil_ne (by rw [h2, h0, zero_smul])
    have hb1 : b = 1 := by
      have hlt := ZMod.val_lt b
      have hne0 : b.val ≠ 0 := fun hz =>
        hb_ne (by rw [← ZMod.natCast_zmod_val b, hz, Nat.cast_zero])
      have hv : b.val = 1 := by omega
      rw [← ZMod.natCast_zmod_val b, hv, Nat.cast_one]
    rw [h2, hb1, one_smul]
  -- Construct basis equiv `eU12 : U ≃ₗ (ZMod p × ZMod p)` sending `u_1 ↦ (1, 0), u_2 ↦ (0, 1)`.
  let toU : (ZMod p × ZMod p) →ₗ[ZMod p] U :=
    { toFun := fun ab => ab.1 • u_1 + ab.2 • u_2
      map_add' := fun _ _ => by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := fun _ _ => by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply,
          mul_smul, smul_add] }
  have htoU_bij : Function.Bijective toU :=
    ⟨by rw [injective_iff_map_eq_zero]; intro ab hab
        obtain ⟨h1, h2⟩ := hu_12_ind ab.1 ab.2 hab; exact Prod.ext h1 h2,
     fun u => by obtain ⟨a, b, rfl⟩ := hu_12_span u; exact ⟨(a, b), rfl⟩⟩
  let eU12 : U ≃ₗ[ZMod p] (ZMod p × ZMod p) := (LinearEquiv.ofBijective toU htoU_bij).symm
  have heU12_1 : eU12 u_1 = (1, 0) :=
    (LinearEquiv.ofBijective toU htoU_bij).symm_apply_eq.mpr (by simp [toU])
  have heU12_2 : eU12 u_2 = (0, 1) :=
    (LinearEquiv.ofBijective toU htoU_bij).symm_apply_eq.mpr (by simp [toU])
  -- In basis `(u_1, u_2)`, ANY `X : U →ₗ U` with `X`, `X + id`, `X + N` all non-surjective
  -- satisfies `(eU12 (X u_1)).2 = 0` and `(eU12 (X u_1)).1 + (eU12 (X u_2)).2 = 1`!
  have hupper_char : ∀ (X : U →ₗ[ZMod p] U),
      ¬ Function.Surjective X →
      ¬ Function.Surjective (X + LinearMap.id : U →ₗ[ZMod p] U) →
      ¬ Function.Surjective (X + N) →
      (eU12 (X u_1)).2 = 0 ∧ (eU12 (X u_1)).1 + (eU12 (X u_2)).2 = 1 := by
    intro X hX0 hX1 hXN
    let a := (eU12 (X u_1)).1; let c := (eU12 (X u_1)).2
    let b := (eU12 (X u_2)).1; let d := (eU12 (X u_2)).2
    have hdet_eq : ∀ Y : U →ₗ[ZMod p] U, ¬ Function.Surjective Y →
        (eU12 (Y u_1)).1 * (eU12 (Y u_2)).2 - (eU12 (Y u_2)).1 * (eU12 (Y u_1)).2 = 0 := by
      intro Y hns
      by_contra hdet
      apply hns; intro y
      let r0 := (eU12 y).1; let r1 := (eU12 y).2
      let ya := (eU12 (Y u_1)).1; let yc := (eU12 (Y u_1)).2
      let yb := (eU12 (Y u_2)).1; let yd := (eU12 (Y u_2)).2
      let s0 := (yd * r0 - yb * r1) * (ya * yd - yb * yc)⁻¹
      let s1 := (-yc * r0 + ya * r1) * (ya * yd - yb * yc)⁻¹
      refine ⟨s0 • u_1 + s1 • u_2, eU12.injective (Prod.ext ?_ ?_)⟩
      · rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
        change s0 * ya + s1 * yb = r0
        dsimp only [s0, s1]
        calc (yd * r0 - yb * r1) * (ya * yd - yb * yc)⁻¹ * ya +
              (-yc * r0 + ya * r1) * (ya * yd - yb * yc)⁻¹ * yb
            = r0 * ((ya * yd - yb * yc) * (ya * yd - yb * yc)⁻¹) := by ring
          _ = r0 := by rw [mul_inv_cancel₀ hdet, mul_one]
      · rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
        change s0 * yc + s1 * yd = r1
        dsimp only [s0, s1]
        calc (yd * r0 - yb * r1) * (ya * yd - yb * yc)⁻¹ * yc +
              (-yc * r0 + ya * r1) * (ya * yd - yb * yc)⁻¹ * yd
            = r1 * ((ya * yd - yb * yc) * (ya * yd - yb * yc)⁻¹) := by ring
          _ = r1 := by rw [mul_inv_cancel₀ hdet, mul_one]
    have h0 : a * d - b * c = 0 := hdet_eq X hX0
    have h1 : (a + 1) * (d + 1) - b * c = 0 := by
      have h := hdet_eq (X + LinearMap.id) hX1
      simpa [a, b, c, d, heU12_1, heU12_2] using h
    have h2 : a * d - (b + 1) * c = 0 := by
      have h := hdet_eq (X + N) hXN
      simpa [a, b, c, d, hNu1, hNu2, heU12_1] using h
    exact ⟨by linear_combination h0 - h2, by linear_combination h1 - h0 - h2eq0⟩
  have hup1 := hupper_char (MU e1')
    (by simpa using hMU_sing e1' hdet_u1 0 T₀.zero_mem)
    (by simpa [map_add, hMU_tinv] using hMU_sing e1' hdet_u1 t_inv ht_invT)
    (by simpa [map_add, N] using hMU_sing e1' hdet_u1 t_nil ht_nilT)
  have hup2 := hupper_char (MU e2')
    (by simpa using hMU_sing e2' hdet_u2 0 T₀.zero_mem)
    (by simpa [map_add, hMU_tinv] using hMU_sing e2' hdet_u2 t_inv ht_invT)
    (by simpa [map_add, N] using hMU_sing e2' hdet_u2 t_nil ht_nilT)
  have hβ2i_mem : alg.β e2' t_inv ∈ U := by
    obtain ⟨r, s, hrs⟩ := Submodule.mem_span_pair.mp ht_invT
    rw [← hrs]; exact hβ_e_T_mem x2 y2 r s
  exact h4_inv_t3 alg hd2 hβK V₀ hV₀_compl hV₀_dim e1 e2 t1 t2 e1' e2' t_nil t_inv x1 y1 x2 y2
    rfl rfl hdet_xy he1'_V0 he2'_V0 (hT₀_le ht_nilT) (hT₀_le ht_invT) h4_ind' ht_nilT ht_invT
    hT₀_basis_ni U hU_sup_top u_1.1 u_2.1
    (fun w hw => by
      obtain ⟨a, b, h⟩ := hu_12_span ⟨w, hw⟩
      exact ⟨a, b, congrArg Subtype.val h⟩)
    rfl hβ2_tnil_eq hβ_ni rfl hβ2i_mem h2eq0 (Φ.trans eU12)
    ((congrArg eU12 (hΦ_inv u_1)).trans heU12_1) ((congrArg eU12 (hΦ_inv u_2)).trans heU12_2)
    ((congrArg eU12 hNu1).trans (map_zero eU12)) ((congrArg eU12 hNu2).trans heU12_1) hup1 hup2

/-- Helper (`inv_t` branch, stage 1): some `t_inv ∈ T₀` has `Γ(t_inv)|_U` onto; this
forces `p = 2` and a nilpotent `N = Φ ∘ Γ(t_nil)|_U` with `t_nil ∈ T₀`. -/
private theorem h4_inv_t {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W)
    (hd2 : ∀ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 → 2 ≤ alg.funcRank χ)
    (hβK : ∀ v : V, ∀ k ∈ alg.actionKer, alg.β v k = 0)
    (V₀ : Submodule (ZMod p) V) (hV₀_compl : IsCompl V₀ alg.actionKer)
    (hV₀_dim : Module.finrank (ZMod p) V₀ = 4) (e1 e2 t1 t2 : V)
    (ht1V : t1 ∈ V₀) (ht2V : t2 ∈ V₀) (hβt12 : alg.β t1 t2 = 0)
    (hU_sup_top : Submodule.span (ZMod p)
        ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W) ⊔
      Submodule.span (ZMod p) ({alg.β e1 e2} : Set W) = ⊤)
    (x1 y1 x2 y2 : ZMod p) (he1'_V0 : x1 • e1 + y1 • e2 ∈ V₀)
    (he2'_V0 : x2 • e1 + y2 • e2 ∈ V₀)
    (h4_ind' : ∀ a b c d : ZMod p,
      a • (x1 • e1 + y1 • e2) + b • (x2 • e1 + y2 • e2) + c • t1 + d • t2 = 0 →
        a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)
    (hU_dim : Module.finrank (ZMod p)
      (Submodule.span (ZMod p) ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W)) = 2)
    (hdet_xy : x1 * y2 - x2 * y1 ≠ 0)
    (hB1_surj : ∀ w ∈ Submodule.span (ZMod p)
        ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W),
      ∃ c1 c2 : ZMod p, alg.β (x1 • e1 + y1 • e2) (c1 • t1 + c2 • t2) = w)
    (hB2_surj : ∀ w ∈ Submodule.span (ZMod p)
        ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W),
      ∃ c1 c2 : ZMod p, alg.β (x2 • e1 + y2 • e2) (c1 • t1 + c2 • t2) = w)
    (hdet_u1 : ∀ c1 c2 : ZMod p, ¬ Function.Surjective
      (fun w : ↥(Submodule.span (ZMod p)
          ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W)) =>
        alg.Γ (x1 • e1 + y1 • e2 + c1 • t1 + c2 • t2) w.1))
    (hdet_u2 : ∀ c1 c2 : ZMod p, ¬ Function.Surjective
      (fun w : ↥(Submodule.span (ZMod p)
          ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W)) =>
        alg.Γ (x2 • e1 + y2 • e2 + c1 • t1 + c2 • t2) w.1))
    (hT₀_dim : Module.finrank (ZMod p) (Submodule.span (ZMod p) ({t1, t2} : Set V)) = 2)
    (hT_sing : ¬ ∀ t ∈ Submodule.span (ZMod p) ({t1, t2} : Set V),
      ¬ Function.Surjective (fun w : ↥(Submodule.span (ZMod p)
          ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W)) =>
        alg.Γ t w.1)) :
    PartialSplit alg 1 := by
  classical
  let T₀ : Submodule (ZMod p) V := Submodule.span (ZMod p) ({t1, t2} : Set V)
  let U : Submodule (ZMod p) W :=
    Submodule.span (ZMod p) ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W)
  let e1' : V := x1 • e1 + y1 • e2
  let e2' : V := x2 • e1 + y2 • e2
  replace he1'_V0 : e1' ∈ V₀ := he1'_V0
  replace he2'_V0 : e2' ∈ V₀ := he2'_V0
  replace h4_ind' : ∀ a b c d : ZMod p,
      a • e1' + b • e2' + c • t1 + d • t2 = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := h4_ind'
  replace hU_dim : Module.finrank (ZMod p) U = 2 := hU_dim
  replace hdet_u1 : ∀ c1 c2 : ZMod p,
      ¬ Function.Surjective (fun w : U => alg.Γ (e1' + c1 • t1 + c2 • t2) w.1) := hdet_u1
  replace hdet_u2 : ∀ c1 c2 : ZMod p,
      ¬ Function.Surjective (fun w : U => alg.Γ (e2' + c1 • t1 + c2 • t2) w.1) := hdet_u2
  let bU := (Module.finBasis (ZMod p) U).reindex (finCongr hU_dim)
  replace hT₀_dim : Module.finrank (ZMod p) T₀ = 2 := hT₀_dim
  replace hT_sing : ¬ ∀ t ∈ T₀, ¬ Function.Surjective (fun w : U => alg.Γ t w.1) := hT_sing
  -- For odd `p ≥ 3`, this is impossible because `det(A + a I) = a^2 + tr(A) a + det(A)`
  -- cannot vanish at `a = 0, 1, -1`! For `p = 2`, we apply our `T₀' = span(e3, t1_nil)` argument!
  push Not at hT_sing
  obtain ⟨t_inv, ht_invT, ht_inv_surj⟩ := hT_sing
  have hD_dim : Module.finrank (ZMod p) (ZMod p × ZMod p) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  let Γ_inv_lin : U →ₗ[ZMod p] (ZMod p × ZMod p) := (alg.Γ t_inv).comp U.subtype
  have hΓ_inv_bij : Function.Bijective Γ_inv_lin :=
    ⟨LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [hU_dim, hD_dim]) |>.mpr ht_inv_surj, ht_inv_surj⟩
  let Φ : (ZMod p × ZMod p) ≃ₗ[ZMod p] U :=
    (LinearEquiv.ofBijective Γ_inv_lin hΓ_inv_bij).symm
  have hΦ_inv : ∀ u : U, Φ (alg.Γ t_inv u.1) = u := fun u =>
    (LinearEquiv.ofBijective Γ_inv_lin hΓ_inv_bij).symm_apply_apply u
  -- For any `v`, `M_U v : U →ₗ U` is `Φ ∘ Γ(v)|_U`, and `M_U (e_i' + t)` is singular for all `t ∈
  -- T₀`.
  let MU : V →ₗ[ZMod p] (U →ₗ[ZMod p] U) :=
    { toFun := fun v => Φ.toLinearMap.comp ((alg.Γ v).comp U.subtype)
      map_add' := fun _ _ => LinearMap.ext fun _ => by simp
      map_smul' := fun _ _ => LinearMap.ext fun _ => by simp }
  have hMU_tinv : MU t_inv = LinearMap.id := LinearMap.ext fun u => hΦ_inv u
  have hMU_sing : ∀ (e_i : V)
      (hdet_ui : ∀ c1 c2 : ZMod p,
        ¬ Function.Surjective (fun w : U => alg.Γ (e_i + c1 • t1 + c2 • t2) w.1))
      (t : V), t ∈ T₀ → ¬ Function.Surjective (MU (e_i + t)) := by
    intro e_i hdet_ui t ht hsu
    obtain ⟨c1, c2, rfl⟩ := Submodule.mem_span_pair.mp ht
    apply hdet_ui c1 c2
    intro d
    obtain ⟨u, hu⟩ := hsu (Φ d)
    exact ⟨u, Φ.injective (by simpa [MU, add_assoc] using hu)⟩
  -- Express `det` and `tr` of `A : U →ₗ U` in basis `bU`!
  let matA : (U →ₗ[ZMod p] U) → Fin 2 → Fin 2 → ZMod p :=
    fun A i j => bU.repr (A (bU j)) i
  let det2 : (U →ₗ[ZMod p] U) → ZMod p :=
    fun A => matA A 0 0 * matA A 1 1 - matA A 0 1 * matA A 1 0
  let tr2 : (U →ₗ[ZMod p] U) → ZMod p := fun A => matA A 0 0 + matA A 1 1
  have hdet2_zero_of_not_surj : ∀ A : U →ₗ[ZMod p] U,
      ¬ Function.Surjective A → det2 A = 0 := by
    intro A hns
    by_contra hdet
    apply hns; intro y
    let r0 := bU.repr y 0; let r1 := bU.repr y 1
    let x0 := (matA A 1 1 * r0 - matA A 0 1 * r1) * (det2 A)⁻¹
    let x1 := (-matA A 1 0 * r0 + matA A 0 0 * r1) * (det2 A)⁻¹
    refine ⟨x0 • bU 0 + x1 • bU 1, bU.repr.injective (Finsupp.ext fun i => ?_)⟩
    have hA : bU.repr (A (x0 • bU 0 + x1 • bU 1)) i =
        x0 * matA A i 0 + x1 * matA A i 1 := by
      rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
      simp [matA]
    rw [hA]
    fin_cases i
    · dsimp only [x0, x1]
      calc (matA A 1 1 * r0 - matA A 0 1 * r1) * (det2 A)⁻¹ * matA A 0 0 +
            (-matA A 1 0 * r0 + matA A 0 0 * r1) * (det2 A)⁻¹ * matA A 0 1
          = r0 * (det2 A * (det2 A)⁻¹) := by dsimp only [det2]; ring
        _ = r0 := by rw [mul_inv_cancel₀ hdet, mul_one]
    · dsimp only [x0, x1]
      calc (matA A 1 1 * r0 - matA A 0 1 * r1) * (det2 A)⁻¹ * matA A 1 0 +
            (-matA A 1 0 * r0 + matA A 0 0 * r1) * (det2 A)⁻¹ * matA A 1 1
          = r1 * (det2 A * (det2 A)⁻¹) := by dsimp only [det2]; ring
        _ = r1 := by rw [mul_inv_cancel₀ hdet, mul_one]
  have hdet2_add_smul_id : ∀ (A : U →ₗ[ZMod p] U) (a : ZMod p),
      det2 (A + a • LinearMap.id) = det2 A + a * tr2 A + a ^ 2 := fun A a => by
    have h00 : matA (A + a • LinearMap.id) 0 0 = matA A 0 0 + a := by
      simp [matA, map_add, map_smul]
    have h11 : matA (A + a • LinearMap.id) 1 1 = matA A 1 1 + a := by
      simp [matA, map_add, map_smul]
    have h01 : matA (A + a • LinearMap.id) 0 1 = matA A 0 1 := by
      simp [matA, map_add, map_smul]
    have h10 : matA (A + a • LinearMap.id) 1 0 = matA A 1 0 := by
      simp [matA, map_add, map_smul]
    dsimp only [det2, tr2]
    rw [h00, h11, h01, h10]; ring
  -- Evaluate `det2(MU e1' + a • id) = 0` at `a = 0, 1, -1`!
  have hdet_A : ∀ a : ZMod p, det2 (MU e1' + a • LinearMap.id) = 0 := fun a => by
    have h := hdet2_zero_of_not_surj (MU (e1' + a • t_inv))
      (hMU_sing e1' hdet_u1 (a • t_inv) (T₀.smul_mem a ht_invT))
    rwa [map_add, map_smul, hMU_tinv] at h
  have h0_eq : det2 (MU e1') = 0 := by simpa using hdet_A 0
  have h1_eq : tr2 (MU e1') + 1 = 0 := by
    have h := hdet_A 1
    rw [hdet2_add_smul_id, h0_eq] at h; linear_combination h
  have hm1_eq : -tr2 (MU e1') + 1 = 0 := by
    have h := hdet_A (-1)
    rw [hdet2_add_smul_id, h0_eq] at h; linear_combination h
  have h2eq0 : (2 : ZMod p) = 0 := by linear_combination h1_eq + hm1_eq
  -- Therefore `p = 2`! Now execute our 10-line `T₀' = span(e3, t_nil)` proof!
  have hp2 : p = 2 := by
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2eq0)
    have hprime := (Fact.out : p.Prime)
    exact (Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hprime.ne_one
  -- Pick `t_other ∈ T₀` complementary to `t_inv` inside `T₀`.
  have ht_inv_ne : t_inv ≠ 0 := fun h0 => by
    have h := hΦ_inv (bU 0)
    rw [h0, map_zero, LinearMap.zero_apply, map_zero] at h
    exact bU.ne_zero 0 h.symm
  obtain ⟨t_oth_sub, ht_oth_compl⟩ :=
    Submodule.exists_isCompl (Submodule.span (ZMod p) ({⟨t_inv, ht_invT⟩} : Set T₀))
  have ht_oth_dim : Module.finrank (ZMod p) t_oth_sub = 1 := by
    have h1 := finrank_sup_eq_add_of_disjoint_h4 _ t_oth_sub ht_oth_compl.disjoint
    rw [ht_oth_compl.codisjoint.eq_top, finrank_top, hT₀_dim,
      finrank_span_singleton (show (⟨t_inv, ht_invT⟩ : T₀) ≠ 0 from
        fun h => ht_inv_ne (congrArg Subtype.val h))] at h1
    omega
  let bt_oth := (Module.finBasis (ZMod p) t_oth_sub).reindex (finCongr ht_oth_dim)
  let t_o : V := (bt_oth 0).1.1
  have ht_oT : t_o ∈ T₀ := (bt_oth 0).1.2
  have hT₀_basis_oi : ∀ a b : ZMod p, a • t_o + b • t_inv = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have h1 : (a • (bt_oth 0).1 : T₀) ∈
        Submodule.span (ZMod p) ({⟨t_inv, ht_invT⟩} : Set T₀) ⊓ t_oth_sub := by
      refine Submodule.mem_inf.mpr ⟨?_, t_oth_sub.smul_mem a (bt_oth 0).2⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨-b, Subtype.ext ?_⟩
      change (-b) • t_inv = a • t_o
      rw [neg_smul]; exact (eq_neg_of_add_eq_zero_left hab).symm
    rw [ht_oth_compl.disjoint.eq_bot] at h1
    have ha0 : a = 0 := by
      have h2 : a • (bt_oth 0).1 = 0 := (Submodule.mem_bot _).mp h1
      exact (smul_eq_zero.mp h2).resolve_right (fun hz => bt_oth.ne_zero 0 (Subtype.ext hz))
    rw [ha0, zero_smul, zero_add] at hab
    exact ⟨ha0, (smul_eq_zero.mp hab).resolve_right ht_inv_ne⟩
  -- `tr2(MU t_o) = 0`, because `det2(MU e1' + MU t_o) = det2(MU e1' + MU t_o + id) = 0`!
  have htr_A1 : tr2 (MU e1') = 1 := by linear_combination h1_eq - h2eq0
  have htr_Ato : tr2 (MU (e1' + t_o)) = 1 := by
    have h0 := hdet2_zero_of_not_surj (MU (e1' + t_o))
      (hMU_sing e1' hdet_u1 t_o ht_oT)
    have h1 := hdet2_zero_of_not_surj (MU (e1' + (t_o + t_inv)))
      (hMU_sing e1' hdet_u1 (t_o + t_inv) (T₀.add_mem ht_oT ht_invT))
    have h1' : MU (e1' + (t_o + t_inv)) = MU (e1' + t_o) + (1 : ZMod p) • LinearMap.id := by
      rw [← add_assoc, map_add, one_smul, hMU_tinv]
    rw [h1', hdet2_add_smul_id, h0] at h1
    linear_combination h1 - h2eq0
  have htr_add : ∀ X Y : U →ₗ[ZMod p] U, tr2 (X + Y) = tr2 X + tr2 Y := fun X Y => by
    dsimp only [tr2, matA]; simp [map_add]; ring
  have htr_to : tr2 (MU t_o) = 0 := by
    rw [map_add, htr_add, htr_A1] at htr_Ato; linear_combination htr_Ato
  -- Choose `t_nil ∈ {t_o, t_o + t_inv}` with `det2(MU t_nil) = 0` and `tr2(MU t_nil) = 0`!
  let t_nil : V := if det2 (MU t_o) = 0 then t_o else t_o + t_inv
  have ht_nilT : t_nil ∈ T₀ := by
    dsimp only [t_nil]; split_ifs
    · exact ht_oT
    · exact T₀.add_mem ht_oT ht_invT
  have hT₀_basis_ni : ∀ a b : ZMod p, a • t_nil + b • t_inv = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    dsimp only [t_nil] at hab; split_ifs at hab
    · exact hT₀_basis_oi a b hab
    · have h1 : a • t_o + (a + b) • t_inv = 0 := by
        rw [smul_add] at hab; rw [add_smul]; rw [← hab]; abel
      obtain ⟨ha, hab0⟩ := hT₀_basis_oi a (a + b) h1
      rw [ha, zero_add] at hab0; exact ⟨ha, hab0⟩
  have hT₀_span_ni : ∀ t ∈ T₀, ∃ a b : ZMod p, t = a • t_nil + b • t_inv := by
    have hsp : Submodule.span (ZMod p) ({t_nil, t_inv} : Set V) = T₀ := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rw [Submodule.span_le]; rintro x (rfl | rfl) <;> assumption
      · have hli : LinearIndependent (ZMod p) ![t_nil, t_inv] := by
          rw [Fintype.linearIndependent_iff]; intro q hq
          obtain ⟨a, b⟩ := hT₀_basis_ni (q 0) (q 1) (by simpa [Fin.sum_univ_two] using hq)
          intro i; fin_cases i <;> assumption
        have hsr : ({t_nil, t_inv} : Set V) = Set.range ![t_nil, t_inv] :=
          set_pair_eq_range t_nil t_inv
        rw [hsr, finrank_span_eq_card hli, Fintype.card_fin, hT₀_dim]
    intro t ht; rw [← hsp] at ht; obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp ht
    exact ⟨a, b, rfl⟩
  have htr_tnil : tr2 (MU t_nil) = 0 := by
    dsimp only [t_nil]; split_ifs
    · exact htr_to
    · rw [map_add, htr_add, htr_to, hMU_tinv, zero_add]
      dsimp only [tr2, matA]; simp; linear_combination h2eq0
  have hdet_tnil : det2 (MU t_nil) = 0 := by
    dsimp only [t_nil]; split_ifs with h0
    · exact h0
    · have hne1 : det2 (MU t_o) = 1 := by
        have h := (ZMod.val_lt (det2 (MU t_o)))
        have hv : (det2 (MU t_o)).val = 1 := by
          have hne0 : (det2 (MU t_o)).val ≠ 0 := fun hz =>
            h0 (by rw [← ZMod.natCast_zmod_val (det2 (MU t_o)), hz, Nat.cast_zero])
          omega
        rw [← ZMod.natCast_zmod_val (det2 (MU t_o)), hv, Nat.cast_one]
      rw [map_add, hMU_tinv]
      have h := hdet2_add_smul_id (MU t_o) 1
      rw [one_smul, hne1, htr_to] at h
      rw [h]; linear_combination h2eq0
  have hN_sq : ∀ u : U, MU t_nil (MU t_nil u) = 0 :=
    h4_nilp2 bU (MU t_nil) htr_tnil hdet_tnil
  exact h4_inv_t2 alg hd2 hβK V₀ hV₀_compl hV₀_dim e1 e2 t1 t2 ht1V ht2V hβt12 hU_sup_top
    x1 y1 x2 y2 he1'_V0 he2'_V0 h4_ind' hU_dim hdet_xy hB1_surj hB2_surj hdet_u1
    hdet_u2 t_inv ht_invT Φ hΦ_inv h2eq0 hp2 t_nil ht_nilT hT₀_basis_ni hT₀_span_ni hN_sq

/-- Helper: two independent onto directions `e₁' = x₁ e₁ + y₁ e₂`, `e₂' = x₂ e₁ + y₂ e₂`. -/
private theorem h4_two_e {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W)
    (hd2 : ∀ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 → 2 ≤ alg.funcRank χ)
    (hβK : ∀ v : V, ∀ k ∈ alg.actionKer, alg.β v k = 0)
    (V₀ : Submodule (ZMod p) V) (hV₀_compl : IsCompl V₀ alg.actionKer)
    (hV₀_dim : Module.finrank (ZMod p) V₀ = 4) (e1 e2 t1 t2 : V)
    (he1V : e1 ∈ V₀) (he2V : e2 ∈ V₀) (ht1V : t1 ∈ V₀) (ht2V : t2 ∈ V₀)
    (hβt12 : alg.β t1 t2 = 0)
    (h4_ind : ∀ a b c d : ZMod p,
      a • e1 + b • e2 + c • t1 + d • t2 = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)
    (hT₀_dim : Module.finrank (ZMod p) (Submodule.span (ZMod p) ({t1, t2} : Set V)) = 2)
    (hU_dim : Module.finrank (ZMod p)
      (Submodule.span (ZMod p) ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W)) = 2)
    (hU_sup_top : Submodule.span (ZMod p)
        ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W) ⊔
      Submodule.span (ZMod p) ({alg.β e1 e2} : Set W) = ⊤)
    (x1 y1 x2 y2 : ZMod p) (hdet_xy : x1 * y2 - x2 * y1 ≠ 0)
    (hB1_surj : ∀ w ∈ Submodule.span (ZMod p)
        ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W),
      ∃ c1 c2 : ZMod p, alg.β (x1 • e1 + y1 • e2) (c1 • t1 + c2 • t2) = w)
    (hB2_surj : ∀ w ∈ Submodule.span (ZMod p)
        ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W),
      ∃ c1 c2 : ZMod p, alg.β (x2 • e1 + y2 • e2) (c1 • t1 + c2 • t2) = w) :
    PartialSplit alg 1 := by
  classical
  let U : Submodule (ZMod p) W :=
    Submodule.span (ZMod p) ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W)
  let T₀ : Submodule (ZMod p) V := Submodule.span (ZMod p) ({t1, t2} : Set V)
  let e1' : V := x1 • e1 + y1 • e2
  let e2' : V := x2 • e1 + y2 • e2
  have he1'_V0 : e1' ∈ V₀ := V₀.add_mem (V₀.smul_mem _ he1V) (V₀.smul_mem _ he2V)
  have he2'_V0 : e2' ∈ V₀ := V₀.add_mem (V₀.smul_mem _ he1V) (V₀.smul_mem _ he2V)
  have h4_ind' : ∀ a b c d : ZMod p,
      a • e1' + b • e2' + c • t1 + d • t2 = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
    intro a b c d h
    have h1 : (a * x1 + b * x2) • e1 + (a * y1 + b * y2) • e2 + c • t1 + d • t2 = 0 := by
      dsimp only [e1', e2'] at h
      calc (a * x1 + b * x2) • e1 + (a * y1 + b * y2) • e2 + c • t1 + d • t2
          = a • (x1 • e1 + y1 • e2) + b • (x2 • e1 + y2 • e2) + c • t1 + d • t2 := by
              simp only [smul_add, smul_smul, add_smul]; abel
        _ = 0 := h
    obtain ⟨hx, hy, hc, hd⟩ := h4_ind _ _ _ _ h1
    have ha : a = 0 := by
      have h2 : (x1 * y2 - x2 * y1) * a = 0 := by linear_combination y2 * hx - x2 * hy
      exact (mul_eq_zero.mp h2).resolve_left hdet_xy
    have hb : b = 0 := by
      have h2 : (x1 * y2 - x2 * y1) * b = 0 := by linear_combination x1 * hy - y1 * hx
      exact (mul_eq_zero.mp h2).resolve_left hdet_xy
    exact ⟨ha, hb, hc, hd⟩
  by_cases hdet_u1 : ∃ c1 c2 : ZMod p,
      Function.Surjective (fun w : U => alg.Γ (e1' + c1 • t1 + c2 • t2) w.1)
  · obtain ⟨c1, c2, hsu⟩ := hdet_u1
    exact h4_close_det_u alg hβK V₀ hV₀_compl hV₀_dim e1' e2' t1 t2 he1'_V0 he2'_V0 ht1V ht2V
      hβt12 h4_ind' U hB1_surj c1 c2 hsu
  by_cases hdet_u2 : ∃ c1 c2 : ZMod p,
      Function.Surjective (fun w : U => alg.Γ (e2' + c1 • t1 + c2 • t2) w.1)
  · obtain ⟨c1, c2, hsu⟩ := hdet_u2
    exact h4_close_det_u alg hβK V₀ hV₀_compl hV₀_dim e2' e1' t1 t2 he2'_V0 he1'_V0 ht1V ht2V
      hβt12 (fun a b c d h => by
        obtain ⟨hb, ha, hc, hd⟩ := h4_ind' b a c d (by
          rw [show b • e1' + a • e2' + c • t1 + d • t2 =
            a • e2' + b • e1' + c • t1 + d • t2 by abel]
          exact h)
        exact ⟨ha, hb, hc, hd⟩) U hB2_surj c1 c2 hsu
  have hdet_u1' : ∀ c1 c2 : ZMod p,
      ¬ Function.Surjective (fun w : U => alg.Γ (e1' + c1 • t1 + c2 • t2) w.1) :=
    fun c1 c2 h => hdet_u1 ⟨c1, c2, h⟩
  have hdet_u2' : ∀ c1 c2 : ZMod p,
      ¬ Function.Surjective (fun w : U => alg.Γ (e2' + c1 • t1 + c2 • t2) w.1) :=
    fun c1 c2 h => hdet_u2 ⟨c1, c2, h⟩
  by_cases hT_sing : ∀ t ∈ T₀, ¬ Function.Surjective (fun w : U => alg.Γ t w.1)
  · exact h4_W3 alg hβK V₀ hV₀_compl hV₀_dim e1 e2 t1 t2 ht1V ht2V hβt12 x1 y1 x2 y2
      he1'_V0 he2'_V0 h4_ind' hU_dim hdet_u1' hdet_u2' hT_sing
  · exact h4_inv_t alg hd2 hβK V₀ hV₀_compl hV₀_dim e1 e2 t1 t2 ht1V ht2V hβt12 hU_sup_top
      x1 y1 x2 y2 he1'_V0 he2'_V0 h4_ind' hU_dim hdet_xy hB1_surj hB2_surj
      hdet_u1' hdet_u2' hT₀_dim hT_sing

/-- Helper (subcase 2): `β(e₁, e₂) ∉ U`, so `dim U = 2`. -/
private theorem h4_beta12_not_in_U {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W) (hW : Module.finrank (ZMod p) W = 3)
    (hd2 : ∀ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 → 2 ≤ alg.funcRank χ)
    (hβK : ∀ v : V, ∀ k ∈ alg.actionKer, alg.β v k = 0)
    (V₀ : Submodule (ZMod p) V) (hV₀_compl : IsCompl V₀ alg.actionKer)
    (hV₀_dim : Module.finrank (ZMod p) V₀ = 4) (e1 e2 t1 t2 : V)
    (he1V : e1 ∈ V₀) (he2V : e2 ∈ V₀) (ht1V : t1 ∈ V₀) (ht2V : t2 ∈ V₀)
    (hβt12 : alg.β t1 t2 = 0)
    (h4_ind : ∀ a b c d : ZMod p,
      a • e1 + b • e2 + c • t1 + d • t2 = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)
    (h12_mem : alg.β e1 e2 ∉ Submodule.span (ZMod p)
        ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W)) :
    PartialSplit alg 1 := by
  classical
  let U : Submodule (ZMod p) W :=
    Submodule.span (ZMod p) ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W)
  replace h12_mem : alg.β e1 e2 ∉ U := h12_mem
  have hβV0_span := h4_βV0_span alg hβK V₀ hV₀_compl
  have hV₀_span4 := h4_span4 V₀ hV₀_dim e1 e2 t1 t2 he1V he2V ht1V ht2V h4_ind
  have hU_sup_top : U ⊔ Submodule.span (ZMod p) ({alg.β e1 e2} : Set W) = ⊤ :=
    h4_U_sup_top alg V₀ e1 e2 t1 t2 hβt12 hβV0_span hV₀_span4
  have hU_dim : Module.finrank (ZMod p) U = 2 := by
    have hdisj : Disjoint U (Submodule.span (ZMod p) ({alg.β e1 e2} : Set W)) := by
      rw [Submodule.disjoint_def]; intro w hwU hwS
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hwS
      by_cases hc : c = 0
      · rw [hc, zero_smul]
      · exfalso; apply h12_mem
        have h1 := U.smul_mem c⁻¹ hwU
        rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h1
    have h1 := finrank_sup_eq_add_of_disjoint_h4 U
      (Submodule.span (ZMod p) ({alg.β e1 e2} : Set W)) hdisj
    have hne : alg.β e1 e2 ≠ 0 := fun hz => h12_mem (hz ▸ U.zero_mem)
    rw [hU_sup_top, finrank_top, hW, finrank_span_singleton hne] at h1
    omega
  have hT₀_dim : Module.finrank (ZMod p) (Submodule.span (ZMod p) ({t1, t2} : Set V)) = 2 :=
    h4_T₀_dim t1 t2 fun c d h => by
      obtain ⟨_, _, hc, hd⟩ := h4_ind 0 0 c d (by simpa using h)
      exact ⟨hc, hd⟩
  have hno_shared_t := h4_no_shared_t alg V₀ hV₀_compl e1 e2 t1 t2 ht1V ht2V hβt12 h4_ind
    hβV0_span hV₀_span4
  obtain ⟨x0, y0, hB0⟩ := h4_not_all_singular alg e1 e2 t1 t2 hT₀_dim hU_dim hno_shared_t
  by_cases htwo_e : ∃ x1 y1 x2 y2 : ZMod p, x1 * y2 - x2 * y1 ≠ 0 ∧
      (∀ w ∈ U, ∃ c1 c2 : ZMod p, alg.β (x1 • e1 + y1 • e2) (c1 • t1 + c2 • t2) = w) ∧
      (∀ w ∈ U, ∃ c1 c2 : ZMod p, alg.β (x2 • e1 + y2 • e2) (c1 • t1 + c2 • t2) = w)
  · obtain ⟨x1, y1, x2, y2, hdet_xy, hB1, hB2⟩ := htwo_e
    exact h4_two_e alg hd2 hβK V₀ hV₀_compl hV₀_dim e1 e2 t1 t2 he1V he2V ht1V ht2V hβt12
      h4_ind hT₀_dim hU_dim hU_sup_top x1 y1 x2 y2 hdet_xy hB1 hB2
  · exact h4_single_nonroot alg hβK V₀ hV₀_compl hV₀_dim e1 e2 t1 t2 he1V he2V ht1V ht2V
      h4_ind hU_dim hno_shared_t x0 y0 hB0
      (fun x1 y1 x2 y2 h1 h2 h3 => htwo_e ⟨x1, y1, x2, y2, h1, h2, h3⟩)

/-- Core Step 1 (`β(V, K) = 0`, `h = 4`, `dim W = 3`, `min d(χ) ≥ 2`) for **ALL primes `p ≥ 2`**,
orbit-free and purely algebraic! -/
theorem partialSplit_h4_zeroK {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W) (hW : Module.finrank (ZMod p) W = 3)
    (hh4 : alg.conjRank = 4)
    (hd2 : ∀ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 → 2 ≤ alg.funcRank χ)
    (hβK : ∀ v : V, ∀ k ∈ alg.actionKer, alg.β v k = 0) :
    PartialSplit alg 1 := by
  classical
  obtain ⟨V₀, e1, e2, t1, t2, hV₀_compl, hV₀_dim, he1V, he2V, ht1V, ht2V, hβt12, h4_ind⟩ :=
    h4_setup alg hW hh4
  by_cases h12_mem : alg.β e1 e2 ∈
      Submodule.span (ZMod p) ({alg.β e1 t1, alg.β e1 t2, alg.β e2 t1, alg.β e2 t2} : Set W)
  · exact h4_beta12_in_U alg hβK V₀ hV₀_compl hV₀_dim e1 e2 t1 t2 he1V he2V ht1V ht2V
      hβt12 h4_ind h12_mem
  · exact h4_beta12_not_in_U alg hW hd2 hβK V₀ hV₀_compl hV₀_dim e1 e2 t1 t2 he1V he2V
      ht1V ht2V hβt12 h4_ind h12_mem

end Step1ZeroK

end AmitClass3Rank2
