/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.NoncyclicAbsorbH3Close
public import AmitClass3Rank2.NoncyclicAbsorbH4Close
public import AmitClass3Rank2.NoncyclicAbsorbN8
public import AmitClass3Rank2.NoncyclicWeffOne
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Corollary N17: the absorbable-pair branch for `D ≅ C_p × C_p`

For a finite class-`≤ 3` `p`-group with `D = [G', G] ≅ C_p × C_p` and a Smith-form word whose
exponent `W.n` absorbs every residual pair, `FibreBoundWF G h3 W` holds for every prime `p`.

1. `conjRank_le_six`, `conjRank_ne_zero`: `1 ≤ h ≤ 6` when `dim W = 3`.
2. `absorbAlg_density_of_finrank_three`: Eq. (R13.1) of the appendix with density `≥ p ^ (-5)` at
   `dim W = 3`, dispatching Theorem N8 (`h ∈ {1, 2, 5, 6}` or `min d(χ) ≤ 1`), `h = 3` and
   `h = 4`.
3. `fibreBoundWF_of_noncyclic_absorb`: Theorem N4 and Corollary N17, splitting on
   `w_eff ≤ 1`, `p ∤ W.n`, `w_eff = 2`, `mW ≥ 4`, and `(w_eff, mW) = (3, 3)`.
-/

public section

namespace AmitClass3Rank2

/-- `h = dim Γ(V) ≤ dim Hom(W, 𝔽_p²) = 6` when `dim W = 3`. -/
theorem conjRank_le_six {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W) (hW : Module.finrank (ZMod p) W = 3) :
    alg.conjRank ≤ 6 := by
  have : Module.Finite (ZMod p) W := Module.Finite.of_finite
  unfold AbsorbAlg.conjRank
  calc Module.finrank (ZMod p) (LinearMap.range alg.Γ)
      ≤ Module.finrank (ZMod p) (W →ₗ[ZMod p] (ZMod p × ZMod p)) := Submodule.finrank_le _
    _ = 6 := by
        rw [Module.finrank_linearMap, hW, Module.finrank_prod, Module.finrank_self]

/-- `h ≠ 0`: `Γ(V)(W)` spans `𝔽_p² ≠ 0`. -/
theorem conjRank_ne_zero {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (alg : AbsorbAlg p V W) : alg.conjRank ≠ 0 := by
  have : Module.Finite (ZMod p) W := Module.Finite.of_finite
  intro h0
  unfold AbsorbAlg.conjRank at h0
  have hΓ : alg.Γ = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h0)
  have hle : Submodule.span (ZMod p) {d : ZMod p × ZMod p | ∃ v w, alg.Γ v w = d} ≤ ⊥ :=
    Submodule.span_le.mpr fun d hd => by
      obtain ⟨v, w, rfl⟩ := hd
      simp only [hΓ, LinearMap.zero_apply, SetLike.mem_coe, Submodule.zero_mem]
  rw [alg.Γ_span] at hle
  have h10 := (Submodule.mem_bot (ZMod p)).mp
    (hle (Submodule.mem_top : ((1, 0) : ZMod p × ZMod p) ∈ ⊤))
  exact one_ne_zero (congrArg Prod.fst h10)

/-- Eq. (R13.1) of the appendix at `dim W = 3` (all `h`, all `p ≥ 2`, arbitrary `K`):
`|X × V^m| ≤ p ^ 5 * #{evalAbsorb = 0}`. -/
theorem absorbAlg_density_of_finrank_three {p : ℕ} [Fact p.Prime] {V W X : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    [AddCommGroup X] [Module (ZMod p) X] [Finite X]
    (alg : AbsorbAlg p V W) (hW : Module.finrank (ZMod p) W = 3)
    (α : X →ₗ[ZMod p] (ZMod p × ZMod p)) (ι : X →ₗ[ZMod p] W)
    {m : ℕ} (b : Fin m → ZMod p) (c : Fin m → Fin m → Fin m → ZMod p) :
    Nat.card (X × (Fin m → V)) ≤ p ^ 5 *
      Nat.card {xz : X × (Fin m → V) // evalAbsorb alg α ι b c xz.1 xz.2 = 0} := by
  by_cases hd1 : ∃ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 ∧ alg.funcRank χ ≤ 1
  · exact absorbAlg_density_of_N8 alg hW (Or.inr (Or.inr (Or.inr (Or.inr hd1)))) α ι b c
  have hd2 : ∀ χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p, χ ≠ 0 → 2 ≤ alg.funcRank χ := by
    intro χ hχ
    by_contra hlt
    exact hd1 ⟨χ, hχ, by omega⟩
  have h6 := conjRank_le_six alg hW
  have h0 := conjRank_ne_zero alg
  have hcase : alg.conjRank = 1 ∨ alg.conjRank = 2 ∨ alg.conjRank = 3 ∨
      alg.conjRank = 4 ∨ alg.conjRank = 5 ∨ alg.conjRank = 6 := by omega
  rcases hcase with h | h | h | h | h | h
  · exact absorbAlg_density_of_N8 alg hW (Or.inl h) α ι b c
  · exact absorbAlg_density_of_N8 alg hW (Or.inr (Or.inl h)) α ι b c
  · exact absorbAlg_density_of_conjRank_three alg hW h hd2 α ι b c
  · exact absorbAlg_density_of_conjRank_four alg hW h hd2 α ι b c
  · exact absorbAlg_density_of_N8 alg hW (Or.inr (Or.inr (Or.inl h))) α ι b c
  · exact absorbAlg_density_of_N8 alg hW (Or.inr (Or.inr (Or.inr (Or.inl h)))) α ι b c

/-- **Corollary N17 at one prime (Theorem N4 with Theorems N8, N12–N16):**
for a finite class-`≤ 3` `p`-group `G` (`p ≥ 2` arbitrary) with `D ≅ C_p × C_p` and a
Smith-form word `W` whose exponent `W.n` absorbs every residual pair,
`FibreBoundWF G h3 W` holds. -/
theorem fibreBoundWF_of_noncyclic_absorb {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {W : WordForm m}
    (hsmith : IsSmithForm W q hq diag)
    (habsorb : ∀ i j : Fin m, i < j →
      ∃ q : ℤ, ∀ a : commutator G, a ^ W.e i j = a ^ (W.n * q)) :
    FibreBoundWF G h3 W := by
  classical
  have hp : p.Prime := Fact.out
  by_cases hw1 : weff (p := p) h3 eD ≤ 1
  · exact fibreBoundWF_of_weff_le_one hP h3 eD hsmith hw1
  by_cases hn : (p : ℤ) ∣ W.n
  swap
  · exact fibreBoundWF_of_noncyclic_not_dvd_n h3 eD W habsorb hn
  let : CommGroup (commutator G ⧸ derivedThirdLayer G) := derivedThirdQuotCommGroup h3
  have hWP : IsPGroup p (commutator G ⧸ derivedThirdLayer G) :=
    (hP.to_subgroup _).to_quotient _
  obtain ⟨mW, hmW⟩ := IsPGroup.iff_card.mp (hWP.to_subgroup
    (zpowGroupHom W.n :
      (commutator G ⧸ derivedThirdLayer G) →* (commutator G ⧸ derivedThirdLayer G)).ker)
  have hle : weff (p := p) h3 eD ≤ mW := weff_le_log_card_ker_zpow hP h3 eD hn hmW
  refine fibreBoundWF_of_absorbAlg_density hP h3 eD W habsorb hn hmW ?_
  intro X _ _ _ α ι b c
  have : Finite (W1Space p h3 ⧸ weffSubspace (p := p) h3 eD) :=
    Finite.of_surjective _ (Submodule.mkQ_surjective _)
  have hfinW : Module.finrank (ZMod p) (W1Space p h3 ⧸ weffSubspace (p := p) h3 eD) =
      weff (p := p) h3 eD := rfl
  by_cases hw2 : weff (p := p) h3 eD = 2
  · exact (absorbAlg_density_of_finrank_two _ (hfinW.trans hw2) α ι b c).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos (by omega)))
  by_cases hm4 : 4 ≤ mW
  · exact (absorbAlg_density_pow_six _ α ι b c).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos (by omega)))
  have hw3 : weff (p := p) h3 eD = 3 := by omega
  have hm3 : mW = 3 := by omega
  rw [hm3]
  exact absorbAlg_density_of_finrank_three _ (hfinW.trans hw3) α ι b c

end AmitClass3Rank2
