/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.IntermContractionCore
import AmitClass3Rank2.IntermContractionSocle
import AmitClass3Rank2.IntermContractionCases1
import AmitClass3Rank2.IntermContractionCases2
import AmitClass3Rank2.IntermContractionCases3

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.GroupTheory.PGroup
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Branch 3, §27.2 (Part 2b): Master `a < N - 1` Regular/Singular Box Analysis

Internal helper module for `AmitClass3Rank2.IntermContraction`, combining the regular (`j₀ ≥ 1`)
and singular (`j₀ = 0`) branches into `corank_box_analysis_of_a_lt`.
-/

namespace AmitClass3Rank2

open scoped BigOperators
open MvPolynomial Multiplicative

section RegularAndSingular

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- **Master `a < N - 1` analysis on a symplectic-adapted `ContractionCover` (Lemmas 4.5–6.4):**
Proves BOTH:
1. The universal corank-1 box bound `(p ^ 2 - 1) * |ℬ| ≤ p ^ (d + 7) * |F| * #{evalBox = 1}`;
2. The §27.3 no-decomposable dichotomy: EITHER
   `(p + 1) * |ℬ| ≤ p ^ (d + 6) * |F| * #{evalBox = 1}`, OR
   `deltaI = 2 ∧ a = 0 ∧ ∃ aL ∈ S` outside `R_S` such that every box-zero with `M₀`-slots
   in `span(aL) + R_S` has all `M₀`-slots in `R_S`! -/
public theorem corank_box_analysis_of_a_lt [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} (hq : 2 * q ≤ mW) (hq_pos : 0 < q) (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i)
    {y : G} {S : Submodule (ZMod p) (Lspace p G r)}
    (hS : IsCompl (ZMod p ∙ lspaceMk p r (QuotientGroup.mk' (commutator G) y)) S)
    (cov : ContractionCover p r y S)
    (lam1 : YRow cov mW (by omega))
    {N : ℕ} (hN2 : 2 ≤ N) (hNM : N ≤ cov.M)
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
    (hlamC_ker : ∀ z, lamC (betaPlus p h3 r
      (lspaceMk p r (QuotientGroup.mk' (commutator G) y)) z) = 0)
    (hlamC_S : ∃ u ∈ S, ∃ v ∈ S, lamC (betaPlus p h3 r u v) ≠ 0)
    (hlamC_F : letI := ESubCommGroup p h3 r
      ∀ z : ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) (QuotientGroup.mk' (commutator G) y),
        ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (toAdd (eF z).1) =
          lamC (EspaceToPspace p h3 r
            ((espaceEquivContrFModP h3 eD hr hpr1_n (f ⟨0, hq_pos⟩)
              (QuotientGroup.mk' (commutator G) y)).symm (ModPVec.mk p z))))
    (hδ2_kill : deltaI p h3 r = 2 → ∀ d : DInE p h3 r,
      (eF (contrMk h3 eD hr hpr1_n (f ⟨0, hq_pos⟩)
        (QuotientGroup.mk' (commutator G) y) d.1)).1 = 1)
    {rS : ℕ} (hrS2 : 2 ≤ rS) (hrS_le : rS ≤ sI p G r - 1)
    (h01 : lamC (betaPlus p h3 r (cov.bS ⟨0, by omega⟩).1 (cov.bS ⟨1, by omega⟩).1) = 1)
    (hrad : ∀ k : Fin (sI p G r - 1), rS ≤ k.val →
      ∀ w ∈ S, lamC (betaPlus p h3 r (cov.bS k).1 w) = 0)
    (hnondeg : ∀ c : Fin rS → ZMod p,
      (∀ w ∈ S, lamC (betaPlus p h3 r
        (∑ k : Fin rS, c k • (cov.bS ⟨k.val, by omega⟩ : S)).1 w) = 0) → c = 0)
    {a : ℕ} (ha_lt : a + 1 < N)
    (hf_dvd : ∀ k : Fin q, 0 < k.val → ((p ^ a : ℕ) : ℤ) ∣ f k)
    (hM₀_ne : ((Finset.univ : Finset (Fin q)).filter fun k : Fin q =>
      0 < k.val ∧ ¬ (p : ℤ) ∣ (f k / ((p ^ a : ℕ) : ℤ))).Nonempty) :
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
     (deltaI p h3 r = 2 ∧ a = 0 ∧
      ∃ aL ∈ S, (∃ bL ∈ S, lamC (betaPlus p h3 r aL bL) ≠ 0) ∧
        ∀ b : BoxDomain cov mW (by omega),
          evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1 →
          (∀ k : Fin q, ∀ hk : 0 < k.val, ¬ (p : ℤ) ∣ f k →
            (∃ c : ZMod p, ∀ w ∈ S, lamC (betaPlus p h3 r
              (boxSlotS cov (by omega) b ⟨⟨2 * k.val, by omega⟩, by
                intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ - c • aL) w) = 0) ∧
            (∃ c : ZMod p, ∀ w ∈ S, lamC (betaPlus p h3 r
              (boxSlotS cov (by omega) b ⟨⟨2 * k.val + 1, by omega⟩, by
                intro h; have := congrArg Fin.val h; dsimp at this; omega⟩ -
                c • aL) w) = 0)) →
          ∀ k : Fin q, ∀ hk : 0 < k.val, ¬ (p : ℤ) ∣ f k →
            (∀ w ∈ S, lamC (betaPlus p h3 r
              (boxSlotS cov (by omega) b ⟨⟨2 * k.val, by omega⟩, by
                intro h; have := congrArg Fin.val h; dsimp at this; omega⟩) w) = 0) ∧
            (∀ w ∈ S, lamC (betaPlus p h3 r
              (boxSlotS cov (by omega) b ⟨⟨2 * k.val + 1, by omega⟩, by
                intro h; have := congrArg Fin.val h; dsimp at this; omega⟩) w) = 0))) := by
  classical
  let := commutatorQuotientCommGroup G
  let := ESubCommGroup p h3 r
  have hm : 0 < mW := by omega
  let l := N - a
  have hl2 : 2 ≤ l := by omega
  have hal : a + l = N := by omega
  let yV := QuotientGroup.mk' (commutator G) y
  let F := ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
  let πC : F →* Multiplicative (ZMod (p ^ N)) := (MonoidHom.fst _ _).comp eF.toMonoidHom
  obtain ⟨eΩ⟩ := exists_omega_mulEquiv (p := p) (G := G) r
  obtain ⟨soc, hsoc_deg, hsoc_eq⟩ :=
    exists_socle_part h3 eD hr hq hq_pos W hpr1_n f hdiv cov eΩ lam1 hN2 πC hδ2_kill
  obtain ⟨g, Qfun, hg_def, hmul_g, hg1, hQ_deg, hQ0, hg_cast_p⟩ :=
    exists_corank_Q_and_g h3 eD hr hq hq_pos W hpr1_n f hdiv cov eΩ lam1 hal hl2 πC lamC
      hlamC_ker hlamC_F hrS_le hrad hf_dvd soc hsoc_eq
  obtain ⟨PSig, hPSig_deg, hPSig_0, hPSig_Q0, hzero_in_Sig, hSig_eval_iff⟩ :=
    exists_corank_PSig h3 eD hr hq hq_pos W hpr1_n f hdiv cov eΩ lam1 hal hl2 eF hF₀_pow
      lamC hlamC_S hlamC_F g hmul_g Qfun hQ_deg hQ0 hg_cast_p
  let fk' : Fin q → ℤ := fun k => f k / ((p ^ a : ℕ) : ℤ)
  let M₀ : Finset (Fin q) :=
    Finset.univ.filter fun k : Fin q => 0 < k.val ∧ ¬ (p : ℤ) ∣ fk' k
  let U := M₀ → Fin 2 → Fin rS → ZMod p
  let DQ : (Fin (boxDim cov mW) → ZMod p) →ₗ[ZMod p] U :=
    { toFun := fun x k side j => x (boxIdxEquiv cov hm (Sum.inr
        (⟨⟨2 * k.1.val + side.val, by have := (Finset.mem_filter.mp k.2).2.1; omega⟩, by
          have := (Finset.mem_filter.mp k.2).2.1
          intro h; have := congrArg Fin.val h; dsimp at this; omega⟩,
         Sum.inl ⟨j.val, by omega⟩)))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let U₀ : Submodule (ZMod p) U :=
    Submodule.span (ZMod p) {u : U | ∃ x, eval x PSig ≠ 0 ∧ DQ x = u}
  let j₀ := Module.finrank (ZMod p) U₀
  have hsum_fib :=
    corank_box_sum_fib h3 eD hr hq hq_pos W hpr1_n f cov eΩ lam1 g PSig hSig_eval_iff
  have hα_of_j0_le_one := fun (_ : deltaI p h3 r = 2) (ha0 : a = 0) (hj01 : j₀ ≤ 1) =>
    corank_box_alpha_of_j0_le_one h3 eD hr hq hq_pos W hpr1_n f cov eΩ lam1 lamC hrS2 hrS_le
      hrad hnondeg fk' (fun k => by simp [fk', ha0]) PSig hzero_in_Sig DQ
      (fun _ _ _ _ => rfl) hj01
  by_cases hj0 : 1 ≤ j₀
  · exact corank_box_regular_branch h3 eD hr hq hq_pos W hpr1_n f cov eΩ lam1 hal hl2
      hF_card g PSig hPSig_deg DQ hj0
      (fun x hxP hxQ => corank_box_regular_fib_pt h3 eD hr hq hq_pos W hpr1_n f cov eΩ lam1
        hal hl2 hNM πC lamC hlamC_ker hlamC_F hrS_le hrad hnondeg fk' soc g hg_def Qfun
        hg_cast_p (fun k hk => (Finset.mem_filter.mp hk).2) DQ (fun _ _ _ _ => rfl) x
        (hPSig_Q0 x hxP) hxQ)
      hsum_fib hα_of_j0_le_one
  · push Not at hj0
    have hj0_eq : j₀ = 0 := by omega
    have hDQ_zero_on_Sig : ∀ x : Fin (boxDim cov mW) → ZMod p, eval x PSig ≠ 0 → DQ x = 0 :=
      fun x hx => by
        have hbot : U₀ = ⊥ := (Submodule.finrank_eq_zero (R := ZMod p) (S := U₀)).mp hj0_eq
        have hmem : DQ x ∈ U₀ := Submodule.subset_span ⟨x, hx, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem; exact hmem
    exact corank_box_singular_branch h3 eD hr hq hq_pos W hpr1_n f hS cov eΩ lam1 hal hl2 hNM
      hF_card πC lamC hlamC_ker hlamC_F hrS2 hrS_le h01 hrad fk' hM₀_ne soc hsoc_deg g
      hg_def hg1 PSig hPSig_deg hPSig_0
      (fun x hx k side j => congrFun (congrFun (congrFun (hDQ_zero_on_Sig x hx) k) side) j)
      hsum_fib (fun hδ2 ha0 => hα_of_j0_le_one hδ2 ha0 (by omega))

end RegularAndSingular

end AmitClass3Rank2
