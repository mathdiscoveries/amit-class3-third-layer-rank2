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
# Branch 3, §27.2 (Part 2b-ii): Singular Slice Set and Singular (`j₀ = 0`) Branch

Internal helper module for `AmitClass3Rank2.IntermContractionCases`.
-/

namespace AmitClass3Rank2

open scoped BigOperators
open MvPolynomial Multiplicative

section SingularBranch

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- Construct the singular slice subset `T ⊆ Σ` where `g mod p^2 = 0` on every fibre over `T`,
with `p ^ boxDim ≤ p ^ (D + dg) * T.card` and full `ω_C`-radical vanishing on `M₀`-slots. -/
private lemma exists_singular_slice_set [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} (hq : 2 * q ≤ mW) (hq_pos : 0 < q) (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ)
    {y : G} {S : Submodule (ZMod p) (Lspace p G r)}
    (hS : IsCompl (ZMod p ∙ lspaceMk p r (QuotientGroup.mk' (commutator G) y)) S)
    (cov : ContractionCover p r y S)
    (eΩ : OmegaSub p G r ≃* Multiplicative (Fin (sI p G r) → ZMod p))
    (lam1 : YRow cov mW (by omega))
    {N l : ℕ} (hl2 : 2 ≤ l) (hlN : l ≤ N)
    (πC : letI := ESubCommGroup p h3 r
      ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) (QuotientGroup.mk' (commutator G) y) →*
        Multiplicative (ZMod (p ^ N)))
    (lamC : Pspace p h3 r →ₗ[ZMod p] ZMod p)
    (hlamC_ker : ∀ z, lamC (betaPlus p h3 r
      (lspaceMk p r (QuotientGroup.mk' (commutator G) y)) z) = 0)
    (hlamC_F : letI := ESubCommGroup p h3 r
      ∀ z : ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) (QuotientGroup.mk' (commutator G) y),
        ZMod.castHom (dvd_pow_self p (n := N) (by omega)) (ZMod p) (toAdd (πC z)) =
          lamC (EspaceToPspace p h3 r
            ((espaceEquivContrFModP h3 eD hr hpr1_n (f ⟨0, hq_pos⟩)
              (QuotientGroup.mk' (commutator G) y)).symm (ModPVec.mk p z))))
    {rS : ℕ} (hrS_le : rS ≤ sI p G r - 1)
    (hrad : ∀ k : Fin (sI p G r - 1), rS ≤ k.val →
      ∀ w ∈ S, lamC (betaPlus p h3 r (cov.bS k).1 w) = 0)
    (fk' : Fin q → ℤ)
    (soc : (Fin (boxDim cov mW) → ZMod p) → ZMod p)
    (hsoc_deg : HasPolyDeg (if deltaI p h3 r = 2 then 1 else 3) soc)
    (g : BoxDomain cov mW (by omega) → ZMod (p ^ l))
    (hg_def : letI := ESubCommGroup p h3 r
      let yV := QuotientGroup.mk' (commutator G) y
      let cMk := contrMk h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
      ∀ b, g b =
        mulPow1Hom (p := p) (show 1 ≤ l by omega) (soc (toAdd (boxModP cov (by omega) eΩ b))) +
        ∑ k ∈ (Finset.univ : Finset (Fin q)).filter (fun k : Fin q => 0 < k.val),
          (fk' k : ZMod (p ^ l)) *
            ZMod.castHom (pow_dvd_pow p hlN) (ZMod (p ^ l))
              (toAdd (πC (cMk (pairPowE p h3 eD hr
                (withFirst (by omega) yV (boxToV cov (by omega) lam1 b) ⟨2 * k.val, by omega⟩)
                (withFirst (by omega) yV (boxToV cov (by omega) lam1 b)
                  ⟨2 * k.val + 1, by omega⟩))))))
    (hg1 : g 1 = 0)
    (PSig : MvPolynomial (Fin (boxDim cov mW)) (ZMod p))
    (hPSig_deg : PSig.totalDegree ≤ (tI p h3 r + dI p h3 r S + 3 * deltaI p h3 r) * (p - 1))
    (hPSig_0 : eval (0 : Fin (boxDim cov mW) → ZMod p) PSig ≠ 0)
    (hDQ_zero_on_Sig : ∀ x : Fin (boxDim cov mW) → ZMod p, eval x PSig ≠ 0 →
      ∀ (k : ↥(Finset.univ.filter fun k : Fin q => 0 < k.val ∧ ¬ (p : ℤ) ∣ fk' k))
        (side : Fin 2) (j : Fin rS),
        x (boxIdxEquiv cov (by omega) (Sum.inr
          (⟨⟨2 * k.1.val + side.val, by have := (Finset.mem_filter.mp k.2).2.1; omega⟩, by
            have := (Finset.mem_filter.mp k.2).2.1
            intro h; have := congrArg Fin.val h; dsimp at this; omega⟩,
           Sum.inl ⟨j.val, by omega⟩))) = 0) :
    let dg := if 3 ≤ l ∨ deltaI p h3 r = 2 then 2 else 3
    ∃ T : Finset (Fin (boxDim cov mW) → ZMod p),
      (∀ x ∈ T, eval x PSig ≠ 0) ∧
      (p ^ boxDim cov mW ≤ p ^ ((tI p h3 r + dI p h3 r S + 3 * deltaI p h3 r) + dg) * T.card) ∧
      (∀ x ∈ T, ∀ b : BoxDomain cov mW (by omega),
        boxModP cov (by omega) eΩ b = ofAdd x →
        ZMod.castHom (pow_dvd_pow p hl2) (ZMod (p ^ 2)) (g b) = 0) ∧
      (∀ x ∈ T, ∀ b : BoxDomain cov mW (by omega),
        boxModP cov (by omega) eΩ b = ofAdd x →
        ∀ (k : Fin q) (hk : 0 < k.val), ¬ (p : ℤ) ∣ fk' k →
          ∀ (side : Fin 2) (w : Lspace p G r),
            lamC (betaPlus p h3 r (lspaceMk p r (boxToV cov (by omega) lam1 b
              ⟨⟨2 * k.val + side.val, by omega⟩, by
                intro h; have := congrArg Fin.val h; dsimp at this; omega⟩)) w) = 0) := by
  classical
  let := ESubCommGroup p h3 r
  have hm : 0 < mW := by omega
  let M₀ : Finset (Fin q) :=
    Finset.univ.filter fun k : Fin q => 0 < k.val ∧ ¬ (p : ℤ) ∣ fk' k
  let slotIdx (k : Fin q) (hk : 0 < k.val) (side : Fin 2) (j : Fin rS) : Fin (boxDim cov mW) :=
    boxIdxEquiv cov hm (Sum.inr
      (⟨⟨2 * k.val + side.val, by omega⟩, by
        intro h; have := congrArg Fin.val h; dsimp at this; omega⟩,
       Sum.inl ⟨j.val, by omega⟩))
  let D := tI p h3 r + dI p h3 r S + 3 * deltaI p h3 r
  let isBad (idx : Fin (boxDim cov mW)) : Prop :=
    ∃ (k : M₀) (side : Fin 2) (j : Fin rS),
      idx = slotIdx k.1 (Finset.mem_filter.mp k.2).2.1 side j
  let c := Fintype.card {idx : Fin (boxDim cov mW) // isBad idx}
  let K' := Fintype.card {idx : Fin (boxDim cov mW) // ¬ isBad idx}
  let eSplit : Fin (c + K') ≃ Fin (boxDim cov mW) :=
    (finSumFinEquiv.symm.trans
      ((Fintype.equivFin {idx : Fin (boxDim cov mW) // isBad idx}).symm.sumCongr
        (Fintype.equivFin {idx : Fin (boxDim cov mW) // ¬ isBad idx}).symm)).trans
      (Equiv.sumCompl isBad)
  have hcK : c + K' = boxDim cov mW := by
    have h1 := Fintype.card_congr eSplit
    simpa [Fintype.card_fin] using h1
  have heSplit_bad : ∀ (i : Fin (c + K')), isBad (eSplit i) ↔ i.val < c := fun i => by
    dsimp only [eSplit, Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.sumCompl]
    cases h : finSumFinEquiv.symm i with
    | inl a' =>
      have hi : i = finSumFinEquiv (Sum.inl a') := by rw [← h, Equiv.apply_symm_apply]
      have hlt : i.val < c := by rw [hi]; simp [finSumFinEquiv]
      simp only [hlt, iff_true]
      exact ((Fintype.equivFin _).symm a').2
    | inr b' =>
      have hi : i = finSumFinEquiv (Sum.inr b') := by rw [← h, Equiv.apply_symm_apply]
      have hge : ¬ i.val < c := by rw [hi]; simp [finSumFinEquiv]
      simp only [hge, iff_false]
      exact ((Fintype.equivFin _).symm b').2
  let PSig' : MvPolynomial (Fin (c + K')) (ZMod p) := MvPolynomial.rename eSplit.symm PSig
  have hPSig'_deg : PSig'.totalDegree ≤ D * (p - 1) :=
    (MvPolynomial.totalDegree_rename_le _ _).trans hPSig_deg
  have hPSig'_ev : ∀ z : Fin (c + K') → ZMod p, eval z PSig' = eval (z ∘ eSplit.symm) PSig :=
    fun z => by dsimp only [PSig']; rw [MvPolynomial.eval_rename]
  have hPSig'_supp : ∀ (y1 : Fin c → ZMod p) (x' : Fin K' → ZMod p),
      y1 ≠ 0 → eval (Fin.append y1 x') PSig' = 0 := by
    intro y1 x' hy1
    by_contra hne
    rw [hPSig'_ev] at hne
    apply hy1; funext j
    let idx := eSplit (Fin.castAdd K' j)
    have hbad : isBad idx := (heSplit_bad (Fin.castAdd K' j)).mpr j.2
    obtain ⟨k, side, jS, hidx⟩ := hbad
    have hcoord : ((Fin.append y1 x') ∘ eSplit.symm) idx = 0 := by
      rw [hidx]; exact hDQ_zero_on_Sig _ hne k side jS
    have hval : ((Fin.append y1 x') ∘ eSplit.symm) idx = y1 j := by
      dsimp only [Function.comp_apply, idx]
      rw [eSplit.symm_apply_apply, Fin.append_left]
    exact hval.symm.trans hcoord
  have hPSig'_0 : eval (Fin.append (0 : Fin c → ZMod p) (0 : Fin K' → ZMod p)) PSig' ≠ 0 := by
    rw [hPSig'_ev]
    have hcomp0 :
        (Fin.append (0 : Fin c → ZMod p) (0 : Fin K' → ZMod p)) ∘ eSplit.symm = 0 := by
      funext i; dsimp only [Function.comp_apply, Pi.zero_apply]
      cases h : eSplit.symm i using Fin.addCases with
      | left a' => simp [Fin.append_left]
      | right b' => simp [Fin.append_right]
    rw [hcomp0]; exact hPSig_0
  let embedX (x' : Fin K' → ZMod p) : Fin (boxDim cov mW) → ZMod p :=
    (Fin.append 0 x') ∘ eSplit.symm
  let g₁ (x' : Fin K' → ZMod p) : ZMod p := divPModP hl2 (g (boxLift cov hm eΩ (embedX x')))
  have hembed_bad : ∀ (x' : Fin K' → ZMod p) (k : Fin q) (hk : 0 < k.val),
      ¬ (p : ℤ) ∣ fk' k → ∀ (side : Fin 2) (j : Fin rS),
        embedX x' (slotIdx k hk side j) = 0 := fun x' k hk hnd side j => by
    dsimp only [embedX, Function.comp_apply]
    have hkM : k ∈ M₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hnd⟩
    have hbad : isBad (slotIdx k hk side j) := ⟨⟨k, hkM⟩, side, j, rfl⟩
    have hlt : (eSplit.symm (slotIdx k hk side j)).val < c :=
      (heSplit_bad (eSplit.symm (slotIdx k hk side j))).mp (by rwa [eSplit.apply_symm_apply])
    have hcast : eSplit.symm (slotIdx k hk side j) =
        Fin.castAdd K' ⟨(eSplit.symm (slotIdx k hk side j)).val, hlt⟩ := by ext; rfl
    rw [hcast, Fin.append_left]; rfl
  obtain ⟨hrad_lam, hfib_g2⟩ :=
    corank_box_singular_fib_g2 h3 eD hr hq hq_pos W hpr1_n f hS cov eΩ lam1 hl2 hlN πC lamC
      hlamC_ker hlamC_F hrS_le hrad fk' soc g hg_def eSplit hembed_bad
  obtain ⟨hg₁_deg, hg₁_0⟩ :=
    corank_box_singular_g1_deg h3 eD hr hq hq_pos W hpr1_n f hS cov eΩ lam1 hl2 hlN πC lamC
      hlamC_ker hlamC_F hrS_le hrad fk' soc hsoc_deg g hg_def hg1 eSplit hembed_bad hrad_lam
  have hsing_ge :=
    HasPolyDeg.card_sing_ge PSig' hPSig'_deg hPSig'_supp hPSig'_0 g₁ hg₁_deg hg₁_0
  let Ssing' := Finset.univ.filter fun x' : Fin K' → ZMod p =>
    eval (Fin.append 0 x') PSig' ≠ 0 ∧ g₁ x' = 0
  have hembed_inj : Function.Injective embedX := fun x₁' x₂' h => funext fun j => by
    have h1 := congrFun h (eSplit (Fin.natAdd c j))
    dsimp only [embedX, Function.comp_apply] at h1
    rwa [eSplit.symm_apply_apply, Fin.append_right, Fin.append_right] at h1
  let T := Ssing'.image embedX
  have hT_card : T.card = Ssing'.card := Finset.card_image_of_injective Ssing' hembed_inj
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    have h1 := (Finset.mem_filter.mp hx').2.1
    rwa [hPSig'_ev] at h1
  · have hpow : p ^ boxDim cov mW = p ^ (c + K') := congrArg (p ^ ·) hcK.symm
    rw [hpow, hT_card]; exact hsing_ge
  · intro x hx b hbx
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    have hg1_x' : g₁ x' = 0 := (Finset.mem_filter.mp hx').2.2
    rw [hfib_g2 x' b hbx]
    change mulPow1Hom (p := p) (by omega) (g₁ x') = 0
    rw [hg1_x', map_zero]
  · intro x hx b hbx k hk hnd side w
    obtain ⟨x', _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨wV, rfl⟩ := lspaceMk_surjective p r w
    exact hrad_lam x' b hbx k hk hnd side wV

/-- Pure arithmetic reduction for the singular `l ≥ 3` branch. -/
private lemma arith_singular_l3 {p N a l t d δ dim Nbox NF NT Nsol : ℕ}
    (hp2 : 2 ≤ p) (hal : a + l = N) (hl2 : 2 ≤ l) (hδ2 : δ ≤ 2) (hF : NF = p ^ (N + t + δ - 1))
    (hT : p ^ dim ≤ p ^ (t + d + 3 * δ + 2) * NT)
    (hsum : (p ^ 2 - 1) * NT * Nbox ≤ p ^ l * p ^ dim * Nsol) :
    ((p ^ 2 - 1) * Nbox ≤ p ^ (d + 7) * NF * Nsol) ∧
    ((1 ≤ a ∨ δ < 2) → (p + 1) * Nbox ≤ p ^ (d + 6) * NF * Nsol) := by
  have hp_pos : 0 < p := by omega
  have hpos_X : 0 < p ^ dim := pow_pos hp_pos dim
  have hp1_le2 : p + 1 ≤ p ^ 2 - 1 := by
    have : p + 2 ≤ p ^ 2 := by nlinarith
    omega
  have hpow_eq : p ^ a * p ^ (t + d + 3 * δ + 2) * p ^ l = p ^ (d + 2 * δ + 3) * NF := by
    rw [hF, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  have hbound : p ^ a * (p ^ 2 - 1) * Nbox ≤ p ^ (d + 2 * δ + 3) * NF * Nsol := by
    refine Nat.le_of_mul_le_mul_left ?_ hpos_X
    calc p ^ dim * (p ^ a * (p ^ 2 - 1) * Nbox)
        = p ^ a * (p ^ 2 - 1) * (p ^ dim * Nbox) := by ring
      _ ≤ p ^ a * (p ^ 2 - 1) * (p ^ (t + d + 3 * δ + 2) * NT * Nbox) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hT)
      _ = p ^ a * p ^ (t + d + 3 * δ + 2) * ((p ^ 2 - 1) * NT * Nbox) := by ring
      _ ≤ p ^ a * p ^ (t + d + 3 * δ + 2) * (p ^ l * p ^ dim * Nsol) :=
          Nat.mul_le_mul_left _ hsum
      _ = p ^ dim * (p ^ a * p ^ (t + d + 3 * δ + 2) * p ^ l * Nsol) := by ring
      _ = p ^ dim * (p ^ (d + 2 * δ + 3) * NF * Nsol) := by rw [hpow_eq]
  refine ⟨?_, fun hgood => ?_⟩
  · calc (p ^ 2 - 1) * Nbox
        ≤ p ^ a * (p ^ 2 - 1) * Nbox := by
          rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (pow_pos hp_pos a)
      _ ≤ p ^ (d + 2 * δ + 3) * NF * Nsol := hbound
      _ ≤ p ^ (d + 7) * NF * Nsol :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp_pos (by omega)))
  · rcases hgood with ha1 | hδ1
    · have hp_dvd : p * ((p ^ 2 - 1) * Nbox) ≤ p * (p ^ (d + 6) * NF * Nsol) := by
        calc p * ((p ^ 2 - 1) * Nbox)
            ≤ p ^ a * (p ^ 2 - 1) * Nbox := by
              rw [← mul_assoc]
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
                ((pow_one p).symm.trans_le (Nat.pow_le_pow_right hp_pos ha1)))
          _ ≤ p ^ (d + 7) * NF * Nsol :=
              hbound.trans (Nat.mul_le_mul_right _
                (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp_pos (by omega))))
          _ = p * (p ^ (d + 6) * NF * Nsol) := by
              rw [show d + 7 = (d + 6) + 1 by omega, pow_succ]; ring
      exact (Nat.mul_le_mul_right _ hp1_le2).trans (Nat.le_of_mul_le_mul_left hp_dvd hp_pos)
    · calc (p + 1) * Nbox
          ≤ (p ^ 2 - 1) * Nbox := Nat.mul_le_mul_right _ hp1_le2
        _ ≤ p ^ a * (p ^ 2 - 1) * Nbox := by
            rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (pow_pos hp_pos a)
        _ ≤ p ^ (d + 2 * δ + 3) * NF * Nsol := hbound
        _ ≤ p ^ (d + 6) * NF * Nsol :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp_pos (by omega)))

/-- Pure arithmetic reduction for the singular `l = 2` branch. -/
private lemma arith_singular_l2 {p N a t d δ ε dim Nbox NF NT Nsol : ℕ}
    (hp2 : 2 ≤ p) (ha2 : a + 2 = N) (hδ2 : δ ≤ 2) (hε : 2 * δ + ε ≤ 4)
    (hF : NF = p ^ (N + t + δ - 1))
    (hT : p ^ dim ≤ p ^ (t + d + 3 * δ + (2 + ε)) * NT)
    (hsum : NT * Nbox ≤ p ^ dim * Nsol) :
    ((p ^ 2 - 1) * Nbox ≤ p ^ (d + 7) * NF * Nsol) ∧
    ((1 ≤ a ∨ (δ < 2 ∧ ε ≤ 1)) → (p + 1) * Nbox ≤ p ^ (d + 6) * NF * Nsol) := by
  have hp_pos : 0 < p := by omega
  have hpos_X : 0 < p ^ dim := pow_pos hp_pos dim
  have hp1_le : p + 1 ≤ p ^ 2 := by nlinarith
  have hpow_eq : p ^ a * p ^ (t + d + 3 * δ + (2 + ε)) = p ^ (d + 2 * δ + ε + 1) * NF := by
    rw [hF, ← pow_add, ← pow_add]; congr 1; omega
  have hbound : p ^ a * Nbox ≤ p ^ (d + 2 * δ + ε + 1) * NF * Nsol := by
    refine Nat.le_of_mul_le_mul_left ?_ hpos_X
    calc p ^ dim * (p ^ a * Nbox)
        = p ^ a * (p ^ dim * Nbox) := by ring
      _ ≤ p ^ a * (p ^ (t + d + 3 * δ + (2 + ε)) * NT * Nbox) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hT)
      _ = p ^ a * p ^ (t + d + 3 * δ + (2 + ε)) * (NT * Nbox) := by ring
      _ ≤ p ^ a * p ^ (t + d + 3 * δ + (2 + ε)) * (p ^ dim * Nsol) :=
          Nat.mul_le_mul_left _ hsum
      _ = p ^ dim * (p ^ (d + 2 * δ + ε + 1) * NF * Nsol) := by rw [← hpow_eq]; ring
  refine ⟨?_, fun hgood => ?_⟩
  · have h1 : Nbox ≤ p ^ (d + 5) * NF * Nsol :=
      (Nat.le_mul_of_pos_left _ (pow_pos hp_pos a)).trans
        (hbound.trans (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp_pos (by omega)))))
    calc (p ^ 2 - 1) * Nbox
        ≤ p ^ 2 * (p ^ (d + 5) * NF * Nsol) := Nat.mul_le_mul (Nat.sub_le _ _) h1
      _ = p ^ (d + 7) * NF * Nsol := by
          rw [← mul_assoc, ← mul_assoc, ← pow_add]; congr 3; omega
  · rcases hgood with ha1 | ⟨hδ1, hε1⟩
    · have hp_dvd : p * Nbox ≤ p * (p ^ (d + 4) * NF * Nsol) := by
        calc p * Nbox
            ≤ p ^ a * Nbox := Nat.mul_le_mul_right _
              ((pow_one p).symm.trans_le (Nat.pow_le_pow_right hp_pos ha1))
          _ ≤ p ^ (d + 5) * NF * Nsol :=
              hbound.trans (Nat.mul_le_mul_right _
                (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp_pos (by omega))))
          _ = p * (p ^ (d + 4) * NF * Nsol) := by
              rw [show d + 5 = (d + 4) + 1 by omega, pow_succ]; ring
      have h1 := Nat.le_of_mul_le_mul_left hp_dvd hp_pos
      calc (p + 1) * Nbox
          ≤ p ^ 2 * (p ^ (d + 4) * NF * Nsol) := Nat.mul_le_mul hp1_le h1
        _ = p ^ (d + 6) * NF * Nsol := by
            rw [← mul_assoc, ← mul_assoc, ← pow_add]; congr 3; omega
    · have h1 : Nbox ≤ p ^ (d + 4) * NF * Nsol :=
        (Nat.le_mul_of_pos_left _ (pow_pos hp_pos a)).trans
          (hbound.trans (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp_pos (by omega)))))
      calc (p + 1) * Nbox
          ≤ p ^ 2 * (p ^ (d + 4) * NF * Nsol) := Nat.mul_le_mul hp1_le h1
        _ = p ^ (d + 6) * NF * Nsol := by
            rw [← mul_assoc, ← mul_assoc, ← pow_add]; congr 3; omega

/-- Singular (`j₀ = 0`) branch of `corank_box_analysis_of_a_lt` (Lemmas 6.1–6.4): splits
`l ≥ 3` (two-vector bilinear lift) and `l = 2` (direct fibre inclusion). -/
public theorem corank_box_singular_branch [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} (hq : 2 * q ≤ mW) (hq_pos : 0 < q) (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ)
    {y : G} {S : Submodule (ZMod p) (Lspace p G r)}
    (hS : IsCompl (ZMod p ∙ lspaceMk p r (QuotientGroup.mk' (commutator G) y)) S)
    (cov : ContractionCover p r y S)
    (eΩ : OmegaSub p G r ≃* Multiplicative (Fin (sI p G r) → ZMod p))
    (lam1 : YRow cov mW (by omega))
    {N a l : ℕ} (hal : a + l = N) (hl2 : 2 ≤ l) (hNM : N ≤ cov.M)
    (hF_card : letI := ESubCommGroup p h3 r
      Nat.card (ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) (QuotientGroup.mk' (commutator G) y)) =
        p ^ (N + tI p h3 r + deltaI p h3 r - 1))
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
    {rS : ℕ} (hrS2 : 2 ≤ rS) (hrS_le : rS ≤ sI p G r - 1)
    (h01 : lamC (betaPlus p h3 r (cov.bS ⟨0, by omega⟩).1 (cov.bS ⟨1, by omega⟩).1) = 1)
    (hrad : ∀ k : Fin (sI p G r - 1), rS ≤ k.val →
      ∀ w ∈ S, lamC (betaPlus p h3 r (cov.bS k).1 w) = 0)
    (fk' : Fin q → ℤ)
    (hM₀_ne : ((Finset.univ : Finset (Fin q)).filter fun k : Fin q =>
      0 < k.val ∧ ¬ (p : ℤ) ∣ fk' k).Nonempty)
    (soc : (Fin (boxDim cov mW) → ZMod p) → ZMod p)
    (hsoc_deg : HasPolyDeg (if deltaI p h3 r = 2 then 1 else 3) soc)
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
    (hg1 : g 1 = 0)
    (PSig : MvPolynomial (Fin (boxDim cov mW)) (ZMod p))
    (hPSig_deg : PSig.totalDegree ≤ (tI p h3 r + dI p h3 r S + 3 * deltaI p h3 r) * (p - 1))
    (hPSig_0 : eval (0 : Fin (boxDim cov mW) → ZMod p) PSig ≠ 0)
    (hDQ_zero_on_Sig : ∀ x : Fin (boxDim cov mW) → ZMod p, eval x PSig ≠ 0 →
      ∀ (k : ↥(Finset.univ.filter fun k : Fin q => 0 < k.val ∧ ¬ (p : ℤ) ∣ fk' k))
        (side : Fin 2) (j : Fin rS),
        x (boxIdxEquiv cov (by omega) (Sum.inr
          (⟨⟨2 * k.1.val + side.val, by have := (Finset.mem_filter.mp k.2).2.1; omega⟩, by
            have := (Finset.mem_filter.mp k.2).2.1
            intro h; have := congrArg Fin.val h; dsimp at this; omega⟩,
           Sum.inl ⟨j.val, by omega⟩))) = 0)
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
    {P_alpha : Prop} (hα_wit : deltaI p h3 r = 2 → a = 0 → P_alpha) :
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
  let := ESubCommGroup p h3 r
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hm : 0 < mW := by omega
  have hlN : l ≤ N := by omega
  have hδ_le : deltaI p h3 r ≤ 2 := deltaI_le_two h3 eD r
  let yV := QuotientGroup.mk' (commutator G) y
  let F := ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
  let D := tI p h3 r + dI p h3 r S + 3 * deltaI p h3 r
  let dg := if 3 ≤ l ∨ deltaI p h3 r = 2 then 2 else 3
  obtain ⟨T, hT_Sig, hT_ge, hT_g2, hT_rad⟩ :=
    exists_singular_slice_set h3 eD hr hq hq_pos W hpr1_n f hS cov eΩ lam1 hl2 hlN πC lamC
      hlamC_ker hlamC_F hrS_le hrad fk' soc hsoc_deg g hg_def hg1 PSig hPSig_deg hPSig_0
      hDQ_zero_on_Sig
  by_cases hl3 : 3 ≤ l
  · have hdg2 : dg = 2 := by dsimp only [dg]; simp [hl3]
    obtain ⟨k₀, hk₀⟩ := hM₀_ne
    have hk₀_pos : 0 < k₀.val := (Finset.mem_filter.mp hk₀).2.1
    have hk₀_unit : ¬ (p : ℤ) ∣ fk' k₀ := (Finset.mem_filter.mp hk₀).2.2
    have hT_fib : ∀ x ∈ T,
        (p ^ 2 - 1) * Nat.card {b : BoxDomain cov mW hm // boxModP cov hm eΩ b = ofAdd x} ≤
        p ^ l * Nat.card {b : BoxDomain cov mW hm // boxModP cov hm eΩ b = ofAdd x ∧ g b = 0} :=
      fun x hx =>
        two_vec_lift_fibre_card h3 eD hr hq hq_pos W hpr1_n f cov eΩ lam1 hal hl3 hNM
          πC lamC hlamC_ker hlamC_F (by omega) h01 fk' soc k₀ hk₀_pos hk₀_unit x
          (fun b hbx => ⟨fun w _ => by
              simpa only [Fin.val_zero, add_zero] using
                hT_rad x hx b hbx k₀ hk₀_pos hk₀_unit 0 w,
            fun w _ => by
              simpa only [Fin.val_one] using hT_rad x hx b hbx k₀ hk₀_pos hk₀_unit 1 w⟩)
          g hg_def (fun b hbx => hT_g2 x hx b hbx)
    have hsum_T := hsum_fib T (p ^ 2 - 1) (p ^ l) hT_Sig hT_fib
    have hT_ge2 : p ^ boxDim cov mW ≤ p ^ (tI p h3 r + dI p h3 r S + 3 * deltaI p h3 r + 2) *
        T.card := by
      simpa only [hl3, true_or, ↓reduceIte] using hT_ge
    obtain ⟨hmain, hgood_imp⟩ :=
      arith_singular_l3 hp2 hal hl2 hδ_le hF_card hT_ge2 hsum_T
    refine ⟨hmain, ?_⟩
    by_cases hgood : 1 ≤ a ∨ deltaI p h3 r < 2
    · exact Or.inl (hgood_imp hgood)
    · right
      push Not at hgood
      have ha0 : a = 0 := by omega
      have hδ2 : deltaI p h3 r = 2 := by omega
      exact ⟨hδ2, ha0, hα_wit hδ2 ha0⟩
  · have hl_eq2 : l = 2 := by omega
    let ε := if deltaI p h3 r = 2 then 0 else 1
    have hdg_eq : dg = 2 + ε := by dsimp only [dg, ε]; split_ifs <;> omega
    have hT_fib : ∀ x ∈ T,
        1 * Nat.card {b : BoxDomain cov mW hm // boxModP cov hm eΩ b = ofAdd x} ≤
        1 * Nat.card {b : BoxDomain cov mW hm // boxModP cov hm eΩ b = ofAdd x ∧ g b = 0} := by
      intro x hx
      rw [one_mul, one_mul]
      refine Nat.card_le_card_of_injective (fun b => ⟨b.1, b.2, ?_⟩)
        fun b₁ b₂ h => Subtype.ext (congrArg
          (fun z : {b : BoxDomain cov mW hm //
            boxModP cov hm eΩ b = ofAdd x ∧ g b = 0} => z.1) h)
      have hc2 := hT_g2 x hx b.1 b.2
      have hEq : ∀ (z : ZMod (p ^ l)),
          ZMod.castHom (pow_dvd_pow p hl2) (ZMod (p ^ 2)) z = 0 → z = 0 := fun z hz => by
        have hdvd : p ^ 2 ∣ z.val := (cast_zmod_eq_zero_iff_dvd hl2 z).mp hz
        have hlt : z.val < p ^ 2 := by rw [← hl_eq2]; exact z.val_lt
        exact ZMod.val_injective (p ^ l)
          (by rw [ZMod.val_zero]; exact Nat.eq_zero_of_dvd_of_lt hdvd hlt)
      exact hEq (g b.1) hc2
    have hsum_T := hsum_fib T 1 1 hT_Sig hT_fib
    rw [one_mul, one_mul] at hsum_T
    have hif : (if 3 ≤ l ∨ deltaI p h3 r = 2 then 2 else 3) = 2 + ε := by
      dsimp only [ε]; split_ifs <;> omega
    have hT_ge2 : p ^ boxDim cov mW ≤ p ^ (tI p h3 r + dI p h3 r S + 3 * deltaI p h3 r +
        (2 + ε)) * T.card := by
      simpa only [hif] using hT_ge
    have h2de : 2 * deltaI p h3 r + ε ≤ 4 := by dsimp only [ε]; split_ifs <;> omega
    have hε1 : ε ≤ 1 := by dsimp only [ε]; split_ifs <;> omega
    obtain ⟨hmain, hgood_imp⟩ :=
      arith_singular_l2 (a := a) hp2 (by omega) hδ_le h2de hF_card hT_ge2 hsum_T
    refine ⟨hmain, ?_⟩
    by_cases hgood : 1 ≤ a ∨ deltaI p h3 r < 2
    · exact Or.inl (hgood_imp (hgood.imp_right fun h => ⟨h, hε1⟩))
    · right
      push Not at hgood
      have ha0 : a = 0 := by omega
      have hδ2 : deltaI p h3 r = 2 := by omega
      exact ⟨hδ2, ha0, hα_wit hδ2 ha0⟩

end SingularBranch

end AmitClass3Rank2
