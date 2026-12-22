/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.CentralPairsPoly
public import AmitClass3Rank2.CyclicAction
public import AmitClass3Rank2.OneDigit

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 18: central powers of residual commutators

Let `G` be a finite `p`-group of class at most three with cyclic third layer `D = [[G, G], G]`,
`A = [G, G]`, `W = A ⧸ D`, and `V = G ⧸ A`. Suppose a word form `W_f` is in Smith form with
diagonal `diag`, and every pair exponent `diag k` annihilates `W` (i.e., `a ^ diag k ∈ D` for all
`a ∈ A`). Then the identity fibre has at least `|G| ^ m` tuples (`FibreBoundWF G h3 W_f`).

1. `card_range_pow_tors_pow_le`, `centralPairs_dim_ineqs`: the dimension inequalities
   `d + 1 ≤ m_W` and `ℓ * d ≤ m_W` for noncyclic `Γ : V → Hom(W, D)` (`|D| = p ^ d`, `d ≥ 2`).
2. `pairCentral`, `cubicTail_eq_rep_dist`, `evalModS_centralPairPoly_eq_wordVal`: expressing the
   word equation on `A × V ^ m` as `centralPairPoly = 0 mod p ^ d` on generator coordinates.
3. `centralPairs_h2`: binary polarization (`p = 2`) from `closure_bracketAV`, `tripleV_self`, and
   `tripleV_jacobi`.
4. `fibreBoundWF_of_central_pairs`: full Section 18 theorem dispatching absorbed pairs (§11),
   cyclic action (§15), one central digit (§17), `m_W ≥ 4` (§18.1), and `m_W = 3, d = 2, ℓ = 1`
   (§18.2).
-/

public section

namespace AmitClass3Rank2

open scoped commutatorElement
open MvPolynomial Multiplicative

/-! ### 1. Arithmetic and abelian `p`-group dimension bounds -/

section DimBounds

private theorem exists_pow_mul_not_dvd {p : ℕ} [Fact p.Prime] {e : ℤ} (he : e ≠ 0) :
    ∃ (r : ℕ) (u : ℤ), e = ((p ^ r : ℕ) : ℤ) * u ∧ ¬ (p : ℤ) ∣ u := by
  have hp : p.Prime := Fact.out
  have hn : ∀ n : ℕ, n ≠ 0 → ∃ r k : ℕ, n = p ^ r * k ∧ ¬ p ∣ k := fun n => by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn0
      by_cases hd : p ∣ n
      · obtain ⟨m, rfl⟩ := hd
        have hm0 : m ≠ 0 := fun h => hn0 (by simp [h])
        have hlt : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt
        obtain ⟨r, k, hmk, hk⟩ := ih m hlt hm0
        exact ⟨r + 1, k, by rw [pow_succ', mul_assoc, ← hmk], hk⟩
      · exact ⟨0, n, by simp, hd⟩
  obtain ⟨r, k, hnk, hk⟩ := hn e.natAbs (Int.natAbs_ne_zero.mpr he)
  rcases Int.natAbs_eq e with hpos | hneg
  · refine ⟨r, (k : ℤ), ?_, fun hd => hk (Int.ofNat_dvd.mp hd)⟩
    rw [hpos, hnk]; push_cast; ring
  · refine ⟨r, -(k : ℤ), ?_, fun hd => hk (Int.ofNat_dvd.mp (dvd_neg.mp hd))⟩
    have he' : e = -((e.natAbs : ℕ) : ℤ) := by linarith
    rw [he', hnk]; push_cast; ring

/-- In any finite abelian group `W`, `|(W ^ (p ^ j))[p]| ^ (j + 1) ≤ |W|`. -/
theorem card_range_pow_tors_pow_le {W : Type*} [CommGroup W] [Finite W] (p j : ℕ) :
    Nat.card ((powMonoidHom (p ^ j) : W →* W).range ⊓
      (powMonoidHom p : W →* W).ker : Subgroup W) ^ (j + 1) ≤ Nat.card W := by
  let M : ℕ → Subgroup W := fun k => (powMonoidHom (p ^ k) : W →* W).range
  let T : ℕ → Subgroup W := fun k => M k ⊓ (powMonoidHom p : W →* W).ker
  have hM_anti : ∀ {a b : ℕ}, a ≤ b → M b ≤ M a := by
    rintro a b hab _ ⟨w, rfl⟩
    refine ⟨w ^ (p ^ (b - a)), ?_⟩
    change (w ^ p ^ (b - a)) ^ p ^ a = w ^ p ^ b
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hab]
  have hT_anti : ∀ {a b : ℕ}, a ≤ b → T b ≤ T a := fun hab =>
    inf_le_inf_right _ (hM_anti hab)
  have hstep : ∀ k : ℕ, Nat.card (M k) = Nat.card (T k) * Nat.card (M (k + 1)) := fun k => by
    let ψ : M k →* M k := powMonoidHom p
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker
    have hq : Nat.card (M k ⧸ ψ.ker) = Nat.card ψ.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv
    have hker : Nat.card ψ.ker = Nat.card (T k) :=
      Nat.card_congr
        { toFun := fun x => ⟨x.1.1, x.1.2, by
            have hx : (x.1 : M k) ^ p = 1 := x.2
            exact congrArg Subtype.val hx⟩
          invFun := fun y => ⟨⟨y.1, y.2.1⟩, Subtype.ext y.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hrg : Nat.card ψ.range = Nat.card (M (k + 1)) :=
      Nat.card_congr
        { toFun := fun x => ⟨x.1.1, by
            obtain ⟨⟨_, w, rfl⟩, hx⟩ := x.2
            refine ⟨w, ?_⟩
            have hx' : (w ^ p ^ k) ^ p = x.1.1 := congrArg Subtype.val hx
            change w ^ p ^ (k + 1) = x.1.1
            rw [pow_succ, pow_mul, hx']⟩
          invFun := fun y => ⟨⟨y.1, hM_anti (Nat.le_succ k) y.2⟩, by
            obtain ⟨w, hw⟩ := y.2
            refine ⟨⟨w ^ p ^ k, w, rfl⟩, Subtype.ext ?_⟩
            change w ^ p ^ (k + 1) = y.1 at hw
            change (w ^ p ^ k) ^ p = y.1
            rw [← pow_mul, ← pow_succ, hw]⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hq, hker, hrg, mul_comm] at hlag
    exact hlag
  have hind : ∀ n : ℕ, n ≤ j + 1 → Nat.card (T j) ^ n * Nat.card (M n) ≤ Nat.card W := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [pow_zero, one_mul]
      have hM0 : M 0 = ⊤ := eq_top_iff.mpr fun w _ => ⟨w, by change w ^ p ^ 0 = w; simp⟩
      rw [hM0]
      exact le_of_eq (Nat.card_congr Subgroup.topEquiv.toEquiv)
    | succ n ih =>
      intro hn
      have hTle : Nat.card (T j) ≤ Nat.card (T n) :=
        Nat.card_mono (Set.toFinite _) (show (T j : Set W) ⊆ (T n : Set W) from hT_anti (by omega))
      calc Nat.card (T j) ^ (n + 1) * Nat.card (M (n + 1))
          = Nat.card (T j) ^ n * (Nat.card (T j) * Nat.card (M (n + 1))) := by ring
        _ ≤ Nat.card (T j) ^ n * (Nat.card (T n) * Nat.card (M (n + 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hTle)
        _ = Nat.card (T j) ^ n * Nat.card (M n) := by rw [← hstep n]
        _ ≤ Nat.card W := ih (by omega)
  exact (Nat.le_mul_of_pos_right _ (Nat.card_pos (α := M (j + 1)))).trans (hind (j + 1) le_rfl)

/-- Descended commutator action `V → Hom(W, D)` where `W = [G, G] ⧸ D`. -/
@[expose] def bracketWV {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) :
    letI := thirdLayerCommGroup h3
    letI := derivedThirdQuotCommGroup h3
    (G ⧸ commutator G) →* (commutator G ⧸ derivedThirdLayer G) →* thirdLayer (⊤ : Subgroup G) :=
  letI := thirdLayerCommGroup h3
  letI := derivedThirdQuotCommGroup h3
  { toFun := fun v =>
      QuotientGroup.lift (derivedThirdLayer G) ((bracketAV h3).flip v) fun a ha =>
        bracketAV_eq_one_of_mem_thirdLayer h3 (Subgroup.mem_subgroupOf.mp ha) v
    map_one' := MonoidHom.ext fun w => by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (derivedThirdLayer G) w
      change bracketAV h3 a 1 = 1
      exact map_one _
    map_mul' := fun v₁ v₂ => MonoidHom.ext fun w => by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (derivedThirdLayer G) w
      change bracketAV h3 a (v₁ * v₂) = bracketAV h3 a v₁ * bracketAV h3 a v₂
      exact map_mul _ v₁ v₂ }

/-- Reduction of `bracketWV` modulo `D ^ p`: `Γ₁ : V → Hom(W, D ⧸ D ^ p)`. -/
@[expose] def bracketWVModP (p : ℕ) {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) :
    letI := thirdLayerCommGroup h3
    letI := derivedThirdQuotCommGroup h3
    (G ⧸ commutator G) →* (commutator G ⧸ derivedThirdLayer G) →*
      thirdLayer (⊤ : Subgroup G) ⧸
        (powMonoidHom p : thirdLayer (⊤ : Subgroup G) →* thirdLayer (⊤ : Subgroup G)).range :=
  letI := thirdLayerCommGroup h3
  letI := derivedThirdQuotCommGroup h3
  (MonoidHom.compHom
    (QuotientGroup.mk'
      (powMonoidHom p : thirdLayer (⊤ : Subgroup G) →* thirdLayer (⊤ : Subgroup G)).range)).comp
    (bracketWV h3)

/-- **Section 18 dimension inequalities:** when `|D| = p ^ d` (`d ≥ 2`), `D ^ e = 1`, and
`actionMod h3 e` has noncyclic image, we have `d + 1 ≤ m_W`, `1 ≤ ℓ`, and `ℓ * d ≤ m_W`. -/
theorem centralPairs_dim_ineqs {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (hcyc : IsCyclic (thirdLayer (⊤ : Subgroup G)))
    {d : ℕ} (hd : 2 ≤ d) (hDcard : Nat.card (thirdLayer (⊤ : Subgroup G)) = p ^ d)
    {e : ℤ} (hbot : endpointPower h3 e = ⊥)
    (hnoncyc : letI := endpointQuotCommGroup h3 e
      ¬ IsCyclic (actionMod h3 e).range) :
    letI := thirdLayerCommGroup h3
    letI := derivedThirdQuotCommGroup h3
    ∃ m_W ℓ : ℕ,
      Nat.card (commutator G ⧸ derivedThirdLayer G) = p ^ m_W ∧
      Nat.card (bracketWVModP p h3).range = p ^ ℓ ∧
      d + 1 ≤ m_W ∧ 1 ≤ ℓ ∧ ℓ * d ≤ m_W := by
  have hp : p.Prime := Fact.out
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
  let : CommGroup (commutator G ⧸ derivedThirdLayer G) := derivedThirdQuotCommGroup h3
  have hWP : IsPGroup p (commutator G ⧸ derivedThirdLayer G) :=
    (hP.to_subgroup _).to_quotient _
  have hDP : IsPGroup p (thirdLayer (⊤ : Subgroup G)) := hP.to_subgroup _
  have hVP : IsPGroup p (G ⧸ commutator G) := hP.to_quotient _
  obtain ⟨m_W, hm_W⟩ := IsPGroup.iff_card.mp hWP
  set Dp : Subgroup (thirdLayer (⊤ : Subgroup G)) :=
    (powMonoidHom p : thirdLayer (⊤ : Subgroup G) →* thirdLayer (⊤ : Subgroup G)).range
  have hΓ_fin : Finite (bracketWV h3).range :=
    Finite.of_surjective _ (bracketWV h3).rangeRestrict_surjective
  have hΓ1_fin : Finite (bracketWVModP p h3).range :=
    Finite.of_surjective _ (bracketWVModP p h3).rangeRestrict_surjective
  have hΓ_P : IsPGroup p (bracketWV h3).range :=
    IsPGroup.of_surjective hVP (bracketWV h3).rangeRestrict (bracketWV h3).rangeRestrict_surjective
  have hΓ1_P : IsPGroup p (bracketWVModP p h3).range :=
    IsPGroup.of_surjective hVP (bracketWVModP p h3).rangeRestrict
      (bracketWVModP p h3).rangeRestrict_surjective
  obtain ⟨kΓ, hkΓ⟩ := IsPGroup.iff_card.mp hΓ_P
  obtain ⟨ℓ, hℓ⟩ := IsPGroup.iff_card.mp hΓ1_P
  -- Obtain `eD : thirdLayer ⊤ ≃* Multiplicative (ZMod (p ^ d))`
  obtain ⟨d', hd', ⟨eD⟩⟩ := exists_mulEquiv_zmod_pow_of_isCyclic hDP hcyc
  have hd_eq : d' = d := (Nat.pow_right_injective hp.two_le) (hd'.symm.trans hDcard)
  subst d'
  have : NeZero (p ^ d) := ⟨pow_ne_zero d hp.ne_zero⟩
  -- 1. `|Hom(W, D)| ≤ |W| = p ^ m_W`, hence `kΓ ≤ m_W`
  have hhom_le :
      Nat.card ((commutator G ⧸ derivedThirdLayer G) →* thirdLayer (⊤ : Subgroup G)) ≤ p ^ m_W := by
    have : Finite ((commutator G ⧸ derivedThirdLayer G) →* thirdLayer (⊤ : Subgroup G)) :=
      Finite.of_injective _ DFunLike.coe_injective
    have : Finite ((commutator G ⧸ derivedThirdLayer G) →* Multiplicative (ZMod (p ^ d))) :=
      Finite.of_injective _ DFunLike.coe_injective
    have := Fintype.ofFinite (commutator G ⧸ derivedThirdLayer G)
    have := Fintype.ofFinite ((commutator G ⧸ derivedThirdLayer G) →*
      Multiplicative (ZMod (p ^ d)))
    have heq1 :
        Nat.card ((commutator G ⧸ derivedThirdLayer G) →* thirdLayer (⊤ : Subgroup G)) =
        Nat.card ((commutator G ⧸ derivedThirdLayer G) →* Multiplicative (ZMod (p ^ d))) :=
      Nat.card_congr
        { toFun := fun f => eD.toMonoidHom.comp f
          invFun := fun g => eD.symm.toMonoidHom.comp g
          left_inv := fun f => MonoidHom.ext fun w => eD.symm_apply_apply _
          right_inv := fun g => MonoidHom.ext fun w => eD.apply_symm_apply _ }
    rw [heq1, card_hom_zmod_pow_eq_card_torsion hWP, ← hm_W]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hkΓ_le_mW : kΓ ≤ m_W := by
    have : Finite ((commutator G ⧸ derivedThirdLayer G) →* thirdLayer (⊤ : Subgroup G)) :=
      Finite.of_injective _ DFunLike.coe_injective
    have h1 : p ^ kΓ ≤ p ^ m_W := by
      rw [← hkΓ]
      exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans hhom_le
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp h1
  -- 2. `bracketWV` range is noncyclic (isomorphic to `(actionMod h3 e).range`)
  have hΓ_noncyc : ¬ IsCyclic (bracketWV h3).range := by
    intro hcycΓ
    apply hnoncyc
    obtain ⟨⟨f₀, v₀, hv₀⟩, hf₀⟩ := hcycΓ.exists_generator
    refine ⟨⟨actionMod h3 e v₀, v₀, rfl⟩, fun ⟨g, v, hv⟩ => ?_⟩
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hf₀ ⟨bracketWV h3 v, v, rfl⟩)
    refine Subgroup.mem_zpowers_iff.mpr ⟨n, Subtype.ext (MonoidHom.ext fun a => ?_)⟩
    have hn' : bracketWV h3 v₀ ^ n = bracketWV h3 v := by
      have h1 := congrArg Subtype.val hn
      simpa [hv₀] using h1
    have hpt : bracketAV h3 a v₀ ^ n = bracketAV h3 a v := by
      have h1 := DFunLike.congr_fun hn' (QuotientGroup.mk' (derivedThirdLayer G) a)
      rw [MonoidHom.zpow_apply] at h1
      exact h1
    change actionMod h3 e v₀ a ^ n = g a
    rw [← hv, actionMod_apply, actionMod_apply, ← map_zpow, hpt]
  -- 3. Good class `v₀` maps `W` onto `D`, giving an element of order `p ^ d` in `Γ.range`
  have hv₀_ex : ∃ v₀ : G ⧸ commutator G, Function.Surjective (fun a => bracketAV h3 a v₀) := by
    by_contra hall
    push Not at hall
    have hcard := card_good_class h3 hP hcyc
    have : Fintype {v : G ⧸ commutator G // Function.Surjective fun a => bracketAV h3 a v} :=
      Fintype.ofFinite _
    have hemp : IsEmpty {v : G ⧸ commutator G // Function.Surjective fun a => bracketAV h3 a v} :=
      ⟨fun ⟨v, hv⟩ => hall v hv⟩
    have hzero : Nat.card {v : G ⧸ commutator G // Function.Surjective fun a => bracketAV h3 a v} =
        0 := by rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
    rw [hzero, mul_zero] at hcard
    exact absurd hcard (not_le_of_gt Nat.card_pos)
  obtain ⟨v₀, hv₀⟩ := hv₀_ex
  have hord_v₀ : orderOf (⟨bracketWV h3 v₀, v₀, rfl⟩ : (bracketWV h3).range) = p ^ d := by
    apply orderOf_eq_of_pow_and_pow_div_prime (pow_pos hp.pos d)
    · refine Subtype.ext (MonoidHom.ext fun w => ?_)
      obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (derivedThirdLayer G) w
      change bracketAV h3 a v₀ ^ p ^ d = 1
      rw [← hDcard, pow_card_eq_one']
    · intro q hq hqdiv
      have hqp : q = p := ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqdiv))
      subst q
      intro hpow
      have hpow' : ∀ t : thirdLayer (⊤ : Subgroup G), t ^ p ^ (d - 1) = 1 := fun t => by
        obtain ⟨a, ha⟩ := hv₀ t
        have h1 := DFunLike.congr_fun (congrArg Subtype.val hpow)
          (QuotientGroup.mk' (derivedThirdLayer G) a)
        change bracketAV h3 a v₀ ^ (p ^ d / p) = 1 at h1
        dsimp only at ha
        rw [ha, show p ^ d / p = p ^ (d - 1) by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), pow_succ']
          exact Nat.mul_div_cancel_left _ hp.pos] at h1
        exact h1
      have h1 : (eD.symm (ofAdd (1 : ZMod (p ^ d)))) ^ p ^ (d - 1) = 1 := hpow' _
      have h2 := congrArg (fun x => toAdd (eD x)) h1
      simp only [map_pow, map_one, toAdd_pow, MulEquiv.apply_symm_apply, toAdd_ofAdd,
        nsmul_eq_mul, mul_one] at h2
      have hdvd : p ^ d ∣ p ^ (d - 1) := (ZMod.natCast_eq_zero_iff _ _).mp h2
      have hle : p ^ d ≤ p ^ (d - 1) := Nat.le_of_dvd (pow_pos hp.pos _) hdvd
      have hlt : p ^ (d - 1) < p ^ d := (Nat.pow_lt_pow_iff_right hp.one_lt).mpr (by omega)
      omega
  have hd_lt_kΓ : d < kΓ := by
    have hsub : Subgroup.zpowers (⟨bracketWV h3 v₀, v₀, rfl⟩ : (bracketWV h3).range) < ⊤ := by
      refine lt_top_iff_ne_top.mpr fun htop => hΓ_noncyc ?_
      refine ⟨⟨bracketWV h3 v₀, v₀, rfl⟩, fun x => ?_⟩
      change x ∈ Subgroup.zpowers (⟨bracketWV h3 v₀, v₀, rfl⟩ : (bracketWV h3).range)
      rw [htop]
      exact Subgroup.mem_top x
    have hlt_card : Nat.card (Subgroup.zpowers
        (⟨bracketWV h3 v₀, v₀, rfl⟩ : (bracketWV h3).range)) <
        Nat.card (bracketWV h3).range := by
      let H := Subgroup.zpowers (⟨bracketWV h3 v₀, v₀, rfl⟩ : (bracketWV h3).range)
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup H
      have hidx : 1 < H.index := by
        have hne1 : H.index ≠ 1 := fun h1' =>
          hsub.ne (Subgroup.index_eq_one.mp h1')
        have hpos : 0 < H.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
        omega
      have hqcard : 1 < Nat.card ((bracketWV h3).range ⧸ H) := hidx
      rw [h1]
      exact lt_mul_of_one_lt_left Nat.card_pos hqcard
    rw [Nat.card_zpowers, hord_v₀, hkΓ] at hlt_card
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt_card
  -- 4. `|D ⧸ D ^ p| = p` and `1 ≤ ℓ`
  have hDmod_card : Nat.card (thirdLayer (⊤ : Subgroup G) ⧸ Dp) = p := by
    rw [card_quot_pow_eq_card_ker]
    have heq : Nat.card (powMonoidHom p : thirdLayer (⊤ : Subgroup G) →*
        thirdLayer (⊤ : Subgroup G)).ker = Nat.card {x : ZMod (p ^ d) // p • x = 0} :=
      Nat.card_congr
        { toFun := fun ⟨t, ht⟩ => ⟨toAdd (eD t), by
            have h1 := congrArg (fun z => toAdd (eD z)) ht
            simpa [map_pow, toAdd_pow] using h1⟩
          invFun := fun ⟨x, hx⟩ => ⟨eD.symm (ofAdd x), by
            apply eD.injective
            apply toAdd.injective
            simpa [map_pow, toAdd_pow] using hx⟩
          left_inv := fun ⟨t, _⟩ => Subtype.ext (eD.symm_apply_apply t)
          right_inv := fun ⟨x, _⟩ => Subtype.ext (by simp) }
    rw [heq]
    have hbij : Nat.card {x : ZMod (p ^ d) // p • x = 0} = Nat.card (Fin p) :=
      Nat.card_congr
        { toFun := fun ⟨x, _⟩ => ⟨x.val / p ^ (d - 1), by
            have hpow : p ^ d = p ^ (d - 1) * p := by
              conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), pow_succ]
            have hlt : x.val < p ^ (d - 1) * p := hpow ▸ x.val_lt
            exact Nat.div_lt_of_lt_mul hlt⟩
          invFun := fun i => ⟨((i.val * p ^ (d - 1) : ℕ) : ZMod (p ^ d)), by
            rw [nsmul_eq_mul, ← Nat.cast_mul]
            refine (ZMod.natCast_eq_zero_iff _ _).mpr ?_
            refine ⟨i.val, ?_⟩
            have hpow : p ^ d = p * p ^ (d - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), pow_succ']
            rw [hpow]; ring⟩
          left_inv := fun ⟨x, hx⟩ => Subtype.ext (by
            have hdvd : p ^ d ∣ p * x.val := by
              refine (ZMod.natCast_eq_zero_iff _ _).mp ?_
              rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
              exact hx
            have hpow : p ^ d = p * p ^ (d - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), pow_succ']
            have hdvd' : p * p ^ (d - 1) ∣ p * x.val := hpow ▸ hdvd
            have hdiv : p ^ (d - 1) ∣ x.val :=
              (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd'
            change (((x.val / p ^ (d - 1)) * p ^ (d - 1) : ℕ) : ZMod (p ^ d)) = x
            rw [Nat.div_mul_cancel hdiv, ZMod.natCast_zmod_val])
          right_inv := fun i => Fin.ext (by
            have hlt : i.val * p ^ (d - 1) < p ^ d := by
              have hpow : p ^ d = p * p ^ (d - 1) := by
                conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), pow_succ']
              rw [hpow]
              exact Nat.mul_lt_mul_of_pos_right i.isLt (pow_pos hp.pos _)
            change ((i.val * p ^ (d - 1) : ℕ) : ZMod (p ^ d)).val / p ^ (d - 1) = i.val
            rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel _ (pow_pos hp.pos _)]) }
    rw [hbij, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hℓ_pos : 1 ≤ ℓ := by
    by_contra h0
    have hℓ0 : ℓ = 0 := by omega
    rw [hℓ0, pow_zero] at hℓ
    have hsub : Subsingleton (bracketWVModP p h3).range := (Nat.card_eq_one_iff_unique.mp hℓ).1
    have htriv : bracketWVModP p h3 v₀ = 1 :=
      congrArg Subtype.val (Subsingleton.elim (⟨bracketWVModP p h3 v₀, v₀, rfl⟩ :
        (bracketWVModP p h3).range) 1)
    have hDtriv : ∀ x : thirdLayer (⊤ : Subgroup G) ⧸ Dp, x = 1 := fun x => by
      obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective Dp x
      obtain ⟨a, ha⟩ := hv₀ t
      have h1 := DFunLike.congr_fun htriv (QuotientGroup.mk' (derivedThirdLayer G) a)
      change QuotientGroup.mk' Dp (bracketAV h3 a v₀) = 1 at h1
      dsimp only at ha
      rwa [ha] at h1
    have hcard1 : Nat.card (thirdLayer (⊤ : Subgroup G) ⧸ Dp) = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => by rw [hDtriv x, hDtriv y]⟩, ⟨1⟩⟩
    rw [hDmod_card] at hcard1
    exact hp.ne_one hcard1
  -- 5. `ℓ * d ≤ m_W`: every element of `Γ₁.range` kills `W ^ p ⊔ W[p ^ (d - 1)]`
  let Ksub : Subgroup (commutator G ⧸ derivedThirdLayer G) :=
    (powMonoidHom p : (commutator G ⧸ derivedThirdLayer G) →*
      commutator G ⧸ derivedThirdLayer G).range ⊔
    (powMonoidHom (p ^ (d - 1)) : (commutator G ⧸ derivedThirdLayer G) →*
      commutator G ⧸ derivedThirdLayer G).ker
  have hK_kill : ∀ (v : G ⧸ commutator G), Ksub ≤ (bracketWVModP p h3 v).ker := fun v => by
    refine sup_le ?_ ?_
    · rintro _ ⟨w, rfl⟩
      rw [MonoidHom.mem_ker, powMonoidHom_apply, map_pow]
      change QuotientGroup.mk' Dp (bracketWV h3 v w) ^ p = 1
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr ⟨bracketWV h3 v w, rfl⟩
    · intro w hw
      rw [MonoidHom.mem_ker]
      have hw' : w ^ p ^ (d - 1) = 1 := hw
      have htp : bracketWV h3 v w ^ p ^ (d - 1) = 1 := by
        rw [← map_pow, hw', map_one]
      have hx : p ^ (d - 1) • toAdd (eD (bracketWV h3 v w)) = 0 := by
        have h1 := congrArg (fun z => toAdd (eD z)) htp
        simpa [map_pow, toAdd_pow] using h1
      have hdvd : p ^ d ∣ p ^ (d - 1) * (toAdd (eD (bracketWV h3 v w))).val := by
        refine (ZMod.natCast_eq_zero_iff _ _).mp ?_
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
        exact hx
      have hpow : p ^ d = p ^ (d - 1) * p := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), pow_succ]
      have hdvd' : p ^ (d - 1) * p ∣ p ^ (d - 1) * (toAdd (eD (bracketWV h3 v w))).val :=
        hpow ▸ hdvd
      obtain ⟨c, hc⟩ := (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos (d - 1))).mp hdvd'
      change QuotientGroup.mk' Dp (bracketWV h3 v w) = 1
      refine (QuotientGroup.eq_one_iff _).mpr ⟨eD.symm (ofAdd (c : ZMod (p ^ d))), ?_⟩
      apply eD.injective
      apply toAdd.injective
      simp only [powMonoidHom_apply, map_pow, MulEquiv.apply_symm_apply, toAdd_pow, toAdd_ofAdd,
        nsmul_eq_mul, ← Nat.cast_mul, ← hc, ZMod.natCast_zmod_val]
  let Q := (commutator G ⧸ derivedThirdLayer G) ⧸ Ksub
  have hQ_exp : ∀ q : Q, q ^ p = 1 := fun q => by
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective Ksub q
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_left ⟨w, rfl⟩)
  have : Finite (Q →* thirdLayer (⊤ : Subgroup G) ⧸ Dp) :=
    Finite.of_injective _ DFunLike.coe_injective
  have hΓ1_le_Q : Nat.card (bracketWVModP p h3).range ≤ Nat.card Q := by
    refine (Nat.card_le_card_of_injective
      (fun f : (bracketWVModP p h3).range =>
        QuotientGroup.lift Ksub f.1 (by
          obtain ⟨v, hv⟩ := f.2; rw [← hv]; exact hK_kill v)) ?_).trans
      (card_hom_le_of_exp_prime hQ_exp hDmod_card)
    intro f g hfg
    refine Subtype.ext (MonoidHom.ext fun w => ?_)
    exact DFunLike.congr_fun hfg (QuotientGroup.mk' Ksub w)
  have hQ_eq : Nat.card Q =
      Nat.card ((powMonoidHom (p ^ (d - 1)) : (commutator G ⧸ derivedThirdLayer G) →*
        commutator G ⧸ derivedThirdLayer G).range ⊓
      (powMonoidHom p : (commutator G ⧸ derivedThirdLayer G) →*
        commutator G ⧸ derivedThirdLayer G).ker :
        Subgroup (commutator G ⧸ derivedThirdLayer G)) :=
    index_pow_sup_ker_eq_card_range_inf_ker
      (M := commutator G ⧸ derivedThirdLayer G) p (p ^ (d - 1))
  have hpow_le : p ^ (ℓ * d) ≤ p ^ m_W := by
    rw [pow_mul, ← hℓ, ← hm_W]
    calc Nat.card (bracketWVModP p h3).range ^ d
        ≤ Nat.card Q ^ d := Nat.pow_le_pow_left hΓ1_le_Q d
      _ = Nat.card ((powMonoidHom (p ^ (d - 1)) : (commutator G ⧸ derivedThirdLayer G) →*
              commutator G ⧸ derivedThirdLayer G).range ⊓
            (powMonoidHom p : (commutator G ⧸ derivedThirdLayer G) →*
              commutator G ⧸ derivedThirdLayer G).ker :
              Subgroup (commutator G ⧸ derivedThirdLayer G)) ^ ((d - 1) + 1) := by
          rw [hQ_eq, Nat.sub_add_cancel (by omega : 1 ≤ d)]
      _ ≤ Nat.card (commutator G ⧸ derivedThirdLayer G) := card_range_pow_tors_pow_le p (d - 1)
  have hℓd_le : ℓ * d ≤ m_W := (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow_le
  exact ⟨m_W, ℓ, hm_W, hℓ, by omega, hℓ_pos, hℓd_le⟩

end DimBounds

/-! ### 2. Central-pair word evaluation and polynomial matching -/

section CentralWord

variable {G : Type*} [Group G] (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
include h3

/-- If every commutator `a ∈ [G, G]` satisfies `a ^ e ∈ D`, then `D ^ e = 1`. -/
theorem thirdLayer_zpow_eq_one {e : ℤ}
    (heW : ∀ a : commutator G, (a ^ e : G) ∈ thirdLayer (⊤ : Subgroup G))
    (t : thirdLayer (⊤ : Subgroup G)) : t ^ e = 1 := by
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  let K : Subgroup (thirdLayer (⊤ : Subgroup G)) := (zpowGroupHom e).ker
  have htop : K = ⊤ := by
    rw [eq_top_iff, ← closure_bracketAV h3, Subgroup.closure_le]
    rintro _ ⟨a, v, rfl⟩
    change bracketAV h3 a v ^ e = 1
    have h1 : bracketAV h3 (a ^ e) v = bracketAV h3 a v ^ e := by
      have := map_zpow (bracketAV h3) a e
      exact DFunLike.congr_fun this v
    rw [← h1]
    exact bracketAV_eq_one_of_mem_thirdLayer h3 (heW a) v
  exact (htop ▸ Subgroup.mem_top t : t ∈ K)

theorem endpointPower_eq_bot_of_mem_thirdLayer {e : ℤ}
    (heW : ∀ a : commutator G, (a ^ e : G) ∈ thirdLayer (⊤ : Subgroup G)) :
    endpointPower h3 e = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  obtain ⟨d, hd⟩ := (mem_endpointPower h3).mp ha
  have hd1 : (d : G) ^ e = 1 := by
    rw [← Subgroup.coe_zpow, thirdLayer_zpow_eq_one h3 heW d, Subgroup.coe_one]
  exact Subgroup.mem_bot.mpr (Subtype.ext (hd.symm.trans hd1))

@[expose] def pairCentralAux {e : ℤ}
    (heW : ∀ a : commutator G, (a ^ e : G) ∈ thirdLayer (⊤ : Subgroup G)) :
    letI := thirdLayerCommGroup h3
    G →* G →* thirdLayer (⊤ : Subgroup G) :=
  letI := derivedCommGroup h3
  letI := thirdLayerCommGroup h3
  MonoidHom.mk' (fun x => MonoidHom.mk' (fun y => ⟨(pairOf x y ^ e : commutator G), heW _⟩)
    (fun y y' => by
      apply Subtype.ext
      have h1 : pairOf x (y * y') ^ e =
          pairOf x y ^ e * pairOf x y' ^ e * (tripleOf x y' y ^ e)⁻¹ := by
        rw [pairOf_mul_right h3, mul_zpow, mul_zpow, inv_zpow]
      have ht : (tripleOf x y' y ^ e : commutator G) = 1 := by
        have hm : (tripleOf x y' y : G) ∈ thirdLayer (⊤ : Subgroup G) :=
          Subgroup.commutator_mem_commutator (bracket_mem x y') (Subgroup.mem_top y)
        have h31 := congrArg Subtype.val
          (thirdLayer_zpow_eq_one h3 heW
            (⟨(tripleOf x y' y : G), hm⟩ : thirdLayer (⊤ : Subgroup G)))
        exact Subtype.ext h31
      change ((pairOf x (y * y') ^ e : commutator G) : G) =
        ((pairOf x y ^ e : commutator G) : G) * ((pairOf x y' ^ e : commutator G) : G)
      rw [h1, ht, inv_one, mul_one, Subgroup.coe_mul]))
    (fun x x' => MonoidHom.ext fun y => by
      apply Subtype.ext
      have h1 : pairOf (x * x') y ^ e =
          pairOf x y ^ e * pairOf x' y ^ e * (tripleOf x' y x ^ e)⁻¹ := by
        rw [pairOf_mul_left h3, mul_zpow, mul_zpow, inv_zpow]
      have ht : (tripleOf x' y x ^ e : commutator G) = 1 := by
        have hm : (tripleOf x' y x : G) ∈ thirdLayer (⊤ : Subgroup G) :=
          Subgroup.commutator_mem_commutator (bracket_mem x' y) (Subgroup.mem_top x)
        have h31 := congrArg Subtype.val
          (thirdLayer_zpow_eq_one h3 heW
            (⟨(tripleOf x' y x : G), hm⟩ : thirdLayer (⊤ : Subgroup G)))
        exact Subtype.ext h31
      change ((pairOf (x * x') y ^ e : commutator G) : G) =
        ((pairOf x y ^ e : commutator G) : G) * ((pairOf x' y ^ e : commutator G) : G)
      rw [h1, ht, inv_one, mul_one, Subgroup.coe_mul])

/-- Bilinear alternating pairing `(u, v) ↦ ⁅u, v⁆ ^ e` from `V × V` to `D` when `A ^ e ≤ D`. -/
@[expose] def pairCentral {e : ℤ}
    (heW : ∀ a : commutator G, (a ^ e : G) ∈ thirdLayer (⊤ : Subgroup G)) :
    letI := thirdLayerCommGroup h3
    (G ⧸ commutator G) →* (G ⧸ commutator G) →* thirdLayer (⊤ : Subgroup G) :=
  letI := thirdLayerCommGroup h3
  QuotientGroup.lift (commutator G)
    { toFun := fun x => QuotientGroup.lift (commutator G) (pairCentralAux h3 heW x) fun a ha => by
        have hm : (pairOf x a : G) ∈ thirdLayer (⊤ : Subgroup G) :=
          bracket_commutator_mem_thirdLayer x ha
        have h31 := congrArg Subtype.val
          (thirdLayer_zpow_eq_one h3 heW (⟨(pairOf x a : G), hm⟩ : thirdLayer (⊤ : Subgroup G)))
        exact Subtype.ext h31
      map_one' := MonoidHom.ext fun v => by
        obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
        exact DFunLike.congr_fun (map_one (pairCentralAux h3 heW)) y
      map_mul' := fun x x' => MonoidHom.ext fun v => by
        obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
        exact DFunLike.congr_fun (map_mul (pairCentralAux h3 heW) x x') y }
    (fun a ha => MonoidHom.ext fun v => by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
      have hm : (pairOf a y : G) ∈ thirdLayer (⊤ : Subgroup G) :=
        Subgroup.commutator_mem_commutator ha (Subgroup.mem_top y)
      have h31 := congrArg Subtype.val
        (thirdLayer_zpow_eq_one h3 heW (⟨(pairOf a y : G), hm⟩ : thirdLayer (⊤ : Subgroup G)))
      exact Subtype.ext h31)

theorem pairCentral_mk {e : ℤ}
    (heW : ∀ a : commutator G, (a ^ e : G) ∈ thirdLayer (⊤ : Subgroup G)) (x y : G) :
    (pairCentral h3 heW (QuotientGroup.mk' (commutator G) x)
      (QuotientGroup.mk' (commutator G) y) : G) = ((pairOf x y ^ e : commutator G) : G) := rfl

theorem pairCentral_self {e : ℤ}
    (heW : ∀ a : commutator G, (a ^ e : G) ∈ thirdLayer (⊤ : Subgroup G))
    (v : G ⧸ commutator G) : pairCentral h3 heW v v = 1 := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
  apply Subtype.ext
  rw [pairCentral_mk, Subgroup.coe_one]
  have hxx : pairOf x x = 1 := Subtype.ext (commutatorElement_self x)
  rw [hxx, one_zpow, Subgroup.coe_one]

theorem tripleV_swap (u v w : G ⧸ commutator G) :
    tripleV h3 u v w = (tripleV h3 v u w)⁻¹ := by
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  have h1 : tripleV h3 (u * v) (u * v) w = 1 := tripleV_self h3 (u * v) w
  simp only [map_mul, MonoidHom.mul_apply, tripleV_self, one_mul, mul_one] at h1
  exact eq_inv_of_mul_eq_one_right h1

/-- Rewrite `cubicTail h3 c v v v` into repeated-letter `(r, l, l)` triples (with `μ r r = 0`)
and three-distinct-letter triples (with `C3 r l s = 0` when two indices coincide). -/
theorem cubicTail_eq_rep_dist {m : ℕ} (c : Fin m → Fin m → Fin m → ℤ)
    (v : Fin m → G ⧸ commutator G) :
    letI := thirdLayerCommGroup h3
    cubicTail h3 c v v v =
      (∏ r : Fin m, ∏ l : Fin m,
        tripleV h3 (v r) (v l) (v l) ^ (if r = l then (0 : ℤ) else c r l l - c l r l)) *
      (∏ r : Fin m, ∏ l : Fin m, ∏ s : Fin m,
        tripleV h3 (v r) (v l) (v s) ^ (if r = l ∨ l = s ∨ r = s then (0 : ℤ) else c r l s)) := by
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  change (∏ r : Fin m, ∏ l : Fin m, ∏ s : Fin m, tripleV h3 (v r) (v l) (v s) ^ c r l s) = _
  have hsplit : ∀ r l : Fin m,
      (∏ s : Fin m, tripleV h3 (v r) (v l) (v s) ^ c r l s) =
        (if r = l then 1 else tripleV h3 (v r) (v l) (v l) ^ c r l l) *
        (if r = l then 1 else tripleV h3 (v l) (v r) (v r) ^ (-c r l r)) *
        (∏ s : Fin m,
          tripleV h3 (v r) (v l) (v s) ^
            (if r = l ∨ l = s ∨ r = s then (0 : ℤ) else c r l s)) := fun r l => by
    by_cases hrl : r = l
    · subst hrl
      simp [tripleV_self]
    · simp only [hrl, ↓reduceIte, false_or]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
      have hr_mem : r ∈ (Finset.univ : Finset (Fin m)).erase l :=
        Finset.mem_erase.mpr ⟨hrl, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ hr_mem]
      have hswap : tripleV h3 (v r) (v l) (v r) ^ c r l r =
          tripleV h3 (v l) (v r) (v r) ^ (-c r l r) := by
        rw [tripleV_swap h3 (v r) (v l) (v r), inv_zpow', zpow_neg]
      rw [hswap, ← mul_assoc]
      congr 1
      have hrest : (∏ s : Fin m,
          tripleV h3 (v r) (v l) (v s) ^ (if l = s ∨ r = s then (0 : ℤ) else c r l s)) =
          ∏ s ∈ ((Finset.univ : Finset (Fin m)).erase l).erase r,
            tripleV h3 (v r) (v l) (v s) ^ c r l s := by
        rw [← Finset.prod_subset (Finset.subset_univ _)]
        · refine Finset.prod_congr rfl fun s hs => ?_
          have hsr : s ≠ r := (Finset.mem_erase.mp hs).1
          have hsl : s ≠ l := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
          simp [hsl.symm, hsr.symm]
        · intro s _ hs
          by_cases hls : l = s
          · simp [hls]
          · by_cases hrs : r = s
            · simp [hrs]
            · exfalso; apply hs
              exact Finset.mem_erase.mpr ⟨Ne.symm hrs,
                Finset.mem_erase.mpr ⟨Ne.symm hls, Finset.mem_univ _⟩⟩
      exact hrest.symm
  simp_rw [hsplit, Finset.prod_mul_distrib]
  congr 1
  have hcomm : (∏ r : Fin m, ∏ l : Fin m,
      if r = l then 1 else tripleV h3 (v l) (v r) (v r) ^ (-c r l r)) =
      ∏ r : Fin m, ∏ l : Fin m,
        if r = l then 1 else tripleV h3 (v r) (v l) (v l) ^ (-c l r l) := by
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun l _ => ?_
    by_cases h : l = r
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hcomm, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  by_cases hrl : r = l
  · simp [hrl]
  · simp only [hrl, ↓reduceIte, ← zpow_add, sub_eq_add_neg]

/-- Word value inside `D` on `A × V ^ m` when both `A ^ e ≤ D` and `A ^ W.n ≤ D`. -/
@[expose] def wordValCentral {m q : ℕ} (hq : 2 * q ≤ m) (W : WordForm m) {e : ℤ}
    (heW : ∀ a : commutator G, (a ^ e : G) ∈ thirdLayer (⊤ : Subgroup G))
    (hnW : ∀ a : commutator G, (a ^ W.n : G) ∈ thirdLayer (⊤ : Subgroup G))
    (f : Fin q → ℤ) (x : commutator G) (v : Fin m → G ⧸ commutator G) :
    thirdLayer (⊤ : Subgroup G) :=
  letI := thirdLayerCommGroup h3
  ⟨(x ^ W.n : commutator G), hnW x⟩ *
    linTail h3 W.b x v *
    (∏ k : Fin q, pairCentral h3 heW (v ⟨2 * k.val, by omega⟩) (v ⟨2 * k.val + 1, by omega⟩) ^
      f k) *
    cubicTail h3 (fun r l s => W.c (r.succ, l.succ, s.succ)) v v v

theorem eval_eq_wordValCentral {m q : ℕ} {hq : 2 * q ≤ m} {W : WordForm m} {diag : Fin q → ℤ}
    (hsmith : IsSmithForm W q hq diag) {e : ℤ} {f : Fin q → ℤ} (hf : ∀ k, diag k = e * f k)
    (heW : ∀ a : commutator G, (a ^ e : G) ∈ thirdLayer (⊤ : Subgroup G))
    (hnW : ∀ a : commutator G, (a ^ W.n : G) ∈ thirdLayer (⊤ : Subgroup G))
    (x : commutator G) (y : Fin m → G) :
    W.eval h3 (x : G) y =
      (wordValCentral h3 hq W heW hnW f x
        (fun i => QuotientGroup.mk' (commutator G) (y i)) : G) := by
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  let ι : thirdLayer (⊤ : Subgroup G) →* commutator G :=
    Subgroup.inclusion thirdLayer_le_commutator
  rw [eval_of_mem_commutator h3 W x y, pairProd_of_smith h3 hsmith]
  change ((_ : commutator G) : G) = ((ι (wordValCentral h3 hq W heW hnW f x
    (fun i => QuotientGroup.mk' (commutator G) (y i))) : commutator G) : G)
  refine congrArg Subtype.val ?_
  unfold wordValCentral
  rw [map_mul, map_mul, map_mul, map_prod]
  have hxn : (x ^ W.n : commutator G) = ι ⟨(x ^ W.n : commutator G), hnW x⟩ := rfl
  have hpairs : (∏ k : Fin q, pairOf (y ⟨2 * k.val, by omega⟩)
      (y ⟨2 * k.val + 1, by omega⟩) ^ diag k : commutator G) =
      ∏ k : Fin q, ι (pairCentral h3 heW
        (QuotientGroup.mk' (commutator G) (y ⟨2 * k.val, by omega⟩))
        (QuotientGroup.mk' (commutator G) (y ⟨2 * k.val + 1, by omega⟩)) ^ f k) := by
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_zpow, hf k, zpow_mul]
    exact congrArg (fun z : commutator G => z ^ f k) (Subtype.ext rfl)
  conv_lhs => rw [hxn, hpairs]
  rw [map_mul]
  ac_rfl

/-- Evaluating `wordValCentral` on generator coordinates `z : Fin M_A ⊕ (Fin m × Fin N_V) →
ZMod (p ^ E)` matches `evalModS (p ^ d) (red ∘ z) (centralPairPoly ...)`. -/
theorem evalModS_centralPairPoly_eq_wordVal {p m q d E M_A N_V : ℕ} [Fact p.Prime]
    (hq : 2 * q ≤ m) (hdE : d ≤ E) (W : WordForm m) {e : ℤ} (f : Fin q → ℤ)
    (heW : ∀ a : commutator G, (a ^ e : G) ∈ thirdLayer (⊤ : Subgroup G))
    (hnW : ∀ a : commutator G, (a ^ W.n : G) ∈ thirdLayer (⊤ : Subgroup G))
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod (p ^ d)))
    (gA : Fin M_A → commutator G) (hgA : ∀ i, gA i ^ (p ^ E) = 1)
    (gV : Fin N_V → G ⧸ commutator G) (hgV : ∀ j, gV j ^ (p ^ E) = 1)
    (z : Fin M_A ⊕ (Fin m × Fin N_V) → ZMod (p ^ E)) :
    letI := derivedCommGroup h3
    letI := commutatorQuotientCommGroup G
    letI := thirdLayerCommGroup h3
    letI : NeZero (p ^ E) := ⟨pow_ne_zero E (Fact.out : p.Prime).ne_zero⟩
    letI : NeZero (p ^ d) := ⟨pow_ne_zero d (Fact.out : p.Prime).ne_zero⟩
    let c : Fin m → Fin m → Fin m → ℤ := fun r l s => W.c (r.succ, l.succ, s.succ)
    let α : Fin M_A → ℤ := fun i =>
      (toAdd (eD ⟨(gA i ^ W.n : commutator G), hnW (gA i)⟩)).val
    let β : Fin M_A → Fin m → Fin N_V → ℤ := fun i r j =>
      W.b r * (toAdd (eD (bracketAV h3 (gA i) (gV j)))).val
    let γ : Fin q → Fin N_V → Fin N_V → ℤ := fun k j₁ j₂ =>
      f k * (toAdd (eD (pairCentral h3 heW (gV j₁) (gV j₂)))).val
    let μ : Fin m → Fin m → ℤ := fun r l => if r = l then 0 else c r l l - c l r l
    let C3 : Fin m → Fin m → Fin m → ℤ := fun r l s =>
      if r = l ∨ l = s ∨ r = s then 0 else c r l s
    let τ : Fin N_V → Fin N_V → Fin N_V → ℤ := fun j₁ j₂ j₃ =>
      (toAdd (eD (tripleV h3 (gV j₁) (gV j₂) (gV j₃)))).val
    let red : ZMod (p ^ E) → ZMod (p ^ d) := ZMod.castHom (pow_dvd_pow p hdE) (ZMod (p ^ d))
    toAdd (eD (wordValCentral h3 hq W heW hnW f
      (genHom gA hgA (ofAdd (z ∘ Sum.inl)))
      (fun r => genHom gV hgV (ofAdd (fun j => z (Sum.inr (r, j))))))) =
      evalModS (p ^ d) (fun s => red (z s)) (centralPairPoly hq α β γ μ C3 τ) := by
  have hp : p.Prime := Fact.out
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  have : NeZero (p ^ E) := ⟨pow_ne_zero E hp.ne_zero⟩
  have : NeZero (p ^ d) := ⟨pow_ne_zero d hp.ne_zero⟩
  intro c α β γ μ C3 τ red
  set xA : commutator G := genHom gA hgA (ofAdd (z ∘ Sum.inl))
  set vV : Fin m → G ⧸ commutator G := fun r => genHom gV hgV (ofAdd (fun j => z (Sum.inr (r, j))))
  set zr : Fin M_A ⊕ (Fin m × Fin N_V) → ZMod (p ^ d) := fun s => red (z s)
  have hcast_val : ∀ w : ZMod (p ^ E), ((w.val : ℕ) : ZMod (p ^ d)) = red w := fun w => by
    rw [← map_natCast (ZMod.castHom (pow_dvd_pow p hdE) (ZMod (p ^ d))), ZMod.natCast_zmod_val]
  -- 1. Linear part
  let powD : commutator G →* Multiplicative (ZMod (p ^ d)) :=
    eD.toMonoidHom.comp
      { toFun := fun a => ⟨(a ^ W.n : commutator G), hnW a⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun a b => Subtype.ext (by
          change (((a * b) ^ W.n : commutator G) : G) =
            ((a ^ W.n : commutator G) : G) * ((b ^ W.n : commutator G) : G)
          rw [mul_zpow, Subgroup.coe_mul]) }
  have h1 : toAdd (eD ⟨(xA ^ W.n : commutator G), hnW xA⟩) = evalModS (p ^ d) zr (cpLin α) := by
    have hpow := map_genHom_cast hdE gA hgA powD (z ∘ Sum.inl)
    change toAdd (powD xA) = _
    rw [hpow]
    unfold linPoly evalMod cpLin evalModS
    simp only [map_sum, map_mul, map_C, map_X, eval_C, eval_X]
    refine Finset.sum_congr rfl fun i _ => ?_
    rfl
  -- 2. X-row part
  have h2 : toAdd (eD (linTail h3 W.b xA vV)) = evalModS (p ^ d) zr (cpXRow β) := by
    let BAV : commutator G →* (G ⧸ commutator G) →* Multiplicative (ZMod (p ^ d)) :=
      (MonoidHom.compHom eD.toMonoidHom).comp (bracketAV h3)
    change toAdd (eD (∏ r : Fin m, bracketAV h3 xA (vV r) ^ W.b r)) = _
    rw [map_prod, toAdd_prod]
    have hterm : ∀ r : Fin m,
        toAdd (eD (bracketAV h3 xA (vV r) ^ W.b r)) =
          ∑ i : Fin M_A, ∑ j : Fin N_V,
            (β i r j : ZMod (p ^ d)) * zr (Sum.inl i) * zr (Sum.inr (r, j)) := fun r => by
      rw [map_zpow, toAdd_zpow, zsmul_eq_mul]
      have hbil := map_bilin_genHom_cast hdE hdE gA hgA gV hgV BAV
        (z ∘ Sum.inl) (fun j => z (Sum.inr (r, j)))
      change (W.b r : ZMod (p ^ d)) * toAdd (BAV xA (vV r)) = _
      rw [hbil, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold linPoly evalMod
      simp only [map_sum, map_mul, map_C, map_X, eval_C, eval_X, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hB : BAV (gA i) (gV j) = eD (bracketAV h3 (gA i) (gV j)) := rfl
      rw [hB]
      dsimp only [β, zr, red, Function.comp_apply]
      simp only [eq_intCast, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      ring
    simp_rw [hterm]
    unfold cpXRow evalModS
    simp only [map_sum, map_mul, map_C, map_X, eval_C, eval_X]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun j _ => rfl
  -- 3. Pair part
  have h3p : toAdd (eD (∏ k : Fin q, pairCentral h3 heW
      (vV ⟨2 * k.val, by omega⟩) (vV ⟨2 * k.val + 1, by omega⟩) ^ f k)) =
      evalModS (p ^ d) zr (cpPair hq γ) := by
    let BPC : (G ⧸ commutator G) →* (G ⧸ commutator G) →* Multiplicative (ZMod (p ^ d)) :=
      (MonoidHom.compHom eD.toMonoidHom).comp (pairCentral h3 heW)
    rw [map_prod, toAdd_prod]
    unfold cpPair evalModS
    simp only [map_sum, map_mul, map_C, map_X, eval_C, eval_X]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zpow, toAdd_zpow, zsmul_eq_mul]
    have hbil := map_bilin_genHom_cast hdE hdE gV hgV gV hgV BPC
      (fun j => z (Sum.inr (⟨2 * k.val, by omega⟩, j)))
      (fun j => z (Sum.inr (⟨2 * k.val + 1, by omega⟩, j)))
    change (f k : ZMod (p ^ d)) *
      toAdd (BPC (vV ⟨2 * k.val, by omega⟩) (vV ⟨2 * k.val + 1, by omega⟩)) = _
    rw [hbil, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    unfold linPoly evalMod
    simp only [map_sum, map_mul, map_C, map_X, eval_C, eval_X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    have hB : BPC (gV j₁) (gV j₂) = eD (pairCentral h3 heW (gV j₁) (gV j₂)) := rfl
    rw [hB]
    dsimp only [γ, zr, red]
    simp only [eq_intCast, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    ring
  -- 4. Trilinear evaluation helper
  have htrip_ev : ∀ r l s : Fin m,
      toAdd (eD (tripleV h3 (vV r) (vV l) (vV s))) =
        ∑ j₁ : Fin N_V, ∑ j₂ : Fin N_V, ∑ j₃ : Fin N_V,
          (τ j₁ j₂ j₃ : ZMod (p ^ d)) * zr (Sum.inr (r, j₁)) *
            zr (Sum.inr (l, j₂)) * zr (Sum.inr (s, j₃)) := fun r l s => by
    let T3 : (G ⧸ commutator G) →* (G ⧸ commutator G) →* (G ⧸ commutator G) →*
        Multiplicative (ZMod (p ^ d)) :=
      (MonoidHom.compHom (MonoidHom.compHom eD.toMonoidHom)).comp (tripleV h3)
    have hL : T3 (vV r) = ∏ j₁ : Fin N_V, T3 (gV j₁) ^ (z (Sum.inr (r, j₁))).val := by
      dsimp only [vV]; rw [genHom_apply, map_prod]
      exact Finset.prod_congr rfl fun j₁ _ => map_pow T3 _ _
    change toAdd (T3 (vV r) (vV l) (vV s)) = _
    rw [hL, MonoidHom.finsetProd_apply, MonoidHom.finsetProd_apply, toAdd_prod]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [MonoidHom.pow_apply, MonoidHom.pow_apply, toAdd_pow, nsmul_eq_mul, hcast_val]
    have hbil := map_bilin_genHom_cast hdE hdE gV hgV gV hgV (T3 (gV j₁))
      (fun j₂ => z (Sum.inr (l, j₂))) (fun j₃ => z (Sum.inr (s, j₃)))
    rw [hbil, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    unfold linPoly evalMod
    simp only [map_sum, map_mul, map_C, map_X, eval_C, eval_X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₃ _ => ?_
    have hT : T3 (gV j₁) (gV j₂) (gV j₃) = eD (tripleV h3 (gV j₁) (gV j₂) (gV j₃)) := rfl
    rw [hT]
    dsimp only [τ, zr, red]
    simp only [eq_intCast, Int.cast_natCast, ZMod.natCast_zmod_val]
    ring
  -- 5. Combine all five parts
  unfold wordValCentral centralPairPoly
  rw [cubicTail_eq_rep_dist h3]
  simp only [map_mul, toAdd_mul, evalModS, map_add]
  have hrep : toAdd (eD (∏ r : Fin m, ∏ l : Fin m, tripleV h3 (vV r) (vV l) (vV l) ^ μ r l)) =
      evalModS (p ^ d) zr (cpRep μ τ) := by
    rw [map_prod, toAdd_prod]
    unfold cpRep evalModS
    simp only [map_sum, map_mul, map_C, map_X, eval_C, eval_X]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_prod, toAdd_prod]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_zpow, toAdd_zpow, zsmul_eq_mul, htrip_ev r l l]
    rfl
  have hdist : toAdd (eD (∏ r : Fin m, ∏ l : Fin m, ∏ s : Fin m,
        tripleV h3 (vV r) (vV l) (vV s) ^ C3 r l s)) =
      evalModS (p ^ d) zr (cpDist C3 τ) := by
    rw [map_prod, toAdd_prod]
    unfold cpDist evalModS
    simp only [map_sum, map_mul, map_C, map_X, eval_C, eval_X]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_prod, toAdd_prod]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_prod, toAdd_prod]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_zpow, toAdd_zpow, zsmul_eq_mul, htrip_ev r l s]
    rfl
  change toAdd (eD ⟨(xA ^ W.n : commutator G), hnW xA⟩) + toAdd (eD (linTail h3 W.b xA vV)) +
    toAdd (eD (∏ k : Fin q, pairCentral h3 heW (vV ⟨2 * k.val, by omega⟩)
      (vV ⟨2 * k.val + 1, by omega⟩) ^ f k)) +
    (toAdd (eD (∏ r : Fin m, ∏ l : Fin m, tripleV h3 (vV r) (vV l) (vV l) ^ μ r l)) +
      toAdd (eD (∏ r : Fin m, ∏ l : Fin m, ∏ s : Fin m,
        tripleV h3 (vV r) (vV l) (vV s) ^ C3 r l s))) = _
  rw [h1, h2, h3p, hrep, hdist]
  rfl

/-- **Binary polarization hypothesis (`h2`).** When `p = 2`, `1 ≤ d`, and `gV` generates `V`, there
exist `a₀, b₀, c₀` with `b₀ ≠ c₀` and `τ a₀ b₀ c₀ + τ a₀ c₀ b₀` odd. -/
theorem centralPairs_h2 [Finite G] {d N_V : ℕ} (hP : IsPGroup 2 G) (hd : 1 ≤ d)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod (2 ^ d)))
    (gV : Fin N_V → G ⧸ commutator G)
    (hgen : Subgroup.closure (Set.range gV) = ⊤) :
    ∃ a₀ b₀ c₀ : Fin N_V, b₀ ≠ c₀ ∧
      ¬ (2 : ℤ) ∣ (((toAdd (eD (tripleV h3 (gV a₀) (gV b₀) (gV c₀)))).val : ℤ) +
        ((toAdd (eD (tripleV h3 (gV a₀) (gV c₀) (gV b₀)))).val : ℤ)) := by
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  have : NeZero (2 ^ d) := ⟨pow_ne_zero d (by norm_num)⟩
  set D2 : Subgroup (thirdLayer (⊤ : Subgroup G)) :=
    (powMonoidHom 2 : thirdLayer (⊤ : Subgroup G) →* thirdLayer (⊤ : Subgroup G)).range
  -- First show `tripleV (gV j₁) (gV j₂) (gV j₃)` cannot all lie in `D ^ 2`
  have hex : ∃ j₁ j₂ j₃ : Fin N_V, tripleV h3 (gV j₁) (gV j₂) (gV j₃) ∉ D2 := by
    by_contra hall
    push Not at hall
    have hV3 : ∀ u v w : G ⧸ commutator G, tripleV h3 u v w ∈ D2 := by
      have h3' : ∀ j₁ j₂ : Fin N_V, ∀ w : G ⧸ commutator G,
          tripleV h3 (gV j₁) (gV j₂) w ∈ D2 := fun j₁ j₂ w => by
        have hmem : w ∈ Subgroup.closure (Set.range gV) := hgen.symm ▸ Subgroup.mem_top w
        refine Subgroup.closure_induction (p := fun x _ => tripleV h3 (gV j₁) (gV j₂) x ∈ D2)
          ?_ (by simp) (fun _ _ _ _ hx hy => by rw [map_mul]; exact D2.mul_mem hx hy)
          (fun _ _ hx => by rw [map_inv]; exact D2.inv_mem hx) hmem
        rintro _ ⟨j₃, rfl⟩
        exact hall j₁ j₂ j₃
      have h2' : ∀ j₁ : Fin N_V, ∀ v w : G ⧸ commutator G,
          tripleV h3 (gV j₁) v w ∈ D2 := fun j₁ v w => by
        have hmem : v ∈ Subgroup.closure (Set.range gV) := hgen.symm ▸ Subgroup.mem_top v
        refine Subgroup.closure_induction (p := fun x _ => tripleV h3 (gV j₁) x w ∈ D2)
          ?_ (by simp)
          (fun _ _ _ _ hx hy => by
            rw [map_mul, MonoidHom.mul_apply]; exact D2.mul_mem hx hy)
          (fun _ _ hx => by rw [map_inv, MonoidHom.inv_apply]; exact D2.inv_mem hx) hmem
        rintro _ ⟨j₂, rfl⟩
        exact h3' j₁ j₂ w
      intro u v w
      have hmem : u ∈ Subgroup.closure (Set.range gV) := hgen.symm ▸ Subgroup.mem_top u
      refine Subgroup.closure_induction (p := fun x _ => tripleV h3 x v w ∈ D2)
        ?_ (by simp)
        (fun _ _ _ _ hx hy => by
          rw [map_mul, MonoidHom.mul_apply, MonoidHom.mul_apply]; exact D2.mul_mem hx hy)
        (fun _ _ hx => by
          rw [map_inv, MonoidHom.inv_apply, MonoidHom.inv_apply]; exact D2.inv_mem hx) hmem
      rintro _ ⟨j₁, rfl⟩
      exact h2' j₁ v w
    have hAV : ∀ (a : commutator G) (w : G ⧸ commutator G), bracketAV h3 a w ∈ D2 := fun a w => by
      let L : Subgroup G := (D2.comap ((bracketAV h3).flip w)).map (commutator G).subtype
      have hcomm_le : commutator G ≤ L := by
        change ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≤ L
        rw [Subgroup.commutator_le]
        intro x _ y _
        refine ⟨pairOf x y, ?_, rfl⟩
        change bracketAV h3 (pairOf x y) w ∈ D2
        rw [← tripleV_eq_bracketAV h3 x y w]
        exact hV3 _ _ w
      obtain ⟨a', ha', haeq⟩ := hcomm_le a.2
      have hsame : a' = a := Subtype.ext haeq
      rwa [← hsame]
    have hD2top : D2 = ⊤ := by
      rw [eq_top_iff, ← closure_bracketAV h3, Subgroup.closure_le]
      rintro _ ⟨a, v, rfl⟩
      exact hAV a v
    have htriv : ∀ t : thirdLayer (⊤ : Subgroup G), t = 1 :=
      eq_one_of_forall_exists_pow (hP.to_subgroup _) fun t => by
        obtain ⟨t', ht'⟩ := (hD2top ▸ Subgroup.mem_top t : t ∈ D2)
        exact ⟨t', ht'.symm⟩
    have h1 := htriv (eD.symm (ofAdd (1 : ZMod (2 ^ d))))
    have h2 := congrArg (fun z => toAdd (eD z)) h1
    simp only [MulEquiv.apply_symm_apply, toAdd_ofAdd, map_one, toAdd_one] at h2
    have hdvd : 2 ^ d ∣ 1 := (ZMod.natCast_eq_zero_iff 1 (2 ^ d)).mp (by simpa using h2)
    have h2le : 2 ≤ 2 ^ d := Nat.le_self_pow (by omega) 2
    have hle1 : 2 ^ d ≤ 1 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  obtain ⟨j₁, j₂, j₃, hj⟩ := hex
  have hodd : ¬ (2 : ℤ) ∣ ((toAdd (eD (tripleV h3 (gV j₁) (gV j₂) (gV j₃)))).val : ℤ) := by
    intro hdvd
    obtain ⟨c, hc⟩ := Int.ofNat_dvd.mp hdvd
    apply hj
    refine ⟨eD.symm (ofAdd (c : ZMod (2 ^ d))), ?_⟩
    apply eD.injective
    apply toAdd.injective
    simp only [powMonoidHom_apply, map_pow, MulEquiv.apply_symm_apply, toAdd_pow, toAdd_ofAdd,
      nsmul_eq_mul, ← Nat.cast_mul, ← hc, ZMod.natCast_zmod_val]
  have hne : j₁ ≠ j₂ := fun heq => by
    subst heq
    rw [tripleV_self, map_one, toAdd_one, ZMod.val_zero, Nat.cast_zero] at hodd
    exact hodd (dvd_zero 2)
  refine ⟨j₃, j₁, j₂, hne, ?_⟩
  have hjac := tripleV_jacobi h3 (gV j₁) (gV j₂) (gV j₃)
  have hsw := tripleV_swap h3 (gV j₂) (gV j₃) (gV j₁)
  -- `tripleV j₂ j₃ j₁ = (tripleV j₃ j₂ j₁)⁻¹`, so `j₁ j₂ j₃ + j₃ j₁ j₂ = j₃ j₂ j₁` in `ZMod (2^d)`
  have hjac_add : toAdd (eD (tripleV h3 (gV j₁) (gV j₂) (gV j₃))) +
      toAdd (eD (tripleV h3 (gV j₃) (gV j₁) (gV j₂))) =
      toAdd (eD (tripleV h3 (gV j₃) (gV j₂) (gV j₁))) := by
    have h1 := congrArg (fun z => toAdd (eD z)) hjac
    rw [hsw] at h1
    simp only [map_mul, map_inv, map_one, toAdd_mul, toAdd_inv, toAdd_one] at h1
    exact eq_of_sub_eq_zero (by linear_combination h1)
  have hmod2 : ((toAdd (eD (tripleV h3 (gV j₁) (gV j₂) (gV j₃)))).val : ZMod 2) =
      ((toAdd (eD (tripleV h3 (gV j₃) (gV j₁) (gV j₂)))).val : ZMod 2) +
        ((toAdd (eD (tripleV h3 (gV j₃) (gV j₂) (gV j₁)))).val : ZMod 2) := by
    have hdvd2 : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
    have h1 := congrArg (ZMod.castHom hdvd2 (ZMod 2)) hjac_add
    rw [map_add] at h1
    have hcast : ∀ x : ZMod (2 ^ d), ZMod.castHom hdvd2 (ZMod 2) x = (x.val : ZMod 2) := fun x => by
      rw [← map_natCast (ZMod.castHom hdvd2 (ZMod 2)), ZMod.natCast_zmod_val]
    simp only [hcast] at h1
    have h2z : ∀ x : ZMod 2, x + x = 0 := fun x => by fin_cases x <;> rfl
    linear_combination h1 - h2z ((toAdd (eD (tripleV h3 (gV j₃) (gV j₁) (gV j₂)))).val : ZMod 2)
  intro hdvd2
  apply hodd
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp ?_
  have h0 : ((((toAdd (eD (tripleV h3 (gV j₃) (gV j₁) (gV j₂)))).val : ℤ) +
      ((toAdd (eD (tripleV h3 (gV j₃) (gV j₂) (gV j₁)))).val : ℤ) : ℤ) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hdvd2
  push_cast at h0 ⊢
  rw [hmod2, h0]

/-- Transfer a `centralPairPoly = 0 mod p ^ d` density bound `≥ 1 / |commutator G|` on generator
coordinates `(Fin M_A ⊕ Fin m × Fin N_V)` to `FibreBoundWF G h3 W`. -/
theorem fibreBoundWF_of_centralPair_density {p m q d E M_A N_V : ℕ} [Fact p.Prime] [Finite G]
    (hq : 2 * q ≤ m) (hdE : d ≤ E) {W : WordForm m} {diag : Fin q → ℤ}
    (hsmith : IsSmithForm W q hq diag) {e : ℤ} {f : Fin q → ℤ} (hf : ∀ k, diag k = e * f k)
    (heW : ∀ a : commutator G, (a ^ e : G) ∈ thirdLayer (⊤ : Subgroup G))
    (hnW : ∀ a : commutator G, (a ^ W.n : G) ∈ thirdLayer (⊤ : Subgroup G))
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod (p ^ d)))
    (gA : Fin M_A → commutator G) (hgA : ∀ i, gA i ^ (p ^ E) = 1)
    (hsurjA : letI := derivedCommGroup h3
      letI : NeZero (p ^ E) := ⟨pow_ne_zero E (Fact.out : p.Prime).ne_zero⟩
      Function.Surjective (genHom gA hgA))
    (gV : Fin N_V → G ⧸ commutator G) (hgV : ∀ j, gV j ^ (p ^ E) = 1)
    (hsurjV : letI := commutatorQuotientCommGroup G
      letI : NeZero (p ^ E) := ⟨pow_ne_zero E (Fact.out : p.Prime).ne_zero⟩
      Function.Surjective (genHom gV hgV))
    (hpoly : letI := thirdLayerCommGroup h3
      let c : Fin m → Fin m → Fin m → ℤ := fun r l s => W.c (r.succ, l.succ, s.succ)
      let α : Fin M_A → ℤ := fun i =>
        (toAdd (eD ⟨(gA i ^ W.n : commutator G), hnW (gA i)⟩)).val
      let β : Fin M_A → Fin m → Fin N_V → ℤ := fun i r j =>
        W.b r * (toAdd (eD (bracketAV h3 (gA i) (gV j)))).val
      let γ : Fin q → Fin N_V → Fin N_V → ℤ := fun k j₁ j₂ =>
        f k * (toAdd (eD (pairCentral h3 heW (gV j₁) (gV j₂)))).val
      let μ : Fin m → Fin m → ℤ := fun r l => if r = l then 0 else c r l l - c l r l
      let C3 : Fin m → Fin m → Fin m → ℤ := fun r l s =>
        if r = l ∨ l = s ∨ r = s then 0 else c r l s
      let τ : Fin N_V → Fin N_V → Fin N_V → ℤ := fun j₁ j₂ j₃ =>
        (toAdd (eD (tripleV h3 (gV j₁) (gV j₂) (gV j₃)))).val
      (p ^ d) ^ Fintype.card (Fin M_A ⊕ (Fin m × Fin N_V)) ≤ Nat.card (commutator G) *
        (Finset.univ.filter fun z : Fin M_A ⊕ (Fin m × Fin N_V) → ZMod (p ^ d) =>
          evalModS (p ^ d) z (centralPairPoly hq α β γ μ C3 τ) = 0).card) :
    FibreBoundWF G h3 W := by
  classical
  have hp : p.Prime := Fact.out
  have := Fintype.ofFinite G
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  have : NeZero (p ^ E) := ⟨pow_ne_zero E hp.ne_zero⟩
  have : NeZero (p ^ d) := ⟨pow_ne_zero d hp.ne_zero⟩
  set σ := Fin M_A ⊕ (Fin m × Fin N_V)
  set N := Fintype.card σ
  let eσ : σ ≃ Fin N := Fintype.equivFin σ
  let red : ZMod (p ^ E) → ZMod (p ^ d) := ZMod.castHom (pow_dvd_pow p hdE) (ZMod (p ^ d))
  let c : Fin m → Fin m → Fin m → ℤ := fun r l s => W.c (r.succ, l.succ, s.succ)
  let α : Fin M_A → ℤ := fun i => (toAdd (eD ⟨(gA i ^ W.n : commutator G), hnW (gA i)⟩)).val
  let β : Fin M_A → Fin m → Fin N_V → ℤ := fun i r j =>
    W.b r * (toAdd (eD (bracketAV h3 (gA i) (gV j)))).val
  let γ : Fin q → Fin N_V → Fin N_V → ℤ := fun k j₁ j₂ =>
    f k * (toAdd (eD (pairCentral h3 heW (gV j₁) (gV j₂)))).val
  let μ : Fin m → Fin m → ℤ := fun r l => if r = l then 0 else c r l l - c l r l
  let C3 : Fin m → Fin m → Fin m → ℤ := fun r l s =>
    if r = l ∨ l = s ∨ r = s then 0 else c r l s
  let τ : Fin N_V → Fin N_V → Fin N_V → ℤ := fun j₁ j₂ j₃ =>
    (toAdd (eD (tripleV h3 (gV j₁) (gV j₂) (gV j₃)))).val
  let F := centralPairPoly hq α β γ μ C3 τ
  -- Step 1: lift density from `ZMod (p ^ d)` to `ZMod (p ^ E)`
  have hliftE : (p ^ E) ^ N ≤ Nat.card (commutator G) *
      (Finset.univ.filter fun z : σ → ZMod (p ^ E) =>
        evalModS (p ^ d) (fun s => red (z s)) F = 0).card := by
    have hcast := card_filter_castVec (N := N) (p := p) hdE
      (fun u : Fin N → ZMod (p ^ d) => evalModS (p ^ d) (u ∘ eσ) F = 0)
    have hbij_d : (Finset.univ.filter fun u : Fin N → ZMod (p ^ d) =>
        evalModS (p ^ d) (u ∘ eσ) F = 0).card =
        (Finset.univ.filter fun z : σ → ZMod (p ^ d) => evalModS (p ^ d) z F = 0).card :=
      Finset.card_bij (fun u _ => u ∘ eσ)
        (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
        (fun u₁ _ u₂ _ heq => funext fun i => by simpa using congrFun heq (eσ.symm i))
        (fun z hz => ⟨z ∘ eσ.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hcomp : (z ∘ eσ.symm) ∘ eσ = z := funext fun s => by simp
          rw [hcomp]; exact (Finset.mem_filter.mp hz).2⟩, funext fun s => by simp⟩)
    have hbij_E : (Finset.univ.filter fun z : Fin N → ZMod (p ^ E) =>
        evalModS (p ^ d) ((fun i => red (z i)) ∘ eσ) F = 0).card =
        (Finset.univ.filter fun z : σ → ZMod (p ^ E) =>
          evalModS (p ^ d) (fun s => red (z s)) F = 0).card :=
      Finset.card_bij (fun u _ => u ∘ eσ)
        (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
        (fun u₁ _ u₂ _ heq => funext fun i => by simpa using congrFun heq (eσ.symm i))
        (fun z hz => ⟨z ∘ eσ.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hcomp : ((fun i => red ((z ∘ eσ.symm) i)) ∘ eσ) = fun s => red (z s) :=
            funext fun s => by simp
          rw [hcomp]; exact (Finset.mem_filter.mp hz).2⟩, funext fun s => by simp⟩)
    rw [hbij_d, hbij_E] at hcast
    refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (pow_pos hp.pos d) N)
    calc (p ^ d) ^ N * (p ^ E) ^ N
        = (p ^ E) ^ N * (p ^ d) ^ N := mul_comm _ _
      _ ≤ (p ^ E) ^ N * (Nat.card (commutator G) *
            (Finset.univ.filter fun z : σ → ZMod (p ^ d) => evalModS (p ^ d) z F = 0).card) :=
          Nat.mul_le_mul_left _ hpoly
      _ = Nat.card (commutator G) * ((p ^ E) ^ N *
            (Finset.univ.filter fun z : σ → ZMod (p ^ d) => evalModS (p ^ d) z F = 0).card) := by
          ring
      _ = Nat.card (commutator G) * ((p ^ d) ^ N *
            (Finset.univ.filter fun z : σ → ZMod (p ^ E) =>
              evalModS (p ^ d) (fun s => red (z s)) F = 0).card) := by rw [← hcast]
      _ = (p ^ d) ^ N * (Nat.card (commutator G) *
            (Finset.univ.filter fun z : σ → ZMod (p ^ E) =>
              evalModS (p ^ d) (fun s => red (z s)) F = 0).card) := by ring
  -- Step 2: push forward along surjective `φ : Multiplicative (σ → ZMod (p^E)) →* A × (Fin m → V)`
  let φ : Multiplicative (σ → ZMod (p ^ E)) →* commutator G × (Fin m → G ⧸ commutator G) :=
    { toFun := fun z =>
        (genHom gA hgA (ofAdd (toAdd z ∘ Sum.inl)),
          fun r => genHom gV hgV (ofAdd (fun j => toAdd z (Sum.inr (r, j)))))
      map_one' := Prod.ext (map_one _) (funext fun _ => map_one _)
      map_mul' := fun z₁ z₂ => Prod.ext
        (map_mul (genHom gA hgA) (ofAdd (toAdd z₁ ∘ Sum.inl)) (ofAdd (toAdd z₂ ∘ Sum.inl)))
        (funext fun r => map_mul (genHom gV hgV)
          (ofAdd (fun j => toAdd z₁ (Sum.inr (r, j))))
          (ofAdd (fun j => toAdd z₂ (Sum.inr (r, j))))) }
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨a, v⟩
    obtain ⟨zA, hzA⟩ := hsurjA a
    choose zV hzV using fun r => hsurjV (v r)
    refine ⟨ofAdd (Sum.elim (toAdd zA) fun b => toAdd (zV b.1) b.2),
      Prod.ext ?_ (funext fun r => ?_)⟩
    · change genHom gA hgA (ofAdd (toAdd zA)) = a
      simpa using hzA
    · change genHom gV hgV (ofAdd (toAdd (zV r))) = v r
      simpa using hzV r
  let P_AV : commutator G × (Fin m → G ⧸ commutator G) → Prop := fun av =>
    wordValCentral h3 hq W heW hnW f av.1 av.2 = 1
  have hmatch : ∀ z : Multiplicative (σ → ZMod (p ^ E)),
      P_AV (φ z) ↔ evalModS (p ^ d) (fun s => red (toAdd z s)) F = 0 := fun z => by
    have hev := evalModS_centralPairPoly_eq_wordVal h3 hq hdE W f heW hnW eD gA hgA gV hgV (toAdd z)
    have h1 : P_AV (φ z) ↔ toAdd (eD (wordValCentral h3 hq W heW hnW f (φ z).1 (φ z).2)) = 0 :=
      ⟨fun h => by rw [show wordValCentral h3 hq W heW hnW f (φ z).1 (φ z).2 = 1 from h,
          map_one, toAdd_one],
       fun h => eD.injective (toAdd.injective (by rwa [map_one, toAdd_one]))⟩
    exact h1.trans (by rw [show toAdd (eD (wordValCentral h3 hq W heW hnW f (φ z).1 (φ z).2)) =
      evalModS (p ^ d) (fun s => red (toAdd z s)) F from hev])
  have hAV_card : Nat.card (commutator G × (Fin m → G ⧸ commutator G)) ≤
      Nat.card (commutator G) * Nat.card {av : commutator G × (Fin m → G ⧸ commutator G) //
        P_AV av} := by
    have hsf := card_filter_of_surjective_hom φ hφ_surj P_AV
    have hcardH : Fintype.card (Multiplicative (σ → ZMod (p ^ E))) = (p ^ E) ^ N := by
      rw [Fintype.card_congr Multiplicative.toAdd, Fintype.card_fun, ZMod.card]
    have hfilH : (Finset.univ.filter fun h : Multiplicative (σ → ZMod (p ^ E)) =>
        P_AV (φ h)).card =
        (Finset.univ.filter fun z : σ → ZMod (p ^ E) =>
          evalModS (p ^ d) (fun s => red (z s)) F = 0).card :=
      Finset.card_bij (fun h _ => toAdd h)
        (fun h hh => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hmatch h).mp (Finset.mem_filter.mp hh).2⟩)
        (fun _ _ _ _ heq => toAdd.injective heq)
        (fun z hz => ⟨ofAdd z, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hmatch (ofAdd z)).mpr (Finset.mem_filter.mp hz).2⟩, rfl⟩)
    rw [hcardH, hfilH] at hsf
    rw [Nat.card_eq_fintype_card (α := commutator G × (Fin m → G ⧸ commutator G)),
      Nat.card_eq_fintype_card (α := {av : commutator G × (Fin m → G ⧸ commutator G) // P_AV av}),
      Fintype.card_subtype]
    refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (pow_pos hp.pos E) N)
    calc Fintype.card (commutator G × (Fin m → G ⧸ commutator G)) * (p ^ E) ^ N
        ≤ Fintype.card (commutator G × (Fin m → G ⧸ commutator G)) *
            (Nat.card (commutator G) * (Finset.univ.filter fun z : σ → ZMod (p ^ E) =>
              evalModS (p ^ d) (fun s => red (z s)) F = 0).card) :=
          Nat.mul_le_mul_left _ hliftE
      _ = Nat.card (commutator G) *
            (Fintype.card (commutator G × (Fin m → G ⧸ commutator G)) *
              (Finset.univ.filter fun z : σ → ZMod (p ^ E) =>
                evalModS (p ^ d) (fun s => red (z s)) F = 0).card) := by ring
      _ = Nat.card (commutator G) *
            ((p ^ E) ^ N * (Finset.univ.filter fun k => P_AV k).card) := by rw [hsf]
      _ = (Nat.card (commutator G) * (Finset.univ.filter fun k => P_AV k).card) * (p ^ E) ^ N := by
          ring
  -- Step 3: pull back along `commutator G × (Fin m → G) →* commutator G × (Fin m → V)`
  let πV : (Fin m → G) →* (Fin m → G ⧸ commutator G) :=
    (QuotientGroup.mk' (commutator G)).compLeft (Fin m)
  let ψ : commutator G × (Fin m → G) →* commutator G × (Fin m → G ⧸ commutator G) :=
    MonoidHom.prodMap (MonoidHom.id _) πV
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨a, v⟩
    choose y hy using fun r => QuotientGroup.mk'_surjective (commutator G) (v r)
    exact ⟨(a, y), Prod.ext rfl (funext hy)⟩
  have hup := (density_of_pullback ψ hψ_surj P_AV (Nat.card (commutator G))).mpr hAV_card
  rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin] at hup
  have hG : Nat.card G ^ m ≤ Nat.card {xy : commutator G × (Fin m → G) // P_AV (ψ xy)} :=
    Nat.le_of_mul_le_mul_left hup Nat.card_pos
  refine hG.trans (Nat.card_le_card_of_injective
    (fun xy => ⟨((xy.1.1 : G), xy.1.2), ?_⟩) ?_)
  · rw [eval_eq_wordValCentral h3 hsmith hf heW hnW xy.1.1 xy.1.2]
    have h1 : wordValCentral h3 hq W heW hnW f xy.1.1
        (fun i => QuotientGroup.mk' (commutator G) (xy.1.2 i)) = 1 := xy.2
    rw [h1, Subgroup.coe_one]
  · intro a b hab
    have h : ((a.1.1 : G), a.1.2) = ((b.1.1 : G), b.1.2) := congrArg Subtype.val hab
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Subtype.ext (Prod.ext (Subtype.ext h1) h2)

end CentralWord

/-! ### 3. Section 18 main theorem -/

section Main

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G] (hP : IsPGroup p G)
  (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
include hP h3

/-- **Section 18 (central powers of residual commutators).** Let `G` be a finite `p`-group of
class at most three with cyclic third layer `D = [[G, G], G]`, and let `W` be a word form in
Smith form whose diagonal exponents kill `[G, G] ⧸ D` (i.e., `a ^ diag k ∈ D` for all `a ∈ [G, G]`).
Then `FibreBoundWF G h3 W` holds. -/
theorem fibreBoundWF_of_central_pairs (hcyc : IsCyclic (thirdLayer (⊤ : Subgroup G)))
    {m q : ℕ} {hq : 2 * q ≤ m} {W : WordForm m} {diag : Fin q → ℤ}
    (hsmith : IsSmithForm W q hq diag)
    (heW : ∀ k : Fin q, ∀ a : commutator G, (a ^ diag k : G) ∈ thirdLayer (⊤ : Subgroup G)) :
    FibreBoundWF G h3 W := by
  classical
  have hp : p.Prime := Fact.out
  have := Fintype.ofFinite G
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · exact fibreBoundWF_of_smith_absorbed hP h3 hcyc hsmith (Or.inl rfl)
  set e : ℤ := diag ⟨0, hq_pos⟩ with he_def
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
  let : CommGroup (commutator G ⧸ derivedThirdLayer G) := derivedThirdQuotCommGroup h3
  have heW0 : ∀ a : commutator G, (a ^ e : G) ∈ thirdLayer (⊤ : Subgroup G) := heW ⟨0, hq_pos⟩
  -- Absorbed case (§11)
  by_cases habs : (Int.gcd W.n (Monoid.exponent (commutator G)) : ℤ) ∣ e
  · exact fibreBoundWF_of_smith_absorbed hP h3 hcyc hsmith (Or.inr fun k =>
      dvd_trans habs (hsmith.2.1 ⟨0, hq_pos⟩ k (Fin.mk_le_of_le_val (Nat.zero_le _))))
  -- Otherwise `e = p ^ r * u` (`r ≥ 1`, `p ∤ u`) and `p ^ (r + 1) ∣ W.n`
  obtain ⟨r, u, he_fac, hu⟩ := exists_pow_mul_not_dvd (p := p) (hsmith.1 ⟨0, hq_pos⟩).ne'
  have he_fac' : e = ((p ^ r : ℕ) : ℤ) * u := he_def.trans he_fac
  obtain ⟨E_A_ord, hEA_ord⟩ := IsPGroup.iff_card.mp (hP.to_subgroup (commutator G))
  have hexp_dvd : Monoid.exponent (commutator G) ∣ p ^ E_A_ord := by
    rw [← hEA_ord]
    exact Monoid.exponent_dvd_of_forall_pow_eq_one fun a => pow_card_eq_one'
  obtain ⟨E_A, -, hEA⟩ := (Nat.dvd_prime_pow hp).mp hexp_dvd
  have hgcd_dvd : Int.gcd W.n (Monoid.exponent (commutator G)) ∣ p ^ E_A := by
    rw [← hEA]
    exact Nat.gcd_dvd_right _ _
  obtain ⟨s, hs_le, hs⟩ := (Nat.dvd_prime_pow hp).mp hgcd_dvd
  have hrs : r < s := by
    by_contra hge
    apply habs
    rw [hs, he_fac']
    exact dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (pow_dvd_pow p (by omega))) u
  have hps_n : ((p ^ s : ℕ) : ℤ) ∣ W.n := by
    rw [← hs]
    exact Int.gcd_dvd_left W.n (Monoid.exponent (commutator G))
  have hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n :=
    dvd_trans (Int.ofNat_dvd.mpr (pow_dvd_pow p (by omega))) hps_n
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr_eq : r = 0 := by omega
    rw [hr_eq, pow_zero, Nat.cast_one, one_mul] at he_fac'
    have hA_in_D : ∀ a : commutator G, (a : G) ∈ thirdLayer (⊤ : Subgroup G) := fun a => by
      obtain ⟨b, hb⟩ := isPGroup_surjective_zpow (hP.to_subgroup (commutator G)) hu a
      have hb' : (b : G) ^ u = (a : G) := by rw [← Subgroup.coe_zpow, hb]
      have h1 := heW0 b
      rwa [he_fac', hb'] at h1
    have hDbot : thirdLayer (⊤ : Subgroup G) = ⊥ := by
      rw [eq_bot_iff]
      refine Subgroup.commutator_le.mpr fun a ha y _ => ?_
      have h1 := congrArg Subtype.val (bracketAV_eq_one_of_mem_thirdLayer h3 (a := ⟨a, ha⟩)
        (hA_in_D ⟨a, ha⟩) (QuotientGroup.mk' (commutator G) y))
      exact Subgroup.mem_bot.mpr h1
    have hAexp1 : Monoid.exponent (commutator G) = 1 :=
      Nat.eq_one_of_dvd_one (Monoid.exponent_dvd_of_forall_pow_eq_one fun a => by
        rw [pow_one]
        exact Subtype.ext (Subgroup.mem_bot.mp (hDbot ▸ hA_in_D a)))
    rw [hAexp1] at habs
    exact habs (by simp)
  have hpe : (p : ℤ) ∣ e := dvd_trans (Int.ofNat_dvd.mpr (dvd_pow_self p (by omega))) ⟨u, he_fac'⟩
  have hpn : (p : ℤ) ∣ W.n :=
    dvd_trans (Int.ofNat_dvd.mpr (dvd_pow_self p (Nat.succ_ne_zero r))) hpr1_n
  -- Cyclic action (§15)
  by_cases hact : IsCyclic (actionMod h3 e).range
  · exact fibreBoundWF_of_cyclic_action h3 hP hcyc hsmith hq_pos hpn hpe hact
  -- `endpointPower h3 e = ⊥`, so `|(thirdLayerMod h3 e).range| = |D| = p ^ d`
  have hbot : endpointPower h3 e = ⊥ := endpointPower_eq_bot_of_mem_thirdLayer h3 heW0
  obtain ⟨d, hd_card, ⟨eD⟩⟩ := exists_mulEquiv_zmod_pow_of_isCyclic (hP.to_subgroup _) hcyc
  have hmod_card : Nat.card (thirdLayerMod h3 e).range = p ^ d := by
    rw [← hd_card]
    refine Nat.card_congr (Equiv.ofBijective (thirdLayerMod h3 e).rangeRestrict
      ⟨fun d₁ d₂ h => ?_, (thirdLayerMod h3 e).rangeRestrict_surjective⟩).symm
    have h1 : thirdLayerMod h3 e (d₁ * d₂⁻¹) = 1 := by
      rw [map_mul, map_inv, mul_inv_eq_one]
      exact congrArg Subtype.val h
    have h2 : Subgroup.inclusion thirdLayer_le_commutator (d₁ * d₂⁻¹) ∈ endpointPower h3 e :=
      (QuotientGroup.eq_one_iff _).mp h1
    rw [hbot] at h2
    have h2' : Subgroup.inclusion thirdLayer_le_commutator (d₁ * d₂⁻¹) = 1 :=
      Subgroup.mem_bot.mp h2
    exact eq_of_mul_inv_eq_one (Subgroup.inclusion_injective _ h2')
  -- One central digit (§17) handles `d ≤ 1`
  by_cases hd1 : d ≤ 1
  · refine fibreBoundWF_of_one_digit hP h3 hcyc hsmith hq_pos hr_pos he_fac hu hpr1_n ?_
    rw [hmod_card]
    exact (Nat.pow_le_pow_right hp.pos hd1).trans (by rw [pow_one])
  have hd2 : 2 ≤ d := by omega
  -- `a ^ W.n ∈ D` follows automatically from `a ^ e ∈ D`, `p ∤ u`, and `p ^ r ∣ W.n`
  have hnW : ∀ a : commutator G, (a ^ W.n : G) ∈ thirdLayer (⊤ : Subgroup G) := fun a => by
    have hprW : ∀ b : commutator G, (b ^ ((p ^ r : ℕ) : ℤ) : G) ∈ thirdLayer (⊤ : Subgroup G) :=
      fun b => by
        obtain ⟨c, hc⟩ := isPGroup_surjective_zpow (hP.to_subgroup (commutator G)) hu b
        have hc' : (c : G) ^ u = (b : G) := by rw [← Subgroup.coe_zpow, hc]
        have h1 := heW0 c
        rw [he_fac', mul_comm, zpow_mul, hc'] at h1
        exact h1
    obtain ⟨k, hk⟩ := dvd_trans (Int.ofNat_dvd.mpr (pow_dvd_pow p (Nat.le_succ r))) hpr1_n
    have h1 := Subgroup.zpow_mem (thirdLayer (⊤ : Subgroup G)) (hprW a) k
    rw [← zpow_mul, ← hk] at h1
    exact h1
  choose f hf using fun k => hsmith.2.1 ⟨0, hq_pos⟩ k (Fin.mk_le_of_le_val (Nat.zero_le _))
  -- Dimension inequalities `d + 1 ≤ m_W`, `1 ≤ ℓ`, `ℓ * d ≤ m_W`
  obtain ⟨m_W, ℓ, hm_W, hℓ_card, hd1_le, hℓ_pos, hℓd_le⟩ :=
    centralPairs_dim_ineqs hP h3 hcyc hd2 hd_card hbot hact
  have hA_card : Nat.card (commutator G) = p ^ (d + m_W) := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (derivedThirdLayer G)
    have hDsub : Nat.card (derivedThirdLayer G) = p ^ d := by
      rw [← hd_card]
      exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe thirdLayer_le_commutator).toEquiv
    rw [hlag, hm_W, hDsub, pow_add, mul_comm]
  -- Pick generators for `A = commutator G`
  obtain ⟨M_A, E_1, hdE1, gA, hgA, hsurjA⟩ :=
    exists_surjective_genHom (p := p) (hP.to_subgroup (commutator G)) d
  by_cases hmW4 : 4 ≤ m_W
  · -- §18.1: `m_W ≥ 4` with arbitrary generators of `V`
    obtain ⟨N_V, E_2, hdE2, gV, hgV, hsurjV⟩ :=
      exists_surjective_genHom (p := p) (hP.to_quotient (commutator G)) d
    let E := max E_1 E_2
    have hdE : d ≤ E := le_trans hdE1 (le_max_left E_1 E_2)
    have : NeZero (p ^ E) := ⟨pow_ne_zero E hp.ne_zero⟩
    have : NeZero (p ^ E_1) := ⟨pow_ne_zero E_1 hp.ne_zero⟩
    have : NeZero (p ^ E_2) := ⟨pow_ne_zero E_2 hp.ne_zero⟩
    have hgA' : ∀ i, gA i ^ (p ^ E) = 1 := fun i => by
      have hpow : p ^ E = p ^ E_1 * p ^ (E - E_1) := by
        rw [← pow_add, Nat.add_sub_of_le (le_max_left E_1 E_2)]
      rw [hpow, pow_mul, hgA i, one_pow]
    have hgV' : ∀ j, gV j ^ (p ^ E) = 1 := fun j => by
      have hpow : p ^ E = p ^ E_2 * p ^ (E - E_2) := by
        rw [← pow_add, Nat.add_sub_of_le (le_max_right E_1 E_2)]
      rw [hpow, pow_mul, hgV j, one_pow]
    have hgenA : Subgroup.closure (Set.range gA) = ⊤ := eq_top_iff.mpr fun a _ => by
      obtain ⟨z, rfl⟩ := hsurjA a
      rw [show z = ofAdd (toAdd z) from rfl, genHom_apply]
      exact Subgroup.prod_mem _ fun i _ =>
        Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_range_self i)) _
    have hgenV : Subgroup.closure (Set.range gV) = ⊤ := eq_top_iff.mpr fun v _ => by
      obtain ⟨z, rfl⟩ := hsurjV v
      rw [show z = ofAdd (toAdd z) from rfl, genHom_apply]
      exact Subgroup.prod_mem _ fun j _ =>
        Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_range_self j)) _
    refine fibreBoundWF_of_centralPair_density h3 hq hdE hsmith hf heW0 hnW eD gA hgA'
      (genHom_surjective_of_closure_eq_top gA hgA' hgenA) gV hgV'
      (genHom_surjective_of_closure_eq_top gV hgV' hgenV) ?_
    rw [hA_card]
    refine card_zeros_centralPair_ge hq _ _ _ _ (fun r => by simp) _ (fun r l s h => by simp [h])
      _ (fun hp2 => ?_) hmW4
    subst hp2
    exact centralPairs_h2 h3 hP (by omega) eD gV hgenV
  · -- §18.2: `m_W < 4` forces `d = 2, m_W = 3, ℓ = 1`
    have hd_eq2 : d = 2 := by omega
    have hmW_eq3 : m_W = 3 := by omega
    have hℓ_eq1 : ℓ = 1 := by
      have h1 : ℓ * 2 ≤ 3 := by rwa [hd_eq2, hmW_eq3] at hℓd_le
      omega
    subst hd_eq2
    -- Build `K`-adapted generators `gV : Fin (L + 1) → V` with `gV 0 ∉ K` and `gV j.succ ∈ K`
    set K : Subgroup (G ⧸ commutator G) := (bracketWVModP p h3).ker
    have hK_idx : K.index = p := by
      have h1 : Nat.card ((G ⧸ commutator G) ⧸ K) = Nat.card (bracketWVModP p h3).range :=
        Nat.card_congr (QuotientGroup.quotientKerEquivRange (bracketWVModP p h3)).toEquiv
      change Nat.card ((G ⧸ commutator G) ⧸ K) = p
      rw [h1, hℓ_card, hℓ_eq1, pow_one]
    have hy₀_ex : ∃ y₀ : G ⧸ commutator G, y₀ ∉ K := by
      by_contra hall
      push Not at hall
      have htop : K = ⊤ := eq_top_iff.mpr fun v _ => hall v
      rw [htop, Subgroup.index_top] at hK_idx
      exact hp.ne_one hK_idx.symm
    obtain ⟨y₀, hy₀⟩ := hy₀_ex
    set L := Fintype.card K
    let eK : K ≃ Fin L := Fintype.equivFin K
    let gV : Fin (L + 1) → G ⧸ commutator G := Fin.cons y₀ fun j => (eK.symm j : G ⧸ commutator G)
    have hgenV : Subgroup.closure (Set.range gV) = ⊤ := by
      set S := Subgroup.closure (Set.range gV)
      have hKS : K ≤ S := fun k hk =>
        Subgroup.subset_closure (Set.mem_range.mpr ⟨(eK ⟨k, hk⟩).succ, by simp [gV]⟩)
      have hyS : y₀ ∈ S := Subgroup.subset_closure (Set.mem_range_self (0 : Fin (L + 1)))
      have hlt : K < S := lt_of_le_of_ne hKS fun h => hy₀ (h ▸ hyS)
      have hidx_dvd : S.index ∣ K.index := Subgroup.index_dvd_of_le hKS
      rw [hK_idx] at hidx_dvd
      rcases (Nat.dvd_prime hp).mp hidx_dvd with hS1 | hSp
      · exact Subgroup.index_eq_one.mp hS1
      · exfalso
        have hrel := Subgroup.relIndex_mul_index hKS
        rw [hK_idx, hSp] at hrel
        have hrel1 : K.relIndex S = 1 :=
          Nat.eq_of_mul_eq_mul_right hp.pos (by simpa using hrel)
        have htopS : K.subgroupOf S = ⊤ := Subgroup.index_eq_one.mp hrel1
        have hSK : S ≤ K := fun s hs =>
          Subgroup.mem_subgroupOf.mp (htopS.symm ▸ Subgroup.mem_top (⟨s, hs⟩ : S))
        exact hlt.ne (le_antisymm hKS hSK)
    obtain ⟨E_2, hE2⟩ := isPGroup_iff_exists_pow_pow_eq_one.mp (hP.to_quotient (commutator G))
    let E := max E_1 E_2
    have hdE : 2 ≤ E := le_trans hdE1 (le_max_left E_1 E_2)
    have : NeZero (p ^ E) := ⟨pow_ne_zero E hp.ne_zero⟩
    have : NeZero (p ^ E_1) := ⟨pow_ne_zero E_1 hp.ne_zero⟩
    have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    have hgA' : ∀ i, gA i ^ (p ^ E) = 1 := fun i => by
      have hpow : p ^ E = p ^ E_1 * p ^ (E - E_1) := by
        rw [← pow_add, Nat.add_sub_of_le (le_max_left E_1 E_2)]
      rw [hpow, pow_mul, hgA i, one_pow]
    have hgV' : ∀ j : Fin (L + 1), gV j ^ (p ^ E) = 1 := fun j => by
      have hpow : p ^ E = p ^ E_2 * p ^ (E - E_2) := by
        rw [← pow_add, Nat.add_sub_of_le (le_max_right E_1 E_2)]
      rw [hpow, pow_mul, hE2 (gV j), one_pow]
    have hgenA : Subgroup.closure (Set.range gA) = ⊤ := eq_top_iff.mpr fun a _ => by
      obtain ⟨z, rfl⟩ := hsurjA a
      rw [show z = ofAdd (toAdd z) from rfl, genHom_apply]
      exact Subgroup.prod_mem _ fun i _ =>
        Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_range_self i)) _
    -- Membership in `D ^ p` translates to `p ∣ (toAdd (eD d)).val`
    have hdvd_of_mem_Dp : ∀ t : thirdLayer (⊤ : Subgroup G),
        t ∈ (powMonoidHom p : thirdLayer (⊤ : Subgroup G) →* thirdLayer (⊤ : Subgroup G)).range →
          (p : ℤ) ∣ ((toAdd (eD t)).val : ℤ) := by
      rintro t ⟨s, rfl⟩
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_
      have hdvd2 : p ∣ p ^ 2 := dvd_pow_self p (by norm_num)
      have h1 : ZMod.castHom hdvd2 (ZMod p) (toAdd (eD (s ^ p))) = 0 := by
        rw [map_pow, toAdd_pow, nsmul_eq_mul, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
      rw [← ZMod.natCast_zmod_val (toAdd (eD (s ^ p))), map_natCast] at h1
      simp [powMonoidHom_apply] at h1 ⊢
    have hK_mem_Dp : ∀ (a : commutator G) (j : Fin L),
        bracketAV h3 a (gV j.succ) ∈
          (powMonoidHom p : thirdLayer (⊤ : Subgroup G) →* thirdLayer (⊤ : Subgroup G)).range := by
      intro a j
      have hjK : gV j.succ ∈ K := (eK.symm j).2
      have h1 := DFunLike.congr_fun hjK (QuotientGroup.mk' (derivedThirdLayer G) a)
      exact (QuotientGroup.eq_one_iff _).mp h1
    have htrip_Dp_right : ∀ (j₁ j₂ : Fin (L + 1)) (j₃ : Fin L),
        tripleV h3 (gV j₁) (gV j₂) (gV j₃.succ) ∈
          (powMonoidHom p : thirdLayer (⊤ : Subgroup G) →* thirdLayer (⊤ : Subgroup G)).range := by
      intro j₁ j₂ j₃
      obtain ⟨x₁, hx₁⟩ := QuotientGroup.mk'_surjective (commutator G) (gV j₁)
      obtain ⟨x₂, hx₂⟩ := QuotientGroup.mk'_surjective (commutator G) (gV j₂)
      rw [← hx₁, ← hx₂, tripleV_eq_bracketAV h3 x₁ x₂]
      exact hK_mem_Dp (pairOf x₁ x₂) j₃
    refine fibreBoundWF_of_centralPair_density h3 hq hdE hsmith hf heW0 hnW eD gA hgA'
      (genHom_surjective_of_closure_eq_top gA hgA' hgenA) gV hgV'
      (genHom_surjective_of_closure_eq_top gV hgV' hgenV) ?_
    rw [hA_card, hmW_eq3]
    refine card_zeros_centralPair_small_ge hq _ _ _ _ (fun r => by simp) _
      (fun r l s h => by simp [h]) _
      (fun i r j => dvd_mul_of_dvd_right (hdvd_of_mem_Dp _ (hK_mem_Dp (gA i) j)) (W.b r))
      (fun k => by
        rw [pairCentral_self, map_one, toAdd_one, ZMod.val_zero, Nat.cast_zero, mul_zero]
        exact dvd_zero _)
      (fun j₁ j₂ j₃ hne => ?_) (fun hp2 => ?_)
    · -- `hτ_ne`: `tripleV (gV j₁) (gV j₂) (gV j₃) ∈ D ^ p` unless exactly one index is nonzero
      refine hdvd_of_mem_Dp _ ?_
      cases j₃ using Fin.cases with
      | succ j₃' => exact htrip_Dp_right j₁ j₂ j₃'
      | zero =>
        cases j₁ using Fin.cases with
        | zero =>
          cases j₂ using Fin.cases with
          | zero => rw [tripleV_self]; exact one_mem _
          | succ j₂' => simp [Fin.succ_ne_zero] at hne
        | succ j₁' =>
          cases j₂ using Fin.cases with
          | zero => simp [Fin.succ_ne_zero] at hne
          | succ j₂' =>
            have h1 := htrip_Dp_right j₂'.succ 0 j₁'
            have h2 := htrip_Dp_right 0 j₁'.succ j₂'
            have hjac := tripleV_jacobi h3 (gV j₁'.succ) (gV j₂'.succ) (gV 0)
            have heq : tripleV h3 (gV j₁'.succ) (gV j₂'.succ) (gV 0) =
                (tripleV h3 (gV j₂'.succ) (gV 0) (gV j₁'.succ) *
                  tripleV h3 (gV 0) (gV j₁'.succ) (gV j₂'.succ))⁻¹ :=
              eq_inv_of_mul_eq_one_left (by rw [← mul_assoc]; exact hjac)
            rw [heq]
            exact Subgroup.inv_mem _ (Subgroup.mul_mem _ h1 h2)
    · subst hp2
      exact centralPairs_h2 h3 hP (by omega) eD gV hgenV

end Main

end AmitClass3Rank2
