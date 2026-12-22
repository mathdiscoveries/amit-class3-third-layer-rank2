/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.OneDigitForms
public import AmitClass3Rank2.OneDigitTarget

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 17: one central digit at every rank

Let `G` be a finite `p`-group of class at most three with cyclic third layer `D = [[G, G], G]`,
and let a word form be in Smith form with first pair exponent `e = p ^ r * u` (`r ≥ 1`, `p ∤ u`)
and `p ^ (r + 1) ∣ n`. If `|D / D ^ e| ≤ p` (one central digit modulo `D ^ e`), then the identity
fibre has at least the average size.

1. `card_quot_pow_eq_card_ker`, `index_pow_sup_ker_eq_card_range_inf_ker`,
   `card_hom_le_of_exp_prime`: finite abelian `p`-group index and homomorphism counts.
2. `oneDigit_thirdLayer_props`: when `|D / D ^ e| = p`, elements outside `ker (actionMod h3 e)`
   pair `[G, G]` onto `D`; when `|D ^ e| > 1`, `r = 1` and `D[p] ≤ D ^ e`.
3. `pairPowMod_props`: the pairing `V × V → E ⧸ (D₁ ⊔ E ^ p)` is alternating, generates the
   quotient, and kills `V ^ p ⊔ V[N]`.
4. `fibreBoundWF_of_one_digit`: the Section 17 bound for all ranks and primes, combining the
   two-scalar count, the joint count, and the mixed count of `OneDigitForms`.
-/

public section

namespace AmitClass3Rank2

open scoped commutatorElement

/-! ### 1. Finite abelian `p`-group indices and homomorphism bounds -/

/-- For a finite abelian group `M`, `|M ⧸ M ^ N| = |M[N]|`. -/
theorem card_quot_pow_eq_card_ker {M : Type*} [CommGroup M] [Finite M] (N : ℕ) :
    Nat.card (M ⧸ (powMonoidHom N : M →* M).range) =
      Nat.card (powMonoidHom N : M →* M).ker := by
  let ψ : M →* M := powMonoidHom N
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.range
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker
  have h3 := Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv
  refine Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := ψ.range)) ?_
  calc Nat.card (M ⧸ ψ.range) * Nat.card ψ.range = Nat.card M := h1.symm
    _ = Nat.card (M ⧸ ψ.ker) * Nat.card ψ.ker := h2
    _ = Nat.card ψ.ker * Nat.card ψ.range := by rw [h3, mul_comm]

/-- For a finite abelian group `M`, `[M : M ^ p ⊔ M[N]] = |(M ^ N)[p]|`. -/
theorem index_pow_sup_ker_eq_card_range_inf_ker {M : Type*} [CommGroup M] [Finite M] (p N : ℕ) :
    ((powMonoidHom p : M →* M).range ⊔ (powMonoidHom N : M →* M).ker).index =
      Nat.card ((powMonoidHom N : M →* M).range ⊓
        (powMonoidHom p : M →* M).ker : Subgroup M) := by
  let VN : Subgroup M := (powMonoidHom N : M →* M).range
  let μ : VN →* VN := powMonoidHom p
  have hμker : Nat.card μ.ker = Nat.card ((powMonoidHom N : M →* M).range ⊓
      (powMonoidHom p : M →* M).ker : Subgroup M) := by
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.1.2, by
          have h : (x.1 : VN) ^ p = 1 := x.2
          exact congrArg Subtype.val h⟩
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, Subtype.ext y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hμidx : Nat.card (VN ⧸ μ.range) = Nat.card μ.ker := card_quot_pow_eq_card_ker (M := VN) p
  let π : M →* VN ⧸ μ.range :=
    (QuotientGroup.mk' μ.range).comp (powMonoidHom N : M →* M).rangeRestrict
  have hsurj : Function.Surjective π :=
    (QuotientGroup.mk'_surjective μ.range).comp (powMonoidHom N : M →* M).rangeRestrict_surjective
  have hker : π.ker = (powMonoidHom p : M →* M).range ⊔ (powMonoidHom N : M →* M).ker := by
    ext v
    change QuotientGroup.mk ((powMonoidHom N : M →* M).rangeRestrict v) = 1 ↔ _
    rw [QuotientGroup.eq_one_iff]
    constructor
    · rintro ⟨⟨_, w, rfl⟩, hw⟩
      have hvw : (w ^ N) ^ p = v ^ N := congrArg Subtype.val hw
      refine Subgroup.mem_sup.mpr ⟨w ^ p, ⟨w, rfl⟩, (w ^ p)⁻¹ * v, ?_, mul_inv_cancel_left _ _⟩
      change ((w ^ p)⁻¹ * v) ^ N = 1
      rw [mul_pow, inv_pow, ← pow_mul, mul_comm p N, pow_mul, hvw, inv_mul_cancel]
    · intro hv
      obtain ⟨_, ⟨w, rfl⟩, z, hz, rfl⟩ := Subgroup.mem_sup.mp hv
      have hz' : z ^ N = 1 := hz
      refine ⟨⟨w ^ N, w, rfl⟩, Subtype.ext ?_⟩
      change (w ^ N) ^ p = (w ^ p * z) ^ N
      rw [mul_pow, hz', mul_one, ← pow_mul, mul_comm N p, pow_mul]
  rw [← hker, ← hμker, ← hμidx]
  exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hsurj).toEquiv

/-- If `Q` has exponent `p` and `|D| = p`, then `|Hom(Q, D)| ≤ |Q|`. -/
theorem card_hom_le_of_exp_prime {p : ℕ} [Fact p.Prime] {Q D : Type*} [CommGroup Q] [CommGroup D]
    [Finite Q] [Finite D] (hQ : ∀ x : Q, x ^ p = 1) (hD : Nat.card D = p) :
    Nat.card (Q →* D) ≤ Nat.card Q := by
  let : Module (ZMod p) (Additive Q) := AddCommGroup.zmodModule (n := p) fun x =>
    congrArg Additive.ofMul (hQ x.toMul)
  have : Finite (Additive Q) := ‹Finite Q›
  let b := Module.finBasis (ZMod p) (Additive Q)
  let k := Module.finrank (ZMod p) (Additive Q)
  have hcardQ : Nat.card Q = p ^ k := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Additive Q)
    rw [Nat.card_zmod] at h
    exact h
  have hcardF : Nat.card (Fin k → D) = Nat.card Q := by
    rw [Nat.card_fun, hD, Nat.card_eq_fintype_card, Fintype.card_fin, hcardQ]
  rw [← hcardF]
  refine Nat.card_le_card_of_injective (fun (f : Q →* D) (i : Fin k) => f (b i).toMul) ?_
  intro f g hfg
  refine MonoidHom.ext fun q => ?_
  have hq : Additive.ofMul q = ∑ i : Fin k, (b.repr (Additive.ofMul q) i).val • b i := by
    refine (b.sum_repr (Additive.ofMul q)).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  have h1 := congrArg (MonoidHom.toAdditive f) hq
  have h2 := congrArg (MonoidHom.toAdditive g) hq
  rw [map_sum] at h1 h2
  refine Additive.ofMul.injective ?_
  change MonoidHom.toAdditive f (Additive.ofMul q) = MonoidHom.toAdditive g (Additive.ofMul q)
  rw [h1, h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_nsmul, map_nsmul]
  exact congrArg ((b.repr (Additive.ofMul q) i).val • ·) (congrArg Additive.ofMul (congrFun hfg i))

/-! ### 2. Cyclic third-layer properties and action index bounds -/

section ThirdLayer

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G] (hP : IsPGroup p G)
  (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
include hP h3

/-- Structure of a cyclic third layer when `|D / D ^ e| = p`: elements outside `ker (actionMod)`
pair `[G, G]` onto `D`, and when `|D ^ e| > 1`, we have `r = 1` and `D[p] ≤ D ^ e`. -/
theorem oneDigit_thirdLayer_props (hcyc : IsCyclic (thirdLayer (⊤ : Subgroup G))) {r : ℕ}
    (hr : 1 ≤ r) {e u : ℤ} (he : e = ((p ^ r : ℕ) : ℤ) * u) (hu : ¬ (p : ℤ) ∣ u)
    (ht : Nat.card (thirdLayerMod h3 e).range = p) :
    (Nat.card (endpointPower h3 e) ≠ 1 →
        r = 1 ∧ ∀ d : thirdLayer (⊤ : Subgroup G), d ^ p = 1 → thirdLayerMod h3 e d = 1) ∧
      ∀ v : G ⧸ commutator G,
        (letI := endpointQuotCommGroup h3 e; v ∉ (actionMod h3 e).ker) →
        Function.Surjective (fun a => bracketAV h3 a v) := by
  have hp : p.Prime := Fact.out
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
  have hDP : IsPGroup p (thirdLayer (⊤ : Subgroup G)) := hP.to_subgroup _
  have hker_card : Nat.card (thirdLayerMod h3 e).ker = Nat.card (endpointPower h3 e) := by
    refine Nat.card_congr
      { toFun := fun d => ⟨Subgroup.inclusion thirdLayer_le_commutator d.1,
          (QuotientGroup.eq_one_iff _).mp d.2⟩
        invFun := fun a => ⟨⟨a.1.1, by
            obtain ⟨d, hd⟩ := (mem_endpointPower h3).mp a.2
            exact hd ▸ Subgroup.zpow_mem _ d.2 e⟩,
          (QuotientGroup.eq_one_iff _).mpr a.2⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
  have hDcard : Nat.card (thirdLayer (⊤ : Subgroup G)) = p * Nat.card (endpointPower h3 e) := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (thirdLayerMod h3 e).ker
    have h2 := Nat.card_congr (QuotientGroup.quotientKerEquivRange (thirdLayerMod h3 e)).toEquiv
    rw [h2, ht, hker_card] at h1
    exact h1
  have hker_eq : (thirdLayerMod h3 e).ker =
      (powMonoidHom (p ^ r) :
        thirdLayer (⊤ : Subgroup G) →* thirdLayer (⊤ : Subgroup G)).range := by
    ext d
    change QuotientGroup.mk (Subgroup.inclusion thirdLayer_le_commutator d) = 1 ↔ _
    rw [QuotientGroup.eq_one_iff, mem_endpointPower h3]
    constructor
    · rintro ⟨d', hd'⟩
      refine ⟨d' ^ u, Subtype.ext ?_⟩
      rw [powMonoidHom_apply, Subgroup.coe_pow, Subgroup.coe_zpow, ← zpow_natCast, ← zpow_mul,
        mul_comm u _, ← he, hd']
      rfl
    · rintro ⟨d₀, rfl⟩
      obtain ⟨d', hd'⟩ := isPGroup_surjective_zpow hDP hu d₀
      refine ⟨d', ?_⟩
      have h1 : d' ^ e = d₀ ^ p ^ r := by
        rw [he, mul_comm ((p ^ r : ℕ) : ℤ) u, zpow_mul, hd', zpow_natCast]
      rw [← Subgroup.coe_zpow, h1]
      rfl
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hDP
  have hord : orderOf g = p ^ n := by
    rw [← Nat.card_zpowers, Nat.card_congr (Equiv.subtypeUnivEquiv hg), hn]
  have hrange_zpow : (powMonoidHom (p ^ r) : thirdLayer (⊤ : Subgroup G) →*
      thirdLayer (⊤ : Subgroup G)).range = Subgroup.zpowers (g ^ p ^ r) := by
    ext d
    constructor
    · rintro ⟨d', rfl⟩
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg d')
      refine Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩
      rw [powMonoidHom_apply, ← zpow_natCast, ← zpow_mul, mul_comm ((p ^ r : ℕ) : ℤ) k, zpow_mul,
        zpow_natCast]
    · intro hd
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hd
      refine ⟨g ^ k, ?_⟩
      rw [powMonoidHom_apply, ← zpow_natCast, ← zpow_mul, mul_comm k ((p ^ r : ℕ) : ℤ), zpow_mul,
        zpow_natCast]
  have hend_card : Nat.card (endpointPower h3 e) = orderOf (g ^ p ^ r) := by
    rw [← hker_card, hker_eq, hrange_zpow, Nat.card_zpowers]
  have hpart1 : Nat.card (endpointPower h3 e) ≠ 1 →
      r = 1 ∧ 2 ≤ n ∧ ∀ d : thirdLayer (⊤ : Subgroup G), d ^ p = 1 → thirdLayerMod h3 e d = 1 := by
    intro hne1
    have hpow_ord : orderOf (g ^ p ^ r) = p ^ n / Nat.gcd (p ^ n) (p ^ r) := by
      rw [orderOf_pow' g (pow_ne_zero r hp.ne_zero), hord]
    have hrn : r < n := by
      by_contra hle
      push Not at hle
      have hgcd : Nat.gcd (p ^ n) (p ^ r) = p ^ n := Nat.gcd_eq_left (pow_dvd_pow p hle)
      rw [hend_card, hpow_ord, hgcd, Nat.div_self (pow_pos hp.pos n)] at hne1
      exact hne1 rfl
    have hgcd : Nat.gcd (p ^ n) (p ^ r) = p ^ r := Nat.gcd_eq_right (pow_dvd_pow p hrn.le)
    have hend_pow : Nat.card (endpointPower h3 e) = p ^ (n - r) := by
      rw [hend_card, hpow_ord, hgcd, Nat.pow_div hrn.le hp.pos]
    have hpn_eq : p ^ n = p ^ (n - r + 1) := by
      rw [← hn, hDcard, hend_pow, pow_succ', mul_comm]
    have hneq : n = n - r + 1 := Nat.pow_right_injective hp.two_le hpn_eq
    have hr1 : r = 1 := by omega
    have hn2 : 2 ≤ n := by omega
    refine ⟨hr1, hn2, fun d hd => ?_⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg d)
    have hgk : g ^ (k * (p : ℤ)) = 1 := by rw [zpow_mul, zpow_natCast, hd]
    have hdvd : (p ^ n : ℤ) ∣ k * (p : ℤ) := by
      have h1 := orderOf_dvd_iff_zpow_eq_one.mpr hgk
      rwa [hord, Nat.cast_pow] at h1
    have hpn_split : (p ^ n : ℤ) = (p ^ (n - 1) : ℤ) * (p : ℤ) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [hpn_split] at hdvd
    have hpne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hpk1 : (p ^ (n - 1) : ℤ) ∣ k := (mul_dvd_mul_iff_right hpne).mp hdvd
    have hpk : (p : ℤ) ∣ k := dvd_trans (dvd_pow_self (p : ℤ) (by omega)) hpk1
    obtain ⟨m, rfl⟩ := hpk
    have hmem : g ^ ((p : ℤ) * m) ∈ (thirdLayerMod h3 e).ker := by
      rw [hker_eq, hr1, pow_one]
      exact ⟨g ^ m, by rw [powMonoidHom_apply, ← zpow_natCast, ← zpow_mul, mul_comm]⟩
    exact hmem
  refine ⟨fun hne1 => ⟨(hpart1 hne1).1, (hpart1 hne1).2.2⟩, fun v hv => ?_⟩
  have hex : ∃ a : commutator G, thirdLayerMod h3 e (bracketAV h3 a v) ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hv (MonoidHom.ext hall)
  obtain ⟨a, ha⟩ := hex
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg (bracketAV h3 a v))
  have hndvd : ¬ (p : ℤ) ∣ k := by
    intro hpk
    obtain ⟨m, rfl⟩ := hpk
    by_cases h1 : Nat.card (endpointPower h3 e) = 1
    · have hn1 : n = 1 := Nat.pow_right_injective hp.two_le (by
        change p ^ n = p ^ 1
        rw [← hn, hDcard, h1, mul_one, pow_one])
      have hgp : g ^ (p : ℤ) = 1 := by
        rw [zpow_natCast, ← pow_one p, ← hn1, ← hord, pow_orderOf_eq_one]
      have htriv : bracketAV h3 a v = 1 := by rw [← hk, zpow_mul, hgp, one_zpow]
      exact ha (by rw [htriv, map_one])
    · have hr1 := (hpart1 h1).1
      have hmem : bracketAV h3 a v ∈ (thirdLayerMod h3 e).ker := by
        rw [hker_eq, hr1, pow_one]
        exact ⟨g ^ m, by rw [powMonoidHom_apply, ← zpow_natCast, ← zpow_mul, mul_comm, hk]⟩
      exact ha hmem
  have hcop : IsCoprime k ((p : ℤ) ^ n) :=
    ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hndvd).symm.pow_right
  obtain ⟨x, y, hxy⟩ := hcop
  have hax : bracketAV h3 a v ^ x = g := by
    have hgn : g ^ ((p : ℤ) ^ n) = 1 := by
      rw [← Nat.cast_pow, zpow_natCast, ← hord, pow_orderOf_eq_one]
    calc bracketAV h3 a v ^ x = g ^ (k * x) := by rw [← hk, ← zpow_mul]
      _ = g ^ (k * x) * (g ^ ((p : ℤ) ^ n)) ^ y := by rw [hgn, one_zpow, mul_one]
      _ = g ^ (x * k + y * (p : ℤ) ^ n) := by
          rw [← zpow_mul, ← zpow_add, mul_comm k x, mul_comm _ y]
      _ = g := by rw [hxy, zpow_one]
  intro d
  obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg d)
  refine ⟨a ^ (x * t), ?_⟩
  change bracketAV h3 (a ^ (x * t)) v = g ^ t
  rw [map_zpow, MonoidHom.zpow_apply, zpow_mul, hax]

omit hP in
/-- The index of `ker (actionMod h3 e)` is bounded by `|W[N]|` when `p ∣ N` and `|D₁| = p`. -/
theorem index_actionMod_le_card_W_tors {N : ℕ} (hpN : p ∣ N) {e : ℤ}
    (ht : Nat.card (thirdLayerMod h3 e).range = p) :
    letI := endpointQuotCommGroup h3 e
    letI := derivedThirdQuotCommGroup h3
    (actionMod h3 e).ker.index ≤
      Nat.card (powMonoidHom N : (commutator G ⧸ derivedThirdLayer G) →*
        commutator G ⧸ derivedThirdLayer G).ker := by
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
  let : CommGroup (commutator G ⧸ derivedThirdLayer G) := derivedThirdQuotCommGroup h3
  let W := commutator G ⧸ derivedThirdLayer G
  let Q := W ⧸ (powMonoidHom p : W →* W).range
  let D₁ := (thirdLayerMod h3 e).range
  have hDp : ∀ d : D₁, d ^ p = 1 := fun d => by rw [← ht, pow_card_eq_one']
  have hQp : ∀ x : Q, x ^ p = 1 := fun x => by
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective _ x
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨w, rfl⟩
  let toHom : (actionMod h3 e).range → (Q →* D₁) := fun f =>
    let v := Classical.choose f.2
    have hv : actionMod h3 e v = f.1 := Classical.choose_spec f.2
    let fW : W →* D₁ := QuotientGroup.lift (derivedThirdLayer G)
      (f.1.codRestrict D₁ fun a => by rw [← hv]; exact ⟨bracketAV h3 a v, rfl⟩)
      fun a ha => Subtype.ext (by
        change f.1 a = 1
        rw [← hv, actionMod_apply, bracketAV_eq_one_of_mem_thirdLayer h3
          (Subgroup.mem_subgroupOf.mp ha), map_one])
    QuotientGroup.lift (powMonoidHom p : W →* W).range fW fun w hw => by
      obtain ⟨w', rfl⟩ := hw
      rw [MonoidHom.mem_ker, powMonoidHom_apply, map_pow, hDp]
  have hinj : Function.Injective toHom := fun f g hfg => Subtype.ext (MonoidHom.ext fun a => by
    have h1 := congrArg Subtype.val (DFunLike.congr_fun hfg
      (QuotientGroup.mk' _ (QuotientGroup.mk' (derivedThirdLayer G) a)))
    exact h1)
  have hle1 : (actionMod h3 e).ker.index ≤ Nat.card Q := by
    have : Finite (Q →* D₁) := Finite.of_injective _ DFunLike.coe_injective
    change Nat.card ((G ⧸ commutator G) ⧸ (actionMod h3 e).ker) ≤ Nat.card Q
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange (actionMod h3 e)).toEquiv]
    exact (Nat.card_le_card_of_injective toHom hinj).trans (card_hom_le_of_exp_prime hQp ht)
  have hle2 : Nat.card (powMonoidHom p : W →* W).ker ≤ Nat.card (powMonoidHom N : W →* W).ker := by
    obtain ⟨k, rfl⟩ := hpN
    refine Nat.card_le_card_of_injective (fun x => ⟨x.1, ?_⟩) fun x y hxy =>
      Subtype.ext (by have h' := congrArg Subtype.val hxy; exact h')
    have hx : x.1 ^ p = 1 := x.2
    change x.1 ^ (p * k) = 1
    rw [pow_mul, hx, one_pow]
  rw [card_quot_pow_eq_card_ker (M := W) p] at hle1
  exact hle1.trans hle2

omit [Fact p.Prime] hP in
/-- The index `[E : D₁ ⊔ E ^ p]` equals `|(W ^ N)[p]|` and `[W : W ^ p ⊔ W[N]]`. -/
theorem index_P_eq_card_W_pow_tors (e : ℤ) (N : ℕ) :
    letI := endpointQuotCommGroup h3 e
    letI := derivedThirdQuotCommGroup h3
    ((oneDigitThirdLayer h3 e N) ⊔
      (powMonoidHom p : oneDigitSubgroup h3 e N →* oneDigitSubgroup h3 e N).range).index =
      Nat.card ((powMonoidHom N : (commutator G ⧸ derivedThirdLayer G) →*
        commutator G ⧸ derivedThirdLayer G).range ⊓
        (powMonoidHom p : (commutator G ⧸ derivedThirdLayer G) →*
        commutator G ⧸ derivedThirdLayer G).ker :
          Subgroup (commutator G ⧸ derivedThirdLayer G)) := by
  let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
  let : CommGroup (commutator G ⧸ derivedThirdLayer G) := derivedThirdQuotCommGroup h3
  let W := commutator G ⧸ derivedThirdLayer G
  let E := oneDigitSubgroup h3 e N
  let D₁ := oneDigitThirdLayer h3 e N
  let WN : Subgroup W := (powMonoidHom N : W →* W).range
  let μ : WN →* WN := powMonoidHom p
  let φ : E →* WN := ((endpointToDerivedQuot h3 e).comp E.subtype).codRestrict WN fun x => by
    obtain ⟨_, ⟨y, rfl⟩, _, ⟨d, rfl⟩, hy⟩ := Subgroup.mem_sup.mp x.2
    refine ⟨endpointToDerivedQuot h3 e y, ?_⟩
    change (endpointToDerivedQuot h3 e y) ^ N = endpointToDerivedQuot h3 e x.1
    have hd0 : endpointToDerivedQuot h3 e (thirdLayerMod h3 e d) = 1 := by
      rw [← MonoidHom.mem_ker, ker_endpointToDerivedQuot h3 e]
      exact ⟨d, rfl⟩
    rw [← hy, map_mul, powMonoidHom_apply, map_pow, hd0, mul_one]
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨_, w, rfl⟩
    obtain ⟨y, rfl⟩ := endpointToDerivedQuot_surjective h3 e w
    refine ⟨⟨y ^ N, Subgroup.mem_sup_left ⟨y, rfl⟩⟩, Subtype.ext ?_⟩
    exact map_pow (endpointToDerivedQuot h3 e) y N
  let ψ : E →* WN ⧸ μ.range := (QuotientGroup.mk' μ.range).comp φ
  have hψ_surj : Function.Surjective ψ := (QuotientGroup.mk'_surjective μ.range).comp hφ_surj
  have hψ_ker : ψ.ker = D₁ ⊔ (powMonoidHom p : E →* E).range := by
    ext x
    change QuotientGroup.mk (φ x) = 1 ↔ _
    rw [QuotientGroup.eq_one_iff]
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨y, rfl⟩ := hφ_surj w
      have hker : x * (y ^ p)⁻¹ ∈ D₁ := by
        have h1 : endpointToDerivedQuot h3 e (x * (y ^ p)⁻¹).1 = 1 := by
          have h2 : φ x = (φ y) ^ p := hw.symm
          have h3' := congrArg Subtype.val h2
          change endpointToDerivedQuot h3 e (x.1 * (y.1 ^ p)⁻¹) = 1
          rw [map_mul, map_inv, map_pow]
          exact mul_inv_eq_one.mpr h3'
        change (x * (y ^ p)⁻¹).1 ∈ (thirdLayerMod h3 e).range
        rw [← ker_endpointToDerivedQuot h3 e]
        exact h1
      exact Subgroup.mem_sup.mpr ⟨x * (y ^ p)⁻¹, hker, y ^ p, ⟨y, rfl⟩, inv_mul_cancel_right _ _⟩
    · intro hx
      obtain ⟨d, hd, _, ⟨y, rfl⟩, rfl⟩ := Subgroup.mem_sup.mp hx
      refine ⟨φ y, Subtype.ext ?_⟩
      change (endpointToDerivedQuot h3 e y.1) ^ p = endpointToDerivedQuot h3 e (d.1 * y.1 ^ p)
      have hd0 : endpointToDerivedQuot h3 e d.1 = 1 := by
        rw [← MonoidHom.mem_ker, ker_endpointToDerivedQuot h3 e]
        exact hd
      rw [map_mul, map_pow, hd0, one_mul]
  have hμker : Nat.card μ.ker = Nat.card ((powMonoidHom N : W →* W).range ⊓
      (powMonoidHom p : W →* W).ker : Subgroup W) := by
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.1.2, by
          have h : (x.1 : WN) ^ p = 1 := x.2
          exact congrArg Subtype.val h⟩
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, Subtype.ext y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [← hψ_ker]
  change Nat.card (E ⧸ ψ.ker) = _
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv,
    card_quot_pow_eq_card_ker (M := WN) p, hμker]

omit hP in
/-- When `D[p] ≤ D ^ e` and `|D₁| = p`, `ker (actionMod h3 e)` has index at most
`[E : D₁ ⊔ E ^ p]` (with `N = p`). -/
theorem index_actionMod_le_index_P {e : ℤ} (ht : Nat.card (thirdLayerMod h3 e).range = p)
    (hDp_ker : ∀ d : thirdLayer (⊤ : Subgroup G), d ^ p = 1 → thirdLayerMod h3 e d = 1) :
    letI := endpointQuotCommGroup h3 e
    (actionMod h3 e).ker.index ≤
      ((oneDigitThirdLayer h3 e p) ⊔
        (powMonoidHom p : oneDigitSubgroup h3 e p →* oneDigitSubgroup h3 e p).range).index := by
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
  let : CommGroup (commutator G ⧸ derivedThirdLayer G) := derivedThirdQuotCommGroup h3
  let W := commutator G ⧸ derivedThirdLayer G
  let RW : Subgroup W := (powMonoidHom p : W →* W).range ⊔ (powMonoidHom p : W →* W).ker
  let Q := W ⧸ RW
  let D₁ := (thirdLayerMod h3 e).range
  have hDp : ∀ d : D₁, d ^ p = 1 := fun d => by rw [← ht, pow_card_eq_one']
  have hQp : ∀ x : Q, x ^ p = 1 := fun x => by
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective _ x
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_left ⟨w, rfl⟩)
  let toHom : (actionMod h3 e).range → (Q →* D₁) := fun f =>
    let v := Classical.choose f.2
    have hv : actionMod h3 e v = f.1 := Classical.choose_spec f.2
    let fW : W →* D₁ := QuotientGroup.lift (derivedThirdLayer G)
      (f.1.codRestrict D₁ fun a => by rw [← hv]; exact ⟨bracketAV h3 a v, rfl⟩)
      fun a ha => Subtype.ext (by
        change f.1 a = 1
        rw [← hv, actionMod_apply, bracketAV_eq_one_of_mem_thirdLayer h3
          (Subgroup.mem_subgroupOf.mp ha), map_one])
    QuotientGroup.lift RW fW fun w hw => by
      obtain ⟨_, ⟨w', rfl⟩, z, hz, rfl⟩ := Subgroup.mem_sup.mp hw
      rw [MonoidHom.mem_ker, map_mul, powMonoidHom_apply, map_pow, hDp, one_mul]
      obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (derivedThirdLayer G) z
      have hap : (a ^ p : commutator G).1 ∈ thirdLayer (⊤ : Subgroup G) :=
        Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff (N := derivedThirdLayer G) (a ^ p)).mp
          (show QuotientGroup.mk' (derivedThirdLayer G) (a ^ p) = 1 by rw [map_pow]; exact hz))
      refine Subtype.ext ?_
      change f.1 a = 1
      rw [← hv, actionMod_apply]
      refine hDp_ker (bracketAV h3 a v) ?_
      have hpow_br : bracketAV h3 a v ^ p = bracketAV h3 (a ^ p) v := by
        rw [map_pow (bracketAV h3) a p, MonoidHom.pow_apply]
      rw [hpow_br]
      exact bracketAV_eq_one_of_mem_thirdLayer h3 hap v
  have hinj : Function.Injective toHom := fun f g hfg => Subtype.ext (MonoidHom.ext fun a => by
    have h1 := congrArg Subtype.val (DFunLike.congr_fun hfg
      (QuotientGroup.mk' RW (QuotientGroup.mk' (derivedThirdLayer G) a)))
    exact h1)
  have : Finite (Q →* D₁) := Finite.of_injective _ DFunLike.coe_injective
  change Nat.card ((G ⧸ commutator G) ⧸ (actionMod h3 e).ker) ≤ _
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange (actionMod h3 e)).toEquiv,
    index_P_eq_card_W_pow_tors h3 e p, ← index_pow_sup_ker_eq_card_range_inf_ker (M := W) p p]
  exact (Nat.card_le_card_of_injective toHom hinj).trans (card_hom_le_of_exp_prime hQp ht)

end ThirdLayer

/-! ### 3. The alternating pairing `V × V → E ⧸ (D₁ ⊔ E ^ p)` -/

section PairingMod

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G] (hP : IsPGroup p G)
  (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
include hP h3

omit [Fact p.Prime] [Finite G] hP in
/-- The pairing `V × V → E ⧸ (D₁ ⊔ E ^ p)` induced by `pairPowSub`. -/
@[expose] def pairPowMod {N : ℕ} {e : ℤ} (hNe : (N : ℤ) ∣ e) :
    letI := commutatorQuotientCommGroup G
    letI := endpointQuotCommGroup h3 e
    (G ⧸ commutator G) →* (G ⧸ commutator G) →*
      oneDigitSubgroup h3 e N ⧸ ((oneDigitThirdLayer h3 e N) ⊔
        (powMonoidHom p : oneDigitSubgroup h3 e N →* oneDigitSubgroup h3 e N).range) :=
  letI := endpointQuotCommGroup h3 e
  (MonoidHom.compHom (QuotientGroup.mk' ((oneDigitThirdLayer h3 e N) ⊔
    (powMonoidHom p : oneDigitSubgroup h3 e N →* oneDigitSubgroup h3 e N).range))).comp
    (pairPowSub h3 e hNe)

/-- The pairing `pairPowMod` has target of exponent `p`, is alternating, generates its target, and
vanishes on `V ^ p ⊔ V[N]`. -/
theorem pairPowMod_props {N : ℕ} {e u : ℤ} (he : e = (N : ℤ) * u) (hu : ¬ (p : ℤ) ∣ u) :
    letI := commutatorQuotientCommGroup G
    letI := endpointQuotCommGroup h3 e
    let P_sub := (oneDigitThirdLayer h3 e N) ⊔
      (powMonoidHom p : oneDigitSubgroup h3 e N →* oneDigitSubgroup h3 e N).range
    let b := pairPowMod (p := p) h3 (⟨u, he⟩ : (N : ℤ) ∣ e)
    (∀ x : oneDigitSubgroup h3 e N ⧸ P_sub, x ^ p = 1) ∧
    (∀ v : G ⧸ commutator G, b v v = 1) ∧
    (Subgroup.closure {x | ∃ v₁ v₂, b v₁ v₂ = x} = ⊤) ∧
    (∀ r ∈ (powMonoidHom p : G ⧸ commutator G →* G ⧸ commutator G).range ⊔
        (powMonoidHom N : G ⧸ commutator G →* G ⧸ commutator G).ker,
      ∀ v : G ⧸ commutator G, b r v = 1) := by
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
  let E := oneDigitSubgroup h3 e N
  let D₁ := oneDigitThirdLayer h3 e N
  let P_sub : Subgroup E := D₁ ⊔ (powMonoidHom p : E →* E).range
  have hNe : (N : ℤ) ∣ e := ⟨u, he⟩
  let b := pairPowMod (p := p) h3 hNe
  have hPp : ∀ x : E ⧸ P_sub, x ^ p = 1 := fun x => by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective P_sub x
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_right ⟨y, rfl⟩)
  have halt : ∀ v : G ⧸ commutator G, b v v = 1 := fun v => by
    change QuotientGroup.mk' P_sub (pairPowSub h3 e hNe v v) = 1
    have h1 : pairPowSub h3 e hNe v v = 1 := Subtype.ext (pairPow_self h3 e v)
    rw [h1, map_one]
  have hspan : Subgroup.closure {x | ∃ v₁ v₂, b v₁ v₂ = x} = ⊤ := by
    let S : Subgroup (E ⧸ P_sub) := Subgroup.closure {x | ∃ v₁ v₂, b v₁ v₂ = x}
    let ψ : commutator G →* E ⧸ P_sub :=
      (QuotientGroup.mk' P_sub).comp (MonoidHom.mk' (fun a : commutator G =>
        (⟨QuotientGroup.mk' (endpointPower h3 e) (a ^ e), by
          refine Subgroup.mem_sup_left ⟨QuotientGroup.mk' (endpointPower h3 e) (a ^ u), ?_⟩
          rw [powMonoidHom_apply, ← map_pow, ← zpow_natCast, ← zpow_mul, mul_comm u _, ← he]⟩ : E))
        fun a₁ a₂ => Subtype.ext (by
          change QuotientGroup.mk' (endpointPower h3 e) ((a₁ * a₂) ^ e) =
            QuotientGroup.mk' (endpointPower h3 e) (a₁ ^ e) *
              QuotientGroup.mk' (endpointPower h3 e) (a₂ ^ e)
          rw [mul_zpow, map_mul]))
    have hψS : ∀ a : commutator G, ψ a ∈ S := by
      have hle : commutator G ≤ (S.comap ψ).map (commutator G).subtype := by
        conv_lhs => rw [commutator_def]
        rw [Subgroup.commutator_le]
        intro g₁ _ g₂ _
        refine ⟨pairOf g₁ g₂, ?_, rfl⟩
        change ψ (pairOf g₁ g₂) ∈ S
        exact Subgroup.subset_closure
          ⟨QuotientGroup.mk' (commutator G) g₁, QuotientGroup.mk' (commutator G) g₂, rfl⟩
      intro a
      obtain ⟨a', ha', haeq⟩ := hle a.2
      have h1 : a' = a := Subtype.ext haeq
      rwa [← h1]
    refine (Subgroup.eq_top_iff' S).mpr fun x => ?_
    obtain ⟨⟨y, hy⟩, rfl⟩ := QuotientGroup.mk'_surjective P_sub x
    obtain ⟨_, ⟨y₁, rfl⟩, y₂, hy₂, hy_eq⟩ := Subgroup.mem_sup.mp hy
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (endpointPower h3 e) y₁
    obtain ⟨a', ha'⟩ := isPGroup_surjective_zpow (hP.to_subgroup (commutator G)) hu a
    have h1 : QuotientGroup.mk' P_sub ⟨y, hy⟩ = ψ a' := by
      have hmem : (⟨y, hy⟩ : E) * (⟨QuotientGroup.mk' (endpointPower h3 e) (a' ^ e), by
          refine Subgroup.mem_sup_left ⟨QuotientGroup.mk' (endpointPower h3 e) (a' ^ u), ?_⟩
          rw [powMonoidHom_apply, ← map_pow, ← zpow_natCast, ← zpow_mul,
            mul_comm u _, ← he]⟩ : E)⁻¹ ∈ P_sub := by
        refine Subgroup.mem_sup_left ?_
        change y * (QuotientGroup.mk' (endpointPower h3 e) (a' ^ e))⁻¹ ∈ (thirdLayerMod h3 e).range
        have hya : QuotientGroup.mk' (endpointPower h3 e) (a' ^ e) =
            (QuotientGroup.mk' (endpointPower h3 e) a) ^ N := by
          rw [he, mul_comm (N : ℤ) u, zpow_mul, ha', zpow_natCast, map_pow]
        rw [hya, ← hy_eq, powMonoidHom_apply, mul_comm _ y₂, mul_inv_cancel_right]
        exact hy₂
      have h2 : QuotientGroup.mk' P_sub ((⟨y, hy⟩ : E) *
          (⟨QuotientGroup.mk' (endpointPower h3 e) (a' ^ e), by
            refine Subgroup.mem_sup_left ⟨QuotientGroup.mk' (endpointPower h3 e) (a' ^ u), ?_⟩
            rw [powMonoidHom_apply, ← map_pow, ← zpow_natCast, ← zpow_mul,
              mul_comm u _, ← he]⟩ : E)⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
      rw [map_mul, map_inv, mul_inv_eq_one] at h2
      exact h2
    rw [h1]
    exact hψS a'
  have hrad : ∀ r ∈ (powMonoidHom p : G ⧸ commutator G →* G ⧸ commutator G).range ⊔
      (powMonoidHom N : G ⧸ commutator G →* G ⧸ commutator G).ker,
      ∀ v : G ⧸ commutator G, b r v = 1 := by
    intro r hr v
    obtain ⟨_, ⟨w, rfl⟩, z, hz, rfl⟩ := Subgroup.mem_sup.mp hr
    rw [map_mul, MonoidHom.mul_apply, powMonoidHom_apply, map_pow, MonoidHom.pow_apply, hPp,
      one_mul]
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) z
    obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
    have hgN : g ^ N ∈ commutator G := (QuotientGroup.eq_one_iff _).mp
      (show QuotientGroup.mk' (commutator G) (g ^ N) = 1 by rw [map_pow]; exact hz)
    have hpair : pairOf (g ^ N) h = pairOf g h ^ N * (tripleOf g h g)⁻¹ ^ choose2 (N : ℤ) := by
      rw [← zpow_natCast g N, pairOf_zpow_left h3 g h (N : ℤ), zpow_natCast]
    have hmemD : (pairOf g h ^ N : commutator G).1 ∈ thirdLayer (⊤ : Subgroup G) := by
      have h1 : pairOf g h ^ N = pairOf (g ^ N) h * tripleOf g h g ^ choose2 (N : ℤ) := by
        rw [hpair, inv_zpow, mul_assoc, inv_mul_cancel, mul_one]
      rw [h1, Subgroup.coe_mul, Subgroup.coe_zpow]
      refine mul_mem (Subgroup.commutator_mem_commutator hgN (Subgroup.mem_top h))
        (Subgroup.zpow_mem _
          (Subgroup.commutator_mem_commutator (bracket_mem g h) (Subgroup.mem_top g)) _)
    have hmemDe : (pairOf g h ^ e : commutator G).1 ∈ thirdLayer (⊤ : Subgroup G) := by
      rw [he, zpow_mul, zpow_natCast, Subgroup.coe_zpow]
      exact Subgroup.zpow_mem _ hmemD u
    change QuotientGroup.mk' P_sub (pairPowSub h3 e hNe _ _) = 1
    refine (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_left ?_)
    exact ⟨⟨(pairOf g h ^ e : commutator G).1, hmemDe⟩,
      congrArg (QuotientGroup.mk' (endpointPower h3 e)) (Subtype.ext rfl)⟩
  exact ⟨hPp, halt, hspan, hrad⟩

end PairingMod

/-! ### 4. Abstract dimension case split and the Section 17 theorem -/

section CaseSplit

variable {p : ℕ} [Fact p.Prime] {V P T : Type*} [CommGroup V] [CommGroup P] [Finite V]
  [Finite T]

/-- Dimension split when `|D ^ e| = 1`: either `w + s ≥ 5` (two-scalar count), `qP = 0` (joint
count on every first letter), or `w = s = 2, qP = 1` (joint count outside the radical of `b`). -/
theorem oneDigit_case_d1 (hVP : IsPGroup p V) (b : V →* V →* P) (Q : V → T → Prop)
    (D1idx w s qP : ℕ) (hw2 : 2 ≤ w) (hPcard : Nat.card P = p ^ qP)
    (hPspan : Subgroup.closure {x | ∃ v₁ v₂, b v₁ v₂ = x} = ⊤)
    (hsq1 : s ≤ 1 → qP = 0) (hsq2 : s ≤ 2 → qP ≤ 1)
    (hall : ∀ y : V, Nat.card T ≤ p ^ 6 * D1idx * Nat.card {z : T // Q y z})
    (honto : ∀ y : V, Function.Surjective (b y) →
      Nat.card T ≤ p ^ (3 + qP) * D1idx * Nat.card {z : T // Q y z}) :
    ∃ k : ℕ, k ≤ 1 + w + s ∧ ∃ good : V → Prop,
      Nat.card (V × T) ≤ p ^ k * D1idx * Nat.card {t : V × T // good t.1 ∧ Q t.1 t.2} := by
  have hp : p.Prime := Fact.out
  by_cases h5 : 5 ≤ w + s
  · refine ⟨6, by omega, fun _ => True, ?_⟩
    have h1 := card_le_of_good (fun _ : V => True) Q 1 (p ^ 6 * D1idx)
      (by rw [one_mul, Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)])
      (fun y _ => hall y)
    rwa [one_mul] at h1
  · by_cases hq0 : qP = 0
    · refine ⟨3, by omega, fun _ => True, ?_⟩
      have hsubP : Subsingleton P :=
        (Nat.card_eq_one_iff_unique.mp (by rw [hPcard, hq0, pow_zero])).1
      have h1 := card_le_of_good (fun _ : V => True) Q 1 (p ^ 3 * D1idx)
        (by rw [one_mul, Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)])
        (fun y _ => by
          have h := honto y fun x => ⟨1, Subsingleton.elim _ _⟩
          rwa [hq0, add_zero] at h)
      rwa [one_mul] at h1
    · have hs2 : 2 ≤ s := by by_contra hlt; exact hq0 (hsq1 (by omega))
      have hws : w = 2 ∧ s = 2 := by omega
      have hq1 : qP = 1 := by have := hsq2 (by omega); omega
      let N_sub : Subgroup V := b.ker
      have hN_ne : N_sub ≠ ⊤ := fun htop => by
        have hbot : Subgroup.closure {x | ∃ v₁ v₂, b v₁ v₂ = x} = ⊥ := by
          refine Subgroup.closure_eq_bot_iff.mpr ?_
          rintro _ ⟨v₁, v₂, rfl⟩
          have hv₁ : v₁ ∈ N_sub := htop ▸ Subgroup.mem_top v₁
          exact DFunLike.congr_fun (MonoidHom.mem_ker.mp hv₁) v₂
        rw [hPspan] at hbot
        have hc : Nat.card P = 1 := by rw [← Subgroup.card_top, hbot, Subgroup.card_bot]
        rw [hPcard, hq1, pow_one] at hc
        exact hp.ne_one hc
      have hPprime : Fact (Nat.card P).Prime := ⟨by rw [hPcard, hq1, pow_one]; exact hp⟩
      refine ⟨5, by omega, fun y => y ∉ N_sub, ?_⟩
      have h1 := card_le_of_good (fun y : V => y ∉ N_sub) Q p (p ^ 4 * D1idx)
        (card_le_mul_card_not_mem hVP hN_ne) fun y hy => by
          have hsurj : Function.Surjective (b y) := by
            refine MonoidHom.range_eq_top.mp ?_
            rcases (b y).range.eq_bot_or_eq_top_of_prime_card with hbot | htop
            · exfalso
              refine hy (MonoidHom.mem_ker.mpr (MonoidHom.ext fun v => ?_))
              have hm : b y v ∈ (b y).range := ⟨v, rfl⟩
              rw [hbot] at hm
              exact hm
            · exact htop
          have h := honto y hsurj
          rwa [hq1] at h
      have hcoeff : p * (p ^ 4 * D1idx) = p ^ 5 * D1idx := by ring
      rwa [hcoeff] at h1

/-- Dimension split when `|D ^ e| > 1`: either `w + s ≥ 6` (two-scalar count outside `K`), or
`w = 2, s = 3, qP = 2` (mixed count combining two-scalar and joint counts via `card_mixture`). -/
theorem oneDigit_case_dgt1 (hVP : IsPGroup p V) (b : V →* V →* P) (K : Subgroup V)
    (Q : V → T → Prop) (D1idx w s qP ℓ : ℕ) (hℓ2 : 2 ≤ ℓ) (hℓq : ℓ ≤ qP) (hqw : qP ≤ w)
    (hK_idx : K.index = p ^ ℓ) (hsq2 : s ≤ 2 → qP ≤ 1)
    (hSR3 : s = 3 → qP ≤ 2 → ∃ N : Subgroup V, N ≠ ⊤ ∧ ∀ y ∉ N, Function.Surjective (b y))
    (hall : ∀ y : V, Nat.card T ≤ p ^ 6 * D1idx * Nat.card {z : T // Q y z})
    (honto : ∀ y : V, Function.Surjective (b y) →
      Nat.card T ≤ p ^ (3 + qP) * D1idx * Nat.card {z : T // Q y z}) :
    ∃ k : ℕ, k ≤ 1 + w + s ∧
      Nat.card (V × T) ≤ p ^ k * D1idx * Nat.card {t : V × T // t.1 ∉ K ∧ Q t.1 t.2} := by
  have hp : p.Prime := Fact.out
  have hK_card : p ^ 2 * Nat.card K ≤ Nat.card V := by
    rw [← K.index_mul_card, hK_idx]
    exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_iff_right hp.one_lt).mpr hℓ2)
  have hK_ne : K ≠ ⊤ := fun htop => by
    have h1 : K.index = 1 := Subgroup.index_eq_one.mpr htop
    rw [hK_idx] at h1
    have := (Nat.pow_eq_one.mp h1).resolve_left hp.ne_one
    omega
  by_cases h6 : 6 ≤ w + s
  · refine ⟨7, by omega, ?_⟩
    have h1 := card_le_of_good (fun y : V => y ∉ K) Q p (p ^ 6 * D1idx)
      (card_le_mul_card_not_mem hVP hK_ne) fun y _ => hall y
    have hcoeff : p * (p ^ 6 * D1idx) = p ^ 7 * D1idx := by ring
    rwa [hcoeff] at h1
  · have hs3 : 3 ≤ s := by by_contra hlt; have := hsq2 (by omega); omega
    have hws : w = 2 ∧ s = 3 := by omega
    have hq2 : qP = 2 := by omega
    obtain ⟨N_sub, hN_ne, hN_surj⟩ := hSR3 hws.2 (by omega)
    refine ⟨6, by omega, ?_⟩
    have hmix := card_mixture hp.pos (fun y : V => y ∉ K) (fun y => y ∉ N_sub) Q (p ^ 5 * D1idx)
      (fun y _ => by
        have h := hall y
        have hcoeff : p * (p ^ 5 * D1idx) = p ^ 6 * D1idx := by ring
        rwa [hcoeff])
      (fun y _ hyN => by
        have h := honto y (hN_surj y hyN)
        rwa [hq2] at h)
      (card_le_weighted hVP hK_card hN_ne)
    have hcoeff : p * (p ^ 5 * D1idx) = p ^ 6 * D1idx := by ring
    rwa [hcoeff] at hmix

end CaseSplit

section Main

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G] (hP : IsPGroup p G)
  (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
include hP h3

/-- **Section 17 (one central digit at every rank).** Let `G` be a finite `p`-group of class at
most three with cyclic third layer `D`, and let a word form be in Smith form with first pair
exponent `e = p ^ r * u` (`r ≥ 1`, `p ∤ u`) and `p ^ (r + 1) ∣ n`. If `|D / D ^ e| ≤ p`, then
the word satisfies `FibreBoundWF`. -/
theorem fibreBoundWF_of_one_digit (hcyc : IsCyclic (thirdLayer (⊤ : Subgroup G)))
    {m q : ℕ} {hq : 2 * q ≤ m} {W : WordForm m} {diag : Fin q → ℤ}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q) {r : ℕ} (hr : 1 ≤ r) {u : ℤ}
    (he : diag ⟨0, hq_pos⟩ = ((p ^ r : ℕ) : ℤ) * u) (hu : ¬ (p : ℤ) ∣ u)
    (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (ht : Nat.card (thirdLayerMod h3 (diag ⟨0, hq_pos⟩)).range ≤ p) :
    FibreBoundWF G h3 W := by
  have hp : p.Prime := Fact.out
  set e : ℤ := diag ⟨0, hq_pos⟩ with he_def
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
  let : CommGroup (commutator G ⧸ derivedThirdLayer G) := derivedThirdQuotCommGroup h3
  have hpe : (p : ℤ) ∣ e := dvd_trans (Int.ofNat_dvd.mpr (dvd_pow_self p (by omega))) ⟨u, he⟩
  have hpn1 : (p : ℤ) ∣ W.n :=
    dvd_trans (Int.ofNat_dvd.mpr (dvd_pow_self p (Nat.succ_ne_zero r))) hn
  by_cases hact : IsCyclic (actionMod h3 e).range
  · exact fibreBoundWF_of_cyclic_action h3 hP hcyc hsmith hq_pos hpn1 hpe hact
  have hVP : IsPGroup p (G ⧸ commutator G) := hP.to_quotient _
  have hWP : IsPGroup p (commutator G ⧸ derivedThirdLayer G) :=
    (hP.to_subgroup _).to_quotient _
  have hEP_amb : IsPGroup p (commutator G ⧸ endpointPower h3 e) :=
    (hP.to_subgroup _).to_quotient _
  have ht_eq : Nat.card (thirdLayerMod h3 e).range = p := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (hEP_amb.to_subgroup (thirdLayerMod h3 e).range)
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exfalso
      rw [pow_zero] at hk
      have hsub : Subsingleton (thirdLayerMod h3 e).range :=
        (Nat.card_eq_one_iff_unique.mp hk).1
      refine hact ⟨1, fun f => ⟨0, Subtype.ext (MonoidHom.ext fun a => ?_)⟩⟩
      obtain ⟨v, hv⟩ := f.2
      change ((1 : (actionMod h3 e).range) ^ (0 : ℤ)).1 a = f.1 a
      rw [zpow_zero, ← hv]
      have h1 := congrArg Subtype.val
        (Subsingleton.elim (⟨actionMod h3 e v a, ⟨bracketAV h3 a v, rfl⟩⟩ :
          (thirdLayerMod h3 e).range) 1)
      exact h1.symm
    · have hk1 : k = 1 := by
        rw [hk] at ht
        have hle : k ≤ 1 := (Nat.pow_le_pow_iff_right hp.one_lt).mp (by rwa [pow_one])
        omega
      rw [hk, hk1, pow_one]
  set N : ℕ := p ^ r with hN_def
  have hpN : p ∣ N := dvd_pow_self p (by omega)
  have hNe : (N : ℤ) ∣ e := ⟨u, he⟩
  have hpnN : ((p * N : ℕ) : ℤ) ∣ W.n := by rw [← pow_succ']; exact hn
  have hpsq : ((p * p : ℕ) : ℤ) ∣ W.n := by
    obtain ⟨c, hc⟩ := hpN
    exact dvd_trans (Int.ofNat_dvd.mpr ⟨c, by rw [hc]; ring⟩) hpnN
  have hch2 : (p : ℤ) ∣ choose2 W.n := dvd_choose2_of_sq_dvd hpsq
  choose f hf using fun k => hsmith.2.1 ⟨0, hq_pos⟩ k (Fin.mk_le_of_le_val (Nat.zero_le _))
  have hf0 : f ⟨0, hq_pos⟩ = 1 := by
    have h1 := hf ⟨0, hq_pos⟩
    have h2 : diag ⟨0, hq_pos⟩ ≠ 0 := (hsmith.1 ⟨0, hq_pos⟩).ne'
    exact (mul_right_eq_self₀.mp h1.symm).resolve_right h2
  let H : Subgroup G := oneDigitH G p N
  let : CommGroup (H ⧸ commutator H) := commutatorQuotientCommGroup H
  have hHe := oneDigitH_class_zpow G hP he hu
  have hHA := commutator_mem_of_class_zpow h3 e H hHe
  have htrip := triple_mem_of_class_zpow h3 e H hHe
  have hHp := oneDigitH_pow_mem G p N
  have hpow := zpow_mem_of_pow_mem H hHp hpn1
  have hcorr := corr_mem_of_pow_mem h3 e H hHA htrip hHp hch2
  have hHN := oneDigitH_mem_pow_range G p N
  have hH_P : IsPGroup p (H ⧸ commutator H) := (hP.to_subgroup H).to_quotient _
  let E := oneDigitSubgroup h3 e N
  let D₁ := oneDigitThirdLayer h3 e N
  let P_sub : Subgroup E := D₁ ⊔ (powMonoidHom p : E →* E).range
  have hEP : IsPGroup p E := hEP_amb.to_subgroup E
  have hD₁ : Nat.card D₁ = p := (card_oneDigitThirdLayer h3 e N).trans ht_eq
  have hEcard : Nat.card E = D₁.index * p := by rw [← hD₁, D₁.index_mul_card]
  have hHcard : Nat.card H = Nat.card (endpointPower h3 e) * p * D₁.index *
      Nat.card (powMonoidHom N : (commutator G ⧸ derivedThirdLayer G) →*
        commutator G ⧸ derivedThirdLayer G).ker *
      Nat.card (oneDigitOmega G p N) := by
    rw [card_oneDigitH, card_commutator_eq_oneDigit h3 e N, ht_eq]
  obtain ⟨w, hw⟩ := IsPGroup.iff_card.mp (hWP.to_subgroup
    (powMonoidHom N : (commutator G ⧸ derivedThirdLayer G) →*
      commutator G ⧸ derivedThirdLayer G).ker)
  obtain ⟨s, hs⟩ := IsPGroup.iff_card.mp (hVP.to_subgroup (oneDigitOmega G p N))
  obtain ⟨qP, hqP⟩ := hEP.index P_sub
  obtain ⟨ℓ, hℓ⟩ := hVP.index (actionMod h3 e).ker
  have hℓ2 : 2 ≤ ℓ := by
    by_contra hlt
    push Not at hlt
    have hcard : Nat.card (actionMod h3 e).range = p ^ ℓ := by
      rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange (actionMod h3 e)).toEquiv]
      exact hℓ
    rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
    · rw [pow_zero] at hcard
      have : Subsingleton (actionMod h3 e).range := (Nat.card_eq_one_iff_unique.mp hcard).1
      exact hact ⟨1, fun x => ⟨0, Subsingleton.elim _ _⟩⟩
    · have hℓ1 : ℓ = 1 := by omega
      rw [hℓ1, pow_one] at hcard
      exact hact (isCyclic_of_prime_card hcard)
  have hℓw : ℓ ≤ w := (Nat.pow_le_pow_iff_right hp.one_lt).mp (by
    rw [← hℓ, ← hw]; exact index_actionMod_le_card_W_tors h3 hpN ht_eq)
  obtain ⟨hDprops, hsurj_ker⟩ := oneDigit_thirdLayer_props hP h3 hcyc hr he hu ht_eq
  obtain ⟨hPp, hPalt, hPspan, hPrad⟩ := pairPowMod_props hP h3 he hu
  let R : Subgroup (G ⧸ commutator G) :=
    (powMonoidHom p : G ⧸ commutator G →* G ⧸ commutator G).range ⊔
      (powMonoidHom N : G ⧸ commutator G →* G ⧸ commutator G).ker
  have hR_idx : R.index = p ^ s := by
    rw [← hs]; exact index_pow_sup_ker_eq_card_range_inf_ker (M := G ⧸ commutator G) p N
  obtain ⟨hSR1, hSR2, hSR3⟩ := small_radical_quotient hPp (pairPowMod (p := p) h3 hNe) hPalt hPspan
    R (fun v => Subgroup.mem_sup_left ⟨v, rfl⟩) hPrad
  have hsq1 : s ≤ 1 → qP = 0 := fun hs1 => by
    have h1 : p ^ qP = 1 := by
      rw [← hqP]
      exact hSR1 (by
        rw [hR_idx]
        exact ((Nat.pow_le_pow_iff_right hp.one_lt).mpr hs1).trans (by rw [pow_one]))
    exact (Nat.pow_eq_one.mp h1).resolve_left hp.ne_one
  have hsq2 : s ≤ 2 → qP ≤ 1 := fun hs2 => by
    have h1 : p ^ qP ≤ p ^ 1 := by
      rw [pow_one, ← hqP]
      exact hSR2 (by rw [hR_idx]; exact (Nat.pow_le_pow_iff_right hp.one_lt).mpr hs2)
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp h1
  let pw := powSliceAb h3 e H hHp hpnN htrip hpow hcorr
  let β := bracketAb h3 e H hHA htrip hHN
  let c := pairPowSub h3 e hNe
  let T := cubicSub h3 e N fun r l t => W.c (r.succ, l.succ, t.succ)
  let P_eq : (H ⧸ commutator H) → (Fin m → G ⧸ commutator G) → Prop := fun x v =>
    slicePoly D₁ pw (linPart β W.b) (pairPart hq c f) T x v = 1
  let T_fib := (Fin m → G ⧸ commutator G) × ((H ⧸ commutator H) × (Fin m → G ⧸ commutator G))
  let Q_fib : (G ⧸ commutator G) → T_fib → Prop := fun y z =>
    P_eq z.2.1 (firstLetter m y * maskHom (G ⧸ commutator G) (IsOther q) z.1 *
      maskHom (G ⧸ commutator G) (IsSecond q) z.2.2)
  have hTself : ∀ y, T (firstLetter m y) (firstLetter m y) (firstLetter m y) = 1 :=
    cubicSub_firstLetter_self h3 e N _
  have hb0 : ∀ i, IsSecond q i → W.b i = 0 := smith_b_second_eq_zero hsmith
  have hall : ∀ y : G ⧸ commutator G,
      Nat.card T_fib ≤ p ^ 6 * D₁.index * Nat.card {z : T_fib // Q_fib y z} := fun y =>
    card_letters_all_ge hq β c W.b f hH_P hVP D₁ hD₁ pw T hTself hb0 y
  have honto : ∀ y : G ⧸ commutator G, Function.Surjective (pairPowMod (p := p) h3 hNe y) →
      Nat.card T_fib ≤ p ^ (3 + qP) * D₁.index * Nat.card {z : T_fib // Q_fib y z} := fun y hy => by
    have h1 := card_letters_onto_ge hq β c W.b f hH_P hVP D₁ hD₁ pw T hTself hb0 hEP hq_pos hf0 y
      fun x => by
        obtain ⟨g, hg⟩ := hy (QuotientGroup.mk' P_sub x)
        refine ⟨g, (QuotientGroup.eq_one_iff _).mp ?_⟩
        show QuotientGroup.mk' P_sub (x * (c y g)⁻¹) = 1
        rw [map_mul, map_inv, mul_inv_eq_one]
        exact hg.symm
    have hcoeff : p ^ 2 * Nat.card E * P_sub.index = p ^ (3 + qP) * D₁.index := by
      rw [hEcard, hqP]; ring
    rwa [hcoeff] at h1
  have hfinish : ∀ (good : G ⧸ commutator G → Prop)
      (hgood : Nat.card (endpointPower h3 e) = 1 ∨
        ∀ v, good v → Function.Surjective (fun a => bracketAV h3 a v))
      (k : ℕ), k ≤ 1 + w + s →
      (Nat.card ((G ⧸ commutator G) × T_fib) ≤
        p ^ k * D₁.index * Nat.card {t : (G ⧸ commutator G) × T_fib // good t.1 ∧ Q_fib t.1 t.2}) →
      FibreBoundWF G h3 W := fun good hgood k hk hcnt => by
    have hdens := card_letters_density (q := q) (by omega : 0 < m) good P_eq
      (p ^ k * D₁.index) hcnt
    refine fibreBoundWF_of_oneDigit_poly h3 e H hsmith hq_pos rfl hf hHA htrip hHp hpnN hpow
      hcorr hHN hNe good hgood (p ^ k * D₁.index)
      (Nat.mul_pos (pow_pos hp.pos k) (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite))
      ?_ hdens
    rw [hHcard, hw, hs]
    have hpowle : p ^ k ≤ p ^ (1 + w + s) := (Nat.pow_le_pow_iff_right hp.one_lt).mpr hk
    calc p ^ k * D₁.index * Nat.card (endpointPower h3 e)
        ≤ p ^ (1 + w + s) * D₁.index * Nat.card (endpointPower h3 e) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpowle)
      _ = Nat.card (endpointPower h3 e) * p * D₁.index * p ^ w * p ^ s := by
          rw [pow_add, pow_add, pow_one]; ring
  by_cases hd1 : Nat.card (endpointPower h3 e) = 1
  · obtain ⟨k, hk, good, hcnt⟩ := oneDigit_case_d1 hVP (pairPowMod (p := p) h3 hNe)
      Q_fib D₁.index w s qP (by omega) hqP hPspan hsq1 hsq2 hall honto
    exact hfinish good (Or.inl hd1) k hk hcnt
  · obtain ⟨hr1, hDp_ker⟩ := hDprops hd1
    have hN_eq : N = p := by rw [hN_def, hr1, pow_one]
    have hℓq : ℓ ≤ qP := (Nat.pow_le_pow_iff_right hp.one_lt).mp (by
      have hPeq : P_sub.index = ((oneDigitThirdLayer h3 e p) ⊔
          (powMonoidHom p : oneDigitSubgroup h3 e p →* oneDigitSubgroup h3 e p).range).index := by
        rw [index_P_eq_card_W_pow_tors h3 e N, index_P_eq_card_W_pow_tors h3 e p, hN_eq]
      rw [← hℓ, ← hqP, hPeq]
      exact index_actionMod_le_index_P h3 ht_eq hDp_ker)
    have hqw : qP ≤ w := (Nat.pow_le_pow_iff_right hp.one_lt).mp (by
      rw [← hqP, ← hw, index_P_eq_card_W_pow_tors h3 e N, hN_eq]
      refine Nat.card_le_card_of_injective (fun x => ⟨x.1, x.2.2⟩) fun x y hxy =>
        Subtype.ext (by have h' := congrArg Subtype.val hxy; exact h'))
    obtain ⟨k, hk, hcnt⟩ := oneDigit_case_dgt1 hVP (pairPowMod (p := p) h3 hNe)
      (actionMod h3 e).ker Q_fib D₁.index w s qP ℓ hℓ2 hℓq hqw hℓ hsq2
      (fun hs3 hq2 => hSR3 (by rw [hR_idx, hs3]) (by
        change P_sub.index ≤ p ^ 2
        rw [hqP]
        exact (Nat.pow_le_pow_iff_right hp.one_lt).mpr hq2))
      hall honto
    exact hfinish (fun y => y ∉ (actionMod h3 e).ker) (Or.inr hsurj_ker) k hk hcnt

end Main

end AmitClass3Rank2
