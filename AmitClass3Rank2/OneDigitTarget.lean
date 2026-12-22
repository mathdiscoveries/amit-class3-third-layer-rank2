/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.CyclicAction
public import AmitClass3Rank2.OneDigitSetup
public import AmitClass3Rank2.OneDigitSlice

import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Target subgroup and slice matching for Section 17

For a finite `p`-group `G` of class at most three, `A = [G, G]`, `D = [[G, G], G]`, and a Smith
form first pair exponent `e` divisible by `N = p ^ r`, this file builds the target subgroup
`E = (A ⧸ D ^ e) ^ N ⊔ D / D ^ e`, the enlarged first-letter subgroup `H` above
`Ω = (V ^ N)[p]`, and the codomain-restricted maps on `H ⧸ [H, H]` so that the slice value of
`SubgroupSlice` matches `slicePoly` of `OneDigitSlice`.

1. `isPGroup_surjective_zpow`, `dvd_choose2_of_sq_dvd`: arithmetic helpers for finite `p`-groups.
2. `oneDigitSubgroup`, `oneDigitThirdLayer`, `card_commutator_eq_oneDigit`: the target subgroup
   `E`, its central subgroup `D₁ = D / D ^ e`, and the index decomposition of `|A|`.
3. `oneDigitOmega`, `oneDigitH`, `card_oneDigitH`, `oneDigitH_class_zpow`: the subgroup `H`, its
   order `|A| * |Ω|`, and the descent hypotheses from `e = N * u` with `p ∤ u`.
4. `powSliceAb`, `bracketAb`, `pairPowSub`, `cubicSub`, `sliceValueH_eq_slicePoly`,
   `fibreBoundWF_of_oneDigit_poly`: matching `sliceValueH` to `slicePoly` on `H ⧸ [H, H]` and
   transferring density bounds to `FibreBoundWF`.
-/

public section

namespace AmitClass3Rank2

open scoped commutatorElement

/-! ### 1. Arithmetic and `p`-group helpers -/

/-- In a finite `p`-group, raising to an integer exponent prime to `p` is surjective. -/
theorem isPGroup_surjective_zpow {p : ℕ} [Fact p.Prime] {A : Type*} [Group A] [Finite A]
    (hA : IsPGroup p A) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u) (a : A) : ∃ b : A, b ^ u = a := by
  have hp : p.Prime := Fact.out
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hA
  have hcop : IsCoprime u ((p : ℤ) ^ n) :=
    ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hu).symm.pow_right
  obtain ⟨k, l, hkl⟩ := hcop
  refine ⟨a ^ k, ?_⟩
  have hpn : a ^ ((p : ℤ) ^ n) = 1 := by
    rw [← Nat.cast_pow, zpow_natCast, ← hn, pow_card_eq_one']
  calc (a ^ k) ^ u = a ^ (k * u) := (zpow_mul a k u).symm
    _ = a ^ (k * u) * 1 := (mul_one _).symm
    _ = a ^ (k * u) * (a ^ ((p : ℤ) ^ n)) ^ l := by rw [hpn, one_zpow]
    _ = a ^ (k * u + (p : ℤ) ^ n * l) := by rw [← zpow_mul, ← zpow_add]
    _ = a ^ (1 : ℤ) := by rw [mul_comm ((p : ℤ) ^ n) l, hkl]
    _ = a := zpow_one a

/-- If `p ^ 2` divides `n`, then `p` divides `C(n, 2)` for every prime `p`, including `p = 2`. -/
theorem dvd_choose2_of_sq_dvd {p : ℕ} [Fact p.Prime] {n : ℤ} (h : ((p * p : ℕ) : ℤ) ∣ n) :
    (p : ℤ) ∣ choose2 n := by
  have hp : p.Prime := Fact.out
  have h2 : (2 : ℤ) ∣ n * (n - 1) := by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by ring⟩
  have hmul : 2 * choose2 n = n * (n - 1) := Int.mul_ediv_cancel' h2
  obtain ⟨k, rfl⟩ := h
  by_cases hp2 : p = 2
  · subst hp2
    push_cast at hmul ⊢
    refine ⟨k * (4 * k - 1), ?_⟩
    have h4 : 2 * choose2 (2 * 2 * k) = 2 * (2 * (k * (4 * k - 1))) := by
      rw [show (2 : ℤ) * 2 * k = 4 * k by ring, hmul]; ring
    linarith
  · have hlt : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
    have hndvd : ¬ (p : ℤ) ∣ 2 := fun hd => by
      have hle := Int.le_of_dvd (by norm_num) hd
      omega
    have hdvd : (p : ℤ) ∣ 2 * choose2 (((p * p : ℕ) : ℤ) * k) := by
      rw [hmul]
      push_cast
      exact ⟨(p : ℤ) * k * ((p : ℤ) * (p : ℤ) * k - 1), by ring⟩
    exact ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hdvd).resolve_left hndvd

/-- In a Smith form word, the linear coefficient vanishes on every second pair coordinate. -/
theorem smith_b_second_eq_zero {m q : ℕ} {hq : 2 * q ≤ m} {W : WordForm m} {diag : Fin q → ℤ}
    (hsmith : IsSmithForm W q hq diag) (i : Fin m) (hi : IsSecond q i) : W.b i = 0 := by
  have hk : i.val / 2 < q := by have := hi.1; have := hi.2; omega
  have heq : i = ⟨2 * (i.val / 2) + 1, by omega⟩ := Fin.ext (by have := hi.1; dsimp only; omega)
  rw [heq]
  exact hsmith.2.2.2 ⟨i.val / 2, hk⟩

/-! ### 2. The target subgroup `E` and the index decomposition of `|A|` -/

/-- The subgroup `D = [[G, G], G]` viewed inside `A = [G, G]`. -/
@[expose] def derivedThirdLayer (G : Type*) [Group G] : Subgroup (commutator G) :=
  (thirdLayer (⊤ : Subgroup G)).subgroupOf (commutator G)

instance derivedThirdLayer_normal (G : Type*) [Group G] : (derivedThirdLayer G).Normal := by
  have hnorm : (thirdLayer (⊤ : Subgroup G)).Normal := by
    unfold thirdLayer
    infer_instance
  exact Subgroup.normal_subgroupOf

section TargetSubgroup

variable {G : Type*} [Group G] (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
include h3

/-- The abelian group `W = A ⧸ D`. -/
@[expose, reducible]
def derivedThirdQuotCommGroup : CommGroup (commutator G ⧸ derivedThirdLayer G) where
  toGroup := inferInstance
  mul_comm :=
    (letI := derivedCommGroup h3
     QuotientGroup.Quotient.commGroup (derivedThirdLayer G)).mul_comm

/-- The subgroup `E = (A ⧸ D ^ e) ^ N ⊔ D / D ^ e` inside `A ⧸ D ^ e`. -/
@[expose] def oneDigitSubgroup (e : ℤ) (N : ℕ) : Subgroup (commutator G ⧸ endpointPower h3 e) :=
  letI := endpointQuotCommGroup h3 e
  (powMonoidHom N : commutator G ⧸ endpointPower h3 e →*
    commutator G ⧸ endpointPower h3 e).range ⊔ (thirdLayerMod h3 e).range

/-- The subgroup `D₁ = D / D ^ e` inside `E`. -/
@[expose] def oneDigitThirdLayer (e : ℤ) (N : ℕ) : Subgroup (oneDigitSubgroup h3 e N) :=
  (thirdLayerMod h3 e).range.subgroupOf (oneDigitSubgroup h3 e N)

theorem card_oneDigitThirdLayer (e : ℤ) (N : ℕ) :
    Nat.card (oneDigitThirdLayer h3 e N) = Nat.card (thirdLayerMod h3 e).range :=
  Nat.card_congr (Subgroup.subgroupOfEquivOfLe
    (le_sup_right : (thirdLayerMod h3 e).range ≤ oneDigitSubgroup h3 e N)).toEquiv

theorem endpointPower_le_derivedThirdLayer (e : ℤ) :
    endpointPower h3 e ≤ derivedThirdLayer G := by
  intro a ha
  obtain ⟨d, hd⟩ := (mem_endpointPower h3).mp ha
  exact Subgroup.mem_subgroupOf.mpr (hd ▸ Subgroup.zpow_mem _ d.2 e)

/-- The canonical projection `A ⧸ D ^ e → A ⧸ D`. -/
@[expose] def endpointToDerivedQuot (e : ℤ) :
    commutator G ⧸ endpointPower h3 e →* commutator G ⧸ derivedThirdLayer G :=
  QuotientGroup.lift (endpointPower h3 e) (QuotientGroup.mk' (derivedThirdLayer G)) fun a ha =>
    (QuotientGroup.eq_one_iff a).mpr (endpointPower_le_derivedThirdLayer h3 e ha)

theorem endpointToDerivedQuot_surjective (e : ℤ) :
    Function.Surjective (endpointToDerivedQuot h3 e) := fun w => by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (derivedThirdLayer G) w
  exact ⟨QuotientGroup.mk' (endpointPower h3 e) a, rfl⟩

theorem ker_endpointToDerivedQuot (e : ℤ) :
    (endpointToDerivedQuot h3 e).ker = (thirdLayerMod h3 e).range := by
  ext x
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (endpointPower h3 e) x
  constructor
  · intro hx
    have ha : (a : G) ∈ thirdLayer (⊤ : Subgroup G) :=
      Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff (N := derivedThirdLayer G) a).mp hx)
    exact ⟨⟨(a : G), ha⟩, congrArg (QuotientGroup.mk' (endpointPower h3 e)) (Subtype.ext rfl)⟩
  · rintro ⟨d, hd⟩
    rw [MonoidHom.mem_ker, ← hd]
    exact (QuotientGroup.eq_one_iff (N := derivedThirdLayer G)
      (Subgroup.inclusion thirdLayer_le_commutator d)).mpr (Subgroup.mem_subgroupOf.mpr d.2)

/-- Restricting `A ⧸ D ^ e → A ⧸ D` to `E` maps onto `W ^ N` with kernel `D₁`. -/
theorem index_oneDigitThirdLayer [Finite G] (e : ℤ) (N : ℕ) :
    letI := derivedThirdQuotCommGroup h3
    (oneDigitThirdLayer h3 e N).index =
      Nat.card (powMonoidHom N : (commutator G ⧸ derivedThirdLayer G) →*
        commutator G ⧸ derivedThirdLayer G).range := by
  let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
  let : CommGroup (commutator G ⧸ derivedThirdLayer G) := derivedThirdQuotCommGroup h3
  let φ : oneDigitSubgroup h3 e N →* commutator G ⧸ derivedThirdLayer G :=
    (endpointToDerivedQuot h3 e).comp (oneDigitSubgroup h3 e N).subtype
  have hker : φ.ker = oneDigitThirdLayer h3 e N := by
    ext x
    change x.1 ∈ (endpointToDerivedQuot h3 e).ker ↔ x.1 ∈ (thirdLayerMod h3 e).range
    rw [ker_endpointToDerivedQuot h3 e]
  have hrange : φ.range = (powMonoidHom N : (commutator G ⧸ derivedThirdLayer G) →*
      commutator G ⧸ derivedThirdLayer G).range := by
    ext w
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      obtain ⟨_, ⟨y, rfl⟩, _, ⟨d, rfl⟩, rfl⟩ := Subgroup.mem_sup.mp hx
      refine ⟨endpointToDerivedQuot h3 e y, ?_⟩
      change (endpointToDerivedQuot h3 e y) ^ N =
        endpointToDerivedQuot h3 e (y ^ N * thirdLayerMod h3 e d)
      have hd0 : endpointToDerivedQuot h3 e (thirdLayerMod h3 e d) = 1 := by
        rw [← MonoidHom.mem_ker, ker_endpointToDerivedQuot h3 e]
        exact ⟨d, rfl⟩
      rw [map_mul, map_pow, hd0, mul_one]
    · rintro ⟨w', rfl⟩
      obtain ⟨y, rfl⟩ := endpointToDerivedQuot_surjective h3 e w'
      refine ⟨⟨y ^ N, Subgroup.mem_sup_left ⟨y, rfl⟩⟩, ?_⟩
      exact map_pow (endpointToDerivedQuot h3 e) y N
  rw [← hker, ← hrange]
  exact Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv

/-- The cardinality of `[G, G]` factors as `|D ^ e| * |D₁| * [E : D₁] * |W[N]|`. -/
theorem card_commutator_eq_oneDigit [Finite G] (e : ℤ) (N : ℕ) :
    letI := derivedThirdQuotCommGroup h3
    Nat.card (commutator G) =
      Nat.card (endpointPower h3 e) * Nat.card (thirdLayerMod h3 e).range *
        (oneDigitThirdLayer h3 e N).index *
        Nat.card (powMonoidHom N : (commutator G ⧸ derivedThirdLayer G) →*
          commutator G ⧸ derivedThirdLayer G).ker := by
  let : CommGroup (commutator G ⧸ derivedThirdLayer G) := derivedThirdQuotCommGroup h3
  have h1 : Nat.card (commutator G) =
      Nat.card (commutator G ⧸ endpointPower h3 e) * Nat.card (endpointPower h3 e) :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup _
  have h2 : Nat.card (commutator G ⧸ endpointPower h3 e) =
      Nat.card (commutator G ⧸ derivedThirdLayer G) * Nat.card (thirdLayerMod h3 e).range := by
    have hq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective
      (endpointToDerivedQuot h3 e) (endpointToDerivedQuot_surjective h3 e)).toEquiv
    rw [ker_endpointToDerivedQuot h3 e] at hq
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (thirdLayerMod h3 e).range, hq]
  have h3' : Nat.card (commutator G ⧸ derivedThirdLayer G) =
      (oneDigitThirdLayer h3 e N).index *
        Nat.card (powMonoidHom N : (commutator G ⧸ derivedThirdLayer G) →*
          commutator G ⧸ derivedThirdLayer G).ker := by
    let ψ : (commutator G ⧸ derivedThirdLayer G) →* (commutator G ⧸ derivedThirdLayer G) :=
      powMonoidHom N
    have hq := Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv
    rw [index_oneDigitThirdLayer h3 e N, ← hq]
    exact Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker
  rw [h1, h2, h3']
  ring

end TargetSubgroup

/-! ### 3. The enlarged first-letter subgroup `H` above `Ω = (V ^ N)[p]` -/

section EnlargedSubgroup

variable (G : Type*) [Group G]

/-- The subgroup `Ω = (V ^ N)[p]` inside `V = G ⧸ [G, G]`. -/
@[expose] def oneDigitOmega (p N : ℕ) : Subgroup (G ⧸ commutator G) :=
  letI := commutatorQuotientCommGroup G
  (powMonoidHom N : G ⧸ commutator G →* G ⧸ commutator G).range ⊓
    (powMonoidHom p : G ⧸ commutator G →* G ⧸ commutator G).ker

/-- The preimage `H` of `Ω = (V ^ N)[p]` in `G`. -/
@[expose] def oneDigitH (p N : ℕ) : Subgroup G :=
  (oneDigitOmega G p N).comap (QuotientGroup.mk' (commutator G))

theorem commutator_le_oneDigitH (p N : ℕ) : commutator G ≤ oneDigitH G p N := fun a ha => by
  change QuotientGroup.mk' (commutator G) a ∈ oneDigitOmega G p N
  have h1 : QuotientGroup.mk' (commutator G) a = 1 := (QuotientGroup.eq_one_iff a).mpr ha
  rw [h1]
  exact one_mem _

theorem card_oneDigitH [Finite G] (p N : ℕ) :
    Nat.card (oneDigitH G p N) = Nat.card (commutator G) * Nat.card (oneDigitOmega G p N) := by
  let φ : oneDigitH G p N →* oneDigitOmega G p N :=
    ((QuotientGroup.mk' (commutator G)).comp (oneDigitH G p N).subtype).codRestrict
      (oneDigitOmega G p N) fun x => x.2
  have hsurj : Function.Surjective φ := by
    rintro ⟨v, hv⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
    exact ⟨⟨g, hv⟩, Subtype.ext rfl⟩
  have hker : φ.ker = (commutator G).subgroupOf (oneDigitH G p N) := by
    ext x
    rw [MonoidHom.mem_ker, Subtype.ext_iff]
    exact QuotientGroup.eq_one_iff (x : G)
  have hq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv
  have hk := Nat.card_congr
    (Subgroup.subgroupOfEquivOfLe (commutator_le_oneDigitH G p N)).toEquiv
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker, hq, hker, hk, mul_comm]

theorem oneDigitH_pow_mem (p N : ℕ) : ∀ x ∈ oneDigitH G p N, x ^ p ∈ commutator G := by
  intro x hx
  have hp : (QuotientGroup.mk' (commutator G) x) ^ p = 1 := hx.2
  rw [← map_pow] at hp
  exact (QuotientGroup.eq_one_iff _).mp hp

theorem oneDigitH_mem_pow_range (p N : ℕ) :
    letI := commutatorQuotientCommGroup G
    ∀ x ∈ oneDigitH G p N, QuotientGroup.mk' (commutator G) x ∈
      (powMonoidHom N : G ⧸ commutator G →* G ⧸ commutator G).range :=
  fun _ hx => hx.1

theorem oneDigitH_class_zpow {p : ℕ} [Fact p.Prime] [Finite G] (hP : IsPGroup p G) {N : ℕ}
    {e u : ℤ} (he : e = (N : ℤ) * u) (hu : ¬ (p : ℤ) ∣ u) :
    ∀ x ∈ oneDigitH G p N, ∃ w : G ⧸ commutator G,
      w ^ e = QuotientGroup.mk' (commutator G) x := by
  intro x hx
  obtain ⟨v, hv⟩ := oneDigitH_mem_pow_range G p N x hx
  obtain ⟨w, hw⟩ := isPGroup_surjective_zpow (hP.to_quotient (commutator G)) hu v
  refine ⟨w, ?_⟩
  rw [he, mul_comm (N : ℤ) u, zpow_mul, hw, zpow_natCast]
  exact hv

end EnlargedSubgroup

/-! ### 4. Restricted maps on `H ⧸ [H, H]` and matching `sliceValueH` to `slicePoly` -/

section Matching

variable {G : Type*} [Group G] (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (e : ℤ)
  (H : Subgroup G)
include h3

theorem powSliceHom_mem_oneDigitSubgroup {p N : ℕ} (hHp : ∀ x ∈ H, x ^ p ∈ commutator G) {n : ℤ}
    (hpn : ((p * N : ℕ) : ℤ) ∣ n)
    (htrip : ∀ x ∈ H, ∀ g₁ g₂ : G, ⁅⁅x, g₁⁆, g₂⁆ ∈ endpointPowerAmbient h3 e)
    (hpow : ∀ x ∈ H, x ^ n ∈ commutator G)
    (hcorr : ∀ x ∈ H, ∀ y ∈ H, ⁅y, x⁆ ^ choose2 n ∈ endpointPowerAmbient h3 e) (x : H) :
    powSliceHom h3 e H n htrip hpow hcorr x ∈ oneDigitSubgroup h3 e N := by
  obtain ⟨k, hk⟩ := hpn
  have hx : ((x : G) ^ n) = (((x : G) ^ p) ^ k) ^ N := by
    rw [hk, Nat.cast_mul, mul_assoc, mul_comm (N : ℤ) k, ← mul_assoc, zpow_mul, zpow_mul,
      zpow_natCast, zpow_natCast]
  let a : commutator G := ⟨(x : G) ^ p, hHp x x.2⟩ ^ k
  refine Subgroup.mem_sup_left ⟨QuotientGroup.mk' (endpointPower h3 e) a, ?_⟩
  change (QuotientGroup.mk' (endpointPower h3 e) a) ^ N =
    QuotientGroup.mk' (endpointPower h3 e) ⟨(x : G) ^ n, hpow x x.2⟩
  rw [← map_pow]
  refine congrArg (QuotientGroup.mk' (endpointPower h3 e)) (Subtype.ext ?_)
  rw [Subgroup.coe_pow, Subgroup.coe_zpow]
  exact hx.symm

theorem bracketHV_mem_oneDigitSubgroup {N : ℕ}
    (hHA : ∀ x ∈ H, ∀ a ∈ commutator G, ⁅x, a⁆ ∈ endpointPowerAmbient h3 e)
    (htrip : ∀ x ∈ H, ∀ g₁ g₂ : G, ⁅⁅x, g₁⁆, g₂⁆ ∈ endpointPowerAmbient h3 e)
    (hHN : letI := commutatorQuotientCommGroup G
      ∀ x ∈ H, QuotientGroup.mk' (commutator G) x ∈
        (powMonoidHom N : G ⧸ commutator G →* G ⧸ commutator G).range)
    (x : H) (v : G ⧸ commutator G) :
    bracketHV h3 e H hHA htrip x v ∈ oneDigitSubgroup h3 e N := by
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
  obtain ⟨w₀, hw₀⟩ := hHN x x.2
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) w₀
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
  have ha : (w ^ N)⁻¹ * (x : G) ∈ commutator G := by
    refine (QuotientGroup.eq_one_iff _).mp ?_
    show QuotientGroup.mk' (commutator G) ((w ^ N)⁻¹ * (x : G)) = 1
    rw [powMonoidHom_apply] at hw₀
    rw [map_mul, map_inv, map_pow, hw₀, inv_mul_cancel]
  have hx : (x : G) = w ^ N * ((w ^ N)⁻¹ * (x : G)) := (mul_inv_cancel_left _ _).symm
  rw [bracketHV_mk, hx, pairOf_mul_left h3,
    tripleOf_eq_one_of_mem_commutator_left h3 ha y (w ^ N), inv_one, mul_one]
  have hpow : pairOf (w ^ N) y =
      pairOf w y ^ N * (tripleOf w y w)⁻¹ ^ choose2 (N : ℤ) := by
    rw [← zpow_natCast w N, pairOf_zpow_left h3 w y (N : ℤ), zpow_natCast]
  rw [hpow, map_mul, map_mul, map_pow]
  refine mul_mem (mul_mem ?_ ?_) ?_
  · exact Subgroup.mem_sup_left ⟨QuotientGroup.mk' (endpointPower h3 e) (pairOf w y), rfl⟩
  · refine Subgroup.mem_sup_right ⟨(⟨⁅⁅w, y⁆, w⁆,
      Subgroup.commutator_mem_commutator (bracket_mem w y) (Subgroup.mem_top w)⟩ :
      thirdLayer (⊤ : Subgroup G))⁻¹ ^ choose2 (N : ℤ), ?_⟩
    change QuotientGroup.mk' (endpointPower h3 e) _ = _
    rw [map_zpow, map_inv]
    exact congrArg (fun z : commutator G ⧸ endpointPower h3 e => z⁻¹ ^ choose2 (N : ℤ))
      (congrArg (QuotientGroup.mk' (endpointPower h3 e)) (Subtype.ext rfl))
  · refine Subgroup.mem_sup_right ⟨⟨⁅(w ^ N)⁻¹ * (x : G), y⁆,
      Subgroup.commutator_mem_commutator ha (Subgroup.mem_top y)⟩, ?_⟩
    exact congrArg (QuotientGroup.mk' (endpointPower h3 e)) (Subtype.ext rfl)

theorem pairPow_mem_oneDigitSubgroup {N : ℕ} (hNe : (N : ℤ) ∣ e) (u v : G ⧸ commutator G) :
    pairPow h3 e u v ∈ oneDigitSubgroup h3 e N := by
  obtain ⟨k, rfl⟩ := hNe
  let : CommGroup (commutator G ⧸ endpointPower h3 ((N : ℤ) * k)) := endpointQuotCommGroup h3 _
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) u
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
  refine Subgroup.mem_sup_left ⟨QuotientGroup.mk' (endpointPower h3 _) (pairOf x y ^ k), ?_⟩
  rw [pairPow_mk, powMonoidHom_apply, ← map_pow, ← zpow_natCast, ← zpow_mul,
    mul_comm k (N : ℤ)]

/-- The power map on `H ⧸ [H, H]` with codomain `E`. -/
@[expose] def powSliceAb {p N : ℕ} (hHp : ∀ x ∈ H, x ^ p ∈ commutator G) {n : ℤ}
    (hpn : ((p * N : ℕ) : ℤ) ∣ n)
    (htrip : ∀ x ∈ H, ∀ g₁ g₂ : G, ⁅⁅x, g₁⁆, g₂⁆ ∈ endpointPowerAmbient h3 e)
    (hpow : ∀ x ∈ H, x ^ n ∈ commutator G)
    (hcorr : ∀ x ∈ H, ∀ y ∈ H, ⁅y, x⁆ ^ choose2 n ∈ endpointPowerAmbient h3 e) :
    (H ⧸ commutator H) →* oneDigitSubgroup h3 e N :=
  letI := endpointQuotCommGroup h3 e
  let f : H →* oneDigitSubgroup h3 e N :=
    (powSliceHom h3 e H n htrip hpow hcorr).codRestrict (oneDigitSubgroup h3 e N)
      (powSliceHom_mem_oneDigitSubgroup h3 e H hHp hpn htrip hpow hcorr)
  QuotientGroup.lift (commutator H) f (Abelianization.commutator_subset_ker f)

theorem coe_powSliceAb_mk {p N : ℕ} (hHp : ∀ x ∈ H, x ^ p ∈ commutator G) {n : ℤ}
    (hpn : ((p * N : ℕ) : ℤ) ∣ n)
    (htrip : ∀ x ∈ H, ∀ g₁ g₂ : G, ⁅⁅x, g₁⁆, g₂⁆ ∈ endpointPowerAmbient h3 e)
    (hpow : ∀ x ∈ H, x ^ n ∈ commutator G)
    (hcorr : ∀ x ∈ H, ∀ y ∈ H, ⁅y, x⁆ ^ choose2 n ∈ endpointPowerAmbient h3 e) (x : H) :
    (powSliceAb h3 e H hHp hpn htrip hpow hcorr (QuotientGroup.mk' (commutator H) x) :
      commutator G ⧸ endpointPower h3 e) =
      QuotientGroup.mk' (endpointPower h3 e) ⟨(x : G) ^ n, hpow x x.2⟩ := rfl

/-- The first-letter pairing `(H ⧸ [H, H]) × V → E`. -/
@[expose] def bracketAb {N : ℕ}
    (hHA : ∀ x ∈ H, ∀ a ∈ commutator G, ⁅x, a⁆ ∈ endpointPowerAmbient h3 e)
    (htrip : ∀ x ∈ H, ∀ g₁ g₂ : G, ⁅⁅x, g₁⁆, g₂⁆ ∈ endpointPowerAmbient h3 e)
    (hHN : letI := commutatorQuotientCommGroup G
      ∀ x ∈ H, QuotientGroup.mk' (commutator G) x ∈
        (powMonoidHom N : G ⧸ commutator G →* G ⧸ commutator G).range) :
    letI := endpointQuotCommGroup h3 e
    (H ⧸ commutator H) →* (G ⧸ commutator G) →* oneDigitSubgroup h3 e N :=
  letI := endpointQuotCommGroup h3 e
  let f : H →* (G ⧸ commutator G) →* oneDigitSubgroup h3 e N :=
    MonoidHom.mk' (fun x => (bracketHV h3 e H hHA htrip x).codRestrict (oneDigitSubgroup h3 e N)
      (bracketHV_mem_oneDigitSubgroup h3 e H hHA htrip hHN x)) fun x x' =>
        MonoidHom.ext fun v => Subtype.ext (by
          change bracketHV h3 e H hHA htrip (x * x') v =
            bracketHV h3 e H hHA htrip x v * bracketHV h3 e H hHA htrip x' v
          rw [map_mul, MonoidHom.mul_apply])
  QuotientGroup.lift (commutator H) f (Abelianization.commutator_subset_ker f)

theorem coe_bracketAb_mk {N : ℕ}
    (hHA : ∀ x ∈ H, ∀ a ∈ commutator G, ⁅x, a⁆ ∈ endpointPowerAmbient h3 e)
    (htrip : ∀ x ∈ H, ∀ g₁ g₂ : G, ⁅⁅x, g₁⁆, g₂⁆ ∈ endpointPowerAmbient h3 e)
    (hHN : letI := commutatorQuotientCommGroup G
      ∀ x ∈ H, QuotientGroup.mk' (commutator G) x ∈
        (powMonoidHom N : G ⧸ commutator G →* G ⧸ commutator G).range)
    (x : H) (v : G ⧸ commutator G) :
    (bracketAb h3 e H hHA htrip hHN (QuotientGroup.mk' (commutator H) x) v :
      commutator G ⧸ endpointPower h3 e) = bracketHV h3 e H hHA htrip x v := rfl

/-- The pairing `(u, v) ↦ ⁅u, v⁆ ^ e` with codomain `E`. -/
@[expose] def pairPowSub {N : ℕ} (hNe : (N : ℤ) ∣ e) :
    letI := endpointQuotCommGroup h3 e
    (G ⧸ commutator G) →* (G ⧸ commutator G) →* oneDigitSubgroup h3 e N :=
  letI := endpointQuotCommGroup h3 e
  MonoidHom.mk' (fun u => (pairPow h3 e u).codRestrict (oneDigitSubgroup h3 e N)
    (pairPow_mem_oneDigitSubgroup h3 e hNe u)) fun u u' =>
      MonoidHom.ext fun v => Subtype.ext (by
        change pairPow h3 e (u * u') v = pairPow h3 e u v * pairPow h3 e u' v
        rw [map_mul, MonoidHom.mul_apply])

theorem coe_pairPowSub {N : ℕ} (hNe : (N : ℤ) ∣ e) (u v : G ⧸ commutator G) :
    (pairPowSub h3 e hNe u v : commutator G ⧸ endpointPower h3 e) = pairPow h3 e u v := rfl

/-- The cubic tail on `Fin m → V` with codomain `D₁ ≤ E`. -/
@[expose] def cubicSub (N : ℕ) {m : ℕ} (c : Fin m → Fin m → Fin m → ℤ) :
    letI := endpointQuotCommGroup h3 e
    (Fin m → G ⧸ commutator G) →* (Fin m → G ⧸ commutator G) →*
      (Fin m → G ⧸ commutator G) →* oneDigitThirdLayer h3 e N :=
  letI := thirdLayerCommGroup h3
  letI := endpointQuotCommGroup h3 e
  let ι : thirdLayer (⊤ : Subgroup G) →* oneDigitThirdLayer h3 e N :=
    ((thirdLayerMod h3 e).codRestrict (oneDigitSubgroup h3 e N)
      fun d => Subgroup.mem_sup_right ⟨d, rfl⟩).codRestrict (oneDigitThirdLayer h3 e N)
        fun d => ⟨d, rfl⟩
  (MonoidHom.compHom (MonoidHom.compHom ι)).comp (cubicTail h3 c)

theorem coe_cubicSub (N : ℕ) {m : ℕ} (c : Fin m → Fin m → Fin m → ℤ)
    (v₁ v₂ v₃ : Fin m → G ⧸ commutator G) :
    (((cubicSub h3 e N c v₁ v₂ v₃ : oneDigitThirdLayer h3 e N) :
      oneDigitSubgroup h3 e N) : commutator G ⧸ endpointPower h3 e) =
      QuotientGroup.mk' (endpointPower h3 e) (Subgroup.inclusion thirdLayer_le_commutator
        (cubicTail h3 c v₁ v₂ v₃)) := rfl

/-- The cubic tail vanishes when all three arguments are concentrated on the first letter. -/
theorem cubicSub_firstLetter_self (N : ℕ) {m : ℕ} (c : Fin m → Fin m → Fin m → ℤ)
    (y : G ⧸ commutator G) :
    letI := commutatorQuotientCommGroup G
    cubicSub h3 e N c (firstLetter m y) (firstLetter m y) (firstLetter m y) = 1 := by
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  refine Subtype.ext (Subtype.ext ?_)
  rw [coe_cubicSub]
  have h1 : letI := commutatorQuotientCommGroup G
      cubicTail h3 c (firstLetter m y) (firstLetter m y) (firstLetter m y) = 1 := by
    let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
    change ∏ r : Fin m, ∏ l : Fin m, ∏ s : Fin m,
      tripleV h3 (firstLetter m y r) (firstLetter m y l) (firstLetter m y s) ^ c r l s = 1
    refine Finset.prod_eq_one fun r _ => Finset.prod_eq_one fun l _ =>
      Finset.prod_eq_one fun s _ => ?_
    by_cases hr : r.val = 0
    · by_cases hl : l.val = 0
      · have hfr : firstLetter m y r = y := (firstLetter_apply y r).trans (ite_eq_left hr)
        have hfl : firstLetter m y l = y := (firstLetter_apply y l).trans (ite_eq_left hl)
        rw [hfr, hfl, tripleV_self h3, one_zpow]
      · have hfl : firstLetter m y l = 1 := (firstLetter_apply y l).trans (ite_eq_right hl)
        rw [hfl, map_one, MonoidHom.one_apply, one_zpow]
    · have hfr : firstLetter m y r = 1 := (firstLetter_apply y r).trans (ite_eq_right hr)
      rw [hfr, map_one, MonoidHom.one_apply, MonoidHom.one_apply, one_zpow]
  rw [h1, map_one, map_one]
  rfl

/-- `sliceValueH` equals the coercion of `slicePoly` on `H ⧸ [H, H]` and `V ^ m`. -/
theorem sliceValueH_eq_slicePoly {p N m q : ℕ} (hq : 2 * q ≤ m) (W : WordForm m) (f : Fin q → ℤ)
    (hHA : ∀ x ∈ H, ∀ a ∈ commutator G, ⁅x, a⁆ ∈ endpointPowerAmbient h3 e)
    (htrip : ∀ x ∈ H, ∀ g₁ g₂ : G, ⁅⁅x, g₁⁆, g₂⁆ ∈ endpointPowerAmbient h3 e)
    (hHp : ∀ x ∈ H, x ^ p ∈ commutator G) (hpn : ((p * N : ℕ) : ℤ) ∣ W.n)
    (hpow : ∀ x ∈ H, x ^ W.n ∈ commutator G)
    (hcorr : ∀ x ∈ H, ∀ y ∈ H, ⁅y, x⁆ ^ choose2 W.n ∈ endpointPowerAmbient h3 e)
    (hHN : letI := commutatorQuotientCommGroup G
      ∀ x ∈ H, QuotientGroup.mk' (commutator G) x ∈
        (powMonoidHom N : G ⧸ commutator G →* G ⧸ commutator G).range)
    (hNe : (N : ℤ) ∣ e) (x : H) (v : Fin m → G ⧸ commutator G) :
    letI := commutatorQuotientCommGroup G
    letI := commutatorQuotientCommGroup H
    letI := endpointQuotCommGroup h3 e
    sliceValueH h3 e H hHA htrip W hpow hq f x v =
      ((slicePoly (oneDigitThirdLayer h3 e N)
        (powSliceAb h3 e H hHp hpn htrip hpow hcorr)
        (linPart (bracketAb h3 e H hHA htrip hHN) W.b)
        (pairPart hq (pairPowSub h3 e hNe) f)
        (cubicSub h3 e N fun r l s => W.c (r.succ, l.succ, s.succ))
        (QuotientGroup.mk' (commutator H) x) v : oneDigitSubgroup h3 e N) :
        commutator G ⧸ endpointPower h3 e) := by
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (H ⧸ commutator H) := commutatorQuotientCommGroup H
  let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
  change _ = ((powSliceAb h3 e H hHp hpn htrip hpow hcorr (QuotientGroup.mk' (commutator H) x) *
      linPart (bracketAb h3 e H hHA htrip hHN) W.b (QuotientGroup.mk' (commutator H) x) v *
      (cubicSub h3 e N (fun r l s => W.c (r.succ, l.succ, s.succ)) v v v :
        oneDigitSubgroup h3 e N) *
      pairPart hq (pairPowSub h3 e hNe) f v v : oneDigitSubgroup h3 e N) :
    commutator G ⧸ endpointPower h3 e)
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, coe_powSliceAb_mk, coe_cubicSub]
  have hlin : ((linPart (bracketAb h3 e H hHA htrip hHN) W.b
      (QuotientGroup.mk' (commutator H) x) v : oneDigitSubgroup h3 e N) :
      commutator G ⧸ endpointPower h3 e) =
      ∏ i : Fin m, bracketHV h3 e H hHA htrip x (v i) ^ W.b i := by
    change (oneDigitSubgroup h3 e N).subtype (∏ i : Fin m, bracketAb h3 e H hHA htrip hHN
      (QuotientGroup.mk' (commutator H) x) (v i) ^ W.b i) = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zpow]
    exact congrArg (· ^ W.b i) (coe_bracketAb_mk h3 e H hHA htrip hHN x (v i))
  have hpair : ((pairPart hq (pairPowSub h3 e hNe) f v v : oneDigitSubgroup h3 e N) :
      commutator G ⧸ endpointPower h3 e) =
      ∏ k : Fin q, pairPow h3 e (v ⟨2 * k.val, by omega⟩) (v ⟨2 * k.val + 1, by omega⟩) ^ f k := by
    change (oneDigitSubgroup h3 e N).subtype (∏ k : Fin q, pairPowSub h3 e hNe
      (v ⟨2 * k.val, by omega⟩) (v ⟨2 * k.val + 1, by omega⟩) ^ f k) = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_zpow]
    exact congrArg (· ^ f k) (coe_pairPowSub h3 e hNe _ _)
  rw [hlin, hpair]
  rfl

/-- **Transferring a `slicePoly` density bound on `H ⧸ [H, H]` to `FibreBoundWF`.** If the good
inputs with vanishing `slicePoly` have density at least `1 / C`, and `C * |D ^ e| ≤ |H|`, then
the word satisfies `FibreBoundWF`. -/
theorem fibreBoundWF_of_oneDigit_poly [Finite G] {p N m q : ℕ} {hq : 2 * q ≤ m} {W : WordForm m}
    {diag : Fin q → ℤ} (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    (he : e = diag ⟨0, hq_pos⟩) {f : Fin q → ℤ} (hf : ∀ k, diag k = e * f k)
    (hHA : ∀ x ∈ H, ∀ a ∈ commutator G, ⁅x, a⁆ ∈ endpointPowerAmbient h3 e)
    (htrip : ∀ x ∈ H, ∀ g₁ g₂ : G, ⁅⁅x, g₁⁆, g₂⁆ ∈ endpointPowerAmbient h3 e)
    (hHp : ∀ x ∈ H, x ^ p ∈ commutator G) (hpn : ((p * N : ℕ) : ℤ) ∣ W.n)
    (hpow : ∀ x ∈ H, x ^ W.n ∈ commutator G)
    (hcorr : ∀ x ∈ H, ∀ y ∈ H, ⁅y, x⁆ ^ choose2 W.n ∈ endpointPowerAmbient h3 e)
    (hHN : letI := commutatorQuotientCommGroup G
      ∀ x ∈ H, QuotientGroup.mk' (commutator G) x ∈
        (powMonoidHom N : G ⧸ commutator G →* G ⧸ commutator G).range)
    (hNe : (N : ℤ) ∣ e) (good : G ⧸ commutator G → Prop)
    (hgood : Nat.card (endpointPower h3 e) = 1 ∨
      ∀ v, good v → Function.Surjective (fun a => bracketAV h3 a v))
    (C : ℕ) (hC : 0 < C) (hCH : C * Nat.card (endpointPower h3 e) ≤ Nat.card H)
    (hdens : letI := commutatorQuotientCommGroup G
      letI := commutatorQuotientCommGroup H
      letI := endpointQuotCommGroup h3 e
      Nat.card ((H ⧸ commutator H) × (Fin m → G ⧸ commutator G)) ≤
        C * Nat.card {t : (H ⧸ commutator H) × (Fin m → G ⧸ commutator G) //
          good (t.2 ⟨0, by omega⟩) ∧
            slicePoly (oneDigitThirdLayer h3 e N)
              (powSliceAb h3 e H hHp hpn htrip hpow hcorr)
              (linPart (bracketAb h3 e H hHA htrip hHN) W.b)
              (pairPart hq (pairPowSub h3 e hNe) f)
              (cubicSub h3 e N fun r l s => W.c (r.succ, l.succ, s.succ)) t.1 t.2 = 1}) :
    FibreBoundWF G h3 W := by
  subst he
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  let : CommGroup (H ⧸ commutator H) := commutatorQuotientCommGroup H
  let : CommGroup (commutator G ⧸ endpointPower h3 (diag ⟨0, hq_pos⟩)) :=
    endpointQuotCommGroup h3 (diag ⟨0, hq_pos⟩)
  let φ : H × (Fin m → G ⧸ commutator G) →*
      (H ⧸ commutator H) × (Fin m → G ⧸ commutator G) :=
    MonoidHom.prodMap (QuotientGroup.mk' (commutator H)) (MonoidHom.id _)
  have hφ : Function.Surjective φ := by
    rintro ⟨x, v⟩
    obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective (commutator H) x
    exact ⟨(h, v), rfl⟩
  let P : (H ⧸ commutator H) × (Fin m → G ⧸ commutator G) → Prop := fun t =>
    good (t.2 ⟨0, by omega⟩) ∧
      slicePoly (oneDigitThirdLayer h3 (diag ⟨0, hq_pos⟩) N)
        (powSliceAb h3 (diag ⟨0, hq_pos⟩) H hHp hpn htrip hpow hcorr)
        (linPart (bracketAb h3 (diag ⟨0, hq_pos⟩) H hHA htrip hHN) W.b)
        (pairPart hq (pairPowSub h3 (diag ⟨0, hq_pos⟩) hNe) f)
        (cubicSub h3 (diag ⟨0, hq_pos⟩) N fun r l s => W.c (r.succ, l.succ, s.succ)) t.1 t.2 = 1
  have hpull := (density_of_pullback φ hφ P C).mpr hdens
  rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin] at hpull
  have heq : Nat.card {p : H × (Fin m → G ⧸ commutator G) // P (φ p)} =
      Nat.card {p : H × (Fin m → G ⧸ commutator G) //
        good (p.2 ⟨0, by omega⟩) ∧
          sliceValueH h3 (diag ⟨0, hq_pos⟩) H hHA htrip W hpow hq f p.1 p.2 = 1} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun p => and_congr_right fun _ => ?_)
    have h1 := sliceValueH_eq_slicePoly h3 (diag ⟨0, hq_pos⟩) H hq W f hHA htrip hHp hpn hpow
      hcorr hHN hNe p.1 p.2
    exact ⟨fun h => h1.trans (congrArg Subtype.val h),
      fun h => Subtype.ext (h1.symm.trans h)⟩
  rw [heq] at hpull
  refine fibreBoundWF_of_subgroup_slice_good h3 H hsmith hq_pos hHA htrip hpow hf good hgood ?_
  refine Nat.le_of_mul_le_mul_left ?_ hC
  calc C * (Nat.card (endpointPower h3 (diag ⟨0, hq_pos⟩)) *
        Nat.card (G ⧸ commutator G) ^ m)
      = C * Nat.card (endpointPower h3 (diag ⟨0, hq_pos⟩)) *
          Nat.card (G ⧸ commutator G) ^ m := (mul_assoc _ _ _).symm
    _ ≤ Nat.card H * Nat.card (G ⧸ commutator G) ^ m := Nat.mul_le_mul_right _ hCH
    _ ≤ C * Nat.card {p : H × (Fin m → G ⧸ commutator G) //
        good (p.2 ⟨0, by omega⟩) ∧
          sliceValueH h3 (diag ⟨0, hq_pos⟩) H hHA htrip W hpow hq f p.1 p.2 = 1} := hpull

end Matching

end AmitClass3Rank2
