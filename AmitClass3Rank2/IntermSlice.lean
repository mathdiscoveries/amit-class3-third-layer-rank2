/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.IntermParams
public import AmitClass3Rank2.OneDigitSlice
public import AmitClass3Rank2.SubgroupSlice
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Branch 3, §2.1: slice facts on the intermediate subgroup `H`

For a finite `p`-group of class at most three with `D ≅ C_p × C_p`, take `r ≥ 1` and
`H = π⁻¹((pʳV)[p])` (Prop N11b, Remark N11c, §23.4, §27.5).

* `HSub_comm_A`, `tripleV_HSub_eq_one`: `H` centralizes `A` and kills every triple bracket;
* `bracket_HSub_HSub_le_D`: `⁅H, H⁆ ≤ D`;
* `pow_n_mul_HSub`, `pow_n_mem_E`: `x ↦ xⁿ` is a homomorphism on `H` landing in `E = pʳA · D`
  whenever `pʳ⁺¹ ∣ n`;
* `fibreBoundWF_of_HSub_cost` reduces the problem to a count on `H × G ^ mW` with cost at most
  `|pʳW| * p ^ c` for `c ≤ mI + sI + 2`, where `mI = log_p |W[pʳ]|` and `mW` counts tail letters.
* `ESubToPRW`, `Espace`, `EspaceToPspace`, `card_Espace`, `finrank_Espace`, `card_pESub_mul`:
  the exact sequence `0 → D ⧸ (D ⊓ pE) → E ⧸ pE → P → 0` and its cardinalities;
* `powNHomH`, `bracketHE`, `pairPowE`, `sliceValueHabE`, `eval_HSub_eq_sliceValueHabE`:
  exact `E`-valued slice homomorphisms and exact evaluation on `Hab × V ^ m`;
* `eval_HSub_mod_D_hom`, `xRowModDHom`: the mod-`D` homomorphism `H × G ^ q →* pʳW` in `(x, v)`
  for fixed non-partner letters `u` (with `x`-only hom `xRowModDHom` for arbitrary fixed `y`);
* `isPolyMap_sliceValueHabE_quad`, `isPolyMap_sliceValueHabE_cubic`, `exists_pow_pairPowE_eq_pow`,
  `sliceValueHabE_shift_second`: `E ⧸ pE` polynomial degrees and `pE`-filling shift;
* `card_two_cubic_rank2_ge`, `uniform_two_cubic_cost`: Remark N11c / §27.5 cost `c = 12` count.
-/

public section

namespace AmitClass3Rank2

open Multiplicative
open scoped commutatorElement

/-! ### Membership in `H` -/

theorem mem_HSub_iff {p : ℕ} {G : Type*} [Group G] {r : ℕ} {x : G} :
    x ∈ HSub p G r ↔ (∃ v : G ⧸ commutator G, v ^ (p ^ r) = QuotientGroup.mk' (commutator G) x) ∧
      QuotientGroup.mk' (commutator G) x ^ p = 1 :=
  Iff.rfl

/-- `D` has exponent `p`, so it is killed by `pʳ` for `r ≥ 1`. -/
theorem thirdLayer_pow_eq_one {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) (d : thirdLayer (⊤ : Subgroup G)) : d ^ (p ^ r) = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [pow_succ', pow_mul, elemThirdLayer_pow_p eD, one_pow]

/-! ### `H` centralizes `A` and kills the triple brackets -/

/-- **`⁅H, A⁆ = 1`.** The class of `x ∈ H` is a `pʳ`-th power in `V` and `D` has exponent `p`. -/
theorem HSub_comm_A {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {x : G} (hx : x ∈ HSub p G r) {a : G} (ha : a ∈ commutator G) :
    ⁅x, a⁆ = 1 := by
  let := thirdLayerCommGroup h3
  obtain ⟨⟨v, hv⟩, -⟩ := mem_HSub_iff.mp hx
  have key : bracketAV h3 ⟨a, ha⟩ (QuotientGroup.mk' (commutator G) x) = 1 := by
    rw [← hv, map_pow]
    exact thirdLayer_pow_eq_one eD hr _
  have h2 : ⁅a, x⁆ = 1 := congrArg Subtype.val key
  exact commutatorElement_eq_one_iff_commute.mpr
    (commutatorElement_eq_one_iff_commute.mp h2).symm

/-- **Triple brackets through `H` vanish.** Whichever slot carries the class of `x ∈ H`, the
descended triple bracket is `1`. -/
theorem tripleV_HSub_eq_one {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {x : G} (hx : x ∈ HSub p G r) (u w : G ⧸ commutator G) :
    tripleV h3 (QuotientGroup.mk' (commutator G) x) u w = 1 ∧
      tripleV h3 u (QuotientGroup.mk' (commutator G) x) w = 1 ∧
      tripleV h3 u w (QuotientGroup.mk' (commutator G) x) = 1 := by
  let := thirdLayerCommGroup h3
  obtain ⟨⟨v, hv⟩, -⟩ := mem_HSub_iff.mp hx
  refine ⟨?_, ?_, ?_⟩
  · rw [← hv, map_pow, MonoidHom.pow_apply, MonoidHom.pow_apply]
    exact thirdLayer_pow_eq_one eD hr _
  · rw [← hv, map_pow, MonoidHom.pow_apply]
    exact thirdLayer_pow_eq_one eD hr _
  · rw [← hv, map_pow]
    exact thirdLayer_pow_eq_one eD hr _

/-- `tripleOf` with an entry in `H` is trivial, in each of the three slots. -/
theorem tripleOf_HSub_eq_one {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {x : G} (hx : x ∈ HSub p G r) (y z : G) :
    tripleOf x y z = 1 ∧ tripleOf y x z = 1 ∧ tripleOf y z x = 1 := by
  obtain ⟨h₁, h₂, h₃⟩ := tripleV_HSub_eq_one h3 eD hr hx
    (QuotientGroup.mk' (commutator G) y) (QuotientGroup.mk' (commutator G) z)
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
  · exact congrArg (Subtype.val : thirdLayer (⊤ : Subgroup G) → G) h₁
  · exact congrArg (Subtype.val : thirdLayer (⊤ : Subgroup G) → G) h₂
  · exact congrArg (Subtype.val : thirdLayer (⊤ : Subgroup G) → G) h₃

/-- Every triple bracket has order dividing `p`, so its `d`-th power vanishes when `p ∣ d`. -/
theorem tripleOf_zpow_eq_one {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    (x y z : G) {d : ℤ} (hd : (p : ℤ) ∣ d) : tripleOf x y z ^ d = 1 := by
  have ht : tripleOf x y z ^ p = 1 := by
    have h := elemThirdLayer_pow_p eD (tripleV h3 (QuotientGroup.mk' (commutator G) x)
      (QuotientGroup.mk' (commutator G) y) (QuotientGroup.mk' (commutator G) z))
    refine Subtype.ext ?_
    have h' := congrArg Subtype.val h
    rw [Subgroup.coe_pow, Subgroup.coe_one] at h'
    rw [Subgroup.coe_pow, Subgroup.coe_one, coe_tripleOf]
    exact h'
  obtain ⟨t, rfl⟩ := hd
  rw [zpow_mul, zpow_natCast, ht, one_zpow]

/-! ### `⁅H, H⁆ ≤ D` -/

/-- **`⁅H, H⁆ ≤ D`.** For `x₁ = vᵖʳ` mod `A` and `x₂ᵖ ∈ A`, the class of `⁅x₁, x₂⁆` in `W` is
`β(v, x₂)^{pʳ} = β(v^{pʳ⁻¹}, x₂ᵖ) = 1`. -/
theorem bracket_HSub_HSub_le_D {p : ℕ} {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    {r : ℕ} (hr : 1 ≤ r) {x₁ x₂ : G} (hx₁ : x₁ ∈ HSub p G r) (hx₂ : x₂ ∈ HSub p G r) :
    ⁅x₁, x₂⁆ ∈ thirdLayer (⊤ : Subgroup G) := by
  let := commutatorQuotientCommGroup G
  let := derivedThirdQuotCommGroup h3
  obtain ⟨⟨v, hv⟩, -⟩ := mem_HSub_iff.mp hx₁
  have h2 : QuotientGroup.mk' (commutator G) x₂ ^ p = 1 := (mem_HSub_iff.mp hx₂).2
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have key : QuotientGroup.mk' (derivedThirdLayer G) (pairOf x₁ x₂) = 1 := by
    rw [← pairW_mk h3, ← hv, pow_succ', pow_mul', pairW_pow_left h3,
      ← map_pow (pairW h3 _), h2, map_one]
  have h := (QuotientGroup.eq_one_iff (N := derivedThirdLayer G) (pairOf x₁ x₂)).mp key
  exact Subgroup.mem_subgroupOf.mp h

/-! ### The power map on `H` -/

/-- **`x ↦ xⁿ` is a homomorphism on `H`** for `pʳ⁺¹ ∣ n`: the class-two correction
`⁅y, x⁆ ^ C(n, 2)` lies in the exponent-`p` group `D` and `p ∣ C(n, 2)`. -/
theorem pow_n_mul_HSub {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n) {x y : G}
    (hx : x ∈ HSub p G r) (hy : y ∈ HSub p G r) : (x * y) ^ n = x ^ n * y ^ n := by
  have hc := bracket_HSub_HSub_le_D h3 hr hy hx
  have hcx : Commute ⁅y, x⁆ x := (Subgroup.mem_center_iff.mp (h3 hc) x).symm
  have hcy : Commute ⁅y, x⁆ y := (Subgroup.mem_center_iff.mp (h3 hc) y).symm
  have hcp : ⁅y, x⁆ ^ p = 1 := by
    have h := congrArg Subtype.val (elemThirdLayer_pow_p eD ⟨_, hc⟩)
    rwa [Subgroup.coe_pow, Subgroup.coe_one] at h
  have hp2 : (p : ℤ) ∣ choose2 n := by
    refine dvd_choose2_of_sq_dvd (dvd_trans ?_ hn)
    push_cast
    rw [← sq]
    exact pow_dvd_pow _ (by omega)
  obtain ⟨t, ht⟩ := hp2
  rw [mul_zpow_eq_zpow_mul_zpow_mul_choose2 rfl hcx hcy n, ht, zpow_mul, zpow_natCast, hcp,
    one_zpow, mul_one]

/-- **`xⁿ ∈ E = pʳA · D` for `x ∈ H`** when `pʳ⁺¹ ∣ n`: `xᵖ ∈ A` and `xⁿ = (xᵖ)^{pʳ t}`. -/
theorem pow_n_mem_E {p : ℕ} {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    {r : ℕ} {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n) {x : G} (hx : x ∈ HSub p G r) :
    ∃ h : x ^ n ∈ commutator G, (⟨x ^ n, h⟩ : commutator G) ∈ ESub p h3 r := by
  have h2 : QuotientGroup.mk' (commutator G) x ^ p = 1 := (mem_HSub_iff.mp hx).2
  have hxp : x ^ p ∈ commutator G :=
    (QuotientGroup.eq_one_iff (x ^ p)).mp (by rw [QuotientGroup.mk_pow]; exact h2)
  obtain ⟨t, rfl⟩ := hn
  let a : commutator G := (⟨x ^ p, hxp⟩ : commutator G) ^ t
  have hxn : x ^ (((p ^ (r + 1) : ℕ) : ℤ) * t) = ((a ^ (p ^ r) : commutator G) : G) := by
    rw [Subgroup.coe_pow, Subgroup.coe_zpow]
    change _ = ((x ^ p) ^ t) ^ (p ^ r)
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
    congr 1
    push_cast
    ring
  refine ⟨hxn ▸ (a ^ (p ^ r)).2, ?_⟩
  have heq : (⟨x ^ (((p ^ (r + 1) : ℕ) : ℤ) * t), hxn ▸ (a ^ (p ^ r)).2⟩ : commutator G) =
      a ^ (p ^ r) := Subtype.ext hxn
  rw [heq]
  let := derivedCommGroup h3
  exact Subgroup.mem_sup_left (MonoidHom.mem_range.mpr ⟨a, rfl⟩)

/-! ### The slice reduction -/

/-- **The slice reduction (Prop N11b).** Apply `card_HSub` to pay the cost of restricting the
first letter to `H`. The exponent in `|H| = |pʳW| * p ^ (mI + sI + 2)` uses the torsion
parameter `mI`, independently of the number `mW` of tail letters. -/
theorem fibreBoundWF_of_HSub_cost {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW : ℕ} (W : WordForm mW) (r c : ℕ) (hc : c ≤ mI p h3 r + sI p G r + 2)
    (hcount : Nat.card G ^ mW * Nat.card (HSub p G r) ≤
      Nat.card (pRW p h3 r) * p ^ c *
        Nat.card {z : HSub p G r × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1}) :
    FibreBoundWF G h3 W := by
  have hinj : Nat.card {z : HSub p G r × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1} ≤
      Nat.card {z : G × (Fin mW → G) // W.eval h3 z.1 z.2 = 1} := by
    refine Nat.card_le_card_of_injective (fun z => ⟨((z.1.1 : G), z.1.2), z.2⟩) ?_
    rintro ⟨⟨x, y⟩, _⟩ ⟨⟨x', y'⟩, _⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    exact Subtype.ext (Prod.ext (Subtype.ext h1) rfl)
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hH : Nat.card (pRW p h3 r) * p ^ c ≤ Nat.card (HSub p G r) := by
    rw [card_HSub hP h3 eD r]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp hc)
  have hpos : 0 < Nat.card (pRW p h3 r) * p ^ c :=
    Nat.mul_pos Nat.card_pos (pow_pos hp _)
  unfold FibreBoundWF
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc Nat.card (pRW p h3 r) * p ^ c * Nat.card G ^ mW
        ≤ Nat.card (HSub p G r) * Nat.card G ^ mW := Nat.mul_le_mul_right _ hH
    _ = Nat.card G ^ mW * Nat.card (HSub p G r) := Nat.mul_comm _ _
    _ ≤ _ := hcount
    _ ≤ _ := Nat.mul_le_mul_left _ hinj

/-! ### Structure of `E = pʳA · D`, `D ≤ E`, `E ⧸ D ≅ pʳW`, and `E ⧸ pE` -/

/-- `E = pʳA · D` is commutative, as a subgroup of `A = [G, G]`. -/
@[expose, reducible]
def ESubCommGroup (p : ℕ) {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) :
    CommGroup (ESub p h3 r) where
  toGroup := inferInstance
  mul_comm a b := Subtype.ext ((derivedCommGroup h3).mul_comm a.1 b.1)

/-- The third layer `D` viewed as a subgroup of `E = pʳA · D`. -/
@[expose] def DInE (p : ℕ) {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) :
    Subgroup (ESub p h3 r) :=
  (derivedThirdLayer G).subgroupOf (ESub p h3 r)

/-- Canonical isomorphism `DInE ≃* D`. -/
@[expose] def DInE_equiv_thirdLayer (p : ℕ) {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) :
    DInE p h3 r ≃* thirdLayer (⊤ : Subgroup G) where
  toFun d := ⟨d.1.1.1, Subgroup.mem_subgroupOf.mp d.2⟩
  invFun d :=
    ⟨⟨⟨d.1, thirdLayer_le_commutator d.2⟩,
      by
        let := derivedCommGroup h3
        exact Subgroup.mem_sup_right (Subgroup.mem_subgroupOf.mpr d.2)⟩,
     Subgroup.mem_subgroupOf.mpr d.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem DInE_pow_p {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    (r : ℕ) (d : DInE p h3 r) : d ^ p = 1 :=
  (DInE_equiv_thirdLayer p h3 r).injective (by
    rw [map_pow, map_one]; exact elemThirdLayer_pow_p eD _)

/-- Canonical projection `E = pʳA · D → pʳW` modulo `D`. -/
@[expose] def ESubToPRW (p : ℕ) {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) :
    ESub p h3 r →* pRW p h3 r :=
  ((QuotientGroup.mk' (derivedThirdLayer G)).comp (ESub p h3 r).subtype).codRestrict
    (pRW p h3 r) fun x => by
      let := derivedCommGroup h3
      let := derivedThirdQuotCommGroup h3
      obtain ⟨_, ⟨a, rfl⟩, d, hd, hx⟩ := Subgroup.mem_sup.mp x.2
      refine ⟨QuotientGroup.mk' (derivedThirdLayer G) a, ?_⟩
      change (QuotientGroup.mk' (derivedThirdLayer G) a) ^ (p ^ r) =
        QuotientGroup.mk' (derivedThirdLayer G) x.1
      have hd1 : QuotientGroup.mk' (derivedThirdLayer G) d = 1 :=
        (QuotientGroup.eq_one_iff d).mpr hd
      rw [← hx, map_mul, hd1, mul_one, ← map_pow]
      rfl

theorem coe_ESubToPRW (p : ℕ) {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) (e : ESub p h3 r) :
    ((ESubToPRW p h3 r e : pRW p h3 r) : commutator G ⧸ derivedThirdLayer G) =
      QuotientGroup.mk' (derivedThirdLayer G) e.1 := rfl

theorem ESubToPRW_surjective (p : ℕ) {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) :
    Function.Surjective (ESubToPRW p h3 r) := by
  let := derivedCommGroup h3
  let := derivedThirdQuotCommGroup h3
  rintro ⟨w, a, ha⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (derivedThirdLayer G) a
  refine ⟨⟨x ^ (p ^ r), Subgroup.mem_sup_left ⟨x, rfl⟩⟩, Subtype.ext ?_⟩
  change QuotientGroup.mk' (derivedThirdLayer G) (x ^ (p ^ r)) = w
  rw [map_pow]
  exact ha

theorem ker_ESubToPRW (p : ℕ) {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) :
    (ESubToPRW p h3 r).ker = DInE p h3 r := by
  ext e
  constructor
  · intro he
    have h1 : QuotientGroup.mk' (derivedThirdLayer G) e.1 = 1 :=
      congrArg Subtype.val (MonoidHom.mem_ker.mp he)
    exact (QuotientGroup.eq_one_iff e.1).mp h1
  · intro he
    exact MonoidHom.mem_ker.mpr (Subtype.ext ((QuotientGroup.eq_one_iff e.1).mpr he))

theorem index_DInE (p : ℕ) {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) :
    (DInE p h3 r).index = Nat.card (pRW p h3 r) := by
  rw [← ker_ESubToPRW p h3 r]
  exact Nat.card_congr
    (QuotientGroup.quotientKerEquivOfSurjective (ESubToPRW p h3 r)
      (ESubToPRW_surjective p h3 r)).toEquiv

theorem card_DInE {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    (r : ℕ) : Nat.card (DInE p h3 r) = p ^ 2 :=
  (Nat.card_congr (DInE_equiv_thirdLayer p h3 r).toEquiv).trans (elemThirdLayer_card eD)

theorem card_ESub {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    (r : ℕ) : Nat.card (ESub p h3 r) = Nat.card (pRW p h3 r) * p ^ 2 := by
  rw [← (DInE p h3 r).index_mul_card, index_DInE p h3 r, card_DInE h3 eD r]

/-! ### The `𝔽_p`-space `E ⧸ pE` and its exact sequence over `P` -/

/-- `E ⧸ pE` as an `𝔽_p`-vector space (`ModPVec p (ESub p h3 r)`). -/
abbrev Espace (p : ℕ) {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) : Type _ :=
  letI := ESubCommGroup p h3 r
  ModPVec p (ESub p h3 r)

/-- Canonical projection `E → E ⧸ pE`. -/
@[expose] def espaceMk (p : ℕ) {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) (e : ESub p h3 r) :
    Espace p h3 r :=
  letI := ESubCommGroup p h3 r
  ModPVec.mk p e

/-- Canonical projection `pʳW → P = pʳW ⧸ pʳ⁺¹W`. -/
@[expose] def pspaceMk (p : ℕ) {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) (w : pRW p h3 r) :
    Pspace p h3 r :=
  letI := derivedThirdQuotCommGroup h3
  ModPVec.mk p w

/-- Canonical surjection `E ⧸ pE →ₗ P = pʳW ⧸ pʳ⁺¹W`. -/
@[expose] noncomputable def EspaceToPspace (p : ℕ) [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) :
    Espace p h3 r →ₗ[ZMod p] Pspace p h3 r :=
  letI := ESubCommGroup p h3 r
  letI := derivedThirdQuotCommGroup h3
  ModPVec.liftLinear ((ModPVec.mkHom p (pRW p h3 r)).comp (ESubToPRW p h3 r))

theorem EspaceToPspace_mk (p : ℕ) [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) (e : ESub p h3 r) :
    EspaceToPspace p h3 r (espaceMk p h3 r e) = pspaceMk p h3 r (ESubToPRW p h3 r e) := rfl

theorem EspaceToPspace_surjective (p : ℕ) [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) :
    Function.Surjective (EspaceToPspace p h3 r) := by
  let := derivedThirdQuotCommGroup h3
  intro w
  obtain ⟨x, rfl⟩ := ModPVec.mk_surjective p (M := pRW p h3 r) w
  obtain ⟨e, rfl⟩ := ESubToPRW_surjective p h3 r x
  exact ⟨espaceMk p h3 r e, rfl⟩

theorem mem_ker_EspaceToPspace_iff (p : ℕ) [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) (x : Espace p h3 r) :
    x ∈ LinearMap.ker (EspaceToPspace p h3 r) ↔
      ∃ d : DInE p h3 r, espaceMk p h3 r (d : ESub p h3 r) = x := by
  let := ESubCommGroup p h3 r
  let := derivedThirdQuotCommGroup h3
  constructor
  · intro hx
    obtain ⟨e, rfl⟩ := ModPVec.mk_surjective p (M := ESub p h3 r) x
    have h0 : ModPVec.mk p (ESubToPRW p h3 r e) = 0 := LinearMap.mem_ker.mp hx
    obtain ⟨w, hw⟩ := (ModPVec.mk_eq_zero_iff p _).mp h0
    obtain ⟨y, rfl⟩ := ESubToPRW_surjective p h3 r w
    have hd : e * (y ^ p)⁻¹ ∈ DInE p h3 r := by
      rw [← ker_ESubToPRW p h3 r, MonoidHom.mem_ker, map_mul, map_inv, map_pow, hw,
        mul_inv_cancel]
    refine ⟨⟨e * (y ^ p)⁻¹, hd⟩, ?_⟩
    change ModPVec.mk p (e * (y ^ p)⁻¹) = ModPVec.mk p e
    have hyp : ModPVec.mk p (y ^ p) = 0 := (ModPVec.mk_eq_zero_iff p _).mpr ⟨y, rfl⟩
    rw [ModPVec.mk_mul, ModPVec.mk_inv, hyp, neg_zero, add_zero]
  · rintro ⟨d, rfl⟩
    rw [LinearMap.mem_ker, EspaceToPspace_mk]
    have h1 : ESubToPRW p h3 r (d : ESub p h3 r) = 1 :=
      MonoidHom.mem_ker.mp ((ker_ESubToPRW p h3 r).symm ▸ d.2)
    change ModPVec.mk p (ESubToPRW p h3 r (d : ESub p h3 r)) = 0
    rw [h1, ModPVec.mk_one]

/-- Canonical injection `D ⧸ (D ⊓ pE) →* Multiplicative (E ⧸ pE)`. -/
@[expose] def DmodpEToEspaceHom (p : ℕ) {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) :
    letI := derivedCommGroup h3
    DmodpE p h3 r →* Multiplicative (Espace p h3 r) :=
  letI := ESubCommGroup p h3 r
  letI := derivedCommGroup h3
  let emb : derivedThirdLayer G →* ESub p h3 r :=
    { toFun := fun d => ⟨d.1, Subgroup.mem_sup_right d.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  QuotientGroup.lift ((pESub p h3 r).subgroupOf (derivedThirdLayer G))
    ((ModPVec.mkHom p (ESub p h3 r)).comp emb) fun d hd => by
      obtain ⟨y, hy, hyd⟩ := hd
      apply MonoidHom.mem_ker.mpr
      apply toAdd.injective
      rw [toAdd_one]
      exact (ModPVec.mk_eq_zero_iff p (emb d)).mpr ⟨⟨y, hy⟩, Subtype.ext hyd⟩

theorem DmodpEToEspaceHom_injective (p : ℕ) {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) :
    Function.Injective (DmodpEToEspaceHom p h3 r) := by
  let := ESubCommGroup p h3 r
  let := derivedCommGroup h3
  refine (injective_iff_map_eq_one _).mpr fun q hq => ?_
  obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective _ q
  have h0 : ModPVec.mk p (⟨d.1, Subgroup.mem_sup_right d.2⟩ : ESub p h3 r) = 0 :=
    congrArg toAdd hq
  obtain ⟨y, hy⟩ := (ModPVec.mk_eq_zero_iff p _).mp h0
  refine (QuotientGroup.eq_one_iff d).mpr ?_
  exact ⟨y.1, y.2, congrArg Subtype.val hy⟩

theorem card_DmodpE {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    (r : ℕ) : Nat.card (DmodpE p h3 r) = p ^ deltaI p h3 r := by
  let := derivedCommGroup h3
  have hexp : ∀ x : DmodpE p h3 r, x ^ p = 1 := fun x => by
    obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective _ x
    rw [← map_pow]
    have hd : d ^ p = 1 := by
      have h1 := elemThirdLayer_pow_p eD ⟨d.1.1, Subgroup.mem_subgroupOf.mp d.2⟩
      exact Subtype.ext (Subtype.ext (by
        have h' := congrArg Subtype.val h1
        simpa [Subgroup.coe_pow] using h'))
    rw [hd, map_one]
  have hker : (powMonoidHom p : DmodpE p h3 r →* DmodpE p h3 r).ker = ⊤ :=
    eq_top_iff.mpr fun x _ => MonoidHom.mem_ker.mpr (hexp x)
  calc Nat.card (DmodpE p h3 r)
      = Nat.card (⊤ : Subgroup (DmodpE p h3 r)) := (Nat.card_congr Subgroup.topEquiv.toEquiv).symm
    _ = Nat.card (powMonoidHom p : DmodpE p h3 r →* DmodpE p h3 r).ker := by rw [hker]
    _ = Nat.card (ModPVec p (DmodpE p h3 r)) := (ModPVec.card_eq_card_ker p _).symm
    _ = p ^ deltaI p h3 r := ModPVec.card_eq_pow_finrank (DmodpE p h3 r)

theorem card_Espace {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    (r : ℕ) : Nat.card (Espace p h3 r) = p ^ (tI p h3 r + deltaI p h3 r) := by
  let := ESubCommGroup p h3 r
  let := derivedCommGroup h3
  let φ : Multiplicative (Espace p h3 r) →* Multiplicative (Pspace p h3 r) :=
    AddMonoidHom.toMultiplicative (EspaceToPspace p h3 r).toAddMonoidHom
  have hφ : Function.Surjective φ := fun w => by
    obtain ⟨e, he⟩ := EspaceToPspace_surjective p h3 r (toAdd w)
    exact ⟨ofAdd e, toAdd.injective he⟩
  have hq : Nat.card (Multiplicative (Espace p h3 r) ⧸ φ.ker) = p ^ tI p h3 r := by
    calc Nat.card (Multiplicative (Espace p h3 r) ⧸ φ.ker)
        = Nat.card (Multiplicative (Pspace p h3 r)) :=
          Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ).toEquiv
      _ = Nat.card (Pspace p h3 r) := Nat.card_congr toAdd
      _ = p ^ tI p h3 r := card_Pspace p h3 r
  let ψ : DmodpE p h3 r → φ.ker := fun x =>
    ⟨DmodpEToEspaceHom p h3 r x, by
      obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective _ x
      refine MonoidHom.mem_ker.mpr (toAdd.injective ?_)
      change EspaceToPspace p h3 r (espaceMk p h3 r ⟨d.1, Subgroup.mem_sup_right d.2⟩) = 0
      exact LinearMap.mem_ker.mp ((mem_ker_EspaceToPspace_iff p h3 r _).mpr
        ⟨⟨⟨d.1, Subgroup.mem_sup_right d.2⟩, d.2⟩, rfl⟩)⟩
  have hψ : Function.Bijective ψ := by
    refine ⟨fun x y h => DmodpEToEspaceHom_injective p h3 r (congrArg Subtype.val h), ?_⟩
    rintro ⟨z, hz⟩
    have hz' : toAdd z ∈ LinearMap.ker (EspaceToPspace p h3 r) :=
      LinearMap.mem_ker.mpr (congrArg toAdd (MonoidHom.mem_ker.mp hz))
    obtain ⟨d, hd⟩ := (mem_ker_EspaceToPspace_iff p h3 r (toAdd z)).mp hz'
    refine ⟨QuotientGroup.mk' _ ⟨d.1.1, d.2⟩, Subtype.ext (toAdd.injective ?_)⟩
    exact hd
  have hker : Nat.card φ.ker = p ^ deltaI p h3 r :=
    (Nat.card_congr (Equiv.ofBijective ψ hψ)).symm.trans (card_DmodpE h3 eD r)
  calc Nat.card (Espace p h3 r)
      = Nat.card (Multiplicative (Espace p h3 r)) := (Nat.card_congr toAdd).symm
    _ = Nat.card (Multiplicative (Espace p h3 r) ⧸ φ.ker) * Nat.card φ.ker :=
        Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    _ = p ^ tI p h3 r * p ^ deltaI p h3 r := by rw [hq, hker]
    _ = p ^ (tI p h3 r + deltaI p h3 r) := (pow_add p _ _).symm

theorem finrank_Espace {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    (r : ℕ) : Module.finrank (ZMod p) (Espace p h3 r) = tI p h3 r + deltaI p h3 r := by
  let := ESubCommGroup p h3 r
  apply Nat.pow_right_injective (Fact.out : p.Prime).two_le
  dsimp only
  rw [← ModPVec.card_eq_pow_finrank (ESub p h3 r), card_Espace h3 eD r]

theorem card_pESub_mul {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    (r : ℕ) :
    Nat.card (pESub p h3 r) * p ^ (tI p h3 r + deltaI p h3 r) =
      Nat.card (pRW p h3 r) * p ^ 2 := by
  let := ESubCommGroup p h3 r
  let := derivedCommGroup h3
  let R : Subgroup (ESub p h3 r) := (powMonoidHom p : ESub p h3 r →* ESub p h3 r).range
  have hR : Nat.card (pESub p h3 r) = Nat.card R := Nat.card_congr
    { toFun := fun ⟨a, ha⟩ =>
        ⟨⟨a, by obtain ⟨y, hy, rfl⟩ := ha; exact pow_mem hy p⟩,
         by obtain ⟨y, hy, rfl⟩ := ha; exact ⟨⟨y, hy⟩, rfl⟩⟩
      invFun := fun ⟨e, he⟩ =>
        ⟨e.1, by obtain ⟨y, hy⟩ := he; exact ⟨y.1, y.2, congrArg Subtype.val hy⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [hR, ← card_Espace h3 eD r, ModPVec.card_eq_card_quot, mul_comm,
    ← Subgroup.card_eq_card_quotient_mul_card_subgroup R, card_ESub h3 eD r]

/-! ### Abelianization `Hab = H ⧸ [H, H]` and exact `E`-valued slice homomorphisms -/

/-- Abelianization `H ⧸ [H, H]` of the intermediate subgroup `H`. -/
abbrev Hab (p : ℕ) (G : Type*) [Group G] (r : ℕ) : Type _ :=
  HSub p G r ⧸ commutator (HSub p G r)

/-- Canonical projection `H → Hab`. -/
@[expose] def habMk (p : ℕ) {G : Type*} [Group G] (r : ℕ) : HSub p G r →* Hab p G r :=
  QuotientGroup.mk' (commutator (HSub p G r))

/-- Descend any homomorphism from `H` into a commutative group to `Hab = H ⧸ [H, H]`. -/
@[expose] def habLift {p : ℕ} {G : Type*} [Group G] {r : ℕ} {M : Type*} [CommGroup M]
    (φ : HSub p G r →* M) : Hab p G r →* M :=
  QuotientGroup.lift (commutator (HSub p G r)) φ fun _ ha => by
    have hle : commutator (HSub p G r) ≤ φ.ker := by
      rw [commutator_def, Subgroup.commutator_le]
      intro x _ y _
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact mul_comm _ _
    exact hle ha

theorem habLift_mk {p : ℕ} {G : Type*} [Group G] {r : ℕ} {M : Type*} [CommGroup M]
    (φ : HSub p G r →* M) (x : HSub p G r) : habLift φ (habMk p r x) = φ x := rfl

/-- The exact power homomorphism `x ↦ xⁿ : H →* E` when `pʳ⁺¹ ∣ n`. -/
@[expose] def powNHomH {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n) :
    HSub p G r →* ESub p h3 r :=
  MonoidHom.mk'
    (fun x => ⟨⟨(x : G) ^ n, (pow_n_mem_E h3 hn x.2).1⟩,
      by obtain ⟨_, h2⟩ := pow_n_mem_E h3 hn x.2; exact h2⟩)
    (fun x y => Subtype.ext (Subtype.ext (pow_n_mul_HSub h3 eD hr hn x.2 y.2)))

theorem coe_powNHomH {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n) (x : HSub p G r) :
    (((powNHomH h3 eD hr hn x : ESub p h3 r) : commutator G) : G) = (x : G) ^ n := rfl

/-- The power homomorphism descended to `Hab →* E`. -/
@[expose] def powNHomHab {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n) :
    Hab p G r →* ESub p h3 r :=
  letI := ESubCommGroup p h3 r
  habLift (powNHomH h3 eD hr hn)

theorem powNHomHab_mk {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n) (x : HSub p G r) :
    powNHomHab h3 eD hr hn (habMk p r x) = powNHomH h3 eD hr hn x := rfl

/-- For `x ∈ H` and `y ∈ G`, `⁅x, y⁆ ∈ E = pʳA · D`. -/
theorem pairOf_HSub_mem_E {p : ℕ} {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    {r : ℕ} {x : G} (hx : x ∈ HSub p G r) (y : G) :
    pairOf x y ∈ ESub p h3 r := by
  let := derivedCommGroup h3
  obtain ⟨⟨v, hv⟩, -⟩ := mem_HSub_iff.mp hx
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
  let a : G := (g ^ (p ^ r))⁻¹ * x
  have ha : a ∈ commutator G := by
    refine (QuotientGroup.eq_one_iff a).mp ?_
    change QuotientGroup.mk' (commutator G) ((g ^ (p ^ r))⁻¹ * x) = 1
    rw [map_mul, map_inv, map_pow, hv, inv_mul_cancel]
  have hx_eq : x = g ^ (p ^ r) * a := (mul_inv_cancel_left (g ^ (p ^ r)) x).symm
  rw [hx_eq, pairOf_mul_commutator_left h3 _ ha y, ← zpow_natCast g (p ^ r),
    pairOf_zpow_left h3 g y ((p ^ r : ℕ) : ℤ), zpow_natCast]
  refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_
  · exact Subgroup.mem_sup_left ⟨pairOf g y, rfl⟩
  · exact Subgroup.mem_sup_right (zpow_mem (inv_mem (Subgroup.mem_subgroupOf.mpr
      (Subgroup.commutator_mem_commutator (bracket_mem g y) (Subgroup.mem_top g)))) _)
  · refine Subgroup.mem_sup_right (Subgroup.mem_subgroupOf.mpr ?_)
    rw [coe_pairOf]
    rw [commutator_def] at ha
    exact Subgroup.commutator_mem_commutator ha (Subgroup.mem_top y)

/-- Exact biadditive commutator pairing `H × V → E`, `(x, yA) ↦ ⁅x, y⁆`. -/
@[expose] def bracketHE {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) :
    letI := ESubCommGroup p h3 r
    HSub p G r →* (G ⧸ commutator G) →* ESub p h3 r :=
  letI := ESubCommGroup p h3 r
  MonoidHom.mk'
    (fun x => QuotientGroup.lift (commutator G)
      (MonoidHom.mk' (fun y => ⟨pairOf (x : G) y, pairOf_HSub_mem_E h3 x.2 y⟩) fun y₁ y₂ =>
        Subtype.ext (by
          change pairOf (x : G) (y₁ * y₂) = pairOf (x : G) y₁ * pairOf (x : G) y₂
          rw [pairOf_mul_right h3, (tripleOf_HSub_eq_one h3 eD hr x.2 y₂ y₁).1, inv_one,
            mul_one]))
      fun a ha => Subtype.ext (Subtype.ext (by
        change ⁅(x : G), a⁆ = 1
        exact HSub_comm_A h3 eD hr x.2 ha)))
    fun x₁ x₂ => MonoidHom.ext fun v => by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
      refine Subtype.ext ?_
      change pairOf ((x₁ : G) * (x₂ : G)) y = pairOf (x₁ : G) y * pairOf (x₂ : G) y
      rw [pairOf_mul_left h3, (tripleOf_HSub_eq_one h3 eD hr x₂.2 y (x₁ : G)).1, inv_one, mul_one]

theorem coe_bracketHE {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) (x : HSub p G r) (y : G) :
    ((bracketHE h3 eD hr x (QuotientGroup.mk' (commutator G) y) : ESub p h3 r) : commutator G) =
      pairOf (x : G) y := rfl

/-- The exact biadditive commutator pairing descended to `Hab × V → E`. -/
@[expose] def bracketHabE {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) :
    letI := ESubCommGroup p h3 r
    Hab p G r →* (G ⧸ commutator G) →* ESub p h3 r :=
  letI := ESubCommGroup p h3 r
  habLift (bracketHE h3 eD hr)

theorem bracketHabE_mk {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) (x : HSub p G r) (v : G ⧸ commutator G) :
    bracketHabE h3 eD hr (habMk p r x) v = bracketHE h3 eD hr x v := rfl

/-- If `p ∣ b`, then `⁅x, y⁆ ^ b ∈ D` for `x ∈ H`: `p · (x A) = 0` kills `b β(x, y)` in `W`. -/
theorem pairOf_HSub_zpow_mem_D {p : ℕ} {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    {r : ℕ} {x : G} (hx : x ∈ HSub p G r) (y : G) {b : ℤ} (hb : (p : ℤ) ∣ b) :
    pairOf x y ^ b ∈ derivedThirdLayer G := by
  let := commutatorQuotientCommGroup G
  let := derivedThirdQuotCommGroup h3
  obtain ⟨t, rfl⟩ := hb
  refine (QuotientGroup.eq_one_iff _).mp ?_
  change QuotientGroup.mk' (derivedThirdLayer G) (pairOf x y ^ ((p : ℤ) * t)) = 1
  rw [map_zpow, zpow_mul, zpow_natCast, ← pairW_mk h3, ← pairW_pow_left h3,
    (mem_HSub_iff.mp hx).2, map_one (pairW h3), MonoidHom.one_apply, one_zpow]

theorem bracketHE_zpow_mem_DInE {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) (x : HSub p G r) (v : G ⧸ commutator G) {b : ℤ} (hb : (p : ℤ) ∣ b) :
    bracketHE h3 eD hr x v ^ b ∈ DInE p h3 r := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
  exact pairOf_HSub_zpow_mem_D h3 x.2 y hb

/-- Exact alternating bilinear pairing `(u, v) ↦ ⁅u, v⁆ ^ pʳ : V × V → E` for `r ≥ 1`. -/
@[expose] def pairPowE (p : ℕ) [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) :
    letI := ESubCommGroup p h3 r
    (G ⧸ commutator G) →* (G ⧸ commutator G) →* ESub p h3 r :=
  letI := ESubCommGroup p h3 r
  have hp_dvd : (p : ℤ) ∣ ((p ^ r : ℕ) : ℤ) := by
    push_cast; exact dvd_pow_self _ (by omega)
  let raw : G →* G →* ESub p h3 r :=
    MonoidHom.mk'
      (fun x => MonoidHom.mk'
        (fun y => ⟨pairOf x y ^ (p ^ r),
          by let := derivedCommGroup h3; exact Subgroup.mem_sup_left ⟨pairOf x y, rfl⟩⟩)
        fun y₁ y₂ => Subtype.ext (by
          let := derivedCommGroup h3
          change pairOf x (y₁ * y₂) ^ (p ^ r) = pairOf x y₁ ^ (p ^ r) * pairOf x y₂ ^ (p ^ r)
          rw [pairOf_mul_right h3, mul_pow, mul_pow, inv_pow,
            ← zpow_natCast (tripleOf x y₂ y₁) (p ^ r),
            tripleOf_zpow_eq_one h3 eD x y₂ y₁ hp_dvd, inv_one, mul_one]))
      fun x₁ x₂ => MonoidHom.ext fun y => Subtype.ext (by
        let := derivedCommGroup h3
        change pairOf (x₁ * x₂) y ^ (p ^ r) = pairOf x₁ y ^ (p ^ r) * pairOf x₂ y ^ (p ^ r)
        rw [pairOf_mul_left h3, mul_pow, mul_pow, inv_pow,
          ← zpow_natCast (tripleOf x₂ y x₁) (p ^ r),
          tripleOf_zpow_eq_one h3 eD x₂ y x₁ hp_dvd, inv_one, mul_one])
  QuotientGroup.lift (commutator G)
    (MonoidHom.mk'
      (fun x => QuotientGroup.lift (commutator G) (raw x) fun a ha => Subtype.ext (Subtype.ext (by
        have hmem : (pairOf x a : G) ∈ thirdLayer (⊤ : Subgroup G) := by
          rw [coe_pairOf]; exact bracket_commutator_mem_thirdLayer x ha
        have h1 := congrArg Subtype.val (thirdLayer_pow_eq_one eD hr ⟨_, hmem⟩)
        rw [Subgroup.coe_pow, Subgroup.coe_one] at h1
        change ((pairOf x a ^ (p ^ r) : commutator G) : G) = 1
        rw [Subgroup.coe_pow]
        exact h1)))
      fun x₁ x₂ => MonoidHom.ext fun v => by
        obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
        exact DFunLike.congr_fun (map_mul raw x₁ x₂) y)
    fun a ha => MonoidHom.ext fun v => by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
      rw [MonoidHom.one_apply]
      refine Subtype.ext (Subtype.ext ?_)
      have hmem : (pairOf a y : G) ∈ thirdLayer (⊤ : Subgroup G) := by
        rw [coe_pairOf]
        rw [commutator_def] at ha
        exact Subgroup.commutator_mem_commutator ha (Subgroup.mem_top y)
      have h1 := congrArg Subtype.val (thirdLayer_pow_eq_one eD hr ⟨_, hmem⟩)
      rw [Subgroup.coe_pow, Subgroup.coe_one] at h1
      change ((pairOf a y ^ (p ^ r) : commutator G) : G) = 1
      rw [Subgroup.coe_pow]
      exact h1

theorem coe_pairPowE {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) (x y : G) :
    ((pairPowE p h3 eD hr (QuotientGroup.mk' (commutator G) x)
        (QuotientGroup.mk' (commutator G) y) : ESub p h3 r) : commutator G) =
      pairOf x y ^ (p ^ r) := rfl

theorem pairPowE_self {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) (v : G ⧸ commutator G) :
    pairPowE p h3 eD hr v v = 1 := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
  exact Subtype.ext (by rw [coe_pairPowE, pairOf_self, one_pow]; rfl)

theorem ESubToPRW_pairPowE {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) (u v : G ⧸ commutator G) :
    ((ESubToPRW p h3 r (pairPowE p h3 eD hr u v) : pRW p h3 r) :
      commutator G ⧸ derivedThirdLayer G) = pairW h3 u v ^ (p ^ r) := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) u
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
  rw [coe_ESubToPRW, coe_pairPowE, map_pow, pairW_mk]

theorem EspaceToPspace_pairPowE {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) (u v : G ⧸ commutator G) :
    EspaceToPspace p h3 r (espaceMk p h3 r (pairPowE p h3 eD hr u v)) =
      betaPlus p h3 r (lspaceMk p r u) (lspaceMk p r v) := by
  let := derivedThirdQuotCommGroup h3
  rw [EspaceToPspace_mk, betaPlus_mk]
  refine congrArg (ModPVec.mk p) (Subtype.ext ?_)
  exact ESubToPRW_pairPowE h3 eD hr u v

/-- The cubic tail landing in `DInE p h3 r ≤ ESub p h3 r`. -/
@[expose] def cubicTailDInE (p : ℕ) {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) {mW : ℕ}
    (c : Fin mW → Fin mW → Fin mW → ℤ) :
    letI := ESubCommGroup p h3 r
    (Fin mW → G ⧸ commutator G) →* (Fin mW → G ⧸ commutator G) →*
      (Fin mW → G ⧸ commutator G) →* DInE p h3 r :=
  letI := ESubCommGroup p h3 r
  letI := thirdLayerCommGroup h3
  (MonoidHom.compHom (MonoidHom.compHom
    (DInE_equiv_thirdLayer p h3 r).symm.toMonoidHom)).comp (cubicTail h3 c)

/-! ### Exact `E`-valued evaluation on `Hab × V ^ m` -/

/-- Exact word value on `Hab × V ^ mW` landing in `E = pʳA · D`, when `pʳ⁺¹ ∣ W.n` and
`diag k = pʳ * f k`. -/
@[expose] def sliceValueHabE {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} (hq : 2 * q ≤ mW) (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ)
    (x : Hab p G r) (v : Fin mW → G ⧸ commutator G) : ESub p h3 r :=
  letI := ESubCommGroup p h3 r
  letI := commutatorQuotientCommGroup G
  letI := commutatorQuotientCommGroup (HSub p G r)
  slicePoly (DInE p h3 r) (powNHomHab h3 eD hr hpr1_n)
    (linPart (bracketHabE h3 eD hr) W.b)
    (pairPart hq (pairPowE p h3 eD hr) f)
    (cubicTailDInE p h3 r fun a b c => W.c (a.succ, b.succ, c.succ)) x v

/-- Exact evaluation on `H × G ^ mW`: every word value lands in `E` and agrees identically with
`sliceValueHabE` on `(habMk x, mk' ∘ y)`. -/
theorem eval_HSub_eq_sliceValueHabE {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    {f : Fin q → ℤ} (hf : ∀ k, diag k = ((p ^ r : ℕ) : ℤ) * f k)
    (x : HSub p G r) (y : Fin mW → G) :
    W.eval h3 (x : G) y =
      ((sliceValueHabE h3 eD hr hq W hpr1_n f (habMk p r x)
        (fun i => QuotientGroup.mk' (commutator G) (y i)) : ESub p h3 r) : G) := by
  let := derivedCommGroup h3
  let := thirdLayerCommGroup h3
  let := ESubCommGroup p h3 r
  let := commutatorQuotientCommGroup G
  let := commutatorQuotientCommGroup (HSub p G r)
  let v : Fin mW → G ⧸ commutator G := fun i => QuotientGroup.mk' (commutator G) (y i)
  let tup : Fin (mW + 1) → G := Fin.cons (x : G) y
  have hB : ((linPart (bracketHabE h3 eD hr) W.b (habMk p r x) v : ESub p h3 r) : commutator G) =
      ∏ i : Fin mW, pairOf (x : G) (y i) ^ W.b i := by
    change (ESub p h3 r).subtype (∏ i : Fin mW, bracketHE h3 eD hr x (v i) ^ W.b i) = _
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [map_zpow]; exact congrArg (· ^ W.b i) rfl
  have hP : ((pairPart hq (pairPowE p h3 eD hr) f v v : ESub p h3 r) : commutator G) =
      pairProd h3 W.e y := by
    rw [pairProd_of_smith h3 hsmith]
    change (ESub p h3 r).subtype (∏ k : Fin q,
      pairPowE p h3 eD hr (v ⟨2 * k.val, by omega⟩) (v ⟨2 * k.val + 1, by omega⟩) ^ f k) = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_zpow]
    change (pairOf (y ⟨2 * k.val, by omega⟩) (y ⟨2 * k.val + 1, by omega⟩) ^ (p ^ r)) ^ f k = _
    rw [hf k, zpow_mul, zpow_natCast]
  have hT : (((cubicTailDInE p h3 r (fun a b c => W.c (a.succ, b.succ, c.succ)) v v v :
        DInE p h3 r) : ESub p h3 r) : commutator G) =
      ∏ t : Fin (mW + 1) × Fin (mW + 1) × Fin (mW + 1),
        tripleOf (tup t.1) (tup t.2.1) (tup t.2.2) ^ W.c t := by
    have h₁ : ∀ l s : Fin (mW + 1), tripleOf (tup 0) (tup l) (tup s) ^ W.c (0, l, s) = 1 :=
      fun l s => by
        rw [show tup 0 = (x : G) from rfl, (tripleOf_HSub_eq_one h3 eD hr x.2 _ _).1, one_zpow]
    have h₂ : ∀ a s : Fin (mW + 1), tripleOf (tup a) (tup 0) (tup s) ^ W.c (a, 0, s) = 1 :=
      fun a s => by
        rw [show tup 0 = (x : G) from rfl, (tripleOf_HSub_eq_one h3 eD hr x.2 _ _).2.1, one_zpow]
    have h₃ : ∀ a l : Fin (mW + 1), tripleOf (tup a) (tup l) (tup 0) ^ W.c (a, l, 0) = 1 :=
      fun a l => by
        rw [show tup 0 = (x : G) from rfl, (tripleOf_HSub_eq_one h3 eD hr x.2 _ _).2.2, one_zpow]
    rw [Fintype.prod_prod_type, Fin.prod_univ_succ]
    simp only [Fintype.prod_prod_type]
    rw [Finset.prod_eq_one fun l _ => Finset.prod_eq_one fun s _ => h₁ l s, one_mul]
    have hcoe : (((cubicTailDInE p h3 r (fun a b c => W.c (a.succ, b.succ, c.succ)) v v v :
          DInE p h3 r) : ESub p h3 r) : commutator G) =
        Subgroup.inclusion thirdLayer_le_commutator
          (cubicTail h3 (fun a b c => W.c (a.succ, b.succ, c.succ)) v v v) := rfl
    rw [hcoe]
    change Subgroup.inclusion thirdLayer_le_commutator
        (∏ a : Fin mW, ∏ l : Fin mW, ∏ s : Fin mW,
          tripleV h3 (v a) (v l) (v s) ^ W.c (a.succ, l.succ, s.succ)) = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Fin.prod_univ_succ, Finset.prod_eq_one fun s _ => h₂ a.succ s, one_mul, map_prod]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [Fin.prod_univ_succ, h₃, one_mul, map_prod]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [map_zpow]
    exact congrArg (fun z : commutator G => z ^ W.c (a.succ, l.succ, s.succ)) (Subtype.ext rfl)
  change (x : G) ^ W.n * (((∏ i : Fin mW, pairOf (x : G) (y i) ^ W.b i) * pairProd h3 W.e y *
      ∏ t : Fin (mW + 1) × Fin (mW + 1) × Fin (mW + 1),
        tripleOf (tup t.1) (tup t.2.1) (tup t.2.2) ^ W.c t : commutator G) : G) = _
  rw [← coe_powNHomH h3 eD hr hpr1_n x, ← Subgroup.coe_mul]
  refine congrArg Subtype.val ?_
  change ((powNHomH h3 eD hr hpr1_n x : ESub p h3 r) : commutator G) * _ =
    ((sliceValueHabE h3 eD hr hq W hpr1_n f (habMk p r x) v : ESub p h3 r) : commutator G)
  unfold sliceValueHabE slicePoly
  simp only [Subgroup.coe_mul, powNHomHab_mk]
  rw [hB, hP, hT]
  ac_rfl

/-- Transfer any density bound between `H × G ^ mW` and the abelian `p`-group `Hab × V ^ mW`. -/
theorem card_HSub_of_sliceValueHabE {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    {f : Fin q → ℤ} (hf : ∀ k, diag k = ((p ^ r : ℕ) : ℤ) * f k) (C : ℕ) :
    Nat.card G ^ mW * Nat.card (HSub p G r) ≤
        C * Nat.card {z : HSub p G r × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1} ↔
      Nat.card (Hab p G r × (Fin mW → G ⧸ commutator G)) ≤
        C * Nat.card {z : Hab p G r × (Fin mW → G ⧸ commutator G) //
          sliceValueHabE h3 eD hr hq W hpr1_n f z.1 z.2 = 1} := by
  let πV : (Fin mW → G) →* (Fin mW → G ⧸ commutator G) :=
    (QuotientGroup.mk' (commutator G)).compLeft (Fin mW)
  let Ψ : HSub p G r × (Fin mW → G) →* Hab p G r × (Fin mW → G ⧸ commutator G) :=
    MonoidHom.prodMap (habMk p r) πV
  have hΨ : Function.Surjective Ψ := by
    rintro ⟨x, v⟩
    obtain ⟨x₀, rfl⟩ := QuotientGroup.mk'_surjective (commutator (HSub p G r)) x
    choose y hy using fun i => QuotientGroup.mk'_surjective (commutator G) (v i)
    exact ⟨(x₀, y), Prod.ext rfl (funext hy)⟩
  have hcard : Nat.card (HSub p G r × (Fin mW → G)) = Nat.card G ^ mW * Nat.card (HSub p G r) := by
    rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin mW), Fintype.card_fin,
      mul_comm]
  have heq : Nat.card {z : HSub p G r × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1} =
      Nat.card {z : HSub p G r × (Fin mW → G) //
        sliceValueHabE h3 eD hr hq W hpr1_n f (Ψ z).1 (Ψ z).2 = 1} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun z => ?_)
    rw [eval_HSub_eq_sliceValueHabE h3 eD hr hsmith hpr1_n hf z.1 z.2]
    exact ⟨fun h => Subtype.ext (Subtype.ext h),
      fun h => congrArg (fun e : ESub p h3 r => (e : G)) h⟩
  rw [← hcard, heq]
  exact density_of_pullback Ψ hΨ
    (fun z => sliceValueHabE h3 eD hr hq W hpr1_n f z.1 z.2 = 1) C

/-! ### The mod-`D` slice homomorphism `eval_HSub_mod_D_hom` -/

/-- Replace the second-partner coordinates `2k + 1` (`k < q`) of `u` by `v k`. -/
@[expose] def mergeSecond {G : Type*} {mW q : ℕ} (u : Fin mW → G) (v : Fin q → G)
    (i : Fin mW) : G :=
  if h : i.val % 2 = 1 ∧ i.val / 2 < q then v ⟨i.val / 2, h.2⟩ else u i

theorem mergeSecond_even {G : Type*} {mW q : ℕ} (hq : 2 * q ≤ mW) (u : Fin mW → G)
    (v : Fin q → G) (k : Fin q) :
    mergeSecond u v ⟨2 * k.val, by omega⟩ = u ⟨2 * k.val, by omega⟩ := by
  unfold mergeSecond
  exact dite_eq_right fun h => by have h1 : (2 * k.val) % 2 = 1 := h.1; omega

theorem mergeSecond_odd {G : Type*} {mW q : ℕ} (hq : 2 * q ≤ mW) (u : Fin mW → G)
    (v : Fin q → G) (k : Fin q) :
    mergeSecond u v ⟨2 * k.val + 1, by omega⟩ = v k := by
  unfold mergeSecond
  have h : (2 * k.val + 1) % 2 = 1 ∧ (2 * k.val + 1) / 2 < q := by have := k.isLt; omega
  rw [dite_eq_left h]
  exact congrArg v (Fin.ext (by dsimp only; omega))

theorem mergeSecond_of_not_isSecond {G : Type*} {mW q : ℕ} (u : Fin mW → G) (v : Fin q → G)
    {i : Fin mW} (hi : ¬ IsSecond q i) : mergeSecond u v i = u i := by
  unfold mergeSecond
  refine dite_eq_right fun h => hi ⟨h.1, ?_⟩
  have := h.2; omega

/-- For fixed non-partner letters `u : Fin mW → G`, the non-triple part of
`W.eval x (mergeSecond u v)` is an exact group homomorphism `H × G ^ q →* E = pʳA · D`. -/
@[expose] def nonTripleHomH {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} (hq : 2 * q ≤ mW) (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ) (u : Fin mW → G) :
    HSub p G r × (Fin q → G) →* ESub p h3 r :=
  letI := ESubCommGroup p h3 r
  let vu : Fin mW → G ⧸ commutator G := fun i => QuotientGroup.mk' (commutator G) (u i)
  let xPart : HSub p G r →* ESub p h3 r :=
    powNHomH h3 eD hr hpr1_n *
      MonoidHom.mk' (fun x => ∏ i : Fin mW, bracketHE h3 eD hr x (vu i) ^ W.b i) fun x₁ x₂ => by
        simp only [map_mul, MonoidHom.mul_apply, mul_zpow, Finset.prod_mul_distrib]
  let vPart : (Fin q → G) →* ESub p h3 r :=
    MonoidHom.mk'
      (fun v => ∏ k : Fin q,
        pairPowE p h3 eD hr (vu ⟨2 * k.val, by omega⟩)
          (QuotientGroup.mk' (commutator G) (v k)) ^ f k)
      fun v₁ v₂ => by
        simp only [Pi.mul_apply, map_mul, mul_zpow, Finset.prod_mul_distrib]
  xPart.comp (MonoidHom.fst _ _) * vPart.comp (MonoidHom.snd _ _)

/-- **Mod-`D` slice homomorphism (`eval_HSub_mod_D_hom`, Prop N11b / §23.4 / §27.1).**
For fixed non-partner letters `u : Fin mW → G`, `(x, v) ↦ W.eval x (mergeSecond u v) mod D` is
a group homomorphism `H × G ^ q →* pʳW` (note: fixing all `mW` letters `y` instead leaves the
constant shift `pairProd h3 W.e y mod D`, so the full word mod `D` is a homomorphism in `(x, v)`
once the partners `v` vary; the `x`-only part is exposed separately as `xRowModDHom`). -/
@[expose] def eval_HSub_mod_D_hom {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} (hq : 2 * q ≤ mW) (diag : Fin q → ℤ) (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (u : Fin mW → G) :
    HSub p G r × (Fin q → G) →* pRW p h3 r :=
  (ESubToPRW p h3 r).comp
    (nonTripleHomH h3 eD hr hq W hpr1_n (fun k => diag k / ((p ^ r : ℕ) : ℤ)) u)

/-- On `(x, v) ∈ H × G ^ q`, `W.eval x (mergeSecond u v)` equals `nonTripleHomH` times the cubic
tail in `D`. -/
theorem eval_HSub_mergeSecond {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    {f : Fin q → ℤ} (hf : ∀ k, diag k = ((p ^ r : ℕ) : ℤ) * f k)
    (u : Fin mW → G) (x : HSub p G r) (v : Fin q → G) :
    W.eval h3 (x : G) (mergeSecond u v) =
      ((nonTripleHomH h3 eD hr hq W hpr1_n f u (x, v) : ESub p h3 r) : G) *
        ((cubicTailDInE p h3 r (fun a b c => W.c (a.succ, b.succ, c.succ))
          (fun i => QuotientGroup.mk' (commutator G) (mergeSecond u v i))
          (fun i => QuotientGroup.mk' (commutator G) (mergeSecond u v i))
          (fun i => QuotientGroup.mk' (commutator G) (mergeSecond u v i)) : ESub p h3 r) : G) := by
  let := ESubCommGroup p h3 r
  let := commutatorQuotientCommGroup G
  let := commutatorQuotientCommGroup (HSub p G r)
  rw [eval_HSub_eq_sliceValueHabE h3 eD hr hsmith hpr1_n hf x (mergeSecond u v),
    ← Subgroup.coe_mul, ← Subgroup.coe_mul]
  refine congrArg (fun e : ESub p h3 r => (e : G)) ?_
  unfold sliceValueHabE slicePoly nonTripleHomH
  simp only [powNHomHab_mk, MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.coe_fst,
    MonoidHom.coe_snd, MonoidHom.mk'_apply]
  have hB : linPart (bracketHabE h3 eD hr) W.b (habMk p r x)
        (fun i => QuotientGroup.mk' (commutator G) (mergeSecond u v i)) =
      ∏ i : Fin mW, bracketHE h3 eD hr x (QuotientGroup.mk' (commutator G) (u i)) ^ W.b i := by
    change ∏ i : Fin mW,
      bracketHE h3 eD hr x (QuotientGroup.mk' (commutator G) (mergeSecond u v i)) ^ W.b i = _
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : IsSecond q i
    · rw [smith_b_second_eq_zero hsmith i hi, zpow_zero, zpow_zero]
    · rw [mergeSecond_of_not_isSecond u v hi]
  have hP : pairPart hq (pairPowE p h3 eD hr) f
        (fun i => QuotientGroup.mk' (commutator G) (mergeSecond u v i))
        (fun i => QuotientGroup.mk' (commutator G) (mergeSecond u v i)) =
      ∏ k : Fin q,
        pairPowE p h3 eD hr (QuotientGroup.mk' (commutator G) (u ⟨2 * k.val, by omega⟩))
          (QuotientGroup.mk' (commutator G) (v k)) ^ f k := by
    change ∏ k : Fin q, pairPowE p h3 eD hr
      (QuotientGroup.mk' (commutator G) (mergeSecond u v ⟨2 * k.val, by omega⟩))
      (QuotientGroup.mk' (commutator G) (mergeSecond u v ⟨2 * k.val + 1, by omega⟩)) ^ f k = _
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [mergeSecond_even hq u v k, mergeSecond_odd hq u v k]
  rw [hB, hP]
  ac_rfl

theorem eval_HSub_mod_D_hom_apply {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (hpr_diag : ∀ k : Fin q, ((p ^ r : ℕ) : ℤ) ∣ diag k)
    (u : Fin mW → G) (x : HSub p G r) (v : Fin q → G) :
    ∃ hA : W.eval h3 (x : G) (mergeSecond u v) ∈ commutator G,
      ((eval_HSub_mod_D_hom h3 eD hr hq diag W hpr1_n u (x, v) : pRW p h3 r) :
        commutator G ⧸ derivedThirdLayer G) =
      QuotientGroup.mk' (derivedThirdLayer G) ⟨W.eval h3 (x : G) (mergeSecond u v), hA⟩ := by
  let f : Fin q → ℤ := fun k => diag k / ((p ^ r : ℕ) : ℤ)
  have hf : ∀ k, diag k = ((p ^ r : ℕ) : ℤ) * f k :=
    fun k => (Int.mul_ediv_cancel' (hpr_diag k)).symm
  have hev := eval_HSub_mergeSecond h3 eD hr hsmith hpr1_n hf u x v
  let e1 : ESub p h3 r := nonTripleHomH h3 eD hr hq W hpr1_n f u (x, v)
  let d1 : DInE p h3 r := cubicTailDInE p h3 r (fun a b c => W.c (a.succ, b.succ, c.succ))
    (fun i => QuotientGroup.mk' (commutator G) (mergeSecond u v i))
    (fun i => QuotientGroup.mk' (commutator G) (mergeSecond u v i))
    (fun i => QuotientGroup.mk' (commutator G) (mergeSecond u v i))
  have hA : W.eval h3 (x : G) (mergeSecond u v) ∈ commutator G := by
    rw [hev]; exact mul_mem e1.1.2 d1.1.1.2
  refine ⟨hA, ?_⟩
  have hEq : (⟨W.eval h3 (x : G) (mergeSecond u v), hA⟩ : commutator G) = e1.1 * d1.1.1 :=
    Subtype.ext hev
  have hd1 : QuotientGroup.mk' (derivedThirdLayer G) d1.1.1 = 1 :=
    (QuotientGroup.eq_one_iff d1.1.1).mpr d1.2
  rw [hEq, map_mul, hd1, mul_one]
  rfl

theorem mem_ker_eval_HSub_mod_D_hom_iff {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (hpr_diag : ∀ k : Fin q, ((p ^ r : ℕ) : ℤ) ∣ diag k)
    (u : Fin mW → G) (x : HSub p G r) (v : Fin q → G) :
    (x, v) ∈ (eval_HSub_mod_D_hom h3 eD hr hq diag W hpr1_n u).ker ↔
      W.eval h3 (x : G) (mergeSecond u v) ∈ thirdLayer (⊤ : Subgroup G) := by
  obtain ⟨hA, happly⟩ := eval_HSub_mod_D_hom_apply h3 eD hr hsmith hpr1_n hpr_diag u x v
  rw [MonoidHom.mem_ker, ← Subtype.coe_inj, Subgroup.coe_one, happly]
  exact (QuotientGroup.eq_one_iff _).trans Subgroup.mem_subgroupOf

/-- The kernel of `eval_HSub_mod_D_hom` costs at most `|pʳW|` in `H × G ^ q`. -/
theorem card_le_mul_card_ker_eval_HSub_mod_D {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (hpr_diag : ∀ k : Fin q, ((p ^ r : ℕ) : ℤ) ∣ diag k) (u : Fin mW → G) :
    Nat.card (HSub p G r × (Fin q → G)) ≤
      Nat.card (pRW p h3 r) *
        Nat.card {xv : HSub p G r × (Fin q → G) //
          W.eval h3 (xv.1 : G) (mergeSecond u xv.2) ∈ thirdLayer (⊤ : Subgroup G)} := by
  let := derivedThirdQuotCommGroup h3
  have h1 := card_le_mul_card_ker (⊤ : Subgroup (pRW p h3 r))
    (eval_HSub_mod_D_hom h3 eD hr hq diag W hpr1_n u) fun _ => Subgroup.mem_top _
  rw [Nat.card_congr Subgroup.topEquiv.toEquiv] at h1
  refine h1.trans (Nat.mul_le_mul_left _ (le_of_eq (Nat.card_congr (Equiv.subtypeEquivRight ?_))))
  rintro ⟨x, v⟩
  exact mem_ker_eval_HSub_mod_D_hom_iff h3 eD hr hsmith hpr1_n hpr_diag u x v

/-- For arbitrary fixed letters `y : Fin mW → G`, the `x`-dependent part of `W.eval x y` modulo
`D` is a homomorphism `H →* pʳW`. -/
@[expose] def xRowModDHom {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW : ℕ} (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (y : Fin mW → G) :
    HSub p G r →* pRW p h3 r :=
  letI := ESubCommGroup p h3 r
  (ESubToPRW p h3 r).comp
    (powNHomH h3 eD hr hpr1_n *
      MonoidHom.mk'
        (fun x => ∏ i : Fin mW, bracketHE h3 eD hr x (QuotientGroup.mk' (commutator G) (y i)) ^
          W.b i)
        fun x₁ x₂ => by
          simp only [map_mul, MonoidHom.mul_apply, mul_zpow, Finset.prod_mul_distrib])

theorem eval_HSub_mod_D_eq_xRowModDHom_mul_pairProd {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW : ℕ} (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (x : HSub p G r) (y : Fin mW → G) :
    ∃ hA : W.eval h3 (x : G) y ∈ commutator G,
      QuotientGroup.mk' (derivedThirdLayer G) ⟨W.eval h3 (x : G) y, hA⟩ =
        ((xRowModDHom h3 eD hr W hpr1_n y x : pRW p h3 r) :
          commutator G ⧸ derivedThirdLayer G) *
          QuotientGroup.mk' (derivedThirdLayer G) (pairProd h3 W.e y) := by
  let := derivedCommGroup h3
  let tup : Fin (mW + 1) → G := Fin.cons (x : G) y
  let pw : commutator G := (powNHomH h3 eD hr hpr1_n x : ESub p h3 r).1
  let B : commutator G := ∏ i : Fin mW, pairOf (x : G) (y i) ^ W.b i
  let T : commutator G := ∏ t : Fin (mW + 1) × Fin (mW + 1) × Fin (mW + 1),
    tripleOf (tup t.1) (tup t.2.1) (tup t.2.2) ^ W.c t
  have hT : T ∈ derivedThirdLayer G :=
    Subgroup.prod_mem _ fun t _ => zpow_mem (Subgroup.mem_subgroupOf.mpr
      (Subgroup.commutator_mem_commutator (bracket_mem _ _) (Subgroup.mem_top _))) _
  have hev : W.eval h3 (x : G) y = ((pw * (B * pairProd h3 W.e y * T) : commutator G) : G) := rfl
  refine ⟨hev ▸ (pw * (B * pairProd h3 W.e y * T)).2, ?_⟩
  have hEq : (⟨W.eval h3 (x : G) y, hev ▸ (pw * (B * pairProd h3 W.e y * T)).2⟩ : commutator G) =
      pw * B * pairProd h3 W.e y * T :=
    Subtype.ext (hev.trans (congrArg Subtype.val (by ac_rfl)))
  have hT1 : QuotientGroup.mk' (derivedThirdLayer G) T = 1 :=
    (QuotientGroup.eq_one_iff T).mpr hT
  rw [hEq, map_mul, hT1, mul_one, map_mul]
  congr 1
  change QuotientGroup.mk' (derivedThirdLayer G) (pw * B) =
    QuotientGroup.mk' (derivedThirdLayer G)
      (pw * ((∏ i : Fin mW,
        bracketHE h3 eD hr x (QuotientGroup.mk' (commutator G) (y i)) ^ W.b i : ESub p h3 r) :
        commutator G))
  congr 2
  change _ = (ESub p h3 r).subtype (∏ i : Fin mW,
    bracketHE h3 eD hr x (QuotientGroup.mk' (commutator G) (y i)) ^ W.b i)
  rw [map_prod]
  exact (Finset.prod_congr rfl fun i _ => by rw [map_zpow]; exact congrArg (· ^ W.b i) rfl).symm

/-! ### `E ⧸ pE` polynomial degrees and `pE`-filling shifts for §§23.4–27.2 -/

/-- Any linear functional on `E ⧸ pE` killing `D` makes `sliceValueHabE` along an affine map a
polynomial map of degree at most `2`. -/
theorem isPolyMap_sliceValueHabE_quad {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} (hq : 2 * q ≤ mW) (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ)
    (χ : Espace p h3 r →ₗ[ZMod p] ZMod p)
    (hχD : ∀ d : DInE p h3 r, χ (espaceMk p h3 r (d : ESub p h3 r)) = 0)
    {Z : Type*} [CommGroup Z] (x₀ : Hab p G r) (v₀ : Fin mW → G ⧸ commutator G)
    (φX : Z →* Hab p G r) (φV : Z →* (Fin mW → G ⧸ commutator G)) :
    IsPolyMap p 2 fun z =>
      χ (espaceMk p h3 r (sliceValueHabE h3 eD hr hq W hpr1_n f (x₀ * φX z) (v₀ * φV z))) := by
  let := ESubCommGroup p h3 r
  let := commutatorQuotientCommGroup G
  let := commutatorQuotientCommGroup (HSub p G r)
  let χE : ESub p h3 r →* Multiplicative (ZMod p) :=
    MonoidHom.mk' (fun e => ofAdd (χ (espaceMk p h3 r e))) fun e₁ e₂ => by
      change ofAdd (χ (ModPVec.mk p (e₁ * e₂))) =
        ofAdd (χ (ModPVec.mk p e₁)) * ofAdd (χ (ModPVec.mk p e₂))
      rw [ModPVec.mk_mul, map_add, ofAdd_add]
  have h1 : IsPolyMap p 2 fun z => toAdd (χE (powNHomHab h3 eD hr hpr1_n (x₀ * φX z))) := by
    have hsplit : (fun z => toAdd (χE (powNHomHab h3 eD hr hpr1_n (x₀ * φX z)))) =
        fun z => toAdd (χE (powNHomHab h3 eD hr hpr1_n x₀)) +
          toAdd (χE (powNHomHab h3 eD hr hpr1_n (φX z))) := funext fun z => by
      rw [map_mul, map_mul, toAdd_mul]
    rw [hsplit]
    exact ((IsPolyMap.const _).mono (Nat.zero_le 2)).add
      ((IsPolyMap.hom ((χE.comp (powNHomHab h3 eD hr hpr1_n)).comp φX)).mono (by norm_num))
  have h2 : IsPolyMap p 2 fun z =>
      toAdd (χE (linPart (bracketHabE h3 eD hr) W.b (x₀ * φX z) (v₀ * φV z))) :=
    IsPolyMap.bilin_affine ((MonoidHom.compHom χE).comp (linPart (bracketHabE h3 eD hr) W.b))
      x₀ v₀ φX φV
  have h3' : IsPolyMap p 2 fun z =>
      toAdd (χE (pairPart hq (pairPowE p h3 eD hr) f (v₀ * φV z) (v₀ * φV z))) :=
    IsPolyMap.bilin_affine
      ((MonoidHom.compHom χE).comp (pairPart hq (pairPowE p h3 eD hr) f)) v₀ v₀ φV φV
  have hfun : (fun z =>
        χ (espaceMk p h3 r (sliceValueHabE h3 eD hr hq W hpr1_n f (x₀ * φX z) (v₀ * φV z)))) =
      fun z => toAdd (χE (powNHomHab h3 eD hr hpr1_n (x₀ * φX z))) +
        toAdd (χE (linPart (bracketHabE h3 eD hr) W.b (x₀ * φX z) (v₀ * φV z))) +
        toAdd (χE (pairPart hq (pairPowE p h3 eD hr) f (v₀ * φV z) (v₀ * φV z))) := by
    funext z
    change toAdd (χE (sliceValueHabE h3 eD hr hq W hpr1_n f (x₀ * φX z) (v₀ * φV z))) = _
    unfold sliceValueHabE slicePoly
    rw [map_mul χE, map_mul χE, map_mul χE, toAdd_mul, toAdd_mul, toAdd_mul]
    have hkill : toAdd (χE (cubicTailDInE p h3 r (fun a b c => W.c (a.succ, b.succ, c.succ))
        (v₀ * φV z) (v₀ * φV z) (v₀ * φV z) : ESub p h3 r)) = 0 := hχD _
    rw [hkill, add_zero]
  rw [hfun]
  exact (h1.add h2).add h3'

/-- Any linear functional on `E ⧸ pE` makes `sliceValueHabE` along an affine map a polynomial map
of degree at most `3`. -/
theorem isPolyMap_sliceValueHabE_cubic {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} (hq : 2 * q ≤ mW) (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ)
    (χ : Espace p h3 r →ₗ[ZMod p] ZMod p)
    {Z : Type*} [CommGroup Z] (x₀ : Hab p G r) (v₀ : Fin mW → G ⧸ commutator G)
    (φX : Z →* Hab p G r) (φV : Z →* (Fin mW → G ⧸ commutator G)) :
    IsPolyMap p 3 fun z =>
      χ (espaceMk p h3 r (sliceValueHabE h3 eD hr hq W hpr1_n f (x₀ * φX z) (v₀ * φV z))) := by
  let := ESubCommGroup p h3 r
  let := commutatorQuotientCommGroup G
  let := commutatorQuotientCommGroup (HSub p G r)
  let χE : ESub p h3 r →* Multiplicative (ZMod p) :=
    MonoidHom.mk' (fun e => ofAdd (χ (espaceMk p h3 r e))) fun e₁ e₂ => by
      change ofAdd (χ (ModPVec.mk p (e₁ * e₂))) =
        ofAdd (χ (ModPVec.mk p e₁)) * ofAdd (χ (ModPVec.mk p e₂))
      rw [ModPVec.mk_mul, map_add, ofAdd_add]
  have h1 : IsPolyMap p 3 fun z => toAdd (χE (powNHomHab h3 eD hr hpr1_n (x₀ * φX z))) := by
    have hsplit : (fun z => toAdd (χE (powNHomHab h3 eD hr hpr1_n (x₀ * φX z)))) =
        fun z => toAdd (χE (powNHomHab h3 eD hr hpr1_n x₀)) +
          toAdd (χE (powNHomHab h3 eD hr hpr1_n (φX z))) := funext fun z => by
      rw [map_mul, map_mul, toAdd_mul]
    rw [hsplit]
    exact ((IsPolyMap.const _).mono (Nat.zero_le 3)).add
      ((IsPolyMap.hom ((χE.comp (powNHomHab h3 eD hr hpr1_n)).comp φX)).mono (by norm_num))
  have h2 : IsPolyMap p 3 fun z =>
      toAdd (χE (linPart (bracketHabE h3 eD hr) W.b (x₀ * φX z) (v₀ * φV z))) :=
    (IsPolyMap.bilin_affine ((MonoidHom.compHom χE).comp (linPart (bracketHabE h3 eD hr) W.b))
      x₀ v₀ φX φV).mono (by norm_num)
  have h3' : IsPolyMap p 3 fun z =>
      toAdd (χE (pairPart hq (pairPowE p h3 eD hr) f (v₀ * φV z) (v₀ * φV z))) :=
    (IsPolyMap.bilin_affine
      ((MonoidHom.compHom χE).comp (pairPart hq (pairPowE p h3 eD hr) f))
      v₀ v₀ φV φV).mono (by norm_num)
  have h4 : IsPolyMap p 3 fun z =>
      toAdd (χE (cubicTailDInE p h3 r (fun a b c => W.c (a.succ, b.succ, c.succ))
        (v₀ * φV z) (v₀ * φV z) (v₀ * φV z) : ESub p h3 r)) :=
    IsPolyMap.trilin_affine
      ((MonoidHom.compHom (MonoidHom.compHom (χE.comp (DInE p h3 r).subtype))).comp
        (cubicTailDInE p h3 r fun a b c => W.c (a.succ, b.succ, c.succ)))
      v₀ v₀ v₀ φV φV φV
  have hfun : (fun z =>
        χ (espaceMk p h3 r (sliceValueHabE h3 eD hr hq W hpr1_n f (x₀ * φX z) (v₀ * φV z)))) =
      fun z => toAdd (χE (powNHomHab h3 eD hr hpr1_n (x₀ * φX z))) +
        toAdd (χE (linPart (bracketHabE h3 eD hr) W.b (x₀ * φX z) (v₀ * φV z))) +
        toAdd (χE (cubicTailDInE p h3 r (fun a b c => W.c (a.succ, b.succ, c.succ))
          (v₀ * φV z) (v₀ * φV z) (v₀ * φV z) : ESub p h3 r)) +
        toAdd (χE (pairPart hq (pairPowE p h3 eD hr) f (v₀ * φV z) (v₀ * φV z))) := by
    funext z
    change toAdd (χE (sliceValueHabE h3 eD hr hq W hpr1_n f (x₀ * φX z) (v₀ * φV z))) = _
    unfold sliceValueHabE slicePoly
    rw [map_mul χE, map_mul χE, map_mul χE, toAdd_mul, toAdd_mul, toAdd_mul]
  rw [hfun]
  exact ((h1.add h2).add h4).add h3'

/-- **`pE = p J_y` (§23.4(1)).** If `pʳ β(y, V)` surjects onto `P = pʳW ⧸ pʳ⁺¹W` and `p ∤ u`,
then `g ↦ (pairPowE y g ^ u) ^ p` surjects onto `E ^ p = pE`. -/
theorem exists_pow_pairPowE_eq_pow {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u) (y : G ⧸ commutator G)
    (hsurj : Function.Surjective (betaPlus p h3 r (lspaceMk p r y))) (e : ESub p h3 r) :
    ∃ g : G ⧸ commutator G, (pairPowE p h3 eD hr y g ^ u) ^ p = e ^ p := by
  let := ESubCommGroup p h3 r
  let := commutatorQuotientCommGroup G
  let := derivedThirdQuotCommGroup h3
  have hE : IsPGroup p (ESub p h3 r) := (hP.to_subgroup (commutator G)).to_subgroup (ESub p h3 r)
  let γ : (G ⧸ commutator G) →* ESub p h3 r :=
    (zpowGroupHom u).comp (pairPowE p h3 eD hr y)
  refine exists_pow_eq_pow hE (DInE p h3 r) (fun d hd => by
    have h1 := DInE_pow_p h3 eD r ⟨d, hd⟩
    exact congrArg Subtype.val h1) γ (fun e' => ?_) e
  have hu0 : (u : ZMod p) ≠ 0 := fun h => hu ((ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp h)
  obtain ⟨z, hz⟩ := hsurj ((u : ZMod p)⁻¹ • EspaceToPspace p h3 r (espaceMk p h3 r e'))
  obtain ⟨g, rfl⟩ := lspaceMk_surjective p r z
  refine ⟨g, ?_⟩
  have hγ_eq : EspaceToPspace p h3 r (espaceMk p h3 r (γ g)) =
      EspaceToPspace p h3 r (espaceMk p h3 r e') := by
    change EspaceToPspace p h3 r (ModPVec.mk p (pairPowE p h3 eD hr y g ^ u)) = _
    rw [ModPVec.mk_zpow, map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod p)]
    change (u : ZMod p) • EspaceToPspace p h3 r (espaceMk p h3 r (pairPowE p h3 eD hr y g)) = _
    rw [EspaceToPspace_pairPowE h3 eD hr y g, hz, smul_smul, mul_inv_cancel₀ hu0, one_smul]
  have hker : espaceMk p h3 r (e' * (γ g)⁻¹) ∈ LinearMap.ker (EspaceToPspace p h3 r) := by
    rw [LinearMap.mem_ker]
    change EspaceToPspace p h3 r (ModPVec.mk p (e' * (γ g)⁻¹)) = 0
    rw [ModPVec.mk_mul, ModPVec.mk_inv, map_add, map_neg]
    change EspaceToPspace p h3 r (espaceMk p h3 r e') +
      -EspaceToPspace p h3 r (espaceMk p h3 r (γ g)) = 0
    rw [← hγ_eq]
    exact add_neg_cancel _
  obtain ⟨d, hd⟩ := (mem_ker_EspaceToPspace_iff p h3 r _).mp hker
  have h0 : ModPVec.mk p (e' * (γ g)⁻¹ * (d : ESub p h3 r)⁻¹) = 0 := by
    rw [ModPVec.mk_mul, ModPVec.mk_inv]
    change espaceMk p h3 r (e' * (γ g)⁻¹) + -espaceMk p h3 r (d : ESub p h3 r) = 0
    rw [hd, add_neg_cancel]
  obtain ⟨t, ht⟩ := (ModPVec.mk_eq_zero_iff p _).mp h0
  have hdecomp : e' * (γ g)⁻¹ = (d : ESub p h3 r) * t ^ p := by
    rw [ht, mul_comm (d : ESub p h3 r), inv_mul_cancel_right]
  rw [hdecomp]
  exact Subgroup.mul_mem_sup d.2 ⟨t, rfl⟩

/-- Shifting the partner `v₁` by `g ^ p` multiplies `sliceValueHabE` by
`(pairPowE (v 0) g ^ f 0) ^ p` while leaving the `x`-row and cubic tail unchanged. -/
theorem sliceValueHabE_shift_second {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ)
    (x : Hab p G r) (v : Fin mW → G ⧸ commutator G) (g : G ⧸ commutator G) :
    sliceValueHabE h3 eD hr hq W hpr1_n f x (v * fun i => if i.val = 1 then g ^ p else 1) =
      sliceValueHabE h3 eD hr hq W hpr1_n f x v *
        (pairPowE p h3 eD hr (v ⟨0, by omega⟩) g ^ f ⟨0, hq_pos⟩) ^ p := by
  let := ESubCommGroup p h3 r
  let := commutatorQuotientCommGroup G
  let := commutatorQuotientCommGroup (HSub p G r)
  let s : Fin mW → G ⧸ commutator G := fun i => if i.val = 1 then g else 1
  have hsp : (fun i : Fin mW => if i.val = 1 then g ^ p else 1) = s ^ p := by
    funext i
    rw [Pi.pow_apply]
    by_cases h1 : i.val = 1
    · simp [s, h1]
    · simp [s, h1]
  rw [hsp]
  unfold sliceValueHabE slicePoly
  have hlin : linPart (bracketHabE h3 eD hr) W.b x (v * s ^ p) =
      linPart (bracketHabE h3 eD hr) W.b x v := by
    rw [map_mul, map_pow]
    have hs1 : linPart (bracketHabE h3 eD hr) W.b x s = 1 := by
      change ∏ i : Fin mW, bracketHabE h3 eD hr x (s i) ^ W.b i = 1
      refine Finset.prod_eq_one fun i _ => ?_
      by_cases h1 : i.val = 1
      · have hi : IsSecond q i := ⟨by omega, by omega⟩
        rw [smith_b_second_eq_zero hsmith i hi, zpow_zero]
      · simp [s, h1]
    rw [hs1, one_pow, mul_one]
  have hcub : cubicTailDInE p h3 r (fun a b c => W.c (a.succ, b.succ, c.succ))
        (v * s ^ p) (v * s ^ p) (v * s ^ p) =
      cubicTailDInE p h3 r (fun a b c => W.c (a.succ, b.succ, c.succ)) v v v := by
    let T := cubicTailDInE p h3 r (fun a b c => W.c (a.succ, b.succ, c.succ))
    have hDp : ∀ d : DInE p h3 r, d ^ p = 1 := DInE_pow_p h3 eD r
    change T (v * s ^ p) (v * s ^ p) (v * s ^ p) = T v v v
    rw [map_mul T, map_pow T, MonoidHom.mul_apply, MonoidHom.mul_apply, MonoidHom.pow_apply,
      MonoidHom.pow_apply, hDp, mul_one, map_mul (T v), map_pow (T v), MonoidHom.mul_apply,
      MonoidHom.pow_apply, hDp, mul_one, map_mul (T v v), map_pow (T v v), hDp, mul_one]
  have hpair : pairPart hq (pairPowE p h3 eD hr) f (v * s ^ p) (v * s ^ p) =
      pairPart hq (pairPowE p h3 eD hr) f v v *
        (pairPowE p h3 eD hr (v ⟨0, by omega⟩) g ^ f ⟨0, hq_pos⟩) ^ p := by
    have hsp_even : ∀ k : Fin q, (s ^ p) ⟨2 * k.val, by omega⟩ = 1 := fun k => by
      rw [Pi.pow_apply]
      have hne : ¬ (2 * k.val = 1) := by omega
      simp [s, hne]
    have hsp_odd_ne : ∀ k : Fin q, k ≠ ⟨0, hq_pos⟩ → (s ^ p) ⟨2 * k.val + 1, by omega⟩ = 1 :=
      fun k hk => by
        rw [Pi.pow_apply]
        have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
        simp [s, hk0]
    have hsp_odd_zero : (s ^ p) ⟨2 * (⟨0, hq_pos⟩ : Fin q).val + 1, by omega⟩ = g ^ p := by
      rw [Pi.pow_apply]
      simp [s]
    change ∏ k : Fin q, pairPowE p h3 eD hr
        ((v * s ^ p) ⟨2 * k.val, by omega⟩) ((v * s ^ p) ⟨2 * k.val + 1, by omega⟩) ^ f k =
      (∏ k : Fin q, pairPowE p h3 eD hr (v ⟨2 * k.val, by omega⟩)
        (v ⟨2 * k.val + 1, by omega⟩) ^ f k) * _
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hq_pos⟩ : Fin q)),
      ← Finset.mul_prod_erase Finset.univ (fun k : Fin q =>
        pairPowE p h3 eD hr (v ⟨2 * k.val, by omega⟩) (v ⟨2 * k.val + 1, by omega⟩) ^ f k)
        (Finset.mem_univ (⟨0, hq_pos⟩ : Fin q))]
    have hrest : (∏ k ∈ Finset.univ.erase (⟨0, hq_pos⟩ : Fin q),
        pairPowE p h3 eD hr ((v * s ^ p) ⟨2 * k.val, by omega⟩)
          ((v * s ^ p) ⟨2 * k.val + 1, by omega⟩) ^ f k) =
        ∏ k ∈ Finset.univ.erase (⟨0, hq_pos⟩ : Fin q),
          pairPowE p h3 eD hr (v ⟨2 * k.val, by omega⟩) (v ⟨2 * k.val + 1, by omega⟩) ^ f k := by
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [Pi.mul_apply, Pi.mul_apply, hsp_even k, hsp_odd_ne k (Finset.mem_erase.mp hk).1,
        mul_one, mul_one]
    rw [hrest, Pi.mul_apply, Pi.mul_apply, hsp_even ⟨0, hq_pos⟩, hsp_odd_zero, mul_one,
      map_mul, map_pow, mul_zpow, ← zpow_natCast, ← zpow_mul, mul_comm (p : ℤ), zpow_mul,
      zpow_natCast]
    exact mul_right_comm _ _ _
  rw [hlin, hcub, hpair]
  simp only [mul_assoc]

/-! ### Uniform two-cubic cost (`c = 12`, Remark N11c / §27.5) -/

/-- **Two rank-two cubic equations.** Analogue of `card_two_cubic_ge` when `D₁ ≅ C_p × C_p`:
asking for `t (u, 1) = 1` solves two degree-3 equations (`p ^ 6`), passing to the kernel of
`h u` modulo `D₁` costs `D₁.index`, and solving the remaining two degree-3 equations on that
kernel costs another `p ^ 6`, for total factor `D₁.index * p ^ 12`. -/
theorem card_two_cubic_rank2_ge {p : ℕ} [Fact p.Prime] {U N E : Type*} [CommGroup U]
    [CommGroup N] [CommGroup E] [Finite U] [Finite N] [Finite E] (hU : IsPGroup p U)
    (hN : IsPGroup p N) (D₁ : Subgroup E)
    (κ : Fin 2 → D₁ →* Multiplicative (ZMod p))
    (hκ : ∀ d : D₁, (∀ i, κ i d = 1) → d = 1)
    (h : U → N →* E) (t : U × N → D₁)
    (hU3 : ∀ i, IsPolyMap p 3 fun u => toAdd (κ i (t (u, 1))))
    (hN3 : ∀ i u, IsPolyMap p 3 fun n => toAdd (κ i (t (u, n)))) (h1 : t (1, 1) = 1) :
    Nat.card (U × N) ≤
      D₁.index * p ^ 12 * Nat.card {z : U × N // h z.1 z.2 * (t z : E) = 1} := by
  have hsum : (∑ _ : Fin 2, (3 : ℕ)) = 6 := by decide
  have hfib : ∀ u : {u : U // t (u, 1) = 1}, Nat.card N ≤
      D₁.index * p ^ 6 * Nat.card {n : N // h u.1 n * (t (u.1, n) : E) = 1} := by
    rintro ⟨u, hu⟩
    let K : Subgroup N := D₁.comap (h u)
    have hidx : K.index ≤ D₁.index := by
      refine Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) ?_
      rw [Subgroup.index_comap]
      exact Subgroup.relIndex_dvd_index_of_normal _ _
    let h' : K →* D₁ := ((h u).comp K.subtype).codRestrict D₁ fun k => k.2
    let f : Fin 2 → K → ZMod p := fun i k => toAdd (κ i (h' k)) + toAdd (κ i (t (u, (k : N))))
    have hf : ∀ i, IsPolyMap p ((fun _ : Fin 2 => 3) i) (f i) := fun i =>
      ((IsPolyMap.hom ((κ i).comp h')).mono (by norm_num)).add ((hN3 i u).comp K.subtype)
    have hz := card_zeros_system_ge (hN.to_subgroup K) hf 1 fun i => by
      change toAdd (κ i (h' 1)) + toAdd (κ i (t (u, ((1 : K) : N)))) = 0
      rw [Subgroup.coe_one, hu, map_one, map_one, toAdd_one, add_zero]
    rw [hsum] at hz
    have hinj : Nat.card {k : K // ∀ i, f i k = 0} ≤
        Nat.card {n : N // h u n * (t (u, n) : E) = 1} := by
      refine Nat.card_le_card_of_injective (fun k => ⟨(k.1 : N), ?_⟩) fun k k' hkk =>
        Subtype.ext (Subtype.ext (by have h' := congrArg Subtype.val hkk; exact h'))
      have hd : h' k.1 * t (u, ((k.1 : K) : N)) = 1 := hκ _ fun i => by
        rw [map_mul]
        exact toAdd.injective (by rw [toAdd_mul, toAdd_one]; exact k.2 i)
      exact congrArg Subtype.val hd
    calc Nat.card N = K.index * Nat.card K := K.index_mul_card.symm
      _ ≤ D₁.index * (p ^ 6 * Nat.card {n : N // h u n * (t (u, n) : E) = 1}) :=
        Nat.mul_le_mul hidx (hz.trans (Nat.mul_le_mul_left _ hinj))
      _ = _ := (mul_assoc _ _ _).symm
  have hgood : Nat.card U ≤ p ^ 6 * Nat.card {u : U // t (u, 1) = 1} := by
    have hz := card_zeros_system_ge (k := fun _ : Fin 2 => 3) hU hU3 1 fun i => by
      rw [h1, map_one, toAdd_one]
    rw [hsum] at hz
    refine hz.trans (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective
      (fun u => ⟨u.1, hκ _ fun i => toAdd.injective (by rw [toAdd_one]; exact u.2 i)⟩)
      fun u u' huu => Subtype.ext (by have h' := congrArg Subtype.val huu; exact h')))
  have hS := card_le_mul_card_of_fiberwise
    (fun (u : {u : U // t (u, 1) = 1}) (n : N) => h u.1 n * (t (u.1, n) : E) = 1) _ hfib
  have hinj : Nat.card {z : {u : U // t (u, 1) = 1} × N //
      h z.1.1 z.2 * (t (z.1.1, z.2) : E) = 1} ≤
        Nat.card {z : U × N // h z.1 z.2 * (t z : E) = 1} := by
    refine Nat.card_le_card_of_injective (fun z => ⟨(z.1.1.1, z.1.2), z.2⟩) fun z z' hzz => ?_
    have h' := congrArg Subtype.val hzz
    exact Subtype.ext (Prod.ext (Subtype.ext (by have h2 := congrArg Prod.fst h'; exact h2))
      (by have h2 := congrArg Prod.snd h'; exact h2))
  calc Nat.card (U × N) = Nat.card U * Nat.card N := Nat.card_prod _ _
    _ ≤ p ^ 6 * Nat.card {u : U // t (u, 1) = 1} * Nat.card N := Nat.mul_le_mul_right _ hgood
    _ = p ^ 6 * Nat.card ({u : U // t (u, 1) = 1} × N) := by rw [Nat.card_prod, mul_assoc]
    _ ≤ p ^ 6 * (D₁.index * p ^ 6 * Nat.card {z : U × N // h z.1 z.2 * (t z : E) = 1}) :=
      Nat.mul_le_mul_left _ (hS.trans (Nat.mul_le_mul_left _ hinj))
    _ = _ := by ring

/-- In Smith form, any divisor of the first diagonal entry divides every diagonal entry. -/
theorem dvd_diag_of_smith {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q) {d : ℤ}
    (hd : d ∣ diag ⟨0, hq_pos⟩) (k : Fin q) : d ∣ diag k :=
  dvd_trans hd (hsmith.2.1 ⟨0, hq_pos⟩ k (Nat.zero_le _))

/-- **Uniform two-cubic cost (`c = 12`, Remark N11c / §27.5).**
For any Smith-form word with `1 ≤ r`, `pʳ⁺¹ ∣ W.n`, and `pʳ ∣ diag k` for all `k` (no row
divisibility hypothesis is needed because Smith form already clears `W.b` on partner slots),
sampling `x ∈ H` loses at most `|pʳW| · p ^ 12`. Combined with `fibreBoundWF_of_HSub_cost`, this
closes every intermediate case with `10 ≤ mI + sI`. -/
theorem uniform_two_cubic_cost {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) {r : ℕ} (hr : 1 ≤ r)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (hpr_diag : ∀ k : Fin q, ((p ^ r : ℕ) : ℤ) ∣ diag k) :
    Nat.card G ^ mW * Nat.card (HSub p G r) ≤
      Nat.card (pRW p h3 r) * p ^ 12 *
        Nat.card {z : HSub p G r × (Fin mW → G) // W.eval h3 (z.1 : G) z.2 = 1} := by
  let := commutatorQuotientCommGroup G
  let := commutatorQuotientCommGroup (HSub p G r)
  let := ESubCommGroup p h3 r
  let f : Fin q → ℤ := fun k => diag k / ((p ^ r : ℕ) : ℤ)
  have hf : ∀ k, diag k = ((p ^ r : ℕ) : ℤ) * f k :=
    fun k => (Int.mul_ediv_cancel' (hpr_diag k)).symm
  rw [card_HSub_of_sliceValueHabE h3 eD hr hsmith hpr1_n hf]
  let V := G ⧸ commutator G
  let X := Hab p G r
  let L := Fin mW → V
  let E := ESub p h3 r
  let D₁ := DInE p h3 r
  let μ : L →* L := maskHom V fun i => ¬ IsSecond q i
  let ω : L →* L := maskHom V (IsSecond q)
  have hX : IsPGroup p X := (hP.to_subgroup (HSub p G r)).to_quotient _
  have hL : IsPGroup p L := isPGroup_tuple (hP.to_quotient (commutator G))
  have hN : IsPGroup p (X × L) := isPGroup_prod hX hL
  let eD₁ : D₁ ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p) :=
    (DInE_equiv_thirdLayer p h3 r).trans eD
  let κ : Fin 2 → D₁ →* Multiplicative (ZMod p) := fun i =>
    if i = 0 then (MonoidHom.fst _ _).comp eD₁.toMonoidHom
    else (MonoidHom.snd _ _).comp eD₁.toMonoidHom
  have hκ : ∀ d : D₁, (∀ i, κ i d = 1) → d = 1 := fun d hd =>
    eD₁.injective (by
      rw [map_one]
      exact Prod.ext (hd 0) (hd 1))
  let pw : X →* E := powNHomHab h3 eD hr hpr1_n
  let β : X →* L →* E := linPart (bracketHabE h3 eD hr) W.b
  let c : L →* L →* E := pairPart hq (pairPowE p h3 eD hr) f
  let T : L →* L →* L →* D₁ := cubicTailDInE p h3 r fun a b c => W.c (a.succ, b.succ, c.succ)
  have hβ : ∀ x w, β x (ω w) = 1 :=
    linPart_second (bracketHabE h3 eD hr) W.b (smith_b_second_eq_zero hsmith)
  have hc₁ : ∀ w l, c (ω w) l = 1 := pairPart_second_left hq (pairPowE p h3 eD hr) f
  have hc₂ : ∀ l u, c l (μ u) = 1 := fun l u => by
    change ∏ k : Fin q,
      pairPowE p h3 eD hr (l ⟨2 * k.val, by omega⟩) (μ u ⟨2 * k.val + 1, by omega⟩) ^ f k = 1
    refine Finset.prod_eq_one fun k _ => ?_
    have hi : IsSecond q (⟨2 * k.val + 1, by omega⟩ : Fin mW) :=
      ⟨by change (2 * k.val + 1) % 2 = 1; omega, by change 2 * k.val + 1 < 2 * q; omega⟩
    rw [maskHom_apply, ite_eq_right (not_not.mpr hi), map_one, one_zpow]
  let h : L → X × L →* E := fun u =>
    pw.comp (MonoidHom.fst X L) * (β.flip (μ u)).comp (MonoidHom.fst X L) *
      ((c (μ u)).comp ω).comp (MonoidHom.snd X L)
  let t : L × (X × L) → D₁ := fun z => T (μ z.1 * ω z.2.2) (μ z.1 * ω z.2.2) (μ z.1 * ω z.2.2)
  have hval : ∀ z : L × (X × L),
      sliceValueHabE h3 eD hr hq W hpr1_n f z.2.1 (μ z.1 * ω z.2.2) = h z.1 z.2 * (t z : E) := by
    rintro ⟨u, x, w⟩
    change pw x * β x (μ u * ω w) * (t (u, (x, w)) : E) * c (μ u * ω w) (μ u * ω w) =
      pw x * β x (μ u) * c (μ u) (ω w) * (t (u, (x, w)) : E)
    have h1 : β x (μ u * ω w) = β x (μ u) := by rw [map_mul (β x), hβ, mul_one]
    have h2 : c (μ u * ω w) (μ u * ω w) = c (μ u) (ω w) := by
      rw [map_mul c (μ u), MonoidHom.mul_apply, hc₁, mul_one, map_mul (c (μ u)), hc₂, one_mul]
    rw [h1, h2]
    ac_rfl
  let Tκ : Fin 2 → L →* L →* L →* Multiplicative (ZMod p) := fun i =>
    (MonoidHom.compHom (MonoidHom.compHom (κ i))).comp T
  have hU3 : ∀ i, IsPolyMap p 3 fun u => toAdd (κ i (t (u, 1))) := fun i => by
    have h0 := IsPolyMap.trilin (Tκ i) μ μ μ
    have hfun : (fun u => toAdd (κ i (t (u, 1)))) = fun u => toAdd (Tκ i (μ u) (μ u) (μ u)) :=
      funext fun u => by
        change toAdd (κ i (T (μ u * ω 1) (μ u * ω 1) (μ u * ω 1))) = _
        rw [map_one, mul_one]
        rfl
    rw [hfun]
    exact h0
  have hN3 : ∀ i u, IsPolyMap p 3 fun n : X × L => toAdd (κ i (t (u, n))) := fun i u =>
    IsPolyMap.trilin_affine (Tκ i) (μ u) (μ u) (μ u) (ω.comp (MonoidHom.snd X L))
      (ω.comp (MonoidHom.snd X L)) (ω.comp (MonoidHom.snd X L))
  have h1 : t (1, 1) = 1 := by
    change T (μ 1 * ω 1) (μ 1 * ω 1) (μ 1 * ω 1) = 1
    simp only [map_one, mul_one]
  have hcount := card_two_cubic_rank2_ge hL hN D₁ κ hκ h t hU3 hN3 h1
  rw [index_DInE p h3 r] at hcount
  let Φ : L × (X × L) →* X × L :=
    MonoidHom.prod ((MonoidHom.fst X L).comp (MonoidHom.snd L (X × L)))
      (μ.comp (MonoidHom.fst L (X × L)) *
        ω.comp ((MonoidHom.snd X L).comp (MonoidHom.snd L (X × L))))
  have hΦ : Function.Surjective Φ := by
    rintro ⟨x, v⟩
    refine ⟨(v, (x, v)), Prod.ext rfl (funext fun i => ?_)⟩
    change (if ¬ IsSecond q i then v i else 1) * (if IsSecond q i then v i else 1) = v i
    by_cases hi : IsSecond q i
    · simp [hi]
    · simp [hi]
  refine (density_of_pullback Φ hΦ
    (fun z => sliceValueHabE h3 eD hr hq W hpr1_n f z.1 z.2 = 1)
    (Nat.card (pRW p h3 r) * p ^ 12)).mp ?_
  refine hcount.trans (Nat.mul_le_mul_left _ (le_of_eq (Nat.card_congr
    (Equiv.subtypeEquivRight fun z => ?_))))
  change h z.1 z.2 * (t z : E) = 1 ↔
    sliceValueHabE h3 eD hr hq W hpr1_n f z.2.1 (μ z.1 * ω z.2.2) = 1
  rw [hval z]

/-- Direct closure of `10 ≤ mI + sI` in the intermediate range via `uniform_two_cubic_cost`. -/
theorem fibreBoundWF_of_uniform_two_cubic {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) {r : ℕ} (hr : 1 ≤ r)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (hpr_diag : ∀ k : Fin q, ((p ^ r : ℕ) : ℤ) ∣ diag k)
    (h10 : 10 ≤ mI p h3 r + sI p G r) :
    FibreBoundWF G h3 W :=
  fibreBoundWF_of_HSub_cost hP h3 eD W r 12 (by omega)
    (uniform_two_cubic_cost hP h3 eD hsmith hr hpr1_n hpr_diag)

end AmitClass3Rank2
