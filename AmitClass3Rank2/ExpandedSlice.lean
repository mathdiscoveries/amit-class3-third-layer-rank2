/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.AbelianSampling
public import AmitClass3Rank2.SmithForm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 15: Unit residual pair via the expanded slice

When a class-at-most-three finite `p`-group `G` has cyclic third layer `D = [[G, G], G]` and a
Smith-normal-form word `W` has `p ∣ W.n` and a unit leading residual pair `¬ p ∣ diag 0`, the
identity fibre has size at least `|G| ^ m`:

1. Choose a subgroup `C ≤ G / A` of order `p` and let `H = π_A⁻¹(C) ≤ G` (order `p * |A|`).
2. Because `C` is cyclic, `[H, H] ≤ D`, so `x ↦ x ^ W.n mod D` is a homomorphism `H →* A / D`.
3. Fixing the non-second-endpoint letters `u`, `(x, v) ↦ W(x, u, v) mod D` is a homomorphism
   `H × G ^ q →* A / D`, so at least `|H| * |G| ^ q / |A / D|` inputs land in `D`.
4. For `u₀` with `[u₀, A] = D` (a fraction at least `(p - 1) / p` of `G` when `D ≠ 1`, and `1`
   when `D = 1`), shifting `v₀ ↦ v₀ * a` (`a ∈ A`) fills `D` uniformly via `[u₀, a] ^ diag 0`.
5. Summing over good `u` yields `p * #{good u₀} * |G| ^ (m - 1) ≥ (p - 1) * |G| ^ m ≥ |G| ^ m`.
-/

public section

namespace AmitClass3Rank2

open scoped commutatorElement

/-! ### Reorderings in a commutative group -/

private theorem comm_triple_aux {A : Type*} [CommGroup A] (a a' b b' c c' : A) :
    a * a' * (b * b') * (c * c') = a * b * c * (a' * b' * c') := by
  ac_rfl

private theorem comm_shift_aux {A : Type*} [CommGroup A] (b e s t : A) :
    b * (e * s) * t = b * e * t * s := by
  ac_rfl

/-! ### Commutator identities with elements of the derived subgroup -/

section DerivedIdentities

variable {G : Type*} [Group G] (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
include h3

theorem tripleOf_eq_one_of_mem_commutator_left {a : G} (ha : a ∈ commutator G) (y z : G) :
    tripleOf a y z = 1 := by
  refine Subtype.ext ?_
  rw [coe_tripleOf, Subgroup.coe_one]
  have hc := bracket_mem_center h3 ha y
  exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hc z).symm

theorem tripleOf_eq_one_of_mem_commutator_mid (x : G) {a : G} (ha : a ∈ commutator G) (z : G) :
    tripleOf x a z = 1 := by
  rw [← inv_inv (tripleOf x a z), ← tripleOf_swap h3 x a z,
    tripleOf_eq_one_of_mem_commutator_left h3 ha x z, inv_one]

theorem tripleOf_eq_one_of_mem_commutator_right (x y : G) {a : G} (ha : a ∈ commutator G) :
    tripleOf x y a = 1 := by
  refine Subtype.ext ?_
  rw [coe_tripleOf, Subgroup.coe_one]
  exact bracket_eq_one h3 (bracket_mem x y) ha

theorem tripleOf_mul_commutator_left (x : G) {a : G} (ha : a ∈ commutator G) (y z : G) :
    tripleOf (x * a) y z = tripleOf x y z := by
  rw [tripleOf_mul_left h3, tripleOf_eq_one_of_mem_commutator_left h3 ha y z, mul_one]

theorem tripleOf_mul_commutator_mid (x y : G) {a : G} (ha : a ∈ commutator G) (z : G) :
    tripleOf x (y * a) z = tripleOf x y z := by
  rw [tripleOf_mul_mid h3, tripleOf_eq_one_of_mem_commutator_mid h3 x ha z, mul_one]

theorem tripleOf_mul_commutator_right (x y z : G) {a : G} (ha : a ∈ commutator G) :
    tripleOf x y (z * a) = tripleOf x y z := by
  rw [tripleOf_mul_right h3, tripleOf_eq_one_of_mem_commutator_right h3 x y ha, mul_one]

theorem pairOf_mul_commutator_right (x y : G) {a : G} (ha : a ∈ commutator G) :
    pairOf x (y * a) = pairOf x y * pairOf x a := by
  rw [pairOf_mul_right h3, tripleOf_eq_one_of_mem_commutator_mid h3 x ha y, inv_one, mul_one]

theorem pairOf_mul_commutator_left (x : G) {a : G} (ha : a ∈ commutator G) (y : G) :
    pairOf (x * a) y = pairOf x y * pairOf a y := by
  rw [pairOf_mul_left h3, tripleOf_eq_one_of_mem_commutator_left h3 ha y x, inv_one, mul_one]

omit h3 in
theorem bracket_commutator_mem_thirdLayer (x : G) {a : G} (ha : a ∈ commutator G) :
    ⁅x, a⁆ ∈ thirdLayer (⊤ : Subgroup G) := by
  have h1 : ⁅a, x⁆ ∈ thirdLayer (⊤ : Subgroup G) := by
    rw [commutator_def] at ha
    exact Subgroup.commutator_mem_commutator ha (Subgroup.mem_top x)
  rw [← commutatorElement_inv]
  exact inv_mem h1

theorem bracket_commutator_mem_center (x : G) {a : G} (ha : a ∈ commutator G) :
    ⁅x, a⁆ ∈ Subgroup.center G :=
  h3 (bracket_commutator_mem_thirdLayer x ha)

/-- For fixed `u : G`, `a ↦ ⁅u, a⁆` as a homomorphism `commutator G →* thirdLayer ⊤`. -/
@[expose] def rightBracketHom (u : G) : commutator G →* thirdLayer (⊤ : Subgroup G) where
  toFun a := ⟨⁅u, (a : G)⁆, bracket_commutator_mem_thirdLayer u a.2⟩
  map_one' := Subtype.ext (commutatorElement_one_right u)
  map_mul' a b := Subtype.ext (by
    change ⁅u, (a : G) * (b : G)⁆ = ⁅u, (a : G)⁆ * ⁅u, (b : G)⁆
    have h := congrArg Subtype.val (pairOf_mul_commutator_right h3 u (a : G) b.2)
    simpa [coe_pairOf] using h)

theorem coe_rightBracketHom (u : G) (a : commutator G) :
    (rightBracketHom h3 u a : G) = ⁅u, (a : G)⁆ := rfl

omit h3 in
theorem thirdLayer_le_commutator : thirdLayer (⊤ : Subgroup G) ≤ commutator G := by
  rw [thirdLayer, commutator_def]
  exact Subgroup.commutator_mono (Subgroup.commutator_le.mpr fun _ _ _ _ => Subgroup.mem_top _) le_rfl

/-- `thirdLayer ⊤` is normal in `G` because it is central. -/
theorem thirdLayer_normal : (thirdLayer (⊤ : Subgroup G)).Normal :=
  Subgroup.normal_of_le_center h3

end DerivedIdentities

/-! ### Good first-endpoint count for cyclic `D` -/

open Classical in
/-- When `D = thirdLayer ⊤` is a cyclic finite `p`-group, at least `(p - 1) / p` of elements
`u ∈ G` satisfy `(rightBracketHom h3 u).range = ⊤`, i.e., `[u, A] = D`. -/
theorem card_good_first_endpoint {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Fintype G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (hcyc : IsCyclic (thirdLayer (⊤ : Subgroup G))) :
    Fintype.card G ≤ p * (Finset.univ.filter fun u : G =>
      (rightBracketHom h3 u).range = ⊤).card := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let D : Subgroup G := thirdLayer (⊤ : Subgroup G)
  have hDP : IsPGroup p D := hP.to_subgroup D
  obtain ⟨d, hdcard, ⟨eD⟩⟩ := exists_mulEquiv_zmod_pow_of_isCyclic hDP hcyc
  have : NeZero (p ^ d) := ⟨pow_ne_zero d hp.ne_zero⟩
  by_cases hd0 : d = 0
  · have hDsub : Subsingleton D := by
      have hcard1 : Nat.card D = 1 := by rw [hdcard, hd0, pow_zero]
      exact (Nat.card_eq_one_iff_unique.mp hcard1).1
    have hall : ∀ u : G, (rightBracketHom h3 u).range = ⊤ := by
      intro u
      rw [eq_top_iff]
      intro x _
      rw [Subsingleton.elim x 1]
      exact one_mem _
    clear hDsub
    refine (Nat.le_mul_of_pos_left _ hp.pos).trans (Nat.mul_le_mul_left p ?_)
    rw [← Finset.card_univ]
    exact Finset.card_le_card fun u hu => by
      rw [Finset.mem_filter]
      exact ⟨hu, hall u⟩
  · have hd1 : 1 ≤ d := by omega
    let castP : Multiplicative (ZMod (p ^ d)) →* Multiplicative (ZMod p) :=
      (ZMod.castHom (dvd_pow_self p hd0) (ZMod p)).toAddMonoidHom.toMultiplicative
    let πP : D →* Multiplicative (ZMod p) := castP.comp eD.toMonoidHom
    let := derivedCommGroup h3
    -- Homomorphism ψ : G →* (commutator G →* Multiplicative (ZMod p)) sending u ↦ πP ∘ rightBracketHom u
    let ψ : G →* (commutator G →* Multiplicative (ZMod p)) :=
      { toFun := fun u => πP.comp (rightBracketHom h3 u)
        map_one' := MonoidHom.ext fun a => by
          change πP (rightBracketHom h3 1 a) = 1
          rw [show rightBracketHom h3 1 a = 1 from Subtype.ext (commutatorElement_one_left _),
            map_one]
        map_mul' := fun u v => MonoidHom.ext fun a => by
          change πP (rightBracketHom h3 (u * v) a) =
            πP (rightBracketHom h3 u a) * πP (rightBracketHom h3 v a)
          rw [← map_mul]
          refine congrArg πP (Subtype.ext ?_)
          change ⁅u * v, (a : G)⁆ = ⁅u, (a : G)⁆ * ⁅v, (a : G)⁆
          have h1 : ⁅(a : G), u * v⁆ = ⁅(a : G), u⁆ * ⁅(a : G), v⁆ :=
            bracket_mul_right h3 a.2 u v
          rw [← commutatorElement_inv, h1, mul_inv_rev, commutatorElement_inv,
            commutatorElement_inv]
          exact (Subgroup.mem_center_iff.mp
            (bracket_commutator_mem_center h3 v a.2) ⁅u, (a : G)⁆).symm }
    -- ψ is nontrivial because D = [A, G] and πP is surjective onto ZMod p
    have hψ_ne : ψ.ker ≠ ⊤ := by
      intro htop
      -- Every generator [a, u] of D lies in πP.ker
      have hle_ker : D ≤ (πP.ker).map D.subtype := by
        refine (Subgroup.commutator_le (H₁ := commutator G) (H₂ := (⊤ : Subgroup G))).mpr ?_
        intro a ha u _
        have hu : ψ u = 1 := by rw [← MonoidHom.mem_ker, htop]; exact Subgroup.mem_top u
        have hua : πP (rightBracketHom h3 u ⟨a, ha⟩) = 1 :=
          DFunLike.congr_fun hu ⟨a, ha⟩
        have hinv : (⟨⁅a, u⁆, Subgroup.commutator_mem_commutator ha (Subgroup.mem_top u)⟩ : D) =
            (rightBracketHom h3 u ⟨a, ha⟩)⁻¹ := by
          apply Subtype.ext
          change ⁅a, u⁆ = ⁅u, a⁆⁻¹
          exact (commutatorElement_inv u a).symm
        refine ⟨⟨⁅a, u⁆, Subgroup.commutator_mem_commutator ha (Subgroup.mem_top u)⟩,
          MonoidHom.mem_ker.mpr ?_, rfl⟩
        rw [hinv, map_inv, hua, inv_one]
      -- Pick a generator of D whose πP-image is 1 ≠ 0 in ZMod p
      let gD : D := eD.symm (Multiplicative.ofAdd 1)
      have hmem : (gD : G) ∈ (πP.ker).map D.subtype := hle_ker gD.2
      obtain ⟨x, hx, hxg⟩ := hmem
      have hx_eq : x = gD := Subtype.ext hxg
      subst hx_eq
      have h0 : πP gD = 1 := MonoidHom.mem_ker.mp hx
      have h1 : πP gD = Multiplicative.ofAdd (1 : ZMod p) := by
        change castP (eD (eD.symm (Multiplicative.ofAdd 1))) = _
        rw [MulEquiv.apply_symm_apply]
        exact congrArg Multiplicative.ofAdd
          (map_one (ZMod.castHom (dvd_pow_self p hd0) (ZMod p)))
      rw [h1] at h0
      have h2 : (1 : ZMod p) = 0 := congrArg Multiplicative.toAdd h0
      exact one_ne_zero h2
    -- Every u ∉ ψ.ker has (rightBracketHom h3 u).range = ⊤
    have hgood : ∀ u : G, u ∉ ψ.ker → (rightBracketHom h3 u).range = ⊤ := by
      intro u hu
      rw [MonoidHom.mem_ker] at hu
      have hex : ∃ a : commutator G, πP (rightBracketHom h3 u a) ≠ 1 := by
        by_contra hall
        push Not at hall
        exact hu (MonoidHom.ext hall)
      obtain ⟨a, ha⟩ := hex
      set y := rightBracketHom h3 u a
      set z : ZMod (p ^ d) := Multiplicative.toAdd (eD y)
      have hndvd : ¬ p ∣ z.val := by
        intro hdvd
        apply ha
        change castP (eD y) = 1
        apply Multiplicative.toAdd.injective
        change ZMod.castHom (dvd_pow_self p hd0) (ZMod p) z = 0
        rw [← ZMod.natCast_zmod_val z, map_natCast]
        exact (ZMod.natCast_eq_zero_iff z.val p).mpr hdvd
      have hcop : Nat.Coprime z.val (p ^ d) :=
        (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right d
      have hunit : IsUnit z := by
        rw [← ZMod.natCast_zmod_val z]
        exact (ZMod.isUnit_iff_coprime z.val (p ^ d)).mpr hcop
      obtain ⟨v, hv⟩ := hunit.exists_left_inv
      rw [eq_top_iff]
      intro w _
      let k : ℕ := (Multiplicative.toAdd (eD w) * v).val
      refine ⟨a ^ k, ?_⟩
      rw [map_pow]
      apply eD.injective
      apply Multiplicative.toAdd.injective
      rw [map_pow, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc]
      change Multiplicative.toAdd (eD w) * (v * z) = Multiplicative.toAdd (eD w)
      rw [hv, mul_one]
    -- Since ψ.ker < ⊤ in a p-group, p * |ψ.ker| ≤ |G|
    have hker_le : p * Nat.card ψ.ker ≤ Fintype.card G := by
      have hlag : Nat.card (G ⧸ ψ.ker) * Nat.card ψ.ker = Fintype.card G := by
        rw [← Nat.card_eq_fintype_card]
        exact (Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker).symm
      have hqP : IsPGroup p (G ⧸ ψ.ker) := hP.to_quotient ψ.ker
      obtain ⟨r, hr⟩ := hqP.exists_card_eq
      have hr0 : r ≠ 0 := by
        intro h0
        have h1 : Nat.card (G ⧸ ψ.ker) = 1 := by rw [hr, h0, pow_zero]
        have hsub : Subsingleton (G ⧸ ψ.ker) := (Nat.card_eq_one_iff_unique.mp h1).1
        apply hψ_ne
        rw [eq_top_iff]
        intro x _
        exact (QuotientGroup.eq_one_iff x).mp (Subsingleton.elim _ 1)
      have hp_le : p ≤ Nat.card (G ⧸ ψ.ker) := by
        rw [hr]
        exact le_self_pow₀ hp.one_lt.le hr0
      rw [← hlag]
      exact Nat.mul_le_mul_right _ hp_le
    -- Count u ∉ ψ.ker
    have hsub_le : (Finset.univ.filter fun u : G => u ∉ ψ.ker).card ≤
        (Finset.univ.filter fun u : G => (rightBracketHom h3 u).range = ⊤).card :=
      Finset.card_le_card fun u hu =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood u (Finset.mem_filter.mp hu).2⟩
    have hcompl : (Finset.univ.filter fun u : G => u ∈ ψ.ker).card +
        (Finset.univ.filter fun u : G => u ∉ ψ.ker).card = Fintype.card G := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
    have hker_card : (Finset.univ.filter fun u : G => u ∈ ψ.ker).card = Nat.card ψ.ker := by
      rw [← Fintype.card_subtype, Nat.card_eq_fintype_card]
    have hp2 : 2 ≤ p := hp.two_le
    have h1 : Fintype.card G ≤ p * (Finset.univ.filter fun u : G => u ∉ ψ.ker).card := by
      nlinarith
    exact h1.trans (Nat.mul_le_mul_left p hsub_le)

/-! ### Section 15 main theorem: unit residual pair -/

/-- **Section 15 (Unit residual pair).** If `G` is a finite `p`-group of class at most three
with cyclic third layer, `W` is in alternating Smith normal form with `q ≥ 1`, `p ∣ W.n`, and
`¬ p ∣ diag 0`, then `FibreBoundWF G h3 W` holds. -/
theorem fibreBoundWF_of_unit_pair {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Fintype G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (hcyc : IsCyclic (thirdLayer (⊤ : Subgroup G)))
    {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {W : WordForm m}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 1 ≤ q)
    (hpn : (p : ℤ) ∣ W.n) (hunit : ¬ (p : ℤ) ∣ diag ⟨0, hq_pos⟩) :
    FibreBoundWF G h3 W := by
  classical
  have hp : p.Prime := Fact.out
  let := derivedCommGroup h3
  let D : Subgroup G := thirdLayer (⊤ : Subgroup G)
  have : D.Normal := thirdLayer_normal h3
  let A : Subgroup G := commutator G
  -- Handle trivial group G separately
  by_cases hG1 : Fintype.card G = 1
  · unfold FibreBoundWF
    rw [Nat.card_eq_fintype_card, hG1, one_pow]
    have hsub : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp hG1.le
    have h1 : W.eval h3 (1 : G) (fun _ => 1) = 1 := Subsingleton.elim _ _
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨⟨(1, fun _ => 1), h1⟩⟩
  · have hG_gt : 1 < Fintype.card G := by have := Fintype.card_pos (α := G); omega
    -- Abelianization V = G ⧸ A is nontrivial
    set V := G ⧸ A
    have hV_nontriv : 1 < Fintype.card V := by
      by_contra hle
      have hV1 : Fintype.card V = 1 := by have := Fintype.card_pos (α := V); omega
      have hVsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hV1.le
      have hAtop : A = ⊤ := eq_top_iff.mpr fun x _ =>
        (QuotientGroup.eq_one_iff x).mp (Subsingleton.elim _ 1)
      have hDtop : D = ⊤ := by
        change ⁅A, (⊤ : Subgroup G)⁆ = ⊤
        rw [hAtop, ← commutator_def]; exact hAtop
      have hZtop : Subgroup.center G = ⊤ := top_unique (hDtop ▸ h3)
      have hAbot : A = ⊥ := by
        rw [eq_bot_iff]
        refine (Subgroup.commutator_le (H₁ := (⊤ : Subgroup G)) (H₂ := (⊤ : Subgroup G))).mpr ?_
        intro x _ y _
        rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
        exact (Subgroup.mem_center_iff.mp (hZtop.symm ▸ Subgroup.mem_top x) y).symm
      have htopbot : (⊤ : Subgroup G) = ⊥ := hAtop.symm.trans hAbot
      have hGsub : Subsingleton G :=
        subsingleton_of_forall_eq 1 fun x => Subgroup.mem_bot.mp (htopbot ▸ Subgroup.mem_top x)
      have := Fintype.card_le_one_iff_subsingleton.mpr hGsub
      omega
    -- Pick an element v₀ ∈ V of order p, let C = ⟨v₀⟩, H = π_A⁻¹(C)
    have hVP : IsPGroup p V := hP.to_quotient A
    obtain ⟨rV, hrV⟩ := hVP.exists_card_eq
    have hrV_pos : 1 ≤ rV := by
      by_contra h0
      have : rV = 0 := by omega
      rw [this, pow_zero, Nat.card_eq_fintype_card] at hrV
      omega
    have hp_dvd_V : p ∣ Nat.card V := by
      rw [hrV]
      exact dvd_pow_self p (by omega)
    obtain ⟨v₀, hv₀⟩ := exists_prime_orderOf_dvd_card' p hp_dvd_V
    set C : Subgroup V := Subgroup.zpowers v₀
    have hcardC : Nat.card C = p := by rw [Nat.card_zpowers, hv₀]
    set H : Subgroup G := C.comap (QuotientGroup.mk' A)
    have hcardH : Nat.card H = p * Nat.card A := by
      let φ : H →* C :=
        { toFun := fun h => ⟨QuotientGroup.mk' A h.1, h.2⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun x y => Subtype.ext (map_mul _ _ _) }
      have hsurj : Function.Surjective φ := by
        rintro ⟨c, hc⟩
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective A c
        exact ⟨⟨g, hc⟩, rfl⟩
      have hker : Nat.card φ.ker = Nat.card A := by
        refine Nat.card_congr
          { toFun := fun ⟨⟨h, _⟩, hh⟩ => ⟨h, (QuotientGroup.eq_one_iff h).mp
              (congrArg Subtype.val (MonoidHom.mem_ker.mp hh))⟩
            invFun := fun ⟨a, ha⟩ => ⟨⟨a, by
              have h1 : QuotientGroup.mk' A a = 1 := (QuotientGroup.eq_one_iff a).mpr ha
              change QuotientGroup.mk' A a ∈ C
              rw [h1]; exact one_mem C⟩, by
              rw [MonoidHom.mem_ker]; exact Subtype.ext ((QuotientGroup.eq_one_iff a).mpr ha)⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
      have hq : Nat.card (H ⧸ φ.ker) = Nat.card C :=
        Nat.card_congr ((QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv)
      rw [hq, hcardC, hker] at hlag
      exact hlag
    -- Pick a lift g₀ ∈ G of v₀
    obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk'_surjective A v₀
    -- Quotient Q = G ⧸ D and central subgroup W_ab = A / D
    set Q := G ⧸ D
    let π : G →* Q := QuotientGroup.mk' D
    let Wab : Subgroup Q := A.map π
    have hA_cen_Q : ∀ a ∈ A, π a ∈ Subgroup.center Q := by
      intro a ha
      rw [Subgroup.mem_center_iff]
      intro y
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective D y
      have hcomm : ⁅g, a⁆ ∈ D := bracket_commutator_mem_thirdLayer g ha
      have h1 : π ⁅g, a⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hcomm
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h1
      exact h1
    have hD_ker : ∀ g : G, π g = 1 ↔ g ∈ D := fun g => QuotientGroup.eq_one_iff g
    have hH_comm_Q : ∀ x y : H, Commute (π x.1) (π y.1) := by
      intro x y
      obtain ⟨kx, hkx⟩ := x.2
      obtain ⟨ky, hky⟩ := y.2
      have hxA : (g₀ ^ kx)⁻¹ * x.1 ∈ A := by
        refine (QuotientGroup.eq_one_iff _).mp ?_
        change QuotientGroup.mk' A ((g₀ ^ kx)⁻¹ * x.1) = 1
        rw [map_mul, map_inv, map_zpow, hg₀]
        exact inv_mul_eq_one.mpr hkx
      have hyA : (g₀ ^ ky)⁻¹ * y.1 ∈ A := by
        refine (QuotientGroup.eq_one_iff _).mp ?_
        change QuotientGroup.mk' A ((g₀ ^ ky)⁻¹ * y.1) = 1
        rw [map_mul, map_inv, map_zpow, hg₀]
        exact inv_mul_eq_one.mpr hky
      have hx : π x.1 = π g₀ ^ kx * π ((g₀ ^ kx)⁻¹ * x.1) := by
        rw [← map_zpow, ← map_mul, mul_inv_cancel_left]
      have hy : π y.1 = π g₀ ^ ky * π ((g₀ ^ ky)⁻¹ * y.1) := by
        rw [← map_zpow, ← map_mul, mul_inv_cancel_left]
      rw [hx, hy]
      have hc1 : Commute (π g₀ ^ kx) (π g₀ ^ ky) := ((Commute.refl (π g₀)).zpow_left kx).zpow_right ky
      have hc2 : Commute (π g₀ ^ kx) (π ((g₀ ^ ky)⁻¹ * y.1)) :=
        Subgroup.mem_center_iff.mp (hA_cen_Q _ hyA) _
      have hc3 : Commute (π ((g₀ ^ kx)⁻¹ * x.1)) (π g₀ ^ ky) :=
        (Subgroup.mem_center_iff.mp (hA_cen_Q _ hxA) _).symm
      have hc4 : Commute (π ((g₀ ^ kx)⁻¹ * x.1)) (π ((g₀ ^ ky)⁻¹ * y.1)) :=
        Subgroup.mem_center_iff.mp (hA_cen_Q _ hyA) _
      exact (hc1.mul_right hc2).mul_left (hc3.mul_right hc4)
    have hH_zpow_mem : ∀ x : H, x.1 ^ W.n ∈ A := by
      intro x
      obtain ⟨kx, hkx⟩ := x.2
      obtain ⟨r, hr⟩ := hpn
      have hxp : x.1 ^ p ∈ A := by
        refine (QuotientGroup.eq_one_iff _).mp ?_
        change QuotientGroup.mk' A (x.1 ^ p) = 1
        have hkx' : QuotientGroup.mk' A x.1 = v₀ ^ kx := hkx.symm
        have hv₀p : v₀ ^ p = 1 := by rw [← hv₀]; exact pow_orderOf_eq_one v₀
        rw [map_pow, hkx', ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hv₀p,
          one_zpow]
      rw [hr, zpow_mul, zpow_natCast]
      exact zpow_mem hxp r
    let : CommGroup Wab :=
      { (inferInstance : Group Wab) with
        mul_comm := fun a b => Subtype.ext (by
          obtain ⟨a₀, ha₀, ha⟩ := Subgroup.mem_map.mp a.2
          rw [Subgroup.coe_mul, Subgroup.coe_mul, ← ha]
          exact (Subgroup.mem_center_iff.mp (hA_cen_Q a₀ ha₀) b.1).symm) }
    let res : A →* Wab :=
      { toFun := fun a => ⟨π a.1, Subgroup.mem_map.mpr ⟨a.1, a.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one π)
        map_mul' := fun a b => Subtype.ext (map_mul π a.1 b.1) }
    have hres_triple : ∀ x y z : G, res (tripleOf x y z) = 1 := fun x y z =>
      Subtype.ext ((hD_ker _).mpr
        (Subgroup.commutator_mem_commutator (bracket_mem x y) (Subgroup.mem_top z)))
    have hres_left : ∀ x₁ x₂ y : G,
        res (pairOf (x₁ * x₂) y) = res (pairOf x₁ y) * res (pairOf x₂ y) := fun x₁ x₂ y => by
      rw [pairOf_mul_left h3, map_mul, map_mul, map_inv, hres_triple, inv_one, mul_one]
    have hres_right : ∀ x y₁ y₂ : G,
        res (pairOf x (y₁ * y₂)) = res (pairOf x y₁) * res (pairOf x y₂) := fun x y₁ y₂ => by
      rw [pairOf_mul_right h3, map_mul, map_mul, map_inv, hres_triple, inv_one, mul_one]
    -- The power map `x ↦ x ^ W.n mod D` on `H`
    let powH : H →* Wab := MonoidHom.mk'
      (fun x => ⟨π x.1 ^ W.n, by
        rw [← map_zpow]; exact Subgroup.mem_map.mpr ⟨x.1 ^ W.n, hH_zpow_mem x, rfl⟩⟩)
      (fun x y => Subtype.ext (by
        change π (x.1 * y.1) ^ W.n = π x.1 ^ W.n * π y.1 ^ W.n
        rw [map_mul, (hH_comm_Q x y).mul_zpow]))
    have hcard_Wab : Nat.card D * Nat.card Wab = Nat.card A := by
      have hsurj : Function.Surjective res := by
        rintro ⟨_, ⟨a, ha, rfl⟩⟩
        exact ⟨⟨a, ha⟩, rfl⟩
      have hker : Nat.card res.ker = Nat.card D := by
        refine Nat.card_congr
          { toFun := fun ⟨⟨a, _⟩, ha⟩ => ⟨a, (hD_ker a).mp (congrArg Subtype.val (MonoidHom.mem_ker.mp ha))⟩
            invFun := fun ⟨d, hd⟩ => ⟨⟨d, thirdLayer_le_commutator hd⟩, by
              rw [MonoidHom.mem_ker]; exact Subtype.ext ((hD_ker d).mpr hd)⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup res.ker
      have hq : Nat.card (A ⧸ res.ker) = Nat.card Wab :=
        Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective res hsurj).toEquiv
      rw [hq, hker, mul_comm] at hlag
      exact hlag.symm
    -- Split coordinates Fin m into U_idx (non-second-endpoints) and Fin q (second endpoints 2*k+1)
    let U_idx := {i : Fin m // ¬ (i.val < 2 * q ∧ i.val % 2 = 1)}
    let merge : (U_idx → G) → (Fin q → G) → (Fin m → G) := fun u v i =>
      if h : i.val < 2 * q ∧ i.val % 2 = 1 then v ⟨i.val / 2, by omega⟩ else u ⟨i, h⟩
    let splitY : (Fin m → G) ≃ (U_idx → G) × (Fin q → G) :=
      { toFun := fun y => (fun i => y i.1, fun k => y ⟨2 * k.val + 1, by omega⟩)
        invFun := fun p => merge p.1 p.2
        left_inv := fun y => by
          funext i
          dsimp only [merge]
          by_cases h : i.val < 2 * q ∧ i.val % 2 = 1
          · rw [dite_eq_left h]
            exact congrArg y (Fin.ext (by dsimp only; omega))
          · rw [dite_eq_right h]
        right_inv := fun ⟨u, v⟩ => by
          refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
          · exact dite_eq_right i.2
          · have hcond : (2 * i.val + 1) < 2 * q ∧ (2 * i.val + 1) % 2 = 1 := by omega
            exact (dite_eq_left hcond).trans (congrArg v (Fin.ext (by dsimp only; omega))) }
    let evenU : Fin q → U_idx := fun k => ⟨⟨2 * k.val, by omega⟩, fun h => by
      have := h.2
      dsimp only at this
      omega⟩
    have hmerge_even : ∀ (u : U_idx → G) (v : Fin q → G) (k : Fin q),
        merge u v ⟨2 * k.val, by omega⟩ = u (evenU k) := fun u v k => dite_eq_right (evenU k).2
    have hmerge_odd : ∀ (u : U_idx → G) (v : Fin q → G) (k : Fin q),
        merge u v ⟨2 * k.val + 1, by omega⟩ = v k := fun u v k => by
      have hcond : (2 * k.val + 1) < 2 * q ∧ (2 * k.val + 1) % 2 = 1 := by omega
      exact (dite_eq_left hcond).trans (congrArg v (Fin.ext (by dsimp only; omega)))
    -- Simplify the pair product in WordForm.eval using IsSmithForm
    have hpair_prod : ∀ y : Fin m → G,
        (∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
          pairOf (y i) (y j) ^ W.e i j) =
        ∏ k : Fin q, pairOf (y ⟨2 * k.val, by omega⟩) (y ⟨2 * k.val + 1, by omega⟩) ^ diag k := by
      intro y
      rw [Finset.prod_sigma']
      have hsupp : ∀ p ∈ (Finset.univ.sigma fun i : Fin m =>
            Finset.univ.filter (fun j : Fin m => i < j)),
          p ∉ Finset.univ.image (fun k : Fin q =>
            (⟨⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩⟩ : Σ _ : Fin m, Fin m)) →
          pairOf (y p.1) (y p.2) ^ W.e p.1 p.2 = 1 := by
        rintro ⟨i, j⟩ hp hnot
        have hij : i < j := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
        rw [hsmith.2.2.1 i j hij]
        by_cases hc : i.val % 2 = 0 ∧ j.val = i.val + 1 ∧ i.val / 2 < q
        · exfalso; apply hnot
          refine Finset.mem_image.mpr ⟨⟨i.val / 2, hc.2.2⟩, Finset.mem_univ _, ?_⟩
          refine Sigma.ext (Fin.ext (by dsimp; omega)) (heq_of_eq (Fin.ext (by dsimp; omega)))
        · simp [hc]
      rw [← Finset.prod_subset (s₁ := Finset.univ.image fun k : Fin q =>
            (⟨⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩⟩ : Σ _ : Fin m, Fin m))
            (by
              intro p hp
              obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
              exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp only; omega)⟩⟩)
            hsupp]
      rw [Finset.prod_image (fun k₁ _ k₂ _ heq => by
        have := congrArg (fun p : Σ _ : Fin m, Fin m => p.1.val) heq
        dsimp at this; exact Fin.ext (by omega))]
      refine Finset.prod_congr rfl fun k _ => ?_
      have hlt : (⟨2 * k.val, by omega⟩ : Fin m) < ⟨2 * k.val + 1, by omega⟩ := by
        exact Fin.lt_def.mpr (by dsimp only; omega)
      rw [hsmith.2.2.1 _ _ hlt]
      have hc : (2 * k.val) % 2 = 0 ∧ 2 * k.val + 1 = 2 * k.val + 1 ∧ (2 * k.val) / 2 < q := by
        omega
      exact congrArg _ ((dite_eq_left hc).trans (congrArg diag (Fin.ext (by dsimp only; omega))))
    -- Simplify the b-product: factors with W.b (2*k+1) = 0 drop out, so it depends only on u
    have hb_prod_indep : ∀ (x : G) (u : U_idx → G) (v : Fin q → G),
        (∏ i : Fin m, pairOf x (merge u v i) ^ W.b i) =
        ∏ i : U_idx, pairOf x (u i) ^ W.b i.1 := by
      intro x u v
      have hpart : (∏ i : Fin m, pairOf x (merge u v i) ^ W.b i) =
          (∏ i ∈ Finset.univ.filter (fun i : Fin m => ¬ (i.val < 2 * q ∧ i.val % 2 = 1)),
            pairOf x (merge u v i) ^ W.b i) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val < 2 * q ∧ i.val % 2 = 1),
            pairOf x (merge u v i) ^ W.b i) := by
        exact ((mul_comm _ _).trans (Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun i : Fin m => i.val < 2 * q ∧ i.val % 2 = 1) _)).symm
      rw [hpart]
      have hone : (∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val < 2 * q ∧ i.val % 2 = 1),
          pairOf x (merge u v i) ^ W.b i) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have hcond := (Finset.mem_filter.mp hi).2
        have hb0 : W.b i = 0 := by
          have hk := hsmith.2.2.2 ⟨i.val / 2, by omega⟩
          have hi_eq : (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
          rwa [hi_eq] at hk
        rw [hb0, zpow_zero]
      rw [hone, mul_one]
      refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun i _ => ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
        (fun i hi => by
          have hnot := (Finset.mem_filter.mp hi).2
          simp [merge, hnot])
    -- For fixed u : U_idx → G, (x, v) ↦ π (W.eval h3 x (merge u v)) is a homomorphism H × G^q →* Wab
    let k0 : Fin q := ⟨0, hq_pos⟩
    let idx0 : U_idx := evenU k0
    have hper_u : ∀ u : U_idx → G,
        (rightBracketHom h3 (u idx0)).range = ⊤ →
        p * Fintype.card G ^ q ≤
          (Finset.univ.filter fun xv : H × (Fin q → G) =>
            W.eval h3 xv.1.1 (merge u xv.2) = 1).card := by
      intro u hu_good
      let φ : H × (Fin q → G) →* Wab := MonoidHom.mk'
        (fun xv => powH xv.1 * (∏ i : U_idx, res (pairOf xv.1.1 (u i)) ^ W.b i.1) *
          ∏ k : Fin q, res (pairOf (u (evenU k)) (xv.2 k)) ^ diag k)
        (fun xv yw => by
          have h1 : (∏ i : U_idx, res (pairOf (xv.1.1 * yw.1.1) (u i)) ^ W.b i.1) =
              (∏ i : U_idx, res (pairOf xv.1.1 (u i)) ^ W.b i.1) *
                ∏ i : U_idx, res (pairOf yw.1.1 (u i)) ^ W.b i.1 := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun i _ => by rw [hres_left, mul_zpow]
          have h2 : (∏ k : Fin q, res (pairOf (u (evenU k)) (xv.2 k * yw.2 k)) ^ diag k) =
              (∏ k : Fin q, res (pairOf (u (evenU k)) (xv.2 k)) ^ diag k) *
                ∏ k : Fin q, res (pairOf (u (evenU k)) (yw.2 k)) ^ diag k := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun k _ => by rw [hres_right, mul_zpow]
          change powH (xv.1 * yw.1) *
              (∏ i : U_idx, res (pairOf (xv.1.1 * yw.1.1) (u i)) ^ W.b i.1) *
              (∏ k : Fin q, res (pairOf (u (evenU k)) (xv.2 k * yw.2 k)) ^ diag k) = _
          rw [map_mul, h1, h2]
          exact comm_triple_aux _ _ _ _ _ _)
      have hval : ∀ (x : H) (v : Fin q → G),
          π (W.eval h3 x.1 (merge u v)) = (φ (x, v) : Q) := by
        intro x v
        have key : ∀ B E T : A, res T = 1 →
            res B = (∏ i : U_idx, res (pairOf x.1 (u i)) ^ W.b i.1) →
            res E = (∏ k : Fin q, res (pairOf (u (evenU k)) (v k)) ^ diag k) →
            π (x.1 ^ W.n * ((B * E * T : A) : G)) = (φ (x, v) : Q) := by
          intro B E T hT hB hE
          have h2 : φ (x, v) = powH x * res (B * E * T) := by
            rw [map_mul, map_mul, hT, hB, hE, mul_one, ← mul_assoc]
            rfl
          rw [h2, map_mul, map_zpow]
          rfl
        unfold WordForm.eval
        rw [hb_prod_indep, hpair_prod]
        refine key _ _ _ ?_ ?_ ?_
        · rw [map_prod]
          exact Finset.prod_eq_one fun r _ => by rw [map_zpow, hres_triple, one_zpow]
        · rw [map_prod]
          exact Finset.prod_congr rfl fun i _ => map_zpow res _ _
        · rw [map_prod]
          exact Finset.prod_congr rfl fun k _ => by rw [map_zpow, hmerge_even, hmerge_odd]
      -- S = {xv | W.eval h3 xv.1 (merge u xv.2) ∈ D} = φ.ker has |S| * |Wab| ≥ |H| * |G| ^ q
      set S := Finset.univ.filter fun xv : H × (Fin q → G) => W.eval h3 xv.1.1 (merge u xv.2) ∈ D
      have hS_eq : S.card = Nat.card φ.ker := by
        rw [← Fintype.card_subtype, Nat.card_eq_fintype_card]
        refine Fintype.card_congr (Equiv.subtypeEquivRight fun xv => ?_)
        change W.eval h3 xv.1.1 (merge u xv.2) ∈ D ↔ φ xv = 1
        rw [← hD_ker, hval xv.1 xv.2]
        exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      have hS_ge : Nat.card H * Fintype.card G ^ q ≤ Nat.card Wab * S.card := by
        rw [hS_eq]
        have hlag : Nat.card (H × (Fin q → G)) = Nat.card φ.range * Nat.card φ.ker := by
          have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
          have h2 : Nat.card ((H × (Fin q → G)) ⧸ φ.ker) = Nat.card φ.range :=
            Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
          rw [h2] at h1
          exact h1
        have hdom : Nat.card (H × (Fin q → G)) = Nat.card H * Fintype.card G ^ q := by
          rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin q → G), Fintype.card_fun,
            Fintype.card_fin]
        rw [← hdom, hlag]
        exact Nat.mul_le_mul_right _
          (Nat.card_le_card_of_injective _ φ.range.subtype_injective)
      -- Shift v ⟨0, hq_pos⟩ by a : A
      let u0 : G := u idx0
      let shift : (H × (Fin q → G)) → A → (H × (Fin q → G)) := fun xv a =>
        (xv.1, Function.update xv.2 k0 (xv.2 k0 * a.1))
      let Lhom : A →* G :=
        (D.subtype.comp (rightBracketHom h3 u0)).comp (zpowGroupHom (diag k0))
      have hbij : ∀ a : A, Function.Bijective (fun xv => shift xv a) := fun a =>
        Function.bijective_iff_has_inverse.mpr
          ⟨fun xv => shift xv a⁻¹,
           fun ⟨x, v⟩ => Prod.ext rfl (by
             funext k; dsimp only [shift]; by_cases hk : k = k0
             · subst hk; simp
             · simp [hk]),
           fun ⟨x, v⟩ => Prod.ext rfl (by
             funext k; dsimp only [shift]; by_cases hk : k = k0
             · subst hk; simp
             · simp [hk])⟩
      have hshift_eval : ∀ (xv : H × (Fin q → G)) (a : A),
          W.eval h3 (shift xv a).1.1 (merge u (shift xv a).2) =
            W.eval h3 xv.1.1 (merge u xv.2) * Lhom a := by
        rintro ⟨x, v⟩ a
        have hmerge_shift : ∀ i : Fin m,
            merge u (Function.update v k0 (v k0 * a.1)) i =
              if i = ⟨1, by omega⟩ then merge u v i * a.1 else merge u v i := by
          intro i
          dsimp only [merge]
          by_cases h : i.val < 2 * q ∧ i.val % 2 = 1
          · rw [dite_eq_left h, dite_eq_left h]
            by_cases hi1 : i = ⟨1, by omega⟩
            · have hk : (⟨i.val / 2, by omega⟩ : Fin q) = k0 :=
                Fin.ext (by
                  have h1 : i.val = 1 := congrArg Fin.val hi1
                  change i.val / 2 = 0
                  omega)
              rw [ite_eq_left hi1, hk, Function.update_self]
            · have hk : (⟨i.val / 2, by omega⟩ : Fin q) ≠ k0 := fun h' => hi1 (Fin.ext (by
                have h0 : i.val / 2 = 0 := congrArg Fin.val h'
                change i.val = 1
                omega))
              rw [ite_eq_right hi1, Function.update_of_ne hk]
          · have hi1 : i ≠ ⟨1, by omega⟩ := fun h' => h (by subst h'; dsimp; omega)
            simp [h, hi1]
        have htri_eq : ∀ q' : Fin (m + 1) × Fin (m + 1) × Fin (m + 1),
            tripleOf ((Fin.cons x.1 (merge u (Function.update v k0 (v k0 * a.1))) :
                Fin (m + 1) → G) q'.1)
              ((Fin.cons x.1 (merge u (Function.update v k0 (v k0 * a.1))) :
                Fin (m + 1) → G) q'.2.1)
              ((Fin.cons x.1 (merge u (Function.update v k0 (v k0 * a.1))) :
                Fin (m + 1) → G) q'.2.2) =
            tripleOf ((Fin.cons x.1 (merge u v) : Fin (m + 1) → G) q'.1) ((Fin.cons x.1 (merge u v) : Fin (m + 1) → G) q'.2.1)
              ((Fin.cons x.1 (merge u v) : Fin (m + 1) → G) q'.2.2) := by
          intro q'
          have hslot : ∀ r : Fin (m + 1),
              ∃ c : G, c ∈ A ∧
                (Fin.cons x.1 (merge u (Function.update v k0 (v k0 * a.1))) : Fin (m + 1) → G) r =
                  (Fin.cons x.1 (merge u v) : Fin (m + 1) → G) r * c := by
            intro r
            cases r using Fin.cases with
            | zero => exact ⟨1, one_mem A, by simp⟩
            | succ i =>
              simp only [Fin.cons_succ, hmerge_shift]
              split_ifs
              · exact ⟨a.1, a.2, rfl⟩
              · exact ⟨1, one_mem A, by simp⟩
          obtain ⟨c₁, hc₁, h1⟩ := hslot q'.1
          obtain ⟨c₂, hc₂, h2⟩ := hslot q'.2.1
          obtain ⟨c₃, hc₃, h3'⟩ := hslot q'.2.2
          rw [h1, h2, h3', tripleOf_mul_commutator_left h3 _ hc₁,
            tripleOf_mul_commutator_mid h3 _ _ hc₂, tripleOf_mul_commutator_right h3 _ _ _ hc₃]
        have hpair_shift :
            (∏ k : Fin q,
              pairOf (merge u (Function.update v k0 (v k0 * a.1)) ⟨2 * k.val, by omega⟩)
                (merge u (Function.update v k0 (v k0 * a.1)) ⟨2 * k.val + 1, by omega⟩) ^ diag k) =
            (∏ k : Fin q,
              pairOf (merge u v ⟨2 * k.val, by omega⟩)
                (merge u v ⟨2 * k.val + 1, by omega⟩) ^ diag k) *
              pairOf u0 a.1 ^ diag k0 := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0)]
          have hrest : (∏ k ∈ Finset.univ.erase k0,
              pairOf (merge u (Function.update v k0 (v k0 * a.1)) ⟨2 * k.val, by omega⟩)
                (merge u (Function.update v k0 (v k0 * a.1)) ⟨2 * k.val + 1, by omega⟩) ^ diag k) =
            ∏ k ∈ Finset.univ.erase k0,
              pairOf (merge u v ⟨2 * k.val, by omega⟩)
                (merge u v ⟨2 * k.val + 1, by omega⟩) ^ diag k := by
            refine Finset.prod_congr rfl fun k hk => ?_
            have hne : k ≠ k0 := (Finset.mem_erase.mp hk).1
            rw [hmerge_even, hmerge_even, hmerge_odd, hmerge_odd, Function.update_of_ne hne]
          rw [hrest, hmerge_even, hmerge_even, hmerge_odd, hmerge_odd, Function.update_self,
            pairOf_mul_commutator_right h3 _ _ a.2, mul_zpow]
          exact mul_right_comm _ _ _
        unfold WordForm.eval
        rw [hb_prod_indep, hb_prod_indep, hpair_prod, hpair_prod]
        dsimp only [shift]
        simp_rw [htri_eq]
        rw [hpair_shift]
        have hLcoe : Lhom a = (pairOf u0 a.1 ^ diag k0 : A).1 := by
          change (rightBracketHom h3 u0 (a ^ diag k0) : G) = _
          rw [map_zpow, Subgroup.coe_zpow, Subgroup.coe_zpow, coe_rightBracketHom, coe_pairOf]
        rw [hLcoe]
        have hre : ∀ B E s T : A, ((B * (E * s) * T : A) : G) = ((B * E * T : A) : G) * (s : G) :=
          fun B E s T => congrArg Subtype.val (comm_shift_aux B E s T)
        exact (congrArg _ (hre _ _ _ _)).trans (mul_assoc _ _ _).symm
      -- Lhom.range = D because (rightBracketHom h3 u0).range = ⊤ and ¬ p ∣ diag k0
      have hLrange : Lhom.range = D := by
        apply le_antisymm
        · rintro _ ⟨a, rfl⟩; exact (rightBracketHom h3 u0 (a ^ diag k0)).2
        · intro d hd
          -- Since ¬ p ∣ diag k0, raising to diag k0 is surjective on the p-group D
          have hDP : IsPGroup p D := hP.to_subgroup D
          obtain ⟨E, hE⟩ := isPGroup_iff_exists_pow_pow_eq_one.mp hDP
          have hcop : Nat.Coprime (diag k0).natAbs (p ^ E) :=
            (hp.coprime_iff_not_dvd.mpr fun hdvd => hunit (Int.natCast_dvd.mpr hdvd)).symm.pow_right E
          obtain ⟨e_inv, he_inv⟩ : ∃ r : ℤ, (p ^ E : ℤ) ∣ diag k0 * r - 1 := by
            have hgcd : Int.gcd (diag k0) (p ^ E) = 1 := hcop
            have hbez := Int.gcd_eq_gcd_ab (diag k0) (p ^ E)
            rw [hgcd, Nat.cast_one] at hbez
            refine ⟨Int.gcdA (diag k0) (p ^ E), ⟨-(Int.gcdB (diag k0) (p ^ E)), ?_⟩⟩
            linear_combination -hbez
          have hsurj_pow : (⟨d, hd⟩ : D) = (⟨d, hd⟩ : D) ^ (diag k0 * e_inv) := by
            obtain ⟨q', hq'⟩ := he_inv
            have hpow1 : (⟨d, hd⟩ : D) ^ (p ^ E : ℤ) = 1 := by
              rw [← Nat.cast_pow, zpow_natCast]; exact hE ⟨d, hd⟩
            have h1 : diag k0 * e_inv = 1 + (p ^ E : ℤ) * q' := by omega
            rw [h1, zpow_add, zpow_one, zpow_mul, hpow1, one_zpow, mul_one]
          have hmem_r : (⟨d, hd⟩ : D) ^ e_inv ∈ (rightBracketHom h3 u0).range := by
            rw [hu_good]; exact Subgroup.mem_top _
          obtain ⟨a, ha⟩ := hmem_r
          refine ⟨a, ?_⟩
          change (rightBracketHom h3 u0 (a ^ diag k0) : G) = d
          rw [map_zpow, ha, ← zpow_mul, mul_comm, ← hsurj_pow]
      have hshift_bound := card_filter_le_mul_card_zeros_of_shift
        (F := fun xv : H × (Fin q → G) => W.eval h3 xv.1.1 (merge u xv.2))
        (shift := shift) (L := fun _ => Lhom) (S := S) (M := D)
        hbij hshift_eval (fun xv hxv => ⟨by
          rw [hLrange]; exact (Finset.mem_filter.mp hxv).2, hLrange.le⟩)
      have hmul : Nat.card A * (p * Fintype.card G ^ q) ≤
          Nat.card A * (Finset.univ.filter fun xv : H × (Fin q → G) =>
            W.eval h3 xv.1.1 (merge u xv.2) = 1).card := by
        calc Nat.card A * (p * Fintype.card G ^ q)
            = Nat.card H * Fintype.card G ^ q := by rw [hcardH]; ring
          _ ≤ Nat.card Wab * S.card := hS_ge
          _ ≤ Nat.card Wab * (Nat.card D * (Finset.univ.filter fun xv : H × (Fin q → G) =>
                W.eval h3 xv.1.1 (merge u xv.2) = 1).card) := Nat.mul_le_mul_left _ hshift_bound
          _ = Nat.card A * (Finset.univ.filter fun xv : H × (Fin q → G) =>
                W.eval h3 xv.1.1 (merge u xv.2) = 1).card := by
                rw [← mul_assoc, mul_comm (Nat.card Wab), hcard_Wab]
      exact Nat.le_of_mul_le_mul_left hmul Nat.card_pos
    -- Sum hper_u over all good u : U_idx → G
    let GoodU : Finset (U_idx → G) :=
      Finset.univ.filter fun u : U_idx → G => (rightBracketHom h3 (u idx0)).range = ⊤
    have hcard_Uidx : Fintype.card U_idx = m - q := by
      have h1 : Fintype.card (Fin m → G) = Fintype.card (U_idx → G) * Fintype.card (Fin q → G) := by
        rw [← Fintype.card_prod]
        exact Fintype.card_congr splitY
      simp only [Fintype.card_fun, Fintype.card_fin] at h1
      rw [← pow_add] at h1
      have hsum : Fintype.card U_idx + q = m := (Nat.pow_right_injective hG_gt) h1.symm
      omega
    have hGoodU_ge : Fintype.card G ^ (m - q) ≤ p * GoodU.card := by
      -- Factor u : U_idx → G as (u idx0, rest on U_idx \ {idx0})
      let eU : (U_idx → G) ≃ G × ({i : U_idx // i ≠ idx0} → G) :=
        { toFun := fun u => (u idx0, fun i => u i.1)
          invFun := fun p i => if h : i = idx0 then p.1 else p.2 ⟨i, h⟩
          left_inv := fun u => by funext i; by_cases h : i = idx0 <;> simp [h]
          right_inv := fun ⟨g, r⟩ => by
            ext i
            · simp
            · simp [i.2] }
      have hcard_rest : Fintype.card {i : U_idx // i ≠ idx0} = m - q - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard_Uidx]
      have hGoodU_prod : GoodU.card =
          (Finset.univ.filter fun g : G => (rightBracketHom h3 g).range = ⊤).card *
            Fintype.card G ^ (m - q - 1) := by
        have hbij : GoodU.card =
            ((Finset.univ.filter fun g : G => (rightBracketHom h3 g).range = ⊤) ×ˢ
              (Finset.univ : Finset ({i : U_idx // i ≠ idx0} → G))).card := by
          refine Finset.card_bij (fun u _ => eU u)
            (fun u hu => Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _⟩)
            (fun _ _ _ _ h => eU.injective h)
            (fun p hp => ⟨eU.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
              simpa [eU] using h1⟩, eU.apply_symm_apply p⟩)
        rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, hcard_rest]
      rw [hGoodU_prod, ← mul_assoc]
      have hgood0 := card_good_first_endpoint hP h3 hcyc
      have hexp : 1 + (m - q - 1) = m - q := by omega
      calc Fintype.card G ^ (m - q)
          = Fintype.card G * Fintype.card G ^ (m - q - 1) := by
              rw [← pow_succ', show m - q - 1 + 1 = m - q by omega]
        _ ≤ (p * (Finset.univ.filter fun g : G => (rightBracketHom h3 g).range = ⊤).card) *
              Fintype.card G ^ (m - q - 1) := Nat.mul_le_mul_right _ hgood0
    -- Inject Σ u ∈ GoodU, {xv ∈ H × G^q | W.eval = 1} into {p : G × (Fin m → G) | W.eval = 1}
    unfold FibreBoundWF
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsum_le : (∑ u ∈ GoodU,
        (Finset.univ.filter fun xv : H × (Fin q → G) =>
          W.eval h3 xv.1.1 (merge u xv.2) = 1).card) ≤
        (Finset.univ.filter fun p : G × (Fin m → G) => W.eval h3 p.1 p.2 = 1).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_le_card_of_injOn
        (fun s => (s.2.1.1, merge s.1 s.2.2)) ?_ ?_
      · rintro ⟨u, ⟨x, v⟩⟩ hs
        have hmem := (Finset.mem_sigma.mp (Finset.mem_coe.mp hs)).2
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem).2⟩)
      · rintro ⟨u₁, ⟨x₁, v₁⟩⟩ _ ⟨u₂, ⟨x₂, v₂⟩⟩ _ heq
        have hx : x₁ = x₂ := Subtype.ext (congrArg Prod.fst heq)
        have hm : merge u₁ v₁ = merge u₂ v₂ := congrArg Prod.snd heq
        have huv : (u₁, v₁) = (u₂, v₂) := by
          have h := congrArg splitY hm
          exact (splitY.right_inv (u₁, v₁)).symm.trans (h.trans (splitY.right_inv (u₂, v₂)))
        have hu : u₁ = u₂ := congrArg Prod.fst huv
        have hv : v₁ = v₂ := congrArg Prod.snd huv
        subst hu hx hv
        rfl
    have hlow : GoodU.card * (p * Fintype.card G ^ q) ≤
        ∑ u ∈ GoodU, (Finset.univ.filter fun xv : H × (Fin q → G) =>
          W.eval h3 xv.1.1 (merge u xv.2) = 1).card := by
      calc GoodU.card * (p * Fintype.card G ^ q)
          = ∑ _u ∈ GoodU, (p * Fintype.card G ^ q) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun u hu => hper_u u (Finset.mem_filter.mp hu).2
    calc Fintype.card G ^ m
        = Fintype.card G ^ (m - q) * Fintype.card G ^ q := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
      _ ≤ (p * GoodU.card) * Fintype.card G ^ q := Nat.mul_le_mul_right _ hGoodU_ge
      _ = GoodU.card * (p * Fintype.card G ^ q) := by ring
      _ ≤ _ := hlow.trans hsum_le

end AmitClass3Rank2
