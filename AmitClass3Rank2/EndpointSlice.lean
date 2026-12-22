/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.AbsorbedPairs
public import AmitClass3Rank2.AbelianSampling
public import AmitClass3Rank2.DescendedBrackets
public import AmitClass3Rank2.HomDensity
public import AmitClass3Rank2.SmithForm

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Counting modulo the powers filled by the first second endpoint

Let `G` have class at most three, `A = [G, G]`, `V = G ⧸ A` and `D = [[G, G], G]`, and let a word
form be in Smith form with first pair `⁅u₀, v₀⁆ ^ e`.

1. `eval_update_mul`: replacing `v₀` by `v₀ * a` with `a ∈ A` multiplies the value by `⁅u₀, a⁆ ^ e`.
2. `fibreBoundWF_of_good_slice`: if `a ↦ ⁅u₀, a⁆` maps onto `D`, these factors run uniformly over
   `D ^ e`, so it suffices to count the inputs with value in `D ^ e`.
3. `pairPow`: the pairing `(u, v) ↦ ⁅u, v⁆ ^ e` from `V × V` to `A ⧸ D ^ e` is bilinear.
4. `fibreBoundWF_of_commutator_slice`: the resulting count for `x ∈ A`, stated on `A × V ^ m`.
-/

public section

namespace AmitClass3Rank2

open scoped commutatorElement

private theorem comm_endpoint_aux {A : Type*} [CommGroup A] (b e s t : A) :
    b * (e * s) * t = b * e * t * s := by
  ac_rfl

private theorem comm_split_aux {A : Type*} [CommGroup A] (a b c : A) (n : ℤ) :
    (a * b * c⁻¹) ^ n = a ^ n * b ^ n * (c ^ n)⁻¹ := by
  rw [mul_zpow, mul_zpow, inv_zpow]

private theorem comm_value_aux {A : Type*} [CommGroup A] (a b c : A) : a * b * c = a * c * b :=
  mul_right_comm a b c

section Shift

variable {G : Type*} [Group G] (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) {m : ℕ}
include h3

/-- In Smith form the product of the pairs runs over the `q` disjoint pairs. -/
theorem pairProd_of_smith {W : WordForm m} {q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ}
    (hsmith : IsSmithForm W q hq diag) (y : Fin m → G) :
    letI := derivedCommGroup h3
    pairProd h3 W.e y =
      ∏ k : Fin q, pairOf (y ⟨2 * k.val, by omega⟩) (y ⟨2 * k.val + 1, by omega⟩) ^ diag k := by
  let : CommGroup (commutator G) := derivedCommGroup h3
  change (∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
    pairOf (y i) (y j) ^ W.e i j) = _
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
  have hlt : (⟨2 * k.val, by omega⟩ : Fin m) < ⟨2 * k.val + 1, by omega⟩ :=
    Fin.lt_def.mpr (by dsimp only; omega)
  rw [hsmith.2.2.1 _ _ hlt]
  have hc : (2 * k.val) % 2 = 0 ∧ 2 * k.val + 1 = 2 * k.val + 1 ∧ (2 * k.val) / 2 < q := by
    omega
  exact congrArg _ ((dite_eq_left hc).trans (congrArg diag (Fin.ext (by dsimp only; omega))))

/-- Multiplying the second endpoint of the first pair by `a ∈ [G, G]` multiplies the value of the
word by `⁅u₀, a⁆ ^ diag 0`. -/
theorem eval_update_mul {W : WordForm m} {q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q) (x : G) (y : Fin m → G)
    (a : commutator G) :
    W.eval h3 x (Function.update y ⟨1, by omega⟩ (y ⟨1, by omega⟩ * (a : G))) =
      W.eval h3 x y *
        (rightBracketHom h3 (y ⟨0, by omega⟩) (a ^ diag ⟨0, hq_pos⟩) : G) := by
  let : CommGroup (commutator G) := derivedCommGroup h3
  let v₀ : Fin m := ⟨1, by omega⟩
  let k₀ : Fin q := ⟨0, hq_pos⟩
  let y' : Fin m → G := Function.update y v₀ (y v₀ * (a : G))
  have hy'₀ : y' v₀ = y v₀ * (a : G) := Function.update_self ..
  have hy'ne : ∀ i, i ≠ v₀ → y' i = y i := fun i hi => Function.update_of_ne hi _ _
  let B : (Fin m → G) → commutator G := fun z => ∏ i : Fin m, pairOf x (z i) ^ W.b i
  let T : (Fin m → G) → commutator G := fun z =>
    let tup : Fin (m + 1) → G := Fin.cons x z
    ∏ r : Fin (m + 1) × Fin (m + 1) × Fin (m + 1),
      tripleOf (tup r.1) (tup r.2.1) (tup r.2.2) ^ W.c r
  have hev : ∀ z, W.eval h3 x z =
      x ^ W.n * ((B z * pairProd h3 W.e z * T z : commutator G) : G) := fun z => rfl
  have hB : B y' = B y := by
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i = v₀
    · have hb0 : W.b i = 0 := by rw [hi]; exact hsmith.2.2.2 k₀
      rw [hb0, zpow_zero, zpow_zero]
    · rw [hy'ne i hi]
  have hT : T y' = T y := by
    have hslot : ∀ r : Fin (m + 1), ∃ c : G, c ∈ commutator G ∧
        (Fin.cons x y' : Fin (m + 1) → G) r = (Fin.cons x y : Fin (m + 1) → G) r * c := by
      intro r
      cases r using Fin.cases with
      | zero => exact ⟨1, one_mem _, by simp⟩
      | succ i =>
        simp only [Fin.cons_succ]
        by_cases hi : i = v₀
        · exact ⟨a, a.2, by rw [hi, hy'₀]⟩
        · exact ⟨1, one_mem _, by rw [hy'ne i hi, mul_one]⟩
    refine Finset.prod_congr rfl fun r _ => ?_
    obtain ⟨c₁, hc₁, h1⟩ := hslot r.1
    obtain ⟨c₂, hc₂, h2⟩ := hslot r.2.1
    obtain ⟨c₃, hc₃, h3'⟩ := hslot r.2.2
    have h : tripleOf ((Fin.cons x y' : Fin (m + 1) → G) r.1)
        ((Fin.cons x y' : Fin (m + 1) → G) r.2.1) ((Fin.cons x y' : Fin (m + 1) → G) r.2.2) =
        tripleOf ((Fin.cons x y : Fin (m + 1) → G) r.1)
          ((Fin.cons x y : Fin (m + 1) → G) r.2.1) ((Fin.cons x y : Fin (m + 1) → G) r.2.2) := by
      rw [h1, h2, h3', tripleOf_mul_commutator_left h3 _ hc₁,
        tripleOf_mul_commutator_mid h3 _ _ hc₂, tripleOf_mul_commutator_right h3 _ _ _ hc₃]
    exact congrArg (fun t : commutator G => t ^ W.c r) h
  have hE : pairProd h3 W.e y' =
      pairProd h3 W.e y * pairOf (y ⟨0, by omega⟩) (a : G) ^ diag k₀ := by
    rw [pairProd_of_smith h3 hsmith, pairProd_of_smith h3 hsmith,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
      ← Finset.mul_prod_erase Finset.univ (fun k : Fin q =>
        pairOf (y ⟨2 * k.val, by omega⟩) (y ⟨2 * k.val + 1, by omega⟩) ^ diag k)
        (Finset.mem_univ k₀)]
    have hu : ∀ k : Fin q, y' ⟨2 * k.val, by omega⟩ = y ⟨2 * k.val, by omega⟩ := fun k =>
      hy'ne _ fun h => by
        have h' : 2 * k.val = 1 := congrArg Fin.val h
        omega
    have hrest : (∏ k ∈ Finset.univ.erase k₀,
        pairOf (y' ⟨2 * k.val, by omega⟩) (y' ⟨2 * k.val + 1, by omega⟩) ^ diag k) =
        ∏ k ∈ Finset.univ.erase k₀,
          pairOf (y ⟨2 * k.val, by omega⟩) (y ⟨2 * k.val + 1, by omega⟩) ^ diag k := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
      rw [hu k, hy'ne ⟨2 * k.val + 1, by omega⟩ fun h => hne (Fin.ext (by
        have h' : 2 * k.val + 1 = 1 := congrArg Fin.val h
        change k.val = 0
        omega))]
    have hfirst : pairOf (y' ⟨2 * k₀.val, by omega⟩) (y' ⟨2 * k₀.val + 1, by omega⟩) ^ diag k₀ =
        pairOf (y ⟨2 * k₀.val, by omega⟩) (y ⟨2 * k₀.val + 1, by omega⟩) ^ diag k₀ *
          pairOf (y ⟨0, by omega⟩) (a : G) ^ diag k₀ := by
      rw [hu k₀]
      change pairOf _ (y' v₀) ^ _ = _
      rw [hy'₀, pairOf_mul_commutator_right h3 _ _ a.2, mul_zpow]
      rfl
    rw [hrest, hfirst]
    exact mul_right_comm _ _ _
  have hL : (rightBracketHom h3 (y ⟨0, by omega⟩) (a ^ diag k₀) : G) =
      ((pairOf (y ⟨0, by omega⟩) (a : G) ^ diag k₀ : commutator G) : G) := by
    rw [map_zpow, Subgroup.coe_zpow, Subgroup.coe_zpow, coe_rightBracketHom, coe_pairOf]
  change W.eval h3 x y' = W.eval h3 x y * (rightBracketHom h3 _ (a ^ diag k₀) : G)
  rw [hev, hev, hB, hT, hE, hL, comm_endpoint_aux, Subgroup.coe_mul]
  exact (mul_assoc _ _ _).symm

end Shift

/-! ### The powers of the third layer inside the derived subgroup -/

section EndpointPower

variable {G : Type*} [Group G] (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
include h3

/-- The subgroup `D ^ e` of `[G, G]`, where `D` is the central third layer. -/
@[expose] def endpointPower (e : ℤ) : Subgroup (commutator G) :=
  letI := thirdLayerCommGroup h3
  (zpowGroupHom e : thirdLayer (⊤ : Subgroup G) →* thirdLayer (⊤ : Subgroup G)).range.map
    (Subgroup.inclusion thirdLayer_le_commutator)

theorem mem_endpointPower {e : ℤ} {a : commutator G} :
    a ∈ endpointPower h3 e ↔ ∃ d : thirdLayer (⊤ : Subgroup G), (d : G) ^ e = a := by
  constructor
  · rintro ⟨_, ⟨d, rfl⟩, rfl⟩
    exact ⟨d, rfl⟩
  · rintro ⟨d, hd⟩
    exact ⟨_, ⟨d, rfl⟩, Subtype.ext hd⟩

instance endpointPower_normal (e : ℤ) : (endpointPower h3 e).Normal :=
  letI := derivedCommGroup h3
  (endpointPower h3 e).normal_of_comm

/-- The abelian group `[G, G] ⧸ D ^ e`. -/
@[expose, reducible]
def endpointQuotCommGroup (e : ℤ) : CommGroup (commutator G ⧸ endpointPower h3 e) where
  toGroup := inferInstance
  mul_comm :=
    (letI := derivedCommGroup h3
     QuotientGroup.Quotient.commGroup (endpointPower h3 e)).mul_comm

theorem mk_zpow_eq_one {e : ℤ} {a : commutator G}
    (ha : (a : G) ∈ thirdLayer (⊤ : Subgroup G)) :
    QuotientGroup.mk' (endpointPower h3 e) (a ^ e) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr
    ((mem_endpointPower h3).mpr ⟨⟨a, ha⟩, (Subgroup.coe_zpow _ _ _).symm⟩)

/-- **The endpoint slice.** If the inputs with value in `D ^ e`, whose first endpoint `u₀` maps
`[G, G]` onto `D`, number at least `|D ^ e| * |G| ^ m`, the fibre bound holds. -/
theorem fibreBoundWF_of_good_slice [Finite G] {m : ℕ} {W : WordForm m} {q : ℕ} {hq : 2 * q ≤ m}
    {diag : Fin q → ℤ} (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    (hcount : Nat.card (endpointPower h3 (diag ⟨0, hq_pos⟩)) * Nat.card G ^ m ≤
      Nat.card {p : G × (Fin m → G) //
        Function.Surjective (rightBracketHom h3 (p.2 ⟨0, by omega⟩)) ∧
          ∃ a ∈ endpointPower h3 (diag ⟨0, hq_pos⟩), W.eval h3 p.1 p.2 = (a : G)}) :
    FibreBoundWF G h3 W := by
  classical
  have := Fintype.ofFinite G
  let : CommGroup (commutator G) := derivedCommGroup h3
  set e : ℤ := diag ⟨0, hq_pos⟩ with he
  let u₀ : Fin m := ⟨0, by omega⟩
  let v₀ : Fin m := ⟨1, by omega⟩
  have huv : u₀ ≠ v₀ := fun h => by
    have h' : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  let F : G × (Fin m → G) → G := fun p => W.eval h3 p.1 p.2
  let shift : G × (Fin m → G) → commutator G → G × (Fin m → G) := fun p a =>
    (p.1, Function.update p.2 v₀ (p.2 v₀ * (a : G)))
  let L : G × (Fin m → G) → (commutator G →* G) := fun p =>
    (thirdLayer (⊤ : Subgroup G)).subtype.comp
      ((rightBracketHom h3 (p.2 u₀)).comp (zpowGroupHom e))
  let M : Subgroup G := (endpointPower h3 e).map (commutator G).subtype
  let S : Finset (G × (Fin m → G)) := Finset.univ.filter fun p =>
    Function.Surjective (rightBracketHom h3 (p.2 u₀)) ∧
      ∃ a ∈ endpointPower h3 e, W.eval h3 p.1 p.2 = (a : G)
  have hM : Nat.card M = Nat.card (endpointPower h3 e) :=
    (Nat.card_congr ((endpointPower h3 e).equivMapOfInjective (commutator G).subtype
      (Subgroup.subtype_injective _)).toEquiv).symm
  have hinv : ∀ a b : commutator G, (a : G) * (b : G) = 1 →
      Function.LeftInverse (fun p => shift p b) (fun p => shift p a) := by
    intro a b hab p
    refine Prod.ext rfl ?_
    funext i
    by_cases hi : i = v₀
    · subst hi
      simp only [shift, Function.update_self, mul_assoc, hab, mul_one]
    · simp only [shift, Function.update_of_ne hi]
  have hbij : ∀ a : commutator G, Function.Bijective fun p => shift p a := fun a =>
    Function.bijective_iff_has_inverse.mpr ⟨fun p => shift p a⁻¹,
      hinv a a⁻¹ (by rw [Subgroup.coe_inv, mul_inv_cancel]),
      hinv a⁻¹ a (by rw [Subgroup.coe_inv, inv_mul_cancel])⟩
  have hshift : ∀ p a, F (shift p a) = F p * L p a := fun p a =>
    eval_update_mul h3 hsmith hq_pos p.1 p.2 a
  have hS : ∀ p ∈ S, F p ∈ (L p).range ∧ (L p).range ≤ M := by
    intro p hp
    obtain ⟨hsurj, a, ha, hpa⟩ := (Finset.mem_filter.mp hp).2
    constructor
    · obtain ⟨d, hd⟩ := (mem_endpointPower h3).mp ha
      obtain ⟨b, hb⟩ := hsurj d
      refine ⟨b, ?_⟩
      change (rightBracketHom h3 (p.2 u₀) (b ^ e) : G) = W.eval h3 p.1 p.2
      rw [map_zpow, hb, Subgroup.coe_zpow, hd, hpa]
    · rintro _ ⟨b, rfl⟩
      refine ⟨⟨_, bracket_mem (p.2 u₀) (b : G)⟩ ^ e, ?_, ?_⟩
      · exact (mem_endpointPower h3).mpr ⟨rightBracketHom h3 (p.2 u₀) b, rfl⟩
      · change _ = (rightBracketHom h3 (p.2 u₀) (b ^ e) : G)
        rw [map_zpow, map_zpow, Subgroup.coe_zpow]
        rfl
  have hmain := card_filter_le_mul_card_zeros_of_shift F shift L S M hbij hshift hS
  have hScard : Nat.card {p : G × (Fin m → G) //
      Function.Surjective (rightBracketHom h3 (p.2 u₀)) ∧
        ∃ a ∈ endpointPower h3 e, W.eval h3 p.1 p.2 = (a : G)} = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hZcard : Nat.card {p : G × (Fin m → G) // W.eval h3 p.1 p.2 = 1} =
      (Finset.univ.filter fun p => F p = 1).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hM, ← hScard, ← hZcard] at hmain
  exact Nat.le_of_mul_le_mul_left (hcount.trans hmain) Nat.card_pos

/-- The pairing `(x, y) ↦ ⁅x, y⁆ ^ e` from `G × G` to `[G, G] ⧸ D ^ e`. -/
@[expose] def pairPowAux (e : ℤ) :
    letI := endpointQuotCommGroup h3 e
    G →* G →* commutator G ⧸ endpointPower h3 e :=
  letI := endpointQuotCommGroup h3 e
  MonoidHom.mk' (fun x => MonoidHom.mk'
      (fun y => QuotientGroup.mk' (endpointPower h3 e) (pairOf x y ^ e)) (fun y y' => by
        have h : pairOf x (y * y') ^ e =
            pairOf x y ^ e * pairOf x y' ^ e * (tripleOf x y' y ^ e)⁻¹ := by
          letI := derivedCommGroup h3
          rw [pairOf_mul_right h3]
          exact comm_split_aux _ _ _ _
        rw [h, map_mul, map_mul, map_inv,
          mk_zpow_eq_one h3 (a := tripleOf x y' y)
            (Subgroup.commutator_mem_commutator (bracket_mem x y') (Subgroup.mem_top y)),
          inv_one, mul_one]))
    (fun x x' => by
      refine MonoidHom.ext fun y => ?_
      have h : pairOf (x * x') y ^ e =
          pairOf x y ^ e * pairOf x' y ^ e * (tripleOf x' y x ^ e)⁻¹ := by
        letI := derivedCommGroup h3
        rw [pairOf_mul_left h3]
        exact comm_split_aux _ _ _ _
      change QuotientGroup.mk' (endpointPower h3 e) (pairOf (x * x') y ^ e) =
        QuotientGroup.mk' (endpointPower h3 e) (pairOf x y ^ e) *
          QuotientGroup.mk' (endpointPower h3 e) (pairOf x' y ^ e)
      rw [h, map_mul, map_mul, map_inv,
        mk_zpow_eq_one h3 (a := tripleOf x' y x)
          (Subgroup.commutator_mem_commutator (bracket_mem x' y) (Subgroup.mem_top x)),
        inv_one, mul_one])

/-- The bilinear pairing `(u, v) ↦ ⁅u, v⁆ ^ e` from `V × V` to `[G, G] ⧸ D ^ e`. -/
@[expose] def pairPow (e : ℤ) :
    letI := endpointQuotCommGroup h3 e
    (G ⧸ commutator G) →* (G ⧸ commutator G) →* commutator G ⧸ endpointPower h3 e :=
  letI := endpointQuotCommGroup h3 e
  QuotientGroup.lift (commutator G)
    { toFun := fun x => QuotientGroup.lift (commutator G) (pairPowAux h3 e x) (fun a ha =>
        mk_zpow_eq_one h3 (a := pairOf x a) (bracket_commutator_mem_thirdLayer x ha))
      map_one' := by
        refine MonoidHom.ext fun v => ?_
        obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
        exact DFunLike.congr_fun (map_one (pairPowAux h3 e)) y
      map_mul' := fun x x' => by
        refine MonoidHom.ext fun v => ?_
        obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
        exact DFunLike.congr_fun (map_mul (pairPowAux h3 e) x x') y }
    (fun a ha => by
      refine MonoidHom.ext fun v => ?_
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
      exact mk_zpow_eq_one h3 (a := pairOf a y)
        (Subgroup.commutator_mem_commutator ha (Subgroup.mem_top y)))

theorem pairPow_mk (e : ℤ) (x y : G) :
    pairPow h3 e (QuotientGroup.mk' (commutator G) x) (QuotientGroup.mk' (commutator G) y) =
      QuotientGroup.mk' (endpointPower h3 e) (pairOf x y ^ e) := rfl

theorem pairPow_self (e : ℤ) (v : G ⧸ commutator G) : pairPow h3 e v v = 1 := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
  have hxx : pairOf x x = 1 := Subtype.ext (commutatorElement_self x)
  rw [pairPow_mk, hxx, one_zpow, map_one]

end EndpointPower

/-! ### The slice `x ∈ [G, G]` -/

section CommutatorSlice

variable {G : Type*} [Group G] (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) {m : ℕ}
include h3

/-- The value of a word form modulo `D ^ e`, for `x ∈ [G, G]`, on `[G, G] × V ^ m`. -/
@[expose] def sliceValue (W : WordForm m) {q : ℕ} (hq : 2 * q ≤ m) (e : ℤ) (f : Fin q → ℤ)
    (x : commutator G) (v : Fin m → G ⧸ commutator G) : commutator G ⧸ endpointPower h3 e :=
  letI := endpointQuotCommGroup h3 e
  QuotientGroup.mk' (endpointPower h3 e) (x ^ W.n) *
    QuotientGroup.mk' (endpointPower h3 e) (Subgroup.inclusion thirdLayer_le_commutator
      (linTail h3 W.b x v * cubicTail h3 (fun r l s => W.c (r.succ, l.succ, s.succ)) v v v)) *
    ∏ k : Fin q, pairPow h3 e (v ⟨2 * k.val, by omega⟩) (v ⟨2 * k.val + 1, by omega⟩) ^ f k

theorem eval_mem_endpointPower_of_sliceValue {W : WordForm m} {q : ℕ} {hq : 2 * q ≤ m}
    {diag : Fin q → ℤ} (hsmith : IsSmithForm W q hq diag) {e : ℤ} {f : Fin q → ℤ}
    (hf : ∀ k, diag k = e * f k) (x : commutator G) (y : Fin m → G)
    (h : sliceValue h3 W hq e f x (fun i => QuotientGroup.mk' (commutator G) (y i)) = 1) :
    ∃ a ∈ endpointPower h3 e, W.eval h3 (x : G) y = (a : G) := by
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (commutator G ⧸ endpointPower h3 e) := endpointQuotCommGroup h3 e
  refine ⟨_, ?_, eval_of_mem_commutator h3 W x y⟩
  refine (QuotientGroup.eq_one_iff _).mp ?_
  rw [← h]
  change QuotientGroup.mk' (endpointPower h3 e) _ = _
  rw [map_mul, map_mul, pairProd_of_smith h3 hsmith, map_prod]
  refine (mul_right_comm _ _ _).trans ?_
  refine congrArg _ (Finset.prod_congr rfl fun k _ => ?_)
  rw [pairPow_mk, hf k, zpow_mul, map_zpow]

/-- **The slice `x ∈ [G, G]`.** It suffices to count, on `[G, G] × V ^ m`, the zeros of the word
modulo `D ^ e` whose first endpoint pairs `[G, G]` onto `D`. -/
theorem fibreBoundWF_of_commutator_slice [Finite G] {W : WordForm m} {q : ℕ} {hq : 2 * q ≤ m}
    {diag : Fin q → ℤ} (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q) {f : Fin q → ℤ}
    (hf : ∀ k, diag k = diag ⟨0, hq_pos⟩ * f k)
    (hcount : Nat.card (commutator G) * Nat.card (G ⧸ commutator G) ^ m ≤
      Nat.card (commutator G ⧸ endpointPower h3 (diag ⟨0, hq_pos⟩)) *
        Nat.card {p : commutator G × (Fin m → G ⧸ commutator G) //
          Function.Surjective (fun a => bracketAV h3 a (p.2 ⟨0, by omega⟩)) ∧
            sliceValue h3 W hq (diag ⟨0, hq_pos⟩) f p.1 p.2 = 1}) :
    FibreBoundWF G h3 W := by
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  set e : ℤ := diag ⟨0, hq_pos⟩ with he
  let u₀ : Fin m := ⟨0, by omega⟩
  let πV : (Fin m → G) →* (Fin m → G ⧸ commutator G) :=
    (QuotientGroup.mk' (commutator G)).compLeft (Fin m)
  let φ : commutator G × (Fin m → G) →* commutator G × (Fin m → G ⧸ commutator G) :=
    MonoidHom.prodMap (MonoidHom.id _) πV
  have hφ : Function.Surjective φ := by
    rintro ⟨x, v⟩
    choose y hy using fun i => QuotientGroup.mk'_surjective (commutator G) (v i)
    exact ⟨(x, y), Prod.ext rfl (funext hy)⟩
  let P : commutator G × (Fin m → G ⧸ commutator G) → Prop := fun p =>
    Function.Surjective (fun a => bracketAV h3 a (p.2 u₀)) ∧ sliceValue h3 W hq e f p.1 p.2 = 1
  have hup := (density_of_pullback φ hφ P (Nat.card (commutator G ⧸ endpointPower h3 e))).mpr
    (by rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin m),
      Fintype.card_fin]; exact hcount)
  have hA : Nat.card (commutator G) = Nat.card (commutator G ⧸ endpointPower h3 e) *
      Nat.card (endpointPower h3 e) := Subgroup.card_eq_card_quotient_mul_card_subgroup _
  rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin, hA,
    mul_assoc] at hup
  refine fibreBoundWF_of_good_slice h3 hsmith hq_pos
    ((Nat.le_of_mul_le_mul_left hup Nat.card_pos).trans ?_)
  refine Nat.card_le_card_of_injective
    (fun p => ⟨((p.1.1 : G), p.1.2), ?_, eval_mem_endpointPower_of_sliceValue h3 hsmith hf
      p.1.1 p.1.2 p.2.2⟩) ?_
  · intro d
    obtain ⟨a, ha⟩ := p.2.1 d⁻¹
    refine ⟨a, ?_⟩
    have ha' : ⁅(a : G), p.1.2 u₀⁆ = (d : G)⁻¹ := by
      have h' := congrArg Subtype.val ha; exact h'
    refine Subtype.ext ?_
    change ⁅p.1.2 u₀, (a : G)⁆ = (d : G)
    rw [← commutatorElement_inv, ha', inv_inv]
  · rintro ⟨⟨x, y⟩, hp⟩ ⟨⟨x', y'⟩, hp'⟩ h
    have h' := congrArg Subtype.val h
    have h1 : (x : G) = x' := by have h'' := congrArg Prod.fst h'; exact h''
    have h2 : y = y' := by have h'' := congrArg Prod.snd h'; exact h''
    exact Subtype.ext (Prod.ext (Subtype.ext h1) h2)

end CommutatorSlice

end AmitClass3Rank2
