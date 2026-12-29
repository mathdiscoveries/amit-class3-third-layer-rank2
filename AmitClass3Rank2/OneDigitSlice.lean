/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.OneDigitCount

import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Ring

/-!
# The counts of Section 17 for a fixed first letter

Let `X`, `U`, `M` be finite abelian `p`-groups, `L` an abelian group and `E` a finite abelian
group with `D₁ ≤ E` of order `p`. For `l = a * μ u * ω w`, the slice value is
`pw x * β x l * T l l l * c l l`. Here `μ`, `ω`, `pw` are homomorphisms, `β`, `c` are pairings
and `T` is trilinear into `D₁`. Both counts assume `T a a a = 1` and, for all inputs,
`β x (ω w) = c (ω w) l = c l a = 1`. The first also requires `c l (μ u) = 1` for all `l, u`.
In the Smith application `a` carries the first letter `y = v₀`, the map `ω` fills the
second entries `v_{2k+1}` of the Smith pairs, and `μ` fills the remaining letters.

1. `card_slice_all_ge`: for every first letter the equation has density at least
   `1 / (p ^ 6 * [E : D₁])`.
2. `card_slice_onto_ge` gives density at least `1 / (p ^ 2 * |E| * |E ⧸ D₁ E ^ p|)` if for every
   `e : E` some `g : M` satisfies `c a (ω g) ^ p = e ^ p` and `c (μ u) (ω g) = 1` for all `u`.
   In `card_letters_onto_ge`, with `E` a `p`-group, `q > 0` and `f 0 = 1`, surjectivity of the
   first-letter pairing modulo `D₁ E ^ p` supplies these shifts.
3. `card_letters_all_ge`, `card_letters_onto_ge`: the same for the letters `Fin m → V`.
4. `card_letters_density`: counts over the first letter and the two blocks give counts over all
   letters.
-/

public section

namespace AmitClass3Rank2

open Multiplicative

/-! ### 1. `p`-th powers from a surjection modulo `D₁ E ^ p` -/

/-- If `γ : V → E` maps onto `E` modulo `D₁ E ^ p`, where `D₁` has exponent `p`, then every `p`-th
power in `E` is the `p`-th power of a value of `γ`. -/
theorem exists_pow_eq_pow {p : ℕ} {V E : Type*} [CommGroup V] [CommGroup E] [Finite E]
    [Fact p.Prime] (hE : IsPGroup p E) (D₁ : Subgroup E) (hD₁ : ∀ d ∈ D₁, d ^ p = 1) (γ : V →* E)
    (hγ : ∀ e : E, ∃ g, e * (γ g)⁻¹ ∈ D₁ ⊔ (powMonoidHom p : E →* E).range) (e : E) :
    ∃ g, γ g ^ p = e ^ p := by
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hE
  have key : ∀ k : ℕ, ∃ g, ∃ e' : E, e ^ p = γ g ^ p * e' ^ p ^ (k + 1) := fun k => by
    induction k with
    | zero => exact ⟨1, e, by rw [map_one, one_pow, one_mul, zero_add, pow_one]⟩
    | succ k ih =>
      obtain ⟨g, e', h⟩ := ih
      obtain ⟨g', hg'⟩ := hγ e'
      obtain ⟨d, hd, _, ⟨r, rfl⟩, hdr⟩ := Subgroup.mem_sup.mp hg'
      have he' : e' = d * r ^ p * γ g' := by
        rw [← powMonoidHom_apply, hdr, inv_mul_cancel_right]
      have h1 : d ^ p ^ (k + 1) = 1 := by rw [pow_succ', pow_mul, hD₁ d hd, one_pow]
      have h2 : (r ^ p) ^ p ^ (k + 1) = r ^ p ^ (k + 1 + 1) := by rw [← pow_mul, ← pow_succ']
      have h3 : (γ g' ^ p ^ k) ^ p = γ g' ^ p ^ (k + 1) := by rw [← pow_mul, ← pow_succ]
      refine ⟨g * g' ^ p ^ k, r, ?_⟩
      rw [h, he', mul_pow, mul_pow, h1, h2, one_mul, map_mul, map_pow, mul_pow, h3, mul_assoc,
        mul_comm (r ^ p ^ (k + 1 + 1))]
  obtain ⟨g, e', h⟩ := key n
  refine ⟨g, ?_⟩
  rw [h, pow_succ, pow_mul, ← hn, pow_card_eq_one', one_pow, mul_one]

theorem isPGroup_prod {p : ℕ} {A B : Type*} [Group A] [Group B] (hA : IsPGroup p A)
    (hB : IsPGroup p B) : IsPGroup p (A × B) := by
  rintro ⟨a, b⟩
  obtain ⟨k, hk⟩ := hA a
  obtain ⟨n, hn⟩ := hB b
  refine ⟨k + n, Prod.ext ?_ ?_⟩
  · change a ^ p ^ (k + n) = 1
    rw [pow_add, pow_mul, hk, one_pow]
  · change b ^ p ^ (k + n) = 1
    rw [pow_add, mul_comm, pow_mul, hn, one_pow]

/-! ### 2. The slice value along affine letters -/

section Abstract

variable {p : ℕ} [Fact p.Prime] {X L U M E : Type*} [CommGroup X] [CommGroup L] [CommGroup U]
  [CommGroup M] [CommGroup E]

/-- The slice value `pw x * β x l * T l l l * c l l`. -/
@[expose] def slicePoly (D₁ : Subgroup E) (pw : X →* E) (β : X →* L →* E) (c : L →* L →* E)
    (T : L →* L →* L →* D₁) (x : X) (l : L) : E :=
  pw x * β x l * (T l l l : E) * c l l

/-- A group of order `p` embeds into `ZMod p`. -/
theorem exists_injective_hom_zmod {D : Type*} [CommGroup D] [Finite D] (hD : Nat.card D = p) :
    ∃ κ : D →* Multiplicative (ZMod p), Function.Injective κ := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, hk, χ, hχ⟩ := exists_separating_family (p := p) (Q := D) fun x => by
    rw [← hD, pow_card_eq_one']
  have hk1 : k = 1 := Nat.pow_right_injective hp.two_le (by
    change p ^ k = p ^ 1
    rw [← hk, hD, pow_one])
  subst hk1
  refine ⟨χ 0, (injective_iff_map_eq_one (χ 0)).mpr fun x hx => hχ x fun i => ?_⟩
  rw [Subsingleton.elim i 0]
  exact hx

variable [Finite X] [Finite U] [Finite M] [Finite E] (hX : IsPGroup p X) (hU : IsPGroup p U)
  (hM : IsPGroup p M) (D₁ : Subgroup E) (hD₁ : Nat.card D₁ = p) (pw : X →* E) (β : X →* L →* E)
  (c : L →* L →* E) (T : L →* L →* L →* D₁) (a : L) (μ : U →* L) (ω : M →* L)
  (hβ : ∀ x w, β x (ω w) = 1) (hc₁ : ∀ w l, c (ω w) l = 1) (hc₂ : ∀ l u, c l (μ u) = 1)
  (hc₃ : ∀ l, c l a = 1) (hT : T a a a = 1)

include hX hU hM hD₁ hβ hc₁ hc₂ hc₃ hT in
/-- **Every first letter.** For fixed `u` the slice value is a homomorphism in `(x, w)` times a
cubic map into `D₁`, so two cubic equations and the index of `D₁` bound the cost. -/
theorem card_slice_all_ge :
    Nat.card (U × (X × M)) ≤ p ^ 6 * D₁.index * Nat.card {z : U × (X × M) //
      slicePoly D₁ pw β c T z.2.1 (a * μ z.1 * ω z.2.2) = 1} := by
  obtain ⟨κ, hκ⟩ := exists_injective_hom_zmod hD₁
  let Tκ : L →* L →* L →* Multiplicative (ZMod p) :=
    (MonoidHom.compHom (MonoidHom.compHom κ)).comp T
  let h : U → X × M →* E := fun u =>
    pw.comp (MonoidHom.fst X M) * (β.flip (a * μ u)).comp (MonoidHom.fst X M) *
      ((c (a * μ u)).comp ω).comp (MonoidHom.snd X M)
  let l : U × (X × M) → L := fun z => a * μ z.1 * ω z.2.2
  let t : U × (X × M) → D₁ := fun z => T (l z) (l z) (l z)
  have hN : IsPGroup p (X × M) := isPGroup_prod hX hM
  have hval : ∀ z : U × (X × M), slicePoly D₁ pw β c T z.2.1 (a * μ z.1 * ω z.2.2) =
      h z.1 z.2 * (t z : E) := by
    rintro ⟨u, x, w⟩
    change pw x * β x (a * μ u * ω w) * (t (u, (x, w)) : E) * c (a * μ u * ω w) (a * μ u * ω w) =
      pw x * β x (a * μ u) * c (a * μ u) (ω w) * (t (u, (x, w)) : E)
    have h1 : β x (a * μ u * ω w) = β x (a * μ u) := by rw [map_mul (β x), hβ, mul_one]
    have h2 : c (a * μ u * ω w) (a * μ u * ω w) = c (a * μ u) (ω w) := by
      rw [map_mul c (a * μ u), MonoidHom.mul_apply, hc₁, mul_one, map_mul (c (a * μ u)),
        map_mul (c (a * μ u)), hc₃, hc₂, one_mul, one_mul]
    rw [h1, h2]
    ac_rfl
  have hU3 : IsPolyMap p 3 fun u => toAdd (κ (t (u, 1))) := by
    have h0 := IsPolyMap.trilin_affine Tκ a a a μ μ μ
    have h1 : (fun u => toAdd (κ (t (u, 1)))) =
        fun u => toAdd (Tκ (a * μ u) (a * μ u) (a * μ u)) := funext fun u => by
      have h2 : l (u, 1) = a * μ u := by
        change a * μ u * ω 1 = a * μ u
        rw [map_one, mul_one]
      change toAdd (κ (T (l (u, 1)) (l (u, 1)) (l (u, 1)))) = _
      rw [h2]
      rfl
    rw [h1]
    exact h0
  have hN3 : ∀ u, IsPolyMap p 3 fun n => toAdd (κ (t (u, n))) := fun u =>
    IsPolyMap.trilin_affine Tκ (a * μ u) (a * μ u) (a * μ u) (ω.comp (MonoidHom.snd X M))
      (ω.comp (MonoidHom.snd X M)) (ω.comp (MonoidHom.snd X M))
  have h1 : t (1, 1) = 1 := by
    have h2 : l (1, 1) = a := by
      change a * μ 1 * ω 1 = a
      rw [map_one, map_one, mul_one, mul_one]
    change T (l (1, 1)) (l (1, 1)) (l (1, 1)) = 1
    rw [h2, hT]
  refine (card_two_cubic_ge hU hN D₁ κ hκ h t hU3 hN3 h1).trans
    (Nat.mul_le_mul_left _ (le_of_eq ?_))
  exact Nat.card_congr (Equiv.subtypeEquivRight fun z => by rw [hval z])

include hX hU hM hD₁ hβ hc₁ hc₃ hT in
/-- Count solutions modulo `E ^ p` using `card_joint_ge`. Equations of degree at most two test
membership of the slice value in `D₁ E ^ p`. If `D₁ ≰ E ^ p`, one additional equation of degree
at most three tests the remaining coordinate. Then translate `w` by `g ^ p` to fill `E ^ p`,
using `c (μ u) (ω g) = 1` to eliminate the mixed terms. -/
theorem card_slice_onto_ge
    (hshift : ∀ e : E, ∃ g : M, c a (ω g) ^ p = e ^ p ∧ ∀ u, c (μ u) (ω g) = 1) :
    Nat.card (U × (X × M)) ≤
      p ^ 2 * Nat.card E * (D₁ ⊔ (powMonoidHom p : E →* E).range).index *
        Nat.card {z : U × (X × M) //
          slicePoly D₁ pw β c T z.2.1 (a * μ z.1 * ω z.2.2) = 1} := by
  let ξ : U × (X × M) →* X := (MonoidHom.fst X M).comp (MonoidHom.snd U (X × M))
  let ρ : U × (X × M) →* L :=
    μ.comp (MonoidHom.fst U (X × M)) * ω.comp ((MonoidHom.snd X M).comp (MonoidHom.snd U (X × M)))
  let l : U × (X × M) → L := fun z => a * μ z.1 * ω z.2.2
  have hl : ∀ z, l z = a * ρ z := fun z => mul_assoc _ _ _
  have hmain : ∀ χ : E →* Multiplicative (ZMod p),
      IsPolyMap p 2 fun z : U × (X × M) =>
        toAdd (χ (pw z.2.1)) + toAdd (χ (β z.2.1 (l z))) + toAdd (χ (c (l z) (l z))) := fun χ => by
    have h1 : IsPolyMap p 2 fun z : U × (X × M) => toAdd (χ (pw z.2.1)) :=
      (IsPolyMap.hom ((χ.comp pw).comp ξ)).mono (by norm_num)
    have h2 : IsPolyMap p 2 fun z : U × (X × M) => toAdd (χ (β z.2.1 (l z))) := by
      have h0 := IsPolyMap.bilin_affine ((MonoidHom.compHom χ).comp β) 1 a ξ ρ
      have h3 : (fun z : U × (X × M) => toAdd (χ (β z.2.1 (l z)))) = fun z =>
          toAdd ((MonoidHom.compHom χ).comp β (1 * ξ z) (a * ρ z)) := funext fun z => by
        rw [one_mul, hl]
        rfl
      rw [h3]
      exact h0
    have h3 : IsPolyMap p 2 fun z : U × (X × M) => toAdd (χ (c (l z) (l z))) := by
      have h0 := IsPolyMap.bilin_affine ((MonoidHom.compHom χ).comp c) a a ρ ρ
      have h4 : (fun z : U × (X × M) => toAdd (χ (c (l z) (l z)))) = fun z =>
          toAdd ((MonoidHom.compHom χ).comp c (a * ρ z) (a * ρ z)) := funext fun z => by
        rw [hl]
        rfl
      rw [h4]
      exact h0
    exact (h1.add h2).add h3
  have hcube : ∀ χ : E →* Multiplicative (ZMod p),
      IsPolyMap p 3 fun z : U × (X × M) => toAdd (χ (T (l z) (l z) (l z) : E)) := fun χ => by
    have h0 := IsPolyMap.trilin_affine
      ((MonoidHom.compHom (MonoidHom.compHom (χ.comp D₁.subtype))).comp T) a a a ρ ρ ρ
    have h1 : (fun z : U × (X × M) => toAdd (χ (T (l z) (l z) (l z) : E))) = fun z =>
        toAdd ((MonoidHom.compHom (MonoidHom.compHom (χ.comp D₁.subtype))).comp T
          (a * ρ z) (a * ρ z) (a * ρ z)) := funext fun z => by
      rw [hl]
      rfl
    rw [h1]
    exact h0
  have hsplit : ∀ (χ : E →* Multiplicative (ZMod p)) (z : U × (X × M)),
      toAdd (χ (slicePoly D₁ pw β c T z.2.1 (l z))) =
        toAdd (χ (pw z.2.1)) + toAdd (χ (β z.2.1 (l z))) + toAdd (χ (c (l z) (l z))) +
          toAdd (χ (T (l z) (l z) (l z) : E)) := fun χ z => by
    change toAdd (χ (pw z.2.1 * β z.2.1 (l z) * (T (l z) (l z) (l z) : E) * c (l z) (l z))) = _
    rw [map_mul χ, map_mul χ, map_mul χ, toAdd_mul, toAdd_mul, toAdd_mul]
    ring
  have hDp : ∀ d : D₁, d ^ p = 1 := fun d => by rw [← hD₁, pow_card_eq_one']
  refine card_joint_ge (isPGroup_prod hU (isPGroup_prod hX hM)) D₁ hD₁
    (fun z => slicePoly D₁ pw β c T z.2.1 (l z)) ?_ (fun χ hχ => ?_) (fun χ => ?_) fun e => ?_
  · have h2 : l 1 = a := by
      change a * μ 1 * ω 1 = a
      rw [map_one, map_one, mul_one, mul_one]
    change pw 1 * β 1 (l 1) * (T (l 1) (l 1) (l 1) : E) * c (l 1) (l 1) = 1
    rw [h2, hT, hc₃, map_one, map_one, MonoidHom.one_apply, Subgroup.coe_one, mul_one, mul_one,
      mul_one]
  · have h1 : (fun z : U × (X × M) => toAdd (χ (slicePoly D₁ pw β c T z.2.1 (l z)))) = fun z =>
        toAdd (χ (pw z.2.1)) + toAdd (χ (β z.2.1 (l z))) + toAdd (χ (c (l z) (l z))) :=
      funext fun z => by rw [hsplit, hχ _ (T (l z) (l z) (l z)).2, toAdd_one, add_zero]
    rw [h1]
    exact hmain χ
  · have h1 : (fun z : U × (X × M) => toAdd (χ (slicePoly D₁ pw β c T z.2.1 (l z)))) = fun z =>
        toAdd (χ (pw z.2.1)) + toAdd (χ (β z.2.1 (l z))) + toAdd (χ (c (l z) (l z))) +
          toAdd (χ (T (l z) (l z) (l z) : E)) := funext fun z => hsplit χ z
    rw [h1]
    exact ((hmain χ).mono (by norm_num)).add (hcube χ)
  · obtain ⟨g, hg, hg'⟩ := hshift e
    refine ⟨(1, (1, g ^ p)), ?_⟩
    rintro ⟨u, x, w⟩
    have hl' : l ((u, (x, w)) * (1, (1, g ^ p))) = l (u, (x, w)) * ω g ^ p := by
      change a * μ (u * 1) * ω (w * g ^ p) = a * μ u * ω w * ω g ^ p
      rw [mul_one, map_mul ω, map_pow, mul_assoc (a * μ u)]
    change pw (x * 1) * β (x * 1) (l ((u, (x, w)) * (1, (1, g ^ p)))) *
      (T (l ((u, (x, w)) * (1, (1, g ^ p)))) (l ((u, (x, w)) * (1, (1, g ^ p))))
        (l ((u, (x, w)) * (1, (1, g ^ p)))) : E) *
      c (l ((u, (x, w)) * (1, (1, g ^ p)))) (l ((u, (x, w)) * (1, (1, g ^ p)))) =
      pw x * β x (l (u, (x, w))) * (T (l (u, (x, w))) (l (u, (x, w))) (l (u, (x, w))) : E) *
        c (l (u, (x, w))) (l (u, (x, w))) * e ^ p
    rw [hl', mul_one]
    generalize hlz : l (u, (x, w)) = z
    have h1 : β x (z * ω g ^ p) = β x z := by
      rw [map_mul (β x), map_pow, hβ, one_pow, mul_one]
    have h2 : T (z * ω g ^ p) (z * ω g ^ p) (z * ω g ^ p) = T z z z := by
      rw [map_mul T, map_pow T, MonoidHom.mul_apply, MonoidHom.mul_apply, MonoidHom.pow_apply,
        MonoidHom.pow_apply, hDp, mul_one, map_mul (T z), map_pow (T z), MonoidHom.mul_apply,
        MonoidHom.pow_apply, hDp, mul_one, map_mul (T z z), map_pow (T z z), hDp, mul_one]
    have h3 : c z (ω g) = c a (ω g) := by
      rw [← hlz]
      change c (a * μ u * ω w) (ω g) = c a (ω g)
      rw [map_mul c, map_mul c, MonoidHom.mul_apply, MonoidHom.mul_apply, hg', hc₁, mul_one,
        mul_one]
    have h4 : c (z * ω g ^ p) (z * ω g ^ p) = c z z * e ^ p := by
      rw [map_mul c, map_pow c, MonoidHom.mul_apply, MonoidHom.pow_apply, hc₁, one_pow, mul_one,
        map_mul (c z), map_pow (c z), h3, hg]
    rw [h1, h2, h4, mul_assoc _ (c z z) (e ^ p)]

end Abstract

/-! ### 3. The letters of a word -/

section Letters

variable {V : Type*} [CommGroup V] {m : ℕ}

/-- Keep the letters selected by `s` and replace the others by `1`. -/
@[expose] def maskHom (V : Type*) [CommGroup V] (s : Fin m → Prop) [DecidablePred s] :
    (Fin m → V) →* (Fin m → V) :=
  MonoidHom.mk' (fun v i => if s i then v i else 1) fun v v' => funext fun i => by
    change (if s i then v i * v' i else 1) = (if s i then v i else 1) * (if s i then v' i else 1)
    split_ifs
    · rfl
    · rw [mul_one]

theorem maskHom_apply (s : Fin m → Prop) [DecidablePred s] (v : Fin m → V) (i : Fin m) :
    maskHom V s v i = if s i then v i else 1 := rfl

/-- The tuple with first letter `y` and all other letters trivial. -/
@[expose] def firstLetter (m : ℕ) : V →* (Fin m → V) :=
  MonoidHom.mk' (fun y i => if i.val = 0 then y else 1) fun y y' => funext fun i => by
    change (if i.val = 0 then y * y' else 1) =
      (if i.val = 0 then y else 1) * (if i.val = 0 then y' else 1)
    split_ifs
    · rfl
    · rw [mul_one]

theorem firstLetter_apply (y : V) (i : Fin m) :
    firstLetter m y i = if i.val = 0 then y else 1 := rfl

/-- The second entries `v_{2k+1}` of the `q` Smith pairs. -/
@[expose] def IsSecond (q : ℕ) (i : Fin m) : Prop := i.val % 2 = 1 ∧ i.val < 2 * q

instance (q : ℕ) : DecidablePred (IsSecond (m := m) q) := fun i =>
  inferInstanceAs (Decidable (i.val % 2 = 1 ∧ i.val < 2 * q))

/-- The letters other than the first one and the second entries of the Smith pairs. -/
@[expose] def IsOther (q : ℕ) (i : Fin m) : Prop := i.val ≠ 0 ∧ ¬ IsSecond q i

instance (q : ℕ) : DecidablePred (IsOther (m := m) q) := fun i =>
  inferInstanceAs (Decidable (i.val ≠ 0 ∧ ¬ IsSecond q i))

/-- The letters with first letter `y`, second entries from `w` and the others from `u`. -/
theorem letters_apply (q : ℕ) (y : V) (u w : Fin m → V) (i : Fin m) :
    (firstLetter m y * maskHom V (IsOther q) u * maskHom V (IsSecond q) w) i =
      if i.val = 0 then y else if IsSecond q i then w i else u i := by
  rw [Pi.mul_apply, Pi.mul_apply, firstLetter_apply, maskHom_apply, maskHom_apply]
  by_cases h0 : i.val = 0
  · have h1 : ¬ IsSecond q i := fun h => by have := h.1; omega
    have h2 : ¬ IsOther q i := fun h => h.1 h0
    rw [ite_eq_left h0, ite_eq_left h0, ite_eq_right h1, ite_eq_right h2, mul_one, mul_one]
  · by_cases h1 : IsSecond q i
    · have h2 : ¬ IsOther q i := fun h => h.2 h1
      rw [ite_eq_right h0, ite_eq_right h0, ite_eq_left h1, ite_eq_left h1, ite_eq_right h2,
        one_mul, one_mul]
    · have h2 : IsOther q i := ⟨h0, h1⟩
      rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right h1, ite_eq_right h1, ite_eq_left h2,
        one_mul, mul_one]

variable {X E : Type*} [CommGroup X] [CommGroup E]

/-- The pairing `(x, v) ↦ ∏ i, β x (v i) ^ b i`. -/
@[expose] def linPart (β : X →* V →* E) (b : Fin m → ℤ) : X →* (Fin m → V) →* E :=
  MonoidHom.mk' (fun x => MonoidHom.mk' (fun v => ∏ i, β x (v i) ^ b i) fun v v' => by
      simp only [Pi.mul_apply, map_mul, mul_zpow, Finset.prod_mul_distrib]) fun x x' =>
    MonoidHom.ext fun v => by
      change ∏ i, β (x * x') (v i) ^ b i = (∏ i, β x (v i) ^ b i) * ∏ i, β x' (v i) ^ b i
      simp only [map_mul, MonoidHom.mul_apply, mul_zpow, Finset.prod_mul_distrib]

/-- The pairing `(v, v') ↦ ∏ k, c (v (2k)) (v' (2k+1)) ^ f k` of the Smith pairs. -/
@[expose] def pairPart {q : ℕ} (hq : 2 * q ≤ m) (c : V →* V →* E) (f : Fin q → ℤ) :
    (Fin m → V) →* (Fin m → V) →* E :=
  MonoidHom.mk' (fun v => MonoidHom.mk'
      (fun v' => ∏ k : Fin q, c (v ⟨2 * k.val, by omega⟩) (v' ⟨2 * k.val + 1, by omega⟩) ^ f k)
      fun v' v'' => by
        simp only [Pi.mul_apply, map_mul, mul_zpow, Finset.prod_mul_distrib]) fun u u' =>
    MonoidHom.ext fun v => by
      change ∏ k : Fin q, c ((u * u') ⟨2 * k.val, by omega⟩) (v ⟨2 * k.val + 1, by omega⟩) ^ f k =
        (∏ k : Fin q, c (u ⟨2 * k.val, by omega⟩) (v ⟨2 * k.val + 1, by omega⟩) ^ f k) *
          ∏ k : Fin q, c (u' ⟨2 * k.val, by omega⟩) (v ⟨2 * k.val + 1, by omega⟩) ^ f k
      simp only [Pi.mul_apply, map_mul, MonoidHom.mul_apply, mul_zpow, Finset.prod_mul_distrib]

variable {q : ℕ} (hq : 2 * q ≤ m) (β : X →* V →* E) (c : V →* V →* E) (b : Fin m → ℤ)
  (f : Fin q → ℤ)

/-- The linear part does not see the second entries of the Smith pairs. -/
theorem linPart_second (hb : ∀ i, IsSecond q i → b i = 0) (x : X) (w : Fin m → V) :
    linPart β b x (maskHom V (IsSecond q) w) = 1 := by
  change ∏ i, β x (maskHom V (IsSecond q) w i) ^ b i = 1
  refine Finset.prod_eq_one fun i _ => ?_
  by_cases hi : IsSecond q i
  · rw [hb i hi, zpow_zero]
  · rw [maskHom_apply, ite_eq_right hi, map_one, one_zpow]

theorem pairPart_second_left (w l : Fin m → V) :
    pairPart hq c f (maskHom V (IsSecond q) w) l = 1 := by
  change ∏ k : Fin q, c (maskHom V (IsSecond q) w ⟨2 * k.val, by omega⟩)
    (l ⟨2 * k.val + 1, by omega⟩) ^ f k = 1
  refine Finset.prod_eq_one fun k _ => ?_
  have hi : ¬ IsSecond q (⟨2 * k.val, by omega⟩ : Fin m) := fun h => by
    have h1 : 2 * k.val % 2 = 1 := h.1
    omega
  rw [maskHom_apply, ite_eq_right hi, map_one, MonoidHom.one_apply, one_zpow]

theorem pairPart_other_right (l u : Fin m → V) :
    pairPart hq c f l (maskHom V (IsOther q) u) = 1 := by
  change ∏ k : Fin q, c (l ⟨2 * k.val, by omega⟩)
    (maskHom V (IsOther q) u ⟨2 * k.val + 1, by omega⟩) ^ f k = 1
  refine Finset.prod_eq_one fun k _ => ?_
  have hi : ¬ IsOther q (⟨2 * k.val + 1, by omega⟩ : Fin m) := fun h =>
    h.2 ⟨by change (2 * k.val + 1) % 2 = 1; omega, by change 2 * k.val + 1 < 2 * q; omega⟩
  rw [maskHom_apply, ite_eq_right hi, map_one, one_zpow]

theorem pairPart_first_right (l : Fin m → V) (y : V) :
    pairPart hq c f l (firstLetter m y) = 1 := by
  change ∏ k : Fin q, c (l ⟨2 * k.val, by omega⟩)
    (firstLetter m y ⟨2 * k.val + 1, by omega⟩) ^ f k = 1
  refine Finset.prod_eq_one fun k _ => ?_
  have hi : ¬ (⟨2 * k.val + 1, by omega⟩ : Fin m).val = 0 := Nat.succ_ne_zero _
  rw [firstLetter_apply, ite_eq_right hi, map_one, one_zpow]

/-- Pairing with a tuple supported on the second letter only sees the first letter. -/
theorem pairPart_single (hq0 : 0 < q) (hf : f ⟨0, hq0⟩ = 1) (l : Fin m → V) (g : V) :
    pairPart hq c f l (maskHom V (IsSecond q) fun i => if i.val = 1 then g else 1) =
      c (l ⟨0, by omega⟩) g := by
  change ∏ k : Fin q, c (l ⟨2 * k.val, by omega⟩)
    (maskHom V (IsSecond q) (fun i => if i.val = 1 then g else 1)
      ⟨2 * k.val + 1, by omega⟩) ^ f k = _
  rw [Finset.prod_eq_single (⟨0, hq0⟩ : Fin q)]
  · have h1 : IsSecond q (⟨2 * 0 + 1, by omega⟩ : Fin m) :=
      ⟨by change (2 * 0 + 1) % 2 = 1; omega, by change 2 * 0 + 1 < 2 * q; omega⟩
    have h2 : maskHom V (IsSecond q) (fun i : Fin m => if i.val = 1 then g else 1)
        ⟨2 * 0 + 1, by omega⟩ = g := by
      rw [maskHom_apply, ite_eq_left h1]
      exact ite_eq_left rfl
    rw [hf, zpow_one]
    exact congrArg (c (l ⟨0, by omega⟩)) h2
  · intro k _ hk
    have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
    have h2 : maskHom V (IsSecond q) (fun i : Fin m => if i.val = 1 then g else 1)
        ⟨2 * k.val + 1, by omega⟩ = 1 := by
      have h3 : ¬ (⟨2 * k.val + 1, by omega⟩ : Fin m).val = 1 := fun h => by
        have h4 : 2 * k.val + 1 = 1 := h
        omega
      rw [maskHom_apply, ite_eq_right h3, ite_self]
    rw [h2, map_one, one_zpow]
  · exact fun h => absurd (Finset.mem_univ _) h

variable {p : ℕ} [Fact p.Prime] [Finite X] [Finite V] [Finite E] (hX : IsPGroup p X)
  (hV : IsPGroup p V) (D₁ : Subgroup E) (hD₁ : Nat.card D₁ = p) (pw : X →* E)
  (T : (Fin m → V) →* (Fin m → V) →* (Fin m → V) →* D₁)
  (hT : ∀ y, T (firstLetter m y) (firstLetter m y) (firstLetter m y) = 1)
  (hb : ∀ i, IsSecond q i → b i = 0)

theorem isPGroup_tuple (hV : IsPGroup p V) : IsPGroup p (Fin m → V) := by
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hV
  refine IsPGroup.of_card (n := n * m) ?_
  rw [Nat.card_fun, hn, Nat.card_eq_fintype_card, Fintype.card_fin, pow_mul]

include hX hV hD₁ hT hb in
/-- The count of `card_slice_all_ge` for the letters `Fin m → V` with a fixed first letter. -/
theorem card_letters_all_ge (y : V) :
    Nat.card ((Fin m → V) × (X × (Fin m → V))) ≤
      p ^ 6 * D₁.index * Nat.card {z : (Fin m → V) × (X × (Fin m → V)) //
        slicePoly D₁ pw (linPart β b) (pairPart hq c f) T z.2.1
          (firstLetter m y * maskHom V (IsOther q) z.1 * maskHom V (IsSecond q) z.2.2) = 1} :=
  card_slice_all_ge hX (isPGroup_tuple hV) (isPGroup_tuple hV) D₁ hD₁ pw (linPart β b)
    (pairPart hq c f) T (firstLetter m y) (maskHom V (IsOther q)) (maskHom V (IsSecond q))
    (linPart_second β b hb) (pairPart_second_left hq c f) (pairPart_other_right hq c f)
    (fun l => pairPart_first_right hq c f l y) (hT y)

include hX hV hD₁ hT hb in
/-- The count of `card_slice_onto_ge` for the letters `Fin m → V`, for a first letter `y` such that
`g ↦ c y g` maps onto `E ⧸ D₁ E ^ p`. -/
theorem card_letters_onto_ge (hE : IsPGroup p E) (hq0 : 0 < q) (hf : f ⟨0, hq0⟩ = 1) (y : V)
    (hy : ∀ e : E, ∃ g, e * (c y g)⁻¹ ∈ D₁ ⊔ (powMonoidHom p : E →* E).range) :
    Nat.card ((Fin m → V) × (X × (Fin m → V))) ≤
      p ^ 2 * Nat.card E * (D₁ ⊔ (powMonoidHom p : E →* E).range).index *
        Nat.card {z : (Fin m → V) × (X × (Fin m → V)) //
          slicePoly D₁ pw (linPart β b) (pairPart hq c f) T z.2.1
            (firstLetter m y * maskHom V (IsOther q) z.1 * maskHom V (IsSecond q) z.2.2) = 1} := by
  refine card_slice_onto_ge hX (isPGroup_tuple hV) (isPGroup_tuple hV) D₁ hD₁ pw (linPart β b)
    (pairPart hq c f) T (firstLetter m y) (maskHom V (IsOther q)) (maskHom V (IsSecond q))
    (linPart_second β b hb) (pairPart_second_left hq c f)
    (fun l => pairPart_first_right hq c f l y) (hT y) fun e => ?_
  obtain ⟨g, hg⟩ := exists_pow_eq_pow hE D₁ (fun d hd => by
    have h1 : (⟨d, hd⟩ : D₁) ^ p = 1 := by rw [← hD₁, pow_card_eq_one']
    exact congrArg Subtype.val h1) (c y) hy e
  refine ⟨fun i => if i.val = 1 then g else 1, ?_, fun u => ?_⟩
  · rw [pairPart_single hq c f hq0 hf, ← hg]
    exact congrArg (fun v => c v g ^ p) ((firstLetter_apply y _).trans (ite_eq_left rfl))
  · rw [pairPart_single hq c f hq0 hf]
    have h1 : maskHom V (IsOther q) u ⟨0, by omega⟩ = 1 := by
      rw [maskHom_apply]
      exact ite_eq_right fun h => h.1 rfl
    rw [h1, map_one, MonoidHom.one_apply]

/-- **All letters at once.** A count over the first letter, the block `u`, the group `X` and the
block `w` gives the same count over `X` and all letters. -/
theorem card_letters_density (hm : 0 < m) (good : V → Prop) (P : X → (Fin m → V) → Prop) (C : ℕ)
    (h : Nat.card (V × ((Fin m → V) × (X × (Fin m → V)))) ≤
      C * Nat.card {t : V × ((Fin m → V) × (X × (Fin m → V))) // good t.1 ∧
        P t.2.2.1 (firstLetter m t.1 * maskHom V (IsOther q) t.2.1 *
          maskHom V (IsSecond q) t.2.2.2)}) :
    Nat.card (X × (Fin m → V)) ≤
      C * Nat.card {t : X × (Fin m → V) // good (t.2 ⟨0, hm⟩) ∧ P t.1 t.2} := by
  let ξ : V × ((Fin m → V) × (X × (Fin m → V))) →* X × (Fin m → V) :=
    (MonoidHom.snd _ _).comp (MonoidHom.snd _ _)
  let Φ : V × ((Fin m → V) × (X × (Fin m → V))) →* X × (Fin m → V) :=
    MonoidHom.prod ((MonoidHom.fst _ _).comp ξ)
      ((firstLetter m).comp (MonoidHom.fst _ _) *
        (maskHom V (IsOther q)).comp ((MonoidHom.fst _ _).comp (MonoidHom.snd _ _)) *
        (maskHom V (IsSecond q)).comp ((MonoidHom.snd _ _).comp ξ))
  have hΦ : Function.Surjective Φ := by
    rintro ⟨x, v⟩
    refine ⟨(v ⟨0, hm⟩, (v, (x, v))), Prod.ext rfl (funext fun i => ?_)⟩
    refine (letters_apply q (v ⟨0, hm⟩) v v i).trans ?_
    by_cases h0 : i.val = 0
    · rw [ite_eq_left h0]
      exact congrArg v (Fin.ext h0.symm)
    · rw [ite_eq_right h0, ite_self]
  refine (density_of_pullback Φ hΦ (fun t => good (t.2 ⟨0, hm⟩) ∧ P t.1 t.2) C).mp
    (h.trans (Nat.mul_le_mul_left _ (le_of_eq ?_)))
  refine Nat.card_congr (Equiv.subtypeEquivRight fun t => ?_)
  have h0 : (Φ t).2 ⟨0, hm⟩ = t.1 :=
    (letters_apply q t.1 t.2.1 t.2.2.2 ⟨0, hm⟩).trans (ite_eq_left rfl)
  change _ ↔ good ((Φ t).2 ⟨0, hm⟩) ∧ _
  rw [h0]
  rfl

end Letters

/-- A uniform count over the good first letters. -/
theorem card_le_of_good {S T : Type*} [Finite S] [Finite T] (good : S → Prop)
    (Q : S → T → Prop) (C₁ C₂ : ℕ) (hgood : Nat.card S ≤ C₁ * Nat.card {y : S // good y})
    (h : ∀ y, good y → Nat.card T ≤ C₂ * Nat.card {z : T // Q y z}) :
    Nat.card (S × T) ≤ C₁ * C₂ * Nat.card {t : S × T // good t.1 ∧ Q t.1 t.2} := by
  have h1 := card_le_mul_card_of_fiberwise (fun (y : {y : S // good y}) (z : T) => Q y.1 z) C₂
    fun y => h y.1 y.2
  have h2 : Nat.card {z : {y : S // good y} × T // Q z.1.1 z.2} ≤
      Nat.card {t : S × T // good t.1 ∧ Q t.1 t.2} := by
    refine Nat.card_le_card_of_injective (fun z => ⟨(z.1.1.1, z.1.2), z.1.1.2, z.2⟩)
      fun z z' hzz => ?_
    have h' := congrArg Subtype.val hzz
    exact Subtype.ext (Prod.ext (Subtype.ext (by have h2 := congrArg Prod.fst h'; exact h2))
      (by have h2 := congrArg Prod.snd h'; exact h2))
  calc Nat.card (S × T) = Nat.card S * Nat.card T := Nat.card_prod _ _
    _ ≤ C₁ * Nat.card {y : S // good y} * Nat.card T := Nat.mul_le_mul_right _ hgood
    _ = C₁ * Nat.card ({y : S // good y} × T) := by rw [Nat.card_prod, mul_assoc]
    _ ≤ C₁ * (C₂ * Nat.card {t : S × T // good t.1 ∧ Q t.1 t.2}) :=
      Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul_left _ h2))
    _ = _ := (mul_assoc _ _ _).symm

end AmitClass3Rank2
