/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.HomDensity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting zeros of alternating pairings with row terms

Abstract counts used for the cyclic-image case of Section 16. All groups are finite and abelian.

1. `card_le_mul_card_of_fiberwise`: a density bound can be checked on the fibres of a product.
2. `card_le_mul_card_of_fiberwise_hom`: an equation which becomes a homomorphism after an injective
   substitution, for each value of some of the variables, has density at least `1 / |E|`, where `E`
   contains all the values.
3. `card_zeros_pairs_ge`: this applies to a product of alternating pairings `c (z, z') ^ f` times
   arbitrary powers of two fixed homomorphisms of the variables, after a triangular substitution
   and a change of basis of determinant one in each pair.
-/

public section

namespace AmitClass3Rank2

/-! ### Fibrewise counts -/

theorem card_le_mul_card_of_fiberwise {S T : Type*} [Finite S] [Finite T] (Q : S → T → Prop)
    (c : ℕ) (h : ∀ s, Nat.card T ≤ c * Nat.card {t : T // Q s t}) :
    Nat.card (S × T) ≤ c * Nat.card {p : S × T // Q p.1 p.2} := by
  classical
  have := Fintype.ofFinite S
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype Q), Nat.card_sigma, Finset.mul_sum,
    Nat.card_prod, Nat.card_eq_fintype_card (α := S), ← Finset.card_univ, ← smul_eq_mul]
  exact Finset.card_nsmul_le_sum _ _ _ fun s _ => h s

theorem card_le_mul_card_ker {Y A : Type*} [Group Y] [Finite Y] [CommGroup A] [Finite A]
    (E : Subgroup A) (H : Y →* A) (hE : ∀ y, H y ∈ E) :
    Nat.card Y ≤ Nat.card E * Nat.card {y : Y // H y = 1} := by
  have hker : Nat.card {y : Y // H y = 1} = Nat.card H.ker :=
    Nat.card_congr (Equiv.subtypeEquivRight fun y => MonoidHom.mem_ker.symm)
  have hrange : Nat.card H.range ≤ Nat.card E :=
    Subgroup.card_le_of_le (by rintro _ ⟨y, rfl⟩; exact hE y)
  rw [hker, ← Subgroup.card_ker_mul_card_range H, mul_comm]
  exact Nat.mul_le_mul_right _ hrange

theorem card_le_mul_card_of_fiberwise_hom {Q Z Y A : Type*} [Finite Q] [Finite Z] [Group Y]
    [Finite Y] [CommGroup A] [Finite A] (E : Subgroup A) (val : Q → A) (Ψ : Z × Y → Q)
    (hΨ : Function.Injective Ψ) (H : Z → Y →* A) (hval : ∀ z y, val (Ψ (z, y)) = H z y)
    (hE : ∀ z y, H z y ∈ E) :
    Nat.card (Z × Y) ≤ Nat.card E * Nat.card {q : Q // val q = 1} := by
  refine (card_le_mul_card_of_fiberwise (fun z y => H z y = 1) _ fun z =>
    card_le_mul_card_ker E (H z) (hE z)).trans (Nat.mul_le_mul_left _ ?_)
  refine Nat.card_le_card_of_injective
    (fun p => ⟨Ψ p.1, (hval p.1.1 p.1.2).trans p.2⟩) fun p p' h => ?_
  have h' := congrArg Subtype.val h
  exact Subtype.ext (hΨ h')

/-- Summing over a distinguished coordinate. If for each good `y` the equation with coordinate
`u₀` replaced by `y` has density at least `1 / c`, and at least `1 / p` of all `y` are good, then
the solutions with good coordinate `u₀` have density at least `1 / (p * c)`. -/
theorem card_le_mul_card_of_good_coordinate {X V J : Type*} [Finite X] [Finite V] [Nonempty V]
    [Finite J] [DecidableEq J] (u₀ : J) (good : V → Prop) (Q : X → (J → V) → Prop) (p c : ℕ)
    (hgood : Nat.card V ≤ p * Nat.card {y : V // good y})
    (h : ∀ y, good y → Nat.card (X × (J → V)) ≤
      c * Nat.card {t : X × (J → V) // Q t.1 (Function.update t.2 u₀ y)}) :
    Nat.card (X × (J → V)) ≤
      p * c * Nat.card {t : X × (J → V) // good (t.2 u₀) ∧ Q t.1 t.2} := by
  classical
  have h1 := card_le_mul_card_of_fiberwise (S := {y : V // good y})
    (fun y (t : X × (J → V)) => Q t.1 (Function.update t.2 u₀ y)) c fun y => h y y.2
  have h2 : Nat.card {s : {y : V // good y} × (X × (J → V)) //
        Q s.2.1 (Function.update s.2.2 u₀ s.1)} ≤
      Nat.card (V × {t : X × (J → V) // good (t.2 u₀) ∧ Q t.1 t.2}) := by
    refine Nat.card_le_card_of_injective
      (fun s => (s.1.2.2 u₀, ⟨(s.1.2.1, Function.update s.1.2.2 u₀ s.1.1), ?_, s.2⟩)) ?_
    · change good (Function.update s.1.2.2 u₀ (s.1.1 : V) u₀)
      rw [Function.update_self]
      exact s.1.1.2
    · rintro ⟨⟨⟨y, hy⟩, x, v⟩, hs⟩ ⟨⟨⟨y', hy'⟩, x', v'⟩, hs'⟩ hss
      have e1 : v u₀ = v' u₀ := by have h' := congrArg Prod.fst hss; exact h'
      have e2 : (x, Function.update v u₀ y) = (x', Function.update v' u₀ y') := by
        have h' := congrArg (fun a => a.2.1) hss; exact h'
      have e3 : x = x' := by have h' := congrArg Prod.fst e2; exact h'
      have e4 : Function.update v u₀ y = Function.update v' u₀ y' := by
        have h' := congrArg Prod.snd e2; exact h'
      have e5 : y = y' := by
        have h' := congrFun e4 u₀
        rwa [Function.update_self, Function.update_self] at h'
      have e6 : v = v' := by
        funext j
        by_cases hj : j = u₀
        · rw [hj, e1]
        · have h' := congrFun e4 j
          rwa [Function.update_of_ne hj, Function.update_of_ne hj] at h'
      subst e3 e5 e6
      rfl
  rw [Nat.card_prod] at h1 h2
  refine Nat.le_of_mul_le_mul_left (c := Nat.card V) ?_ Nat.card_pos
  calc Nat.card V * Nat.card (X × (J → V))
      ≤ p * Nat.card {y : V // good y} * Nat.card (X × (J → V)) := Nat.mul_le_mul_right _ hgood
    _ = p * (Nat.card {y : V // good y} * Nat.card (X × (J → V))) := mul_assoc _ _ _
    _ ≤ p * (c * (Nat.card V * Nat.card {t : X × (J → V) // good (t.2 u₀) ∧ Q t.1 t.2})) :=
        Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul_left _ h2))
    _ = _ := by ring

/-! ### Alternating pairings and changes of basis of determinant one -/

section Pairing

variable {U A : Type*} [CommGroup U] [CommGroup A]

theorem pairing_swap (c : U →* U →* A) (hcc : ∀ u, c u u = 1) (u v : U) :
    c v u = (c u v)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  have h : c (u * v) (u * v) = c u u * c u v * (c v u * c v v) := by
    rw [map_mul c, MonoidHom.mul_apply, map_mul (c u), map_mul (c v)]
  rwa [hcc, hcc, hcc, one_mul, mul_one, eq_comm] at h

private theorem pairing_sl2 (c : U →* U →* A) (hcc : ∀ u, c u u = 1) (w w' : U) {a b a' b' : ℤ}
    (hdet : a * b' - b * a' = 1) :
    c (w ^ a * w' ^ b) (w ^ a' * w' ^ b') = c w w' := by
  have h1 : c w (w ^ a' * w' ^ b') = c w w' ^ b' := by
    rw [map_mul, map_zpow, map_zpow, hcc, one_zpow, one_mul]
  have h2 : c w' (w ^ a' * w' ^ b') = c w w' ^ (-a') := by
    rw [map_mul, map_zpow, map_zpow, hcc, one_zpow, mul_one, pairing_swap c hcc w w', inv_zpow,
      zpow_neg]
  rw [map_mul c, MonoidHom.mul_apply, map_zpow c, map_zpow c, MonoidHom.zpow_apply,
    MonoidHom.zpow_apply, h1, h2, ← zpow_mul, ← zpow_mul, ← zpow_add,
    show b' * a + -a' * b = 1 by linarith, zpow_one]

private theorem row_sl2 (g : U →* A) (w w' : U) (a b a' b' α β : ℤ) (h0 : α * a + β * a' = 0) :
    g (w ^ a * w' ^ b) ^ α * g (w ^ a' * w' ^ b') ^ β = g w' ^ (α * b + β * b') := by
  rw [map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_zpow, mul_zpow, mul_zpow, ← zpow_mul,
    ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_mul_mul_comm, ← zpow_add, ← zpow_add,
    show a * α + a' * β = 0 by linarith, zpow_zero, one_mul]
  exact congrArg _ (by ring)

private theorem sl2_inverse (w w' : U) {a b a' b' : ℤ} (hdet : a * b' - b * a' = 1) :
    w = (w ^ a * w' ^ b) ^ b' * (w ^ a' * w' ^ b') ^ (-b) ∧
      w' = (w ^ a * w' ^ b) ^ (-a') * (w ^ a' * w' ^ b') ^ a := by
  constructor
  · rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_mul_mul_comm,
      ← zpow_add, ← zpow_add, show a * b' + a' * -b = 1 by linarith,
      show b * b' + b' * -b = 0 by ring, zpow_one, zpow_zero, mul_one]
  · rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_mul_mul_comm,
      ← zpow_add, ← zpow_add, show a * -a' + a' * a = 0 by ring,
      show b * -a' + b' * a = 1 by linarith, zpow_one, zpow_zero, one_mul]

/-- For integers `α, β` there is an integer matrix of determinant one whose first column is
orthogonal to `(α, β)`. -/
private theorem exists_sl2_clear (α β : ℤ) :
    ∃ a b a' b' : ℤ, a * b' - b * a' = 1 ∧ α * a + β * a' = 0 := by
  by_cases h0 : α = 0 ∧ β = 0
  · exact ⟨1, 0, 0, 1, by ring, by rw [h0.1, h0.2]; ring⟩
  · have hg : (Int.gcd α β : ℤ) ≠ 0 := fun hg =>
      h0 (Int.gcd_eq_zero_iff.mp (Int.natCast_eq_zero.mp hg))
    have hα : (Int.gcd α β : ℤ) * (α / Int.gcd α β) = α :=
      Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
    have hβ : (Int.gcd α β : ℤ) * (β / Int.gcd α β) = β :=
      Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)
    have hbez := Int.gcd_eq_gcd_ab α β
    refine ⟨-(β / Int.gcd α β), -(Int.gcdA α β), α / Int.gcd α β, -(Int.gcdB α β), ?_, ?_⟩
    · exact mul_left_cancel₀ hg (by
        linear_combination (Int.gcdA α β) * hα + (Int.gcdB α β) * hβ - hbez)
    · exact mul_left_cancel₀ hg (by linear_combination β * hα - α * hβ)

/-! ### The count for a product of pairings with row terms -/

private theorem pairs_aux_add {A : Type*} [AddCommGroup A] (r x g pb pq pa pn : A) :
    r + (x + -pb + (g + -pq)) + (pa + pb + (pq + pn)) = r + (x + g) + (pa + pn) := by abel

private theorem pairs_aux {A : Type*} [CommGroup A] (r x g pb pq pa pn : A) :
    r * (x * pb⁻¹ * (g * pq⁻¹)) * (pa * pb * (pq * pn)) = r * (x * g) * (pa * pn) :=
  pairs_aux_add (A := Additive A) r x g pb pq pa pn

/-- Let `c` be an alternating pairing and `c₁, g` homomorphisms on `U`. The equation
`h ρ * c₁ z₀ * g z₀ ^ γ * ∏ₖ c (zₖ, zₖ') ^ fₖ * (powers of c₁ and g at zₖ, zₖ') = 1` has density at
least `1 / |E|` if `E` contains all the values. -/
theorem card_zeros_pairs_ge {R U A K : Type*} [CommGroup R] [CommGroup U] [CommGroup A]
    [Finite R] [Finite U] [Finite A] [Fintype K] (E : Subgroup A) (h : R →* A) (c₁ g : U →* A)
    (c : U →* U →* A) (hcc : ∀ u, c u u = 1) (hhE : ∀ r, h r ∈ E) (hc₁E : ∀ u, c₁ u ∈ E)
    (hgE : ∀ u, g u ∈ E) (hcE : ∀ u v, c u v ∈ E) (γ : ℤ) (f a b α β : K → ℤ) :
    Nat.card (R × U × (K → U × U)) ≤ Nat.card E * Nat.card {q : R × U × (K → U × U) //
      h q.1 * (c₁ q.2.1 * g q.2.1 ^ γ) * ∏ k, (c (q.2.2 k).1 (q.2.2 k).2 ^ f k *
        (c₁ (q.2.2 k).1 ^ a k * c₁ (q.2.2 k).2 ^ b k) *
          (g (q.2.2 k).1 ^ α k * g (q.2.2 k).2 ^ β k)) = 1} := by
  classical
  choose s t s' t' hdet hrow using fun k => exists_sl2_clear (α k - a k * γ) (β k - b k * γ)
  let P : (K → U) → (K → U) → K → U := fun w w' k => w k ^ s k * w' k ^ t k
  let P' : (K → U) → (K → U) → K → U := fun w w' k => w k ^ s' k * w' k ^ t' k
  let Ψ : (K → U) × (R × U × (K → U)) → R × U × (K → U × U) := fun q =>
    (q.2.1, q.2.2.1 * (∏ k, P q.1 q.2.2.2 k ^ a k * P' q.1 q.2.2.2 k ^ b k)⁻¹,
      fun k => (P q.1 q.2.2.2 k, P' q.1 q.2.2.2 k))
  let N : K → ℤ := fun k => (α k - a k * γ) * t k + (β k - b k * γ) * t' k
  let H : (K → U) → R × U × (K → U) →* A := fun w =>
    MonoidHom.mk' (fun y => h y.1 * (c₁ y.2.1 * g y.2.1 ^ γ) *
      ∏ k, (c (w k) (y.2.2 k) ^ f k * g (y.2.2 k) ^ N k)) (fun y y' => by
        simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, map_mul, mul_zpow,
          Finset.prod_mul_distrib]
        ac_rfl)
  have hΨ : Function.Injective Ψ := by
    rintro ⟨w, ρ, z, w'⟩ ⟨x, ρ', z', x'⟩ hq
    have e1 : ρ = ρ' := by have h' := congrArg Prod.fst hq; exact h'
    have e2 : z * (∏ k, P w w' k ^ a k * P' w w' k ^ b k)⁻¹ =
        z' * (∏ k, P x x' k ^ a k * P' x x' k ^ b k)⁻¹ := by
      have h' := congrArg (fun q => q.2.1) hq; exact h'
    have e3 : ∀ k, P w w' k = P x x' k ∧ P' w w' k = P' x x' k := fun k => by
      have h' : (P w w' k, P' w w' k) = (P x x' k, P' x x' k) := by
        have h'' := congrArg (fun q => q.2.2 k) hq; exact h''
      exact Prod.mk.inj h'
    have e4 : w = x := funext fun k => by
      rw [(sl2_inverse (w k) (w' k) (hdet k)).1, (sl2_inverse (x k) (x' k) (hdet k)).1]
      exact congrArg₂ (fun u v => u ^ t' k * v ^ (-t k)) (e3 k).1 (e3 k).2
    have e5 : w' = x' := funext fun k => by
      rw [(sl2_inverse (w k) (w' k) (hdet k)).2, (sl2_inverse (x k) (x' k) (hdet k)).2]
      exact congrArg₂ (fun u v => u ^ (-s' k) * v ^ s k) (e3 k).1 (e3 k).2
    subst e1 e4 e5
    rw [mul_right_cancel e2]
  have hcard : Nat.card (R × U × (K → U × U)) = Nat.card ((K → U) × (R × U × (K → U))) := by
    simp only [Nat.card_prod, Nat.card_fun, mul_pow]
    ring
  rw [hcard]
  refine card_le_mul_card_of_fiberwise_hom E _ Ψ hΨ H ?_ ?_
  · rintro w ⟨ρ, z, w'⟩
    have hc : ∀ k, c (P w w' k) (P' w w' k) = c (w k) (w' k) := fun k =>
      pairing_sl2 c hcc (w k) (w' k) (hdet k)
    have hg : ∀ k, g (P w w' k) ^ α k * g (P' w w' k) ^ β k =
        (g (P w w' k) ^ a k * g (P' w w' k) ^ b k) ^ γ * g (w' k) ^ N k := fun k => by
      rw [← row_sl2 g (w k) (w' k) (s k) (t k) (s' k) (t' k) _ _ (hrow k)]
      change _ = _ * (g (P w w' k) ^ (α k - a k * γ) * g (P' w w' k) ^ (β k - b k * γ))
      rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_mul_mul_comm, ← zpow_add, ← zpow_add,
        add_sub_cancel, add_sub_cancel]
    change h ρ * (c₁ (z * (∏ k, P w w' k ^ a k * P' w w' k ^ b k)⁻¹) *
        g (z * (∏ k, P w w' k ^ a k * P' w w' k ^ b k)⁻¹) ^ γ) *
      ∏ k, (c (P w w' k) (P' w w' k) ^ f k * (c₁ (P w w' k) ^ a k * c₁ (P' w w' k) ^ b k) *
        (g (P w w' k) ^ α k * g (P' w w' k) ^ β k)) =
      h ρ * (c₁ z * g z ^ γ) * ∏ k, (c (w k) (w' k) ^ f k * g (w' k) ^ N k)
    have h1 : c₁ (z * (∏ k, P w w' k ^ a k * P' w w' k ^ b k)⁻¹) =
        c₁ z * (∏ k, c₁ (P w w' k) ^ a k * c₁ (P' w w' k) ^ b k)⁻¹ := by
      simp only [map_mul, map_inv, map_prod, map_zpow]
    have h2 : g (z * (∏ k, P w w' k ^ a k * P' w w' k ^ b k)⁻¹) ^ γ =
        g z ^ γ * (∏ k, (g (P w w' k) ^ a k * g (P' w w' k) ^ b k) ^ γ)⁻¹ := by
      rw [Finset.prod_zpow, ← inv_zpow, ← mul_zpow]
      simp only [map_mul, map_inv, map_prod, map_zpow]
    have h3 : ∏ k, (c (P w w' k) (P' w w' k) ^ f k *
          (c₁ (P w w' k) ^ a k * c₁ (P' w w' k) ^ b k) *
          (g (P w w' k) ^ α k * g (P' w w' k) ^ β k)) =
        (∏ k, c (w k) (w' k) ^ f k) * (∏ k, c₁ (P w w' k) ^ a k * c₁ (P' w w' k) ^ b k) *
          ((∏ k, (g (P w w' k) ^ a k * g (P' w w' k) ^ b k) ^ γ) * ∏ k, g (w' k) ^ N k) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ => by rw [hc k, hg k]
    rw [h1, h2, h3, Finset.prod_mul_distrib (f := fun k => c (w k) (w' k) ^ f k)]
    exact pairs_aux _ _ _ _ _ _ _
  · rintro w ⟨ρ, z, w'⟩
    exact E.mul_mem (E.mul_mem (hhE _) (E.mul_mem (hc₁E _) (E.zpow_mem (hgE _) _)))
      (E.prod_mem fun k _ => E.mul_mem (E.zpow_mem (hcE _ _) _) (E.zpow_mem (hgE _) _))

end Pairing

/-! ### Expansion along a distinguished element -/

section Rows

variable {U A : Type*} [CommGroup U] [CommGroup A]

/-- The functions `z ↦ ∏ j, g (z j) ^ γ j` on `J → U`. -/
private def rowSubgroup (J : Type*) [Fintype J] (g : U →* A) : Subgroup ((J → U) → A) where
  carrier := {Φ | ∃ γ : J → ℤ, ∀ z, Φ z = ∏ j, g (z j) ^ γ j}
  mul_mem' := by
    rintro Φ Φ' ⟨γ, hγ⟩ ⟨γ', hγ'⟩
    refine ⟨γ + γ', fun z => ?_⟩
    rw [Pi.mul_apply, hγ, hγ', ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (zpow_add _ _ _).symm
  one_mem' := ⟨0, fun z => by simp⟩
  inv_mem' := by
    rintro Φ ⟨γ, hγ⟩
    refine ⟨-γ, fun z => ?_⟩
    rw [Pi.inv_apply, hγ, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun j _ => (zpow_neg _ _).symm

private theorem single_mem_rowSubgroup {J : Type*} [Fintype J] [DecidableEq J] (g : U →* A)
    (j : J) : (fun z : J → U => g (z j)) ∈ rowSubgroup J g :=
  ⟨Pi.single j 1, fun z => by
    rw [Finset.prod_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zpow_zero])
      (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, zpow_one]⟩

end Rows

section Expansion

variable {V B : Type*} [CommGroup V] [CommGroup B]

private theorem pair_tail (c : V →* V →* B) (hcc : ∀ u, c u u = 1) (y z w : V) (a b : ℤ) :
    c (y ^ a * z) (y ^ b * w) = c z w * (c y z ^ (-b) * c y w ^ a) := by
  have e1 : ∀ u, c u (y ^ b * w) = c u y ^ b * c u w := fun u => by rw [map_mul, map_zpow]
  rw [map_mul c, map_zpow c, MonoidHom.mul_apply, MonoidHom.zpow_apply, e1, e1, hcc, one_zpow,
    one_mul, pairing_swap c hcc y z, inv_zpow, ← zpow_neg, mul_comm, mul_comm (c y z ^ (-b)),
    mul_assoc]

private theorem triple_tail (τ : V →* V →* V →* B) (hself : ∀ u w, τ u u w = 1)
    (hjac : ∀ u v w, τ u v w * τ v w u * τ w u v = 1) {y : V} {U : Subgroup V}
    (hU : ∀ v w, ∀ u ∈ U, τ v w u = 1) {z w t : V} (hz : z ∈ U) (hw : w ∈ U) (ht : t ∈ U)
    (a b e : ℤ) :
    τ (y ^ a * z) (y ^ b * w) (y ^ e * t) = τ z y y ^ (b * e) * τ w y y ^ (-(a * e)) := by
  have hzw : τ z w y = 1 := by
    have h := hjac z w y
    rwa [hU w y z hz, hU y z w hw, mul_one, mul_one] at h
  have hyw : τ y w y = (τ w y y)⁻¹ :=
    pairing_swap (τ.compr₂ (MonoidHom.eval y)) (fun u => hself u y) w y
  have e1 : ∀ u, τ u (y ^ b * w) y = τ u y y ^ b * τ u w y := fun u => by
    rw [map_mul, map_zpow, MonoidHom.mul_apply, MonoidHom.zpow_apply]
  have h1 : τ (y ^ a * z) (y ^ b * w) y = τ z y y ^ b * τ w y y ^ (-a) := by
    rw [map_mul τ, map_zpow τ, MonoidHom.mul_apply, MonoidHom.mul_apply, MonoidHom.zpow_apply,
      MonoidHom.zpow_apply, e1, e1, hself y y, hyw, hzw, one_zpow, one_mul, mul_one, inv_zpow,
      ← zpow_neg, mul_comm]
  rw [map_mul, map_zpow, hU _ _ t ht, mul_one, h1, mul_zpow, ← zpow_mul, ← zpow_mul, neg_mul]

/-- With `g z = τ z y y`, the cubic expression at `y ^ s j * z j`, `z j ∈ U`, is a product of
powers of the `g (z j)`. -/
private theorem exists_cubic_row {J : Type*} [Fintype J] [DecidableEq J] (τ : V →* V →* V →* B)
    (hself : ∀ u w, τ u u w = 1) (hjac : ∀ u v w, τ u v w * τ v w u * τ w u v = 1) (y : V)
    (U : Subgroup V) (hU : ∀ v w, ∀ u ∈ U, τ v w u = 1) (C : J → J → J → ℤ) (s : J → ℤ) :
    ∃ γ : J → ℤ, ∀ z : J → U, ∏ r, ∏ l, ∏ t,
      τ (y ^ s r * z r) (y ^ s l * z l) (y ^ s t * z t) ^ C r l t =
        ∏ j, τ (z j) y y ^ γ j := by
  let g : U →* B := ((MonoidHom.eval y).comp ((MonoidHom.eval y).comp τ)).comp U.subtype
  have h : (∏ r, ∏ l, ∏ t, (fun z : J → U =>
      τ (y ^ s r * z r) (y ^ s l * z l) (y ^ s t * z t)) ^ C r l t) ∈ rowSubgroup J g := by
    refine Subgroup.prod_mem _ fun r _ => Subgroup.prod_mem _ fun l _ =>
      Subgroup.prod_mem _ fun t _ => Subgroup.zpow_mem _ ?_ _
    have heq : (fun z : J → U => τ (y ^ s r * z r) (y ^ s l * z l) (y ^ s t * z t)) =
        (fun z : J → U => g (z r)) ^ (s l * s t) * (fun z : J → U => g (z l)) ^ (-(s r * s t)) :=
      funext fun z => triple_tail τ hself hjac hU (z r).2 (z l).2 (z t).2 _ _ _
    rw [heq]
    exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ (single_mem_rowSubgroup g r) _)
      (Subgroup.zpow_mem _ (single_mem_rowSubgroup g l) _)
  obtain ⟨γ, hγ⟩ := h
  refine ⟨γ, fun z => ?_⟩
  have h' := hγ z
  simp only [Finset.prod_apply, Pi.pow_apply] at h'
  exact h'

end Expansion

/-! ### Coordinates on the tails -/

private theorem prod_fin_pairs {A : Type*} [CommMonoid A] {m : ℕ} (F : Fin m → A) :
    ∀ (q : ℕ) (hq : 2 * q ≤ m), ∏ j, F j =
      (∏ k : Fin q, F ⟨2 * k.val, by omega⟩ * F ⟨2 * k.val + 1, by omega⟩) *
        ∏ j : Fin m, if 2 * q ≤ j.val then F j else 1
  | 0, _ => by simp
  | q + 1, hq => by
    have hsplit : ∀ j : Fin m, (if 2 * q ≤ j.val then F j else 1) =
        (if j = ⟨2 * q, by omega⟩ then F j else 1) *
          (if j = ⟨2 * q + 1, by omega⟩ then F j else 1) *
            (if 2 * (q + 1) ≤ j.val then F j else 1) := fun j => by
      simp only [Fin.ext_iff]
      split_ifs <;> first | omega | simp
    have hrest : (∏ j : Fin m, if 2 * q ≤ j.val then F j else 1) =
        F ⟨2 * q, by omega⟩ * F ⟨2 * q + 1, by omega⟩ *
          ∏ j : Fin m, if 2 * (q + 1) ≤ j.val then F j else 1 := by
      refine (Finset.prod_congr rfl fun j _ => hsplit j).trans ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq',
        Finset.prod_ite_eq']
      simp only [Finset.mem_univ, ite_true]
    rw [prod_fin_pairs F q (by omega), Fin.prod_univ_castSucc, mul_assoc, hrest]
    rfl

section Tail

variable {U : Type*} {m q : ℕ}

/-- The tail with entries `d` and `z₀` at `0` and `1`, the pairs `zz k` at `2k + 2, 2k + 3`, and
the entries of `zs` from `2q + 2` on. -/
private def tailAt (d : U) (zs : Fin m → U) (z₀ : U) (zz : Fin q → U × U) (j : Fin m) : U :=
  if j.val = 0 then d else if j.val = 1 then z₀ else
    if h : (j.val - 2) / 2 < q then
      (if j.val % 2 = 0 then (zz ⟨(j.val - 2) / 2, h⟩).1 else (zz ⟨(j.val - 2) / 2, h⟩).2)
    else zs j

variable (d : U) (zs : Fin m → U) (z₀ : U) (zz : Fin q → U × U)

private theorem tailAt_left (k : Fin q) (h : 2 * (k.val + 1) < m) :
    tailAt d zs z₀ zz ⟨2 * (k.val + 1), h⟩ = (zz k).1 := by
  have hk : (2 * (k.val + 1) - 2) / 2 = k.val := by omega
  unfold tailAt
  simp only [hk]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_left k.2, ite_eq_left (by omega)]

private theorem tailAt_right (k : Fin q) (h : 2 * (k.val + 1) + 1 < m) :
    tailAt d zs z₀ zz ⟨2 * (k.val + 1) + 1, h⟩ = (zz k).2 := by
  have hk : (2 * (k.val + 1) + 1 - 2) / 2 = k.val := by omega
  unfold tailAt
  simp only [hk]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_left k.2, ite_eq_right (by omega)]

private theorem tailAt_spare (j : Fin m) (h : 2 * (q + 1) ≤ j.val) :
    tailAt d zs z₀ zz j = zs j := by
  unfold tailAt
  rw [ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_right (by omega)]

private theorem tailAt_eval (hq : 2 * (q + 1) ≤ m) (u : Fin m → U) (j : Fin m) :
    tailAt (u ⟨0, by omega⟩) u (u ⟨1, by omega⟩) (fun k : Fin q =>
      (u ⟨2 * (k.val + 1), by omega⟩, u ⟨2 * (k.val + 1) + 1, by omega⟩)) j = u j := by
  unfold tailAt
  split_ifs <;> first | rfl | exact congrArg u (Fin.ext (by dsimp only; omega))

private theorem tailAt_mul [Mul U] (d' : U) (zs' : Fin m → U) (z₀' : U) (zz' : Fin q → U × U)
    (j : Fin m) : tailAt (d * d') (zs * zs') (z₀ * z₀') (zz * zz') j =
      tailAt d zs z₀ zz j * tailAt d' zs' z₀' zz' j := by
  unfold tailAt
  split_ifs <;> rfl

end Tail

/-! ### The word value along a good first endpoint -/

section PairedValue

variable {X V B : Type*} [CommGroup X] [CommGroup V] [CommGroup B] {m : ℕ}

/-- The value `pw x * (row of x) * (cubic in v) * ∏ₖ c (v₂ₖ, v₂ₖ₊₁) ^ fₖ`. -/
@[expose] def pairedValue {q : ℕ} (hq : 2 * q ≤ m) (pw : X →* B) (act : X →* V →* B)
    (τ : V →* V →* V →* B) (c : V →* V →* B) (b : Fin m → ℤ) (C : Fin m → Fin m → Fin m → ℤ)
    (f : Fin q → ℤ) (x : X) (v : Fin m → V) : B :=
  pw x * ((∏ i, act x (v i) ^ b i) * ∏ r, ∏ l, ∏ t, τ (v r) (v l) (v t) ^ C r l t) *
    ∏ k : Fin q, c (v ⟨2 * k.val, by omega⟩) (v ⟨2 * k.val + 1, by omega⟩) ^ f k

private theorem paired_aux {A : Type*} [CommGroup A] (p xr g₁ ps sp c₁ pc : A) :
    p * (xr * (1 * g₁ * ps * sp)) * (c₁ * pc) = p * xr * sp * (c₁ * g₁) * (pc * ps) := by
  rw [one_mul]
  ac_rfl

private theorem hom_aux {A : Type*} [CommGroup A] (a a' b b' c c' : A) :
    a * a' * (b * b') * (c * c') = a * b * c * (a' * b' * c') := by
  ac_rfl

variable [Finite X] [Finite V] [Finite B] {q : ℕ} (hq : 2 * (q + 1) ≤ m) (pw : X →* B)
  (act : X →* V →* B) (τ : V →* V →* V →* B) (c : V →* V →* B) (b : Fin m → ℤ)
  (C : Fin m → Fin m → Fin m → ℤ) (f : Fin (q + 1) → ℤ) (hf : f 0 = 1)
  (hcc : ∀ u, c u u = 1) (hself : ∀ u w, τ u u w = 1)
  (hjac : ∀ u v w, τ u v w * τ v w u * τ w u v = 1) (E : Subgroup B) (hpwE : ∀ x, pw x ∈ E)
  (hactE : ∀ x v, act x v ∈ E) (hτE : ∀ u v w, τ u v w ∈ E) (hcE : ∀ u v, c u v ∈ E)
include hf hcc hself hjac hpwE hactE hτE hcE

/-- The count with first endpoint `y` and fixed coordinates `s j` along `y`. -/
private theorem card_zeros_fixed_scalars (y : V) (U : Subgroup V)
    (hUact : ∀ x, ∀ u ∈ U, act x u = 1) (hUτ : ∀ v w, ∀ u ∈ U, τ v w u = 1) (s : Fin m → ℤ) :
    Nat.card ((X × (U × (Fin m → U))) × U × (Fin q → U × U)) ≤ Nat.card E *
      Nat.card {t : (X × (U × (Fin m → U))) × U × (Fin q → U × U) //
        pairedValue hq pw act τ c b C f t.1.1 (Function.update (fun j => y ^ s j *
          ((tailAt t.1.2.1 t.1.2.2 t.2.1 t.2.2 j : U) : V)) ⟨0, by omega⟩ y) = 1} := by
  classical
  let u₀ : Fin m := ⟨0, by omega⟩
  let u₁ : Fin m := ⟨1, by omega⟩
  let pu : Fin q → Fin m := fun k => ⟨2 * (k.val + 1), by omega⟩
  let pv : Fin q → Fin m := fun k => ⟨2 * (k.val + 1) + 1, by omega⟩
  let s' : Fin m → ℤ := Function.update s u₀ 1
  have hs₀ : s' u₀ = 1 := Function.update_self _ _ _
  obtain ⟨γ, hγ⟩ := exists_cubic_row τ hself hjac y U hUτ C s'
  let g : U →* B := ((MonoidHom.eval y).comp ((MonoidHom.eval y).comp τ)).comp U.subtype
  let γ' : Fin m → ℤ := fun j => if 2 * (q + 1) ≤ j.val then γ j else 0
  let h : X × (U × (Fin m → U)) →* B := MonoidHom.mk' (fun ρ => pw ρ.1 *
    (∏ i, (act ρ.1 y ^ s' i) ^ b i) * ∏ j, g (ρ.2.2 j) ^ γ' j) (fun ρ ρ' => by
      simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, map_mul, MonoidHom.mul_apply,
        mul_zpow, Finset.prod_mul_distrib]
      exact hom_aux _ _ _ _ _ _)
  have main := card_zeros_pairs_ge E h ((c y).comp U.subtype) g
    ((c.comp U.subtype).compl₂ U.subtype) (fun u => hcc u)
    (fun ρ => E.mul_mem (E.mul_mem (hpwE _) (E.prod_mem fun i _ =>
      E.zpow_mem (E.zpow_mem (hactE _ _) _) _)) (E.prod_mem fun j _ => E.zpow_mem (hτE _ _ _) _))
    (fun u => hcE _ _) (fun u => hτE _ _ _) (fun u v => hcE _ _) (γ u₁) (fun k => f k.succ)
    (fun k => -s' (pv k) * f k.succ) (fun k => s' (pu k) * f k.succ)
    (fun k => γ (pu k)) (fun k => γ (pv k))
  refine main.trans (Nat.mul_le_mul_left _ (le_of_eq (Nat.card_congr
    (Equiv.subtypeEquivRight ?_))))
  rintro ⟨⟨x, d, zs⟩, z₀, zz⟩
  let z : Fin m → U := tailAt 1 zs z₀ zz
  have hz₀ : z u₀ = 1 := rfl
  have hz₁ : z u₁ = z₀ := rfl
  have hzu : ∀ k, z (pu k) = (zz k).1 := fun k => tailAt_left 1 zs z₀ zz k _
  have hzv : ∀ k, z (pv k) = (zz k).2 := fun k => tailAt_right 1 zs z₀ zz k _
  have hupd : Function.update (fun j => y ^ s j * ((tailAt d zs z₀ zz j : U) : V)) u₀ y =
      fun j => y ^ s' j * (z j : V) := by
    funext j
    by_cases hj : j = u₀
    · rw [hj, Function.update_self, hs₀, hz₀, zpow_one, Subgroup.coe_one, mul_one]
    · have hj' : j.val ≠ 0 := fun h0 => hj (Fin.ext h0)
      have hzj : tailAt d zs z₀ zz j = z j := by
        change tailAt d zs z₀ zz j = tailAt 1 zs z₀ zz j
        unfold tailAt
        rw [ite_eq_right hj', ite_eq_right hj']
      rw [Function.update_of_ne hj, hzj]
      exact congrArg (fun n : ℤ => y ^ n * (z j : V)) (Function.update_of_ne hj _ _).symm
  have hrow : ∏ i, act x (y ^ s' i * (z i : V)) ^ b i = ∏ i, (act x y ^ s' i) ^ b i :=
    Finset.prod_congr rfl fun i _ => by
      rw [map_mul, map_zpow, hUact x _ (z i).2, mul_one]
  have hcub : ∏ j, τ (z j) y y ^ γ j = 1 * g z₀ ^ γ u₁ *
      (∏ k, g (zz k).1 ^ γ (pu k) * g (zz k).2 ^ γ (pv k)) * ∏ j, g (zs j) ^ γ' j := by
    rw [prod_fin_pairs (fun j => τ (z j) y y ^ γ j) (q + 1) hq, Fin.prod_univ_succ]
    refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ ?_ rfl) ?_) ?_
    · change g (z u₀) ^ γ u₀ = 1
      rw [hz₀, map_one, one_zpow]
    · refine Finset.prod_congr rfl fun k _ => ?_
      change g (z (pu k)) ^ γ (pu k) * g (z (pv k)) ^ γ (pv k) = _
      rw [hzu, hzv]
    · refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : 2 * (q + 1) ≤ j.val
      · have hzj : z j = zs j := tailAt_spare 1 zs z₀ zz j hj
        rw [ite_eq_left hj, hzj, show γ' j = γ j from ite_eq_left hj]
        rfl
      · rw [ite_eq_right hj, show γ' j = 0 from ite_eq_right hj, zpow_zero]
  have hpairs : ∏ k : Fin (q + 1), c (y ^ s' ⟨2 * k.val, by omega⟩ * (z ⟨2 * k.val, by omega⟩ : V))
        (y ^ s' ⟨2 * k.val + 1, by omega⟩ * (z ⟨2 * k.val + 1, by omega⟩ : V)) ^ f k =
      c y z₀ * ∏ k : Fin q, (c (zz k).1 (zz k).2 ^ f k.succ *
        (c y (zz k).1 ^ (-s' (pv k) * f k.succ) * c y (zz k).2 ^ (s' (pu k) * f k.succ))) := by
    rw [Fin.prod_univ_succ]
    refine congrArg₂ _ ?_ (Finset.prod_congr rfl fun k _ => ?_)
    · change c (y ^ s' u₀ * (z u₀ : V)) (y ^ s' u₁ * (z u₁ : V)) ^ f 0 = _
      rw [hf, zpow_one, pair_tail c hcc, hs₀, hz₀, hz₁, zpow_one, Subgroup.coe_one, map_one,
        map_one, one_zpow, one_mul, MonoidHom.one_apply, one_mul]
    · change c (y ^ s' (pu k) * (z (pu k) : V)) (y ^ s' (pv k) * (z (pv k) : V)) ^ f k.succ = _
      rw [pair_tail c hcc, hzu, hzv, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul]
  have hval : pairedValue hq pw act τ c b C f x
      (Function.update (fun j => y ^ s j * ((tailAt d zs z₀ zz j : U) : V)) u₀ y) =
      pw x * (∏ i, (act x y ^ s' i) ^ b i) * (∏ j, g (zs j) ^ γ' j) *
        (c y z₀ * g z₀ ^ γ u₁) * ∏ k : Fin q, (c (zz k).1 (zz k).2 ^ f k.succ *
          (c y (zz k).1 ^ (-s' (pv k) * f k.succ) * c y (zz k).2 ^ (s' (pu k) * f k.succ)) *
            (g (zz k).1 ^ γ (pu k) * g (zz k).2 ^ γ (pv k))) := by
    rw [hupd]
    unfold pairedValue
    rw [hrow, hγ z, hcub, hpairs, Finset.prod_mul_distrib (f := fun k : Fin q =>
      c (zz k).1 (zz k).2 ^ f k.succ * (c y (zz k).1 ^ (-s' (pv k) * f k.succ) *
        c y (zz k).2 ^ (s' (pu k) * f k.succ)))]
    exact paired_aux _ _ _ _ _ _ _
  exact (Eq.congr_left hval.symm)

/-- The count with first endpoint `y`, when `V` is generated by `y` and a subgroup `U` on which
the row of `x` and the last entry of `τ` vanish. -/
theorem card_zeros_fixed_endpoint (y : V) (U : Subgroup V) (hUact : ∀ x, ∀ u ∈ U, act x u = 1)
    (hUτ : ∀ v w, ∀ u ∈ U, τ v w u = 1) (hgen : ∀ v, ∃ s : ℤ, ∃ u ∈ U, v = y ^ s * u) :
    Nat.card (X × (Fin m → V)) ≤ Nat.card E * Nat.card {t : X × (Fin m → V) //
      pairedValue hq pw act τ c b C f t.1 (Function.update t.2 ⟨0, by omega⟩ y) = 1} := by
  let T : Type _ := (X × (U × (Fin m → U))) × U × (Fin q → U × U)
  let φ : (Fin m → Subgroup.zpowers y) × ((X × (U × (Fin m → U))) × U × (Fin q → U × U)) →*
      X × (Fin m → V) := MonoidHom.mk' (fun t => (t.2.1.1, fun j =>
        (t.1 j : V) * ((tailAt t.2.1.2.1 t.2.1.2.2 t.2.2.1 t.2.2.2 j : U) : V))) (fun t t' => by
      refine Prod.ext rfl (funext fun j => ?_)
      change ((t.1 j * t'.1 j : Subgroup.zpowers y) : V) *
        ((tailAt (t.2.1.2.1 * t'.2.1.2.1) (t.2.1.2.2 * t'.2.1.2.2) (t.2.2.1 * t'.2.2.1)
          (t.2.2.2 * t'.2.2.2) j : U) : V) = _
      rw [tailAt_mul, Subgroup.coe_mul, Subgroup.coe_mul]
      exact mul_mul_mul_comm _ _ _ _)
  have hφ : Function.Surjective φ := by
    rintro ⟨x, v⟩
    choose s u hu hv using fun j => hgen (v j)
    let u' : Fin m → U := fun j => ⟨u j, hu j⟩
    refine ⟨(fun j => ⟨y ^ s j, s j, rfl⟩, ((x, (u' ⟨0, by omega⟩, u')), u' ⟨1, by omega⟩,
      fun k : Fin q => (u' ⟨2 * (k.val + 1), by omega⟩, u' ⟨2 * (k.val + 1) + 1, by omega⟩))),
      Prod.ext rfl (funext fun j => ?_)⟩
    change y ^ s j * ((tailAt _ _ _ _ j : U) : V) = v j
    rw [tailAt_eval hq u' j]
    exact (hv j).symm
  refine (density_of_pullback φ hφ (fun t => pairedValue hq pw act τ c b C f t.1
    (Function.update t.2 ⟨0, by omega⟩ y) = 1) (Nat.card E)).mp ?_
  refine card_le_mul_card_of_fiberwise (fun s t => pairedValue hq pw act τ c b C f (φ (s, t)).1
    (Function.update (φ (s, t)).2 ⟨0, by omega⟩ y) = 1) (Nat.card E) fun s => ?_
  choose e he using fun j => Subgroup.mem_zpowers_iff.mp (s j).2
  have hse : (fun j => (s j : V)) = fun j => y ^ e j := funext fun j => (he j).symm
  have h := card_zeros_fixed_scalars hq pw act τ c b C f hf hcc hself hjac E hpwE hactE hτE hcE
    y U hUact hUτ e
  simp only [he] at h
  exact h

/-- **The abstract count of Section 16.** At least `1 / p` of the first endpoints `y` are good, for
each good `y` the group `V` is generated by `y` and a subgroup on which the row of `x` and the last
entry of `τ` vanish, and all the values lie in a subgroup `E` of index at least `p`. Then the
solutions with good first endpoint have density at least `1 / |B|`. -/
theorem card_good_zeros_ge (p : ℕ) (hEB : p * Nat.card E ≤ Nat.card B) (good : V → Prop)
    (hgood : Nat.card V ≤ p * Nat.card {y : V // good y})
    (hU : ∀ y, good y → ∃ U : Subgroup V, (∀ x, ∀ u ∈ U, act x u = 1) ∧
      (∀ v w, ∀ u ∈ U, τ v w u = 1) ∧ ∀ v, ∃ s : ℤ, ∃ u ∈ U, v = y ^ s * u) :
    Nat.card X * Nat.card V ^ m ≤ Nat.card B * Nat.card {t : X × (Fin m → V) //
      good (t.2 ⟨0, by omega⟩) ∧ pairedValue hq pw act τ c b C f t.1 t.2 = 1} := by
  have h := card_le_mul_card_of_good_coordinate (X := X) (J := Fin m) ⟨0, by omega⟩ good
    (fun x v => pairedValue hq pw act τ c b C f x v = 1) p (Nat.card E) hgood fun y hy => by
      obtain ⟨U, hUact, hUτ, hgen⟩ := hU y hy
      exact card_zeros_fixed_endpoint hq pw act τ c b C f hf hcc hself hjac E hpwE hactE hτE hcE
        y U hUact hUτ hgen
  rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right _ hEB)

end PairedValue

end AmitClass3Rank2
