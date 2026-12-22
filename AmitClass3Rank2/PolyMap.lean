/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.AbelianSampling
public import AmitClass3Rank2.HomDensity

import AmitClass3Rank2.QuadraticLift
import AmitClass3Rank2.SupportBound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial maps on finite abelian `p`-groups

A map `f : H → ZMod m` on a commutative group is a *polynomial map of degree at most `k`* when its
composition with every homomorphism `(ZMod n) ^ N → H`, `m ∣ n`, is given by an integral polynomial
of total degree at most `k` in the reduced coordinates. Homomorphisms, bilinear and trilinear maps
are polynomial maps of degree one, two and three, and the class is closed under sums, products and
pullback along homomorphisms.

1. `IsPolyMap` and its closure properties.
2. `card_ge_of_coords`: a density bound for integral polynomials transfers to polynomial maps.
3. `card_zeros_system_ge`, `card_zeros_system_ne_ge`: simultaneous zeros over `ZMod p`.
4. `card_zeros_quadMap_ge`, `card_zeros_quadMap_add_ge`: zeros modulo `p ^ s`.
-/

public section

namespace AmitClass3Rank2

open MvPolynomial Multiplicative

/-! ### 1. The predicate and its closure properties -/

/-- `f : H → ZMod m` is given by integral polynomials of total degree at most `k` along every
homomorphism from a free `ZMod n`-module with `m ∣ n`. -/
@[expose] def IsPolyMap {H : Type*} [CommGroup H] (m k : ℕ) (f : H → ZMod m) : Prop :=
  ∀ (N n : ℕ) (_ : NeZero n) (hmn : m ∣ n) (φ : Multiplicative (Fin N → ZMod n) →* H),
    ∃ F : MvPolynomial (Fin N) ℤ, F.totalDegree ≤ k ∧
      ∀ z : Fin N → ZMod n, f (φ (ofAdd z)) =
        evalMod m (fun i => ZMod.castHom hmn (ZMod m) (z i)) F

namespace IsPolyMap

variable {H H' : Type*} [CommGroup H] [CommGroup H'] {m k l : ℕ} {f g : H → ZMod m}

theorem mono (hf : IsPolyMap m k f) (hkl : k ≤ l) : IsPolyMap m l f := fun N n hn hmn φ => by
  obtain ⟨F, hF, hz⟩ := hf N n hn hmn φ
  exact ⟨F, hF.trans hkl, hz⟩

theorem const (c : ZMod m) : IsPolyMap m 0 (fun _ : H => c) := fun N n _ hmn φ => by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective c
  exact ⟨C a, (totalDegree_C a).le, fun z => (evalMod_C m _ a).symm⟩

theorem add (hf : IsPolyMap m k f) (hg : IsPolyMap m k g) :
    IsPolyMap m k (fun h => f h + g h) := fun N n hn hmn φ => by
  obtain ⟨F, hF, hz⟩ := hf N n hn hmn φ
  obtain ⟨G, hG, hw⟩ := hg N n hn hmn φ
  refine ⟨F + G, (totalDegree_add F G).trans (max_le hF hG), fun z => ?_⟩
  rw [evalMod_add, ← hz, ← hw]

theorem mul (hf : IsPolyMap m k f) (hg : IsPolyMap m l g) :
    IsPolyMap m (k + l) (fun h => f h * g h) := fun N n hn hmn φ => by
  obtain ⟨F, hF, hz⟩ := hf N n hn hmn φ
  obtain ⟨G, hG, hw⟩ := hg N n hn hmn φ
  refine ⟨F * G, (totalDegree_mul F G).trans (Nat.add_le_add hF hG), fun z => ?_⟩
  rw [evalMod_mul, ← hz, ← hw]

theorem sum {ι : Type*} (s : Finset ι) {F : ι → H → ZMod m}
    (hF : ∀ i ∈ s, IsPolyMap m k (F i)) : IsPolyMap m k (fun h => ∑ i ∈ s, F i h) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (H := H) (0 : ZMod m)).mono (Nat.zero_le k)
  | insert a s ha ih =>
    have h := (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have he : (fun h => ∑ i ∈ insert a s, F i h) = fun h => F a h + ∑ i ∈ s, F i h :=
      funext fun h => Finset.sum_insert ha
    rw [he]
    exact h

theorem comp (hf : IsPolyMap m k f) (ψ : H' →* H) : IsPolyMap m k (fun h => f (ψ h)) :=
  fun N n hn hmn φ => hf N n hn hmn (ψ.comp φ)

/-- Contracting the first argument of a map that is multiplicative in it raises the degree by one.
-/
theorem diag (B : H →* H → Multiplicative (ZMod m))
    (hB : ∀ h, IsPolyMap m k fun x => toAdd (B h x)) :
    IsPolyMap m (k + 1) fun x => toAdd (B x x) := fun N n hn hmn φ => by
  classical
  let e : Fin N → H := fun i => φ (ofAdd (Pi.single i 1))
  choose F hF hz using fun i => hB (e i) N n hn hmn φ
  refine ⟨∑ i, F i * X i, totalDegree_finsetSum_le fun i _ => ?_, fun z => ?_⟩
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add (hF i) (totalDegree_X i).le)
  · have hsplit : φ (ofAdd z) = ∏ i, e i ^ (z i).val := by
      have h1 : z = ∑ i, (z i).val • (Pi.single i (1 : ZMod n) : Fin N → ZMod n) := by
        funext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · rw [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
        · intro i _ hij
          rw [Pi.smul_apply, Pi.single_eq_of_ne hij.symm, smul_zero]
        · exact fun h => absurd (Finset.mem_univ j) h
      have h2 : ofAdd z = ∏ i, ofAdd (Pi.single i (1 : ZMod n) : Fin N → ZMod n) ^ (z i).val := by
        conv_lhs => rw [h1]
        rw [ofAdd_sum]
        exact Finset.prod_congr rfl fun i _ => ofAdd_nsmul _ _
      rw [h2, map_prod]
      exact Finset.prod_congr rfl fun i _ => map_pow φ _ _
    have hval : ∀ x : H, toAdd (B (φ (ofAdd z)) x) =
        ∑ i, ZMod.castHom hmn (ZMod m) (z i) * toAdd (B (e i) x) := by
      intro x
      rw [hsplit, map_prod, Finset.prod_apply, toAdd_prod]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_pow, Pi.pow_apply, toAdd_pow, nsmul_eq_mul,
        ← map_natCast (ZMod.castHom hmn (ZMod m)), ZMod.natCast_zmod_val]
    refine (hval _).trans ?_
    rw [evalMod, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 := evalMod_mul m (fun i => ZMod.castHom hmn (ZMod m) (z i)) (F i) (X i)
    rw [evalMod_X, ← hz i z] at h3
    exact (mul_comm _ _).trans h3.symm

/-- A homomorphism is a polynomial map of degree one. -/
theorem hom (a : H →* Multiplicative (ZMod m)) : IsPolyMap m 1 fun h => toAdd (a h) :=
  diag (k := 0)
    { toFun := fun h _ => a h
      map_one' := funext fun _ => map_one a
      map_mul' := fun x y => funext fun _ => map_mul a x y }
    fun h => const (toAdd (a h))

/-- A bilinear map composed with homomorphisms is a polynomial map of degree two. -/
theorem bilin {H₁ H₂ : Type*} [CommGroup H₁] [CommGroup H₂]
    (β : H₁ →* H₂ →* Multiplicative (ZMod m)) (u : H →* H₁) (v : H →* H₂) :
    IsPolyMap m 2 fun h => toAdd (β (u h) (v h)) :=
  diag (k := 1)
    { toFun := fun h x => β (u h) (v x)
      map_one' := funext fun x => by rw [map_one, map_one]; rfl
      map_mul' := fun x y => funext fun w => by rw [map_mul, map_mul]; rfl }
    fun h => hom ((β (u h)).comp v)

/-- A trilinear map composed with homomorphisms is a polynomial map of degree three. -/
theorem trilin {H₁ H₂ H₃ : Type*} [CommGroup H₁] [CommGroup H₂] [CommGroup H₃]
    (T : H₁ →* H₂ →* H₃ →* Multiplicative (ZMod m)) (u : H →* H₁) (v : H →* H₂) (w : H →* H₃) :
    IsPolyMap m 3 fun h => toAdd (T (u h) (v h) (w h)) :=
  diag (k := 2)
    { toFun := fun h x => T (u h) (v x) (w x)
      map_one' := funext fun x => by rw [map_one, map_one]; rfl
      map_mul' := fun x y => funext fun z => by rw [map_mul, map_mul]; rfl }
    fun h => bilin (T (u h)) v w

end IsPolyMap

/-! ### 2. Transfer of densities -/

/-- A density bound that holds for all integral polynomials of the given degrees holds for
polynomial maps on a finite commutative `p`-group. The map `w` supplies coordinates of any chosen
point, and sends the identity to the origin. -/
theorem card_ge_of_coords {p : ℕ} [Fact p.Prime] {H : Type*} [CommGroup H] [Finite H]
    (hH : IsPGroup p H) {m t : ℕ} (hm : m ∣ p ^ t) {ι : Type*} {f : ι → H → ZMod m} {k : ι → ℕ}
    (hf : ∀ j, IsPolyMap m (k j) (f j)) (R : (ι → ZMod m) → Prop) (c : ℕ)
    (hc : ∀ (N : ℕ) (F : ι → MvPolynomial (Fin N) ℤ) (w : H → Fin N → ZMod m),
      (∀ j, (F j).totalDegree ≤ k j) → w 1 = 0 → (∀ j h, evalMod m (w h) (F j) = f j h) →
      m ^ N ≤ c * Nat.card {z : Fin N → ZMod m // R fun j => evalMod m z (F j)}) :
    Nat.card H ≤ c * Nat.card {h : H // R fun j => f j h} := by
  classical
  have := Fintype.ofFinite H
  have hp : p.Prime := Fact.out
  obtain ⟨N, E, hle, g, hg, hsurj⟩ := exists_surjective_genHom hH t
  have hE : NeZero (p ^ E) := ⟨pow_ne_zero E hp.ne_zero⟩
  have hmE : m ∣ p ^ E := hm.trans (pow_dvd_pow p hle)
  have hm0 : NeZero m := ⟨fun h => (pow_ne_zero t hp.ne_zero) (Nat.eq_zero_of_zero_dvd (h ▸ hm))⟩
  let φ : Multiplicative (Fin N → ZMod (p ^ E)) →* H := genHom g hg
  have hφ : Function.Surjective φ := hsurj
  let ψ : Multiplicative (Fin N → ZMod (p ^ E)) →* Multiplicative (Fin N → ZMod m) :=
    AddMonoidHom.toMultiplicative
      ((ZMod.castHom hmE (ZMod m)).toAddMonoidHom.compLeft (Fin N))
  have hψ_apply : ∀ z, ψ z = ofAdd fun i => ZMod.castHom hmE (ZMod m) (toAdd z i) := fun _ => rfl
  have hψ : Function.Surjective ψ := by
    intro z
    refine ⟨ofAdd fun i => (((toAdd z) i).val : ZMod (p ^ E)), ?_⟩
    rw [hψ_apply]
    apply toAdd.injective
    funext i
    rw [toAdd_ofAdd, toAdd_ofAdd, map_natCast, ZMod.natCast_zmod_val]
  choose F hF hz using fun j => hf j N (p ^ E) hE hmE φ
  let lift : H → Multiplicative (Fin N → ZMod (p ^ E)) := fun h =>
    if h = 1 then 1 else Function.surjInv hφ h
  have hlift : ∀ h, φ (lift h) = h := by
    intro h
    by_cases h1 : h = 1
    · have h2 : lift h = 1 := ite_eq_left h1
      rw [h2, map_one, h1]
    · have h2 : lift h = Function.surjInv hφ h := ite_eq_right h1
      rw [h2]
      exact Function.surjInv_eq hφ h
  have hbound := hc N F (fun h => toAdd (ψ (lift h))) hF
    (by
      have h1 : lift 1 = 1 := ite_eq_left rfl
      change toAdd (ψ (lift 1)) = 0
      rw [h1, map_one, toAdd_one])
    (fun j h => by
      have h1 := hz j (toAdd (lift h))
      rw [ofAdd_toAdd, hlift h] at h1
      exact h1.symm)
  let P : H → Prop := fun h => R fun j => f j h
  let Q : Multiplicative (Fin N → ZMod m) → Prop := fun z => R fun j => evalMod m (toAdd z) (F j)
  have heq : ∀ z, P (φ z) = Q (ψ z) := fun z => by
    have h1 : (fun j => f j (φ z)) = fun j => evalMod m (toAdd (ψ z)) (F j) :=
      funext fun j => hz j (toAdd z)
    exact congrArg R h1
  have hset : Nat.card {z // P (φ z)} = Nat.card {z // Q (ψ z)} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun z => (heq z).to_iff)
  have h₁ := density_of_pullback φ hφ P c
  have h₂ := density_of_pullback ψ hψ Q c
  rw [hset] at h₁
  refine h₁.mp (h₂.mpr ?_)
  have hcard : Nat.card (Multiplicative (Fin N → ZMod m)) = m ^ N := by
    rw [Nat.card_congr toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  rw [hcard]
  exact hbound

/-! ### 3. Systems over the prime field -/

/-- Simultaneous zeros of polynomial maps over `ZMod p`, together with one condition `u ≠ 0` of
degree at most `r * (p - 1)`: the density is at least `p ^ (-(r + ∑ k))` once the conditions hold
at one point. -/
theorem card_zeros_system_ne_ge {p : ℕ} [Fact p.Prime] {H : Type*} [CommGroup H] [Finite H]
    (hH : IsPGroup p H) {ι : Type*} [Fintype ι] {f : ι → H → ZMod p} {k : ι → ℕ}
    (hf : ∀ j, IsPolyMap p (k j) (f j)) {u : H → ZMod p} {d r : ℕ} (hu : IsPolyMap p d u)
    (hd : d ≤ r * (p - 1)) (x₀ : H) (hx₀ : ∀ j, f j x₀ = 0) (hux₀ : u x₀ ≠ 0) :
    Nat.card H ≤ p ^ (r + ∑ j, k j) * Nat.card {h : H // (∀ j, f j h = 0) ∧ u h ≠ 0} := by
  classical
  have hp : p.Prime := Fact.out
  have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
  let f' : Option ι → H → ZMod p := fun o => o.elim u f
  let k' : Option ι → ℕ := fun o => o.elim d k
  have hf' : ∀ o, IsPolyMap p (k' o) (f' o) := fun o => by
    cases o with
    | none => exact hu
    | some j => exact hf j
  refine card_ge_of_coords hH (m := p) (t := 1) (by rw [pow_one]) hf'
    (fun v => (∀ j, v (some j) = 0) ∧ v none ≠ 0) _ fun N F w hF _ hw => ?_
  let Fp : Option ι → MvPolynomial (Fin N) (ZMod p) := fun o =>
    MvPolynomial.map (Int.castRingHom (ZMod p)) (F o)
  have hFp : ∀ o, (Fp o).totalDegree ≤ k' o := fun o =>
    (Finset.sup_mono (support_map_subset _ _)).trans (hF o)
  let P : MvPolynomial (Fin N) (ZMod p) := Fp none * ∏ j, (1 - Fp (some j) ^ (p - 1))
  have hone : ∀ a : ZMod p, 1 - a ^ (p - 1) ≠ 0 ↔ a = 0 := by
    intro a
    by_cases ha : a = 0
    · simp [ha, hp1]
    · simp [ha, ZMod.pow_card_sub_one_eq_one ha]
  have hP : ∀ z, eval z P ≠ 0 ↔ (∀ j, evalMod p z (F (some j)) = 0) ∧ evalMod p z (F none) ≠ 0 := by
    intro z
    have h1 : eval z P =
        evalMod p z (F none) * ∏ j, (1 - evalMod p z (F (some j)) ^ (p - 1)) := by
      simp only [P, Fp, evalMod, map_mul, map_prod, map_sub, map_one, map_pow]
    rw [h1, mul_ne_zero_iff, Finset.prod_ne_zero_iff, and_comm]
    refine and_congr_left fun _ => ?_
    exact ⟨fun h j => (hone _).mp (h j (Finset.mem_univ j)), fun h j _ => (hone _).mpr (h j)⟩
  have hdeg : P.totalDegree ≤ (r + ∑ j, k j) * (p - 1) := by
    refine (totalDegree_mul _ _).trans ?_
    rw [add_mul, Finset.sum_mul]
    refine Nat.add_le_add ((hFp none).trans hd) ?_
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_one]; exact Nat.zero_le _
    · refine (totalDegree_pow _ _).trans ?_
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ (hFp (some j))
  have hbound := card_le_mul_card_support P hdeg
    ⟨w x₀, (hP _).mpr ⟨fun j => (hw (some j) x₀).trans (hx₀ j), by
      rw [hw none x₀]; exact hux₀⟩⟩
  refine hbound.trans (Nat.mul_le_mul_left _ (le_of_eq ?_))
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact congrArg Finset.card (Finset.filter_congr fun z _ => hP z)

/-- Simultaneous zeros of polynomial maps over `ZMod p` with one common zero have density at least
`p ^ (-∑ k)`. -/
theorem card_zeros_system_ge {p : ℕ} [Fact p.Prime] {H : Type*} [CommGroup H] [Finite H]
    (hH : IsPGroup p H) {ι : Type*} [Fintype ι] {f : ι → H → ZMod p} {k : ι → ℕ}
    (hf : ∀ j, IsPolyMap p (k j) (f j)) (x₀ : H) (hx₀ : ∀ j, f j x₀ = 0) :
    Nat.card H ≤ p ^ (∑ j, k j) * Nat.card {h : H // ∀ j, f j h = 0} := by
  have h := card_zeros_system_ne_ge hH hf (u := fun _ => 1) (d := 0) (r := 0)
    (IsPolyMap.const 1) (Nat.zero_le _) x₀ hx₀ one_ne_zero
  rw [zero_add] at h
  refine h.trans (Nat.mul_le_mul_left _ (le_of_eq ?_))
  exact Nat.card_congr (Equiv.subtypeEquivRight fun h => by simp)

/-! ### 4. One equation modulo a prime power -/

/-- A polynomial map of degree at most two modulo `p ^ s` that vanishes at the identity has zero
density at least `p ^ (-2s)`. -/
theorem card_zeros_quadMap_ge {p : ℕ} [Fact p.Prime] {H : Type*} [CommGroup H] [Finite H]
    (hH : IsPGroup p H) {s : ℕ} {f : H → ZMod (p ^ s)} (hf : IsPolyMap (p ^ s) 2 f)
    (h1 : f 1 = 0) : Nat.card H ≤ p ^ (2 * s) * Nat.card {h : H // f h = 0} := by
  classical
  have : NeZero (p ^ s) := ⟨pow_ne_zero s (Fact.out : p.Prime).ne_zero⟩
  refine card_ge_of_coords (ι := Unit) hH (dvd_refl (p ^ s)) (f := fun _ => f) (k := fun _ => 2)
    (fun _ => hf) (fun v => v () = 0) _ fun N F w hF hw1 hw => ?_
  have h0 : (p : ℤ) ^ s ∣ eval 0 (F ()) := by
    have h2 := hw () 1
    rw [hw1, h1] at h2
    have h3 := (evalMod_eq_zero_iff_dvd (p ^ s) 0 (F ())).mp h2
    simpa using h3
  refine (card_zeros_quadratic_ge p s (F ()) (hF ()) h0).trans
    (Nat.mul_le_mul_left _ (le_of_eq ?_))
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- A polynomial map `f + p ^ (s - 1) * g` modulo `p ^ s` with `f` of degree at most two and `g` of
degree at most three that vanishes at the identity has zero density at least `p ^ (-(2s + 1))`. -/
theorem card_zeros_quadMap_add_ge {p : ℕ} [Fact p.Prime] {H : Type*} [CommGroup H] [Finite H]
    (hH : IsPGroup p H) {s : ℕ} (hs : 1 ≤ s) {f g : H → ZMod (p ^ s)}
    (hf : IsPolyMap (p ^ s) 2 f) (hg : IsPolyMap (p ^ s) 3 g)
    (h1 : f 1 + (p : ZMod (p ^ s)) ^ (s - 1) * g 1 = 0) :
    Nat.card H ≤ p ^ (2 * s + 1) *
      Nat.card {h : H // f h + (p : ZMod (p ^ s)) ^ (s - 1) * g h = 0} := by
  classical
  have : NeZero (p ^ s) := ⟨pow_ne_zero s (Fact.out : p.Prime).ne_zero⟩
  refine card_ge_of_coords (ι := Bool) hH (dvd_refl (p ^ s)) (f := fun b => cond b f g)
    (k := fun b => cond b 2 3) (fun b => by cases b <;> assumption)
    (fun v => v true + (p : ZMod (p ^ s)) ^ (s - 1) * v false = 0) _ fun N F w hF hw1 hw => ?_
  have hev : ∀ z, evalMod (p ^ s) z (F true + MvPolynomial.C ((p : ℤ) ^ (s - 1)) * F false) =
      evalMod (p ^ s) z (F true) + (p : ZMod (p ^ s)) ^ (s - 1) * evalMod (p ^ s) z (F false) := by
    intro z
    rw [evalMod_add, evalMod_mul, evalMod_C]
    push_cast
    rfl
  have h0 : (p : ℤ) ^ s ∣ eval 0 (F true + MvPolynomial.C ((p : ℤ) ^ (s - 1)) * F false) := by
    have h2 := hev (w 1)
    rw [hw true 1, hw false 1] at h2
    have h3 := (evalMod_eq_zero_iff_dvd (p ^ s) (w 1) _).mp (h2.trans h1)
    rw [hw1] at h3
    simpa using h3
  refine (card_zeros_cubic_div_one_ge p s hs (F true) (F false) (hF true) (hF false) h0).trans
    (Nat.mul_le_mul_left _ (le_of_eq ?_))
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact congrArg Finset.card (Finset.filter_congr fun z _ => by rw [hev z])

end AmitClass3Rank2
