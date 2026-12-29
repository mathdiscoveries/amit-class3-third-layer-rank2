/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.CyclicCount
public import AmitClass3Rank2.PolyMap

import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Two counts for one central digit

Let `E` be a finite abelian `p`-group with a subgroup `D₁` of order `p`. The counts here bound from
below the number of solutions of `F z = 1` for a map `F : Z → E` on a finite abelian `p`-group
whose only cubic part takes its values in `D₁`.

1. `IsPolyMap.bilin_affine`, `IsPolyMap.trilin_affine`: bilinear and trilinear maps along affine
   maps are polynomial maps of degree two and three.
2. `exists_separating_family`: an abelian group of exponent `p` and order `p ^ k` has `k` characters
   with trivial common kernel.
3. `card_two_cubic_ge`: solve the cubic equation in the first letters, pass to the kernel of the
   equation modulo `D₁`, and solve the remaining cubic equation there.
4. `card_joint_ge`: solve the equation modulo `p`-th powers as one polynomial system, then fill the
   `p`-th powers by translations.
-/

public section

namespace AmitClass3Rank2

open Multiplicative

/-! ### 1. Affine arguments -/

namespace IsPolyMap

variable {H : Type*} [CommGroup H] {m : ℕ}

/-- A bilinear map along two affine maps is a polynomial map of degree two. -/
theorem bilin_affine {H₁ H₂ : Type*} [CommGroup H₁] [CommGroup H₂]
    (β : H₁ →* H₂ →* Multiplicative (ZMod m)) (u₀ : H₁) (v₀ : H₂) (u : H →* H₁) (v : H →* H₂) :
    IsPolyMap m 2 fun h => toAdd (β (u₀ * u h) (v₀ * v h)) := by
  have h1 : IsPolyMap m 2 fun h => toAdd (β u₀ v₀) + toAdd (β u₀ (v h)) +
      (toAdd (β.flip v₀ (u h)) + toAdd (β (u h) (v h))) :=
    (((const _).mono (Nat.zero_le 1)).add (hom ((β u₀).comp v)) |>.mono (by norm_num)).add
      (((hom ((β.flip v₀).comp u)).mono (by norm_num)).add (bilin β u v))
  have h2 : (fun h => toAdd (β (u₀ * u h) (v₀ * v h))) = fun h =>
      toAdd (β u₀ v₀) + toAdd (β u₀ (v h)) +
        (toAdd (β.flip v₀ (u h)) + toAdd (β (u h) (v h))) := funext fun h => by
    rw [map_mul β, MonoidHom.mul_apply, toAdd_mul, map_mul (β u₀), map_mul (β (u h)), toAdd_mul,
      toAdd_mul]
    rfl
  rw [h2]
  exact h1

/-- A trilinear map along three affine maps is a polynomial map of degree three. -/
theorem trilin_affine {H₁ H₂ H₃ : Type*} [CommGroup H₁] [CommGroup H₂] [CommGroup H₃]
    (T : H₁ →* H₂ →* H₃ →* Multiplicative (ZMod m)) (u₀ : H₁) (v₀ : H₂) (w₀ : H₃)
    (u : H →* H₁) (v : H →* H₂) (w : H →* H₃) :
    IsPolyMap m 3 fun h => toAdd (T (u₀ * u h) (v₀ * v h) (w₀ * w h)) := by
  have h1 : IsPolyMap m 3 fun h => toAdd (T (u h) (v₀ * v h) (w₀ * w h)) :=
    diag (k := 2)
      { toFun := fun h x => T (u h) (v₀ * v x) (w₀ * w x)
        map_one' := funext fun x => by rw [map_one, map_one]; rfl
        map_mul' := fun x y => funext fun z => by rw [map_mul u, map_mul T]; rfl }
      fun h => bilin_affine (T (u h)) v₀ w₀ v w
  have h2 : (fun h => toAdd (T (u₀ * u h) (v₀ * v h) (w₀ * w h))) = fun h =>
      toAdd (T u₀ (v₀ * v h) (w₀ * w h)) + toAdd (T (u h) (v₀ * v h) (w₀ * w h)) :=
    funext fun h => by
      rw [map_mul T, MonoidHom.mul_apply, MonoidHom.mul_apply, toAdd_mul]
  rw [h2]
  exact ((bilin_affine (T u₀) v₀ w₀ v w).mono (by norm_num)).add h1

end IsPolyMap

/-! ### 2. Characters of an elementary abelian group -/

/-- A finite space over `ZMod p` has order `p ^ k` and `k` separating additive functionals. -/
theorem exists_coordinate_family {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M]
    [Module (ZMod p) M] [Finite M] :
    ∃ k : ℕ, Nat.card M = p ^ k ∧ ∃ χ : Fin k → M →+ ZMod p, ∀ x, (∀ i, χ i x = 0) → x = 0 := by
  let b := Module.finBasis (ZMod p) M
  refine ⟨Module.finrank (ZMod p) M, ?_, fun i => (b.coord i).toAddMonoidHom, fun x hx => ?_⟩
  · have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := M)
    rw [Nat.card_zmod] at h
    exact h
  · exact b.ext_elem_iff.mpr fun i => by
      rw [map_zero, Finsupp.zero_apply]
      exact hx i

/-- An abelian group of exponent `p` has order `p ^ k` and `k` characters with trivial common
kernel. -/
theorem exists_separating_family {p : ℕ} [Fact p.Prime] {Q : Type*} [CommGroup Q] [Finite Q]
    (hQ : ∀ x : Q, x ^ p = 1) :
    ∃ k : ℕ, Nat.card Q = p ^ k ∧ ∃ χ : Fin k → Q →* Multiplicative (ZMod p),
      ∀ x, (∀ i, χ i x = 1) → x = 1 := by
  let : Module (ZMod p) (Additive Q) := AddCommGroup.zmodModule (n := p) fun x => by
    exact congrArg Additive.ofMul (hQ x.toMul)
  have : Finite (Additive Q) := ‹Finite Q›
  obtain ⟨k, hk, χ, hχ⟩ := exists_coordinate_family (p := p) (M := Additive Q)
  refine ⟨k, hk, fun i => MonoidHom.mk' (fun x => ofAdd (χ i (Additive.ofMul x))) fun x y => ?_,
    fun x hx => ?_⟩
  · rw [ofMul_mul, map_add, ofAdd_add]
  · exact Additive.ofMul.injective (hχ _ fun i => ofAdd.injective (hx i))

/-! ### 3. Two cubic equations in a row -/

/-- **Two cubic equations.** Let `U, N` be finite abelian `p`-groups and `E` a finite abelian
group. For each `u`, let `h u` be a homomorphism from `N` to `E`. Embed `D₁ ≤ E` in the
additive prime field via `κ`. Assume `t (1, 1) = 1` and degree at most three after applying `κ`
both for `u ↦ t (u, 1)` and for `n ↦ t (u, n)` at each fixed `u`. First impose `t (u, 1) = 1`,
then restrict to the kernel of `h u` modulo `D₁` and solve `h u n * t (u, n) = 1`. The costs
are at most `p ^ 3`, `[E : D₁]` and `p ^ 3`, respectively. -/
theorem card_two_cubic_ge {p : ℕ} [Fact p.Prime] {U N E : Type*} [CommGroup U] [CommGroup N]
    [CommGroup E] [Finite U] [Finite N] [Finite E] (hU : IsPGroup p U) (hN : IsPGroup p N)
    (D₁ : Subgroup E) (κ : D₁ →* Multiplicative (ZMod p)) (hκ : Function.Injective κ)
    (h : U → N →* E) (t : U × N → D₁)
    (hU3 : IsPolyMap p 3 fun u => toAdd (κ (t (u, 1))))
    (hN3 : ∀ u, IsPolyMap p 3 fun n => toAdd (κ (t (u, n)))) (h1 : t (1, 1) = 1) :
    Nat.card (U × N) ≤
      p ^ 6 * D₁.index * Nat.card {z : U × N // h z.1 z.2 * (t z : E) = 1} := by
  have hfib : ∀ u : {u : U // t (u, 1) = 1}, Nat.card N ≤
      D₁.index * p ^ 3 * Nat.card {n : N // h u.1 n * (t (u.1, n) : E) = 1} := by
    rintro ⟨u, hu⟩
    let K : Subgroup N := D₁.comap (h u)
    have hidx : K.index ≤ D₁.index := by
      refine Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) ?_
      rw [Subgroup.index_comap]
      exact Subgroup.relIndex_dvd_index_of_normal _ _
    let h' : K →* D₁ := ((h u).comp K.subtype).codRestrict D₁ fun k => k.2
    let f : Unit → K → ZMod p := fun _ k => toAdd (κ (h' k)) + toAdd (κ (t (u, (k : N))))
    have hf : ∀ j, IsPolyMap p ((fun _ : Unit => 3) j) (f j) := fun _ =>
      ((IsPolyMap.hom (κ.comp h')).mono (by norm_num)).add ((hN3 u).comp K.subtype)
    have hz := card_zeros_system_ge (hN.to_subgroup K) hf 1 fun _ => by
      change toAdd (κ (h' 1)) + toAdd (κ (t (u, ((1 : K) : N)))) = 0
      rw [Subgroup.coe_one, hu, map_one, map_one, toAdd_one, add_zero]
    rw [Finset.univ_unique, Finset.sum_singleton] at hz
    have hinj : Nat.card {k : K // ∀ j, f j k = 0} ≤
        Nat.card {n : N // h u n * (t (u, n) : E) = 1} := by
      refine Nat.card_le_card_of_injective (fun k => ⟨(k.1 : N), ?_⟩) fun k k' hkk =>
        Subtype.ext (Subtype.ext (by have h' := congrArg Subtype.val hkk; exact h'))
      have h2 : κ (h' k.1 * t (u, ((k.1 : K) : N))) = κ 1 := by
        rw [map_mul, map_one]
        exact toAdd.injective (k.2 ())
      have h3 := congrArg Subtype.val (hκ h2)
      exact h3
    calc Nat.card N = K.index * Nat.card K := K.index_mul_card.symm
      _ ≤ D₁.index * (p ^ 3 * Nat.card {n : N // h u n * (t (u, n) : E) = 1}) :=
        Nat.mul_le_mul hidx (hz.trans (Nat.mul_le_mul_left _ hinj))
      _ = _ := (mul_assoc _ _ _).symm
  have hgood : Nat.card U ≤ p ^ 3 * Nat.card {u : U // t (u, 1) = 1} := by
    have hz := card_zeros_system_ge (ι := Unit) (k := fun _ => 3) hU (fun _ => hU3) 1 fun _ => by
      rw [h1, map_one, toAdd_one]
    rw [Finset.univ_unique, Finset.sum_singleton] at hz
    refine hz.trans (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective
      (fun u => ⟨u.1, hκ ?_⟩) fun u u' huu => Subtype.ext (by
        have h' := congrArg Subtype.val huu; exact h')))
    rw [map_one]
    exact toAdd.injective (u.2 ())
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
    _ ≤ p ^ 3 * Nat.card {u : U // t (u, 1) = 1} * Nat.card N := Nat.mul_le_mul_right _ hgood
    _ = p ^ 3 * Nat.card ({u : U // t (u, 1) = 1} × N) := by rw [Nat.card_prod, mul_assoc]
    _ ≤ p ^ 3 * (D₁.index * p ^ 3 * Nat.card {z : U × N // h z.1 z.2 * (t z : E) = 1}) :=
      Nat.mul_le_mul_left _ (hS.trans (Nat.mul_le_mul_left _ hinj))
    _ = _ := by ring

/-! ### 4. One joint system -/

/-- If translations change `F` by arbitrary `p`-th powers, the inputs with `F z` a `p`-th power are
at most `|E ^ p|` times as many as the solutions of `F z = 1`. -/
theorem card_pow_values_le {p : ℕ} {Z E : Type*} [CommGroup Z] [CommGroup E] [Finite Z] [Finite E]
    (F : Z → E) (hshift : ∀ e : E, ∃ s : Z, ∀ z, F (z * s) = F z * e ^ p) :
    Nat.card {z : Z // F z ∈ (powMonoidHom p : E →* E).range} ≤
      Nat.card (powMonoidHom p : E →* E).range * Nat.card {z : Z // F z = 1} := by
  have hs : ∀ r : (powMonoidHom p : E →* E).range, ∃ s : Z, ∀ z, F (z * s) = F z * (r : E)⁻¹ := by
    rintro ⟨_, e, rfl⟩
    obtain ⟨s, hs⟩ := hshift e⁻¹
    exact ⟨s, fun z => by rw [hs z, inv_pow]; rfl⟩
  choose s hs using hs
  rw [← Nat.card_prod]
  refine Nat.card_le_card_of_injective
    (fun z => (⟨F z.1, z.2⟩, ⟨z.1 * s ⟨F z.1, z.2⟩, by rw [hs, mul_inv_cancel]⟩)) ?_
  intro z z' hzz
  have h1 := congrArg Prod.fst hzz
  have h2 := congrArg Subtype.val (congrArg Prod.snd hzz)
  change z.1 * s ⟨F z.1, z.2⟩ = z'.1 * s ⟨F z'.1, z'.2⟩ at h2
  change (⟨F z.1, z.2⟩ : (powMonoidHom p : E →* E).range) = ⟨F z'.1, z'.2⟩ at h1
  rw [h1] at h2
  exact Subtype.ext (mul_right_cancel h2)

/-- **One joint system.** Let `D₁ ≤ E` have order `p` and let `F : Z → E` satisfy `F 1 = 1`.
For each character `χ : E →* Multiplicative (ZMod p)`, assume that `z ↦ toAdd (χ (F z))` has
degree at most three, and at most two when `χ` is trivial on `D₁`. Every such character kills
`E ^ p`, so the quadratic tests work modulo `D₁ E ^ p`. Let translations of `Z` change `F` by arbitrary
`p`-th powers. Then `F z = 1` has density at least `1 / (p ^ 2 * |E| * |E ⧸ D₁ E ^ p|)`. -/
theorem card_joint_ge {p : ℕ} [Fact p.Prime] {Z E : Type*} [CommGroup Z] [CommGroup E] [Finite Z]
    [Finite E] (hZ : IsPGroup p Z) (D₁ : Subgroup E) (hD₁ : Nat.card D₁ = p) (F : Z → E)
    (hF1 : F 1 = 1)
    (hquad : ∀ χ : E →* Multiplicative (ZMod p), (∀ d ∈ D₁, χ d = 1) →
      IsPolyMap p 2 fun z => toAdd (χ (F z)))
    (hcub : ∀ χ : E →* Multiplicative (ZMod p), IsPolyMap p 3 fun z => toAdd (χ (F z)))
    (hshift : ∀ e : E, ∃ s : Z, ∀ z, F (z * s) = F z * e ^ p) :
    Nat.card Z ≤ p ^ 2 * Nat.card E * (D₁ ⊔ (powMonoidHom p : E →* E).range).index *
      Nat.card {z : Z // F z = 1} := by
  set R : Subgroup E := (powMonoidHom p : E →* E).range with hR
  have hexp : ∀ S : Subgroup E, R ≤ S → ∀ x : E ⧸ S, x ^ p = 1 := fun S hS x => by
    obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective S x
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (hS ⟨e, rfl⟩)
  have hfill : Nat.card {z : Z // F z ∈ R} ≤ Nat.card R * Nat.card {z : Z // F z = 1} :=
    card_pow_values_le F hshift
  have hsys : ∀ (ι : Type) [Fintype ι] (χ : ι → E →* Multiplicative (ZMod p)) (k : ι → ℕ),
      (∀ j, IsPolyMap p (k j) fun z => toAdd (χ j (F z))) →
      (∀ e, (∀ j, χ j e = 1) → e ∈ R) →
      Nat.card Z ≤ p ^ (∑ j, k j) * (Nat.card R * Nat.card {z : Z // F z = 1}) := by
    intro ι _ χ k hk hsep
    refine (card_zeros_system_ge hZ hk 1 fun j => by rw [hF1, map_one, toAdd_one]).trans
      (Nat.mul_le_mul_left _ (le_trans ?_ hfill))
    exact Nat.card_le_card_of_injective
      (fun z => ⟨z.1, hsep _ fun j => toAdd.injective (z.2 j)⟩) fun z z' hzz =>
        Subtype.ext (by have h' := congrArg Subtype.val hzz; exact h')
  obtain ⟨k, hk, χ, hχ⟩ := exists_separating_family (hexp (D₁ ⊔ R) le_sup_right)
  have hidx : (D₁ ⊔ R).index = p ^ k := hk
  have hχS : ∀ e, (∀ i, (χ i).comp (QuotientGroup.mk' (D₁ ⊔ R)) e = 1) → e ∈ D₁ ⊔ R :=
    fun e he => (QuotientGroup.eq_one_iff e).mp (hχ _ he)
  have hχD : ∀ i, ∀ d ∈ D₁, (χ i).comp (QuotientGroup.mk' (D₁ ⊔ R)) d = 1 := fun i d hd => by
    have h0 : QuotientGroup.mk' (D₁ ⊔ R) d = 1 :=
      (QuotientGroup.eq_one_iff d).mpr (Subgroup.mem_sup_left hd)
    rw [MonoidHom.comp_apply, h0, map_one]
  have hE : Nat.card E = p ^ k * Nat.card (D₁ ⊔ R : Subgroup E) := by
    rw [← hidx, Subgroup.index_mul_card]
  rw [hidx]
  by_cases hDR : D₁ ≤ R
  · have hSR : D₁ ⊔ R = R := sup_eq_right.mpr hDR
    have h := hsys (Fin k) (fun i => (χ i).comp (QuotientGroup.mk' (D₁ ⊔ R))) (fun _ => 2)
      (fun i => hquad _ (hχD i)) fun e he => hSR ▸ hχS e he
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
    rw [hSR] at hE
    refine h.trans ?_
    have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    calc p ^ (k * 2) * (Nat.card R * Nat.card {z : Z // F z = 1})
        = 1 * (p ^ k * Nat.card R * p ^ k * Nat.card {z : Z // F z = 1}) := by ring
      _ ≤ p ^ 2 * (p ^ k * Nat.card R * p ^ k * Nat.card {z : Z // F z = 1}) :=
        Nat.mul_le_mul_right _ hp2
      _ = _ := by rw [hE]; ring
  · obtain ⟨d₀, hd₀, hd₀R⟩ := IsConcreteLE.not_le_iff_exists.mp hDR
    obtain ⟨l, -, ψ, hψ⟩ := exists_separating_family (hexp R le_rfl)
    obtain ⟨i₀, hi₀⟩ : ∃ i, ψ i (QuotientGroup.mk' R d₀) ≠ 1 := by
      by_contra hcon
      push Not at hcon
      exact hd₀R ((QuotientGroup.eq_one_iff d₀).mp (hψ _ hcon))
    let χ₀ : E →* Multiplicative (ZMod p) := (ψ i₀).comp (QuotientGroup.mk' R)
    have hχ₀R : ∀ r ∈ R, χ₀ r = 1 := fun r hr => by
      have h0 : QuotientGroup.mk' R r = 1 := (QuotientGroup.eq_one_iff r).mpr hr
      change ψ i₀ (QuotientGroup.mk' R r) = 1
      rw [h0, map_one]
    have hker : ∀ d ∈ D₁, χ₀ d = 1 → d = 1 := by
      have : Fact (Nat.card D₁).Prime := ⟨by rw [hD₁]; exact Fact.out⟩
      rcases (χ₀.comp D₁.subtype).ker.eq_bot_or_eq_top_of_prime_card with hb | ht
      · intro d hd hd1
        have h0 : (⟨d, hd⟩ : D₁) ∈ (χ₀.comp D₁.subtype).ker := hd1
        rw [hb, Subgroup.mem_bot] at h0
        exact congrArg Subtype.val h0
      · have h0 : (⟨d₀, hd₀⟩ : D₁) ∈ (χ₀.comp D₁.subtype).ker := ht ▸ Subgroup.mem_top _
        exact absurd h0 hi₀
    have h := hsys (Option (Fin k))
      (fun j => j.elim χ₀ fun i => (χ i).comp (QuotientGroup.mk' (D₁ ⊔ R)))
      (fun j => j.elim 3 fun _ => 2)
      (fun j => by
        cases j with
        | none => exact hcub χ₀
        | some i => exact hquad _ (hχD i))
      fun e he => by
        obtain ⟨d, hd, r, hr, rfl⟩ := Subgroup.mem_sup.mp (hχS e fun i => he (some i))
        have h0 : χ₀ (d * r) = 1 := he none
        rw [map_mul, hχ₀R r hr, mul_one] at h0
        rw [hker d hd h0, one_mul]
        exact hr
    rw [Fintype.sum_option] at h
    simp only [Option.elim_none, Option.elim_some, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at h
    have hcard : p * Nat.card R ≤ Nat.card (D₁ ⊔ R : Subgroup E) := by
      rw [← hD₁, ← Nat.card_prod]
      refine Nat.card_le_card_of_injective
        (fun x => ⟨(x.1 : E) * x.2, Subgroup.mul_mem_sup x.1.2 x.2.2⟩) fun x y hxy => ?_
      have hxy' : (x.1 : E) * x.2 = y.1 * y.2 := by
        have h' := congrArg Subtype.val hxy; exact h'
      have h0 := congrArg χ₀ hxy'
      rw [map_mul, map_mul, hχ₀R _ x.2.2, hχ₀R _ y.2.2, mul_one, mul_one] at h0
      have h1 : (x.1 : E) * (y.1 : E)⁻¹ = 1 :=
        hker _ (D₁.mul_mem x.1.2 (D₁.inv_mem y.1.2)) (by rw [map_mul, map_inv, h0, mul_inv_cancel])
      have h2 : (x.1 : E) = y.1 := mul_inv_eq_one.mp h1
      rw [h2] at hxy'
      exact Prod.ext (Subtype.ext h2) (Subtype.ext (mul_left_cancel hxy'))
    refine h.trans ?_
    calc p ^ (3 + k * 2) * (Nat.card R * Nat.card {z : Z // F z = 1})
        = p ^ 2 * p ^ k * p ^ k * Nat.card {z : Z // F z = 1} * (p * Nat.card R) := by ring
      _ ≤ p ^ 2 * p ^ k * p ^ k * Nat.card {z : Z // F z = 1} *
          Nat.card (D₁ ⊔ R : Subgroup E) := Nat.mul_le_mul_left _ hcard
      _ = _ := by rw [hE]; ring

end AmitClass3Rank2
