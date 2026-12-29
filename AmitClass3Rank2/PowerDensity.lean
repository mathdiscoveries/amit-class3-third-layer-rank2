/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.AbelianSampling
public import AmitClass3Rank2.HomDensity

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Ring

/-!
# Solutions of `a ^ n * (linear tail) * (cubic tail) = 1` in finite abelian `p`-groups

Let `A`, `D`, `V` be finite abelian `p`-groups with `D ≤ A` cyclic. Let `β : A → V → D` be a
bilinear pairing vanishing on `D` with values generating `D`. Let `τ : V → V → V → D` be
trilinear, alternating in the first two arguments and satisfying the Jacobi identity. Assume
`∀ x y, ∃ a, ∀ w, τ x y w = β a w`. Sections 11.1 to 11.3 bound the number of solutions
`(a, v) ∈ A × V ^ m` of

  `a ^ n * ∏ i, β a (v i) ^ b i * ∏ r l s, τ (v r) (v l) (v s) ^ c r l s = 1`

from below by `|V| ^ m`.

1. `card_solutions_of_density`: a density bound modulo the `n`-th powers of `D`, on the subgroup of
   those `a` with `a ^ n ∈ D`, gives a bound for exact solutions on all of `A`.
2. For finite abelian `p`-groups `V, W` and a pairing `Γ : V → W → ZMod (p ^ t)` of exponent
   `p ^ t` with `t ≥ 1`, `exists_split_of_pairing` splits off a cyclic factor in `Γ.range`.
   Lifting gives `y₀` and `U ≤ V` generating `V`, with `Γ(U, W)` killed by `p ^ b` for some
   `b ≤ t` such that `p ^ (t + b) ≤ |W[p ^ t]|`.
3. `card_zeros_power_tail_ge`: the bound `|V| ^ m`.
-/

public section

namespace AmitClass3Rank2

open Multiplicative

/-! ### From density modulo `n`-th powers to exact solutions -/

/-- Let `powE a` be the element of `D` with `ι (powE a) = a ^ n`, for `a` in the subgroup `E` of
elements with `a ^ n ∈ D`. A lower density bound for `powE a * F a x ∈ D ^ n` gives a lower bound
for the number of solutions of `a ^ n * F a x = 1`, when `F` does not change under translation of
`a` by `D`. -/
theorem card_solutions_of_density {A D X : Type*} [CommGroup A] [CommGroup D] [Finite A] [Finite D]
    [Finite X] (ι : D →* A) (hι : Function.Injective ι) (n : ℤ) (F : A → X → D)
    (hF : ∀ a d x, F (a * ι d) x = F a x)
    (powE : (ι.range.comap (zpowGroupHom n : A →* A)) →* D)
    (hpowE : ∀ a, ι (powE a) = (a : A) ^ n) {N : ℕ}
    (hN : Nat.card (ι.range.comap (zpowGroupHom n : A →* A)) =
      Nat.card (zpowGroupHom n : D →* D).range * N)
    (hdens : Nat.card (ι.range.comap (zpowGroupHom n : A →* A)) * Nat.card X ≤ N *
      Nat.card {ax : (ι.range.comap (zpowGroupHom n : A →* A)) × X //
        powE ax.1 * F ax.1 ax.2 ∈ (zpowGroupHom n : D →* D).range}) :
    Nat.card X ≤ Nat.card {ax : A × X // ax.1 ^ n * ι (F ax.1 ax.2) = 1} := by
  classical
  let E : Subgroup A := ι.range.comap (zpowGroupHom n : A →* A)
  let Dn : Subgroup D := (zpowGroupHom n : D →* D).range
  have := Fintype.ofFinite A
  have := Fintype.ofFinite D
  have := Fintype.ofFinite X
  have := Fintype.ofFinite E
  have hmem : ∀ d : D, ι d ∈ E := fun d => ⟨d ^ n, map_zpow ι d n⟩
  let incl : D →* E := ι.codRestrict E hmem
  have hpow : ∀ d : D, powE (incl d) = d ^ n := fun d => hι <| by
    rw [hpowE, map_zpow]; rfl
  let shift : E × X → D → E × X := fun ax d => (ax.1 * incl d, ax.2)
  have hfill := card_filter_le_mul_card_zeros_of_shift
    (F := fun ax : E × X => powE ax.1 * F ax.1 ax.2) (shift := shift)
    (L := fun _ => (zpowGroupHom n : D →* D))
    (S := Finset.univ.filter fun ax : E × X => powE ax.1 * F ax.1 ax.2 ∈ Dn) (M := Dn)
    (fun d => by
      refine Function.bijective_iff_has_inverse.mpr ⟨fun ax => shift ax d⁻¹, fun ax => ?_,
        fun ax => ?_⟩
      · exact Prod.ext (by simp only [shift, map_inv, mul_inv_cancel_right]) rfl
      · exact Prod.ext (by simp only [shift, map_inv, inv_mul_cancel_right]) rfl)
    (fun ax d => by
      have h1 : F ((ax.1 * incl d : E) : A) ax.2 = F ax.1 ax.2 := hF ax.1 d ax.2
      change powE (ax.1 * incl d) * F ((ax.1 * incl d : E) : A) ax.2 =
        powE ax.1 * F ax.1 ax.2 * d ^ n
      rw [h1, map_mul, hpow, mul_assoc, mul_assoc, mul_comm (d ^ n)])
    (fun ax hax => ⟨(Finset.mem_filter.mp hax).2, le_rfl⟩)
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card] at hfill
  have hinj : Nat.card {ax : E × X // powE ax.1 * F ax.1 ax.2 = 1} ≤
      Nat.card {ax : A × X // ax.1 ^ n * ι (F ax.1 ax.2) = 1} := by
    refine Nat.card_le_card_of_injective
      (fun ax => ⟨((ax.1.1 : A), ax.1.2), ?_⟩) fun a b hab => ?_
    · rw [← hpowE, ← map_mul, ax.2, map_one]
    · have h : ((a.1.1 : A), a.1.2) = ((b.1.1 : A), b.1.2) := by
        have h' := congrArg Subtype.val hab; exact h'
      have h₁ : (a.1.1 : A) = b.1.1 := by have h' := congrArg Prod.fst h; exact h'
      have h₂ : a.1.2 = b.1.2 := by have h' := congrArg Prod.snd h; exact h'
      exact Subtype.ext (Prod.ext (Subtype.ext h₁) h₂)
  have hpos : 0 < Nat.card E := Nat.card_pos
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc Nat.card E * Nat.card X
      ≤ N * Nat.card {ax : E × X // powE ax.1 * F ax.1 ax.2 ∈ Dn} := hdens
    _ ≤ N * (Nat.card Dn * Nat.card {ax : E × X // powE ax.1 * F ax.1 ax.2 = 1}) :=
        Nat.mul_le_mul_left _ hfill
    _ = Nat.card E * Nat.card {ax : E × X // powE ax.1 * F ax.1 ax.2 = 1} := by
        have h : Nat.card E = Nat.card Dn * N := hN
        rw [h]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hinj

/-- The subgroup of elements whose `n`-th power lies in `ι D` has order `|D|` times the number of
elements of `A ⧸ ι D` killed by `n`. -/
theorem card_comap_zpow_range {A D : Type*} [CommGroup A] [CommGroup D] [Finite A]
    (ι : D →* A) (hι : Function.Injective ι) (n : ℤ) :
    Nat.card (ι.range.comap (zpowGroupHom n : A →* A)) =
      Nat.card D * Nat.card (zpowGroupHom n : A ⧸ ι.range →* A ⧸ ι.range).ker := by
  let E : Subgroup A := ι.range.comap (zpowGroupHom n : A →* A)
  let f : E →* A ⧸ ι.range := (QuotientGroup.mk' ι.range).comp E.subtype
  have hpow : ∀ a : A, (QuotientGroup.mk' ι.range a) ^ n = 1 ↔ a ∈ E := fun a => by
    rw [← map_zpow]
    exact QuotientGroup.eq_one_iff (a ^ n)
  have hrange : f.range = (zpowGroupHom n : A ⧸ ι.range →* A ⧸ ι.range).ker := by
    ext w
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective ι.range w
    rw [MonoidHom.mem_ker]
    constructor
    · rintro ⟨e, he⟩
      have h := (hpow e).mpr e.2
      change (QuotientGroup.mk' ι.range a) ^ n = 1
      rw [← he]; exact h
    · intro h
      exact ⟨⟨a, (hpow a).mp h⟩, rfl⟩
  have hmem : ∀ d : D, ι d ∈ E := fun d => ⟨d ^ n, map_zpow ι d n⟩
  have hker : Nat.card f.ker = Nat.card D := by
    refine (Nat.card_eq_of_bijective (fun d : D => (⟨⟨ι d, hmem d⟩,
      (QuotientGroup.eq_one_iff (ι d)).mpr ⟨d, rfl⟩⟩ : f.ker)) ⟨fun d e hde => ?_, ?_⟩).symm
    · exact hι (congrArg (fun z : f.ker => (z.1 : A)) hde)
    · rintro ⟨⟨a, haE⟩, ha⟩
      obtain ⟨d, rfl⟩ := (QuotientGroup.eq_one_iff a).mp ha
      exact ⟨d, rfl⟩
  have h := Subgroup.card_ker_mul_card_range f
  rw [hker, hrange] at h
  exact h.symm

/-- The quotient of a finite cyclic `p`-group by its `n`-th powers is `ZMod (p ^ t)`. -/
theorem exists_hom_zmod_ker_zpow {p : ℕ} [Fact p.Prime] {D : Type*} [CommGroup D] [Finite D]
    (hD : IsPGroup p D) (hcyc : IsCyclic D) (n : ℤ) :
    ∃ (t : ℕ) (π : D →* Multiplicative (ZMod (p ^ t))), Function.Surjective π ∧
      (∀ d, π d = 1 ↔ d ∈ (zpowGroupHom n : D →* D).range) ∧ (p : ℤ) ^ t ∣ n ∧
      Nat.card D = Nat.card (zpowGroupHom n : D →* D).range * p ^ t := by
  let Dn : Subgroup D := (zpowGroupHom n : D →* D).range
  have hq : IsCyclic (D ⧸ Dn) :=
    isCyclic_of_surjective (QuotientGroup.mk' Dn) (QuotientGroup.mk'_surjective Dn)
  obtain ⟨t, ht, ⟨e⟩⟩ := exists_mulEquiv_zmod_pow_of_isCyclic (hD.to_quotient Dn) hq
  let π : D →* Multiplicative (ZMod (p ^ t)) := e.toMonoidHom.comp (QuotientGroup.mk' Dn)
  have hsurj : Function.Surjective π := e.surjective.comp (QuotientGroup.mk'_surjective Dn)
  have hker : ∀ d, π d = 1 ↔ d ∈ Dn := fun d => by
    change e (QuotientGroup.mk' Dn d) = 1 ↔ _
    rw [map_eq_one_iff e e.injective]
    exact QuotientGroup.eq_one_iff d
  refine ⟨t, π, hsurj, hker, ?_, ?_⟩
  · obtain ⟨d, hd⟩ := hsurj (ofAdd (1 : ZMod (p ^ t)))
    have h := (hker (d ^ n)).mpr ⟨d, rfl⟩
    rw [map_zpow, hd, ← ofAdd_zsmul, ofAdd_eq_one, zsmul_eq_mul, mul_one] at h
    have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd n (p ^ t)).mp h
    exact_mod_cast h'
  · have h := Subgroup.card_eq_card_quotient_mul_card_subgroup Dn
    rw [ht, mul_comm] at h
    exact h

/-! ### Splitting a pairing of full exponent -/

/-- If the pairing `Γ : V → Hom(W, ZMod (p ^ t))` is not killed by `p ^ (t - 1)`, then `V` is
generated by one element `y₀` and a subgroup `U` whose pairing with `W` is killed by `p ^ b`, and
`p ^ (t + b)` is at most the number of elements of `W` killed by `p ^ t`. -/
theorem exists_split_of_pairing {p : ℕ} [Fact p.Prime] {V W : Type*} [CommGroup V] [CommGroup W]
    [Finite V] [Finite W] (hV : IsPGroup p V) (hW : IsPGroup p W) {t : ℕ} (ht : 1 ≤ t)
    (Γ : V →* W →* Multiplicative (ZMod (p ^ t)))
    (hΓ : ∃ v w, Γ v w ^ p ^ (t - 1) ≠ 1) :
    ∃ (y₀ : V) (U : Subgroup V) (b : ℕ), b ≤ t ∧
      p ^ (t + b) ≤ Nat.card {w : W // w ^ p ^ t = 1} ∧
      (∀ v : V, ∃ s : ℕ, ∃ u ∈ U, v = y₀ ^ s * u) ∧
      ∀ u ∈ U, ∀ w, Γ u w ^ p ^ b = 1 := by
  have : NeZero (p ^ t) := ⟨pow_ne_zero t (Fact.out : p.Prime).ne_zero⟩
  have hfin : Finite (W →* Multiplicative (ZMod (p ^ t))) :=
    Finite.of_injective (fun f : W →* Multiplicative (ZMod (p ^ t)) => (f : W → _))
      DFunLike.coe_injective
  have hP : IsPGroup p Γ.range := hV.of_surjective Γ.rangeRestrict Γ.rangeRestrict_surjective
  have hexp : ∀ φ : Γ.range, φ ^ p ^ t = 1 := fun φ => by
    refine Subtype.ext (MonoidHom.ext fun w => ?_)
    change (φ : W →* Multiplicative (ZMod (p ^ t))) w ^ p ^ t = 1
    rw [← ofAdd_toAdd ((φ : W →* Multiplicative (ZMod (p ^ t))) w), ← ofAdd_nsmul, ofAdd_eq_one,
      nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hnon : ∃ φ : Γ.range, φ ^ p ^ (t - 1) ≠ 1 := by
    obtain ⟨v, w, hvw⟩ := hΓ
    refine ⟨Γ.rangeRestrict v, fun h => hvw ?_⟩
    exact DFunLike.congr_fun (congrArg Subtype.val h) w
  obtain ⟨δ, P₀, b, hbt, hcard, hP₀, e, he⟩ := exists_cyclic_direct_factor_of_exp hP ht hexp hnon
  obtain ⟨y₀, hy₀⟩ := Γ.rangeRestrict_surjective δ
  refine ⟨y₀, P₀.comap Γ.rangeRestrict, b, hbt, ?_, fun v => ?_, fun u hu w => ?_⟩
  · rw [← card_hom_zmod_pow_eq_card_torsion hW t]
    exact hcard.trans (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
  · obtain ⟨⟨s, x⟩, hsx⟩ := e.surjective (Γ.rangeRestrict v)
    refine ⟨s.val, (y₀ ^ s.val)⁻¹ * v, ?_, (mul_inv_cancel_left _ _).symm⟩
    change Γ.rangeRestrict ((y₀ ^ s.val)⁻¹ * v) ∈ P₀
    rw [map_mul, map_inv, map_pow, hy₀, ← hsx, he, inv_mul_cancel_left]
    exact x.2
  · have h := hP₀ _ hu
    exact DFunLike.congr_fun (congrArg Subtype.val h) w

/-- An element of `ZMod (p ^ t)` killed by `p ^ b` has a representative divisible by
`p ^ (t - b)`. -/
theorem dvd_val_of_pow_eq_one {p : ℕ} [Fact p.Prime] {t b : ℕ} (hbt : b ≤ t)
    {z : Multiplicative (ZMod (p ^ t))} (hz : z ^ p ^ b = 1) :
    (p : ℤ) ^ (t - b) ∣ ((toAdd z).val : ℤ) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  have h : ((p ^ b * (toAdd z).val : ℕ) : ZMod (p ^ t)) = 0 := by
    rw [← ofAdd_toAdd z, ← ofAdd_nsmul, ofAdd_eq_one, nsmul_eq_mul] at hz
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    exact hz
  rw [ZMod.natCast_eq_zero_iff] at h
  have hsplit : p ^ t = p ^ b * p ^ (t - b) := by rw [← pow_add, Nat.add_sub_of_le hbt]
  exact_mod_cast Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos b) ((dvd_of_eq hsplit.symm).trans h)

/-! ### The bound for power, linear tail and cubic tail -/

/-- **Sections 11.1 to 11.3.** The equation `a ^ n * lam a v * κ v v v = 1` has at least `|V| ^ m`
solutions in `A × V ^ m`. Here `lam` is a combination of the pairing `β` and `κ` a combination of
the alternating trilinear map `τ`. -/
theorem card_zeros_power_tail_ge {p : ℕ} [Fact p.Prime] {A D V : Type*}
    [CommGroup A] [CommGroup D] [CommGroup V] [Finite A] [Finite D] [Finite V]
    (hA : IsPGroup p A) (hD : IsPGroup p D) (hV : IsPGroup p V) (hcyc : IsCyclic D)
    (ι : D →* A) (hι : Function.Injective ι)
    (β : A →* V →* D) (hβι : ∀ d v, β (ι d) v = 1)
    (hβgen : Subgroup.closure {d : D | ∃ a v, β a v = d} = ⊤)
    (τ : V →* V →* V →* D) (hτβ : ∀ x y, ∃ a, ∀ w, τ x y w = β a w)
    (hτself : ∀ u w, τ u u w = 1) (hτjac : ∀ u v w, τ u v w * τ v w u * τ w u v = 1)
    {m : ℕ} (n : ℤ) (lam : A →* (Fin m → V) →* D) (b : Fin m → ℤ)
    (hlam : ∀ a v, lam a v = ∏ i, β a (v i) ^ b i)
    (κ : (Fin m → V) →* (Fin m → V) →* (Fin m → V) →* D) (c : Fin m → Fin m → Fin m → ℤ)
    (hκ : ∀ v₁ v₂ v₃, κ v₁ v₂ v₃ = ∏ r, ∏ l, ∏ s, τ (v₁ r) (v₂ l) (v₃ s) ^ c r l s) :
    Nat.card (Fin m → V) ≤ Nat.card {av : A × (Fin m → V) //
      av.1 ^ n * ι (lam av.1 av.2 * κ av.2 av.2 av.2) = 1} := by
  have hp : p.Prime := Fact.out
  obtain ⟨t, π, hπsurj, hπker, htn, hcardD⟩ := exists_hom_zmod_ker_zpow hD hcyc n
  have hWP : IsPGroup p (A ⧸ ι.range) := hA.to_quotient ι.range
  obtain ⟨rW, hrW⟩ := (hWP.to_subgroup
    (zpowGroupHom n : A ⧸ ι.range →* A ⧸ ι.range).ker).exists_card_eq
  let E : Subgroup A := ι.range.comap (zpowGroupHom n : A →* A)
  let powE : E →* D := (MonoidHom.ofInjective hι).symm.toMonoidHom.comp
    (((zpowGroupHom n : A →* A).comp E.subtype).codRestrict ι.range fun a => a.2)
  have hpowE : ∀ a, ι (powE a) = (a : A) ^ n := fun a =>
    MonoidHom.apply_ofInjective_symm hι ⟨(a : A) ^ n, a.2⟩
  have hlamι : ∀ d v, lam (ι d) v = 1 := fun d v => by
    rw [hlam]
    exact Finset.prod_eq_one fun i _ => by rw [hβι, one_zpow]
  refine card_solutions_of_density ι hι n (fun a v => lam a v * κ v v v)
    (fun a d v => by rw [map_mul, MonoidHom.mul_apply, hlamι, mul_one]) powE hpowE
    (N := p ^ (t + rW)) ?_ ?_
  · rw [card_comap_zpow_range ι hι n, hrW, hcardD, pow_add, mul_assoc]
  let aHom : E →* Multiplicative (ZMod (p ^ t)) := π.comp powE
  let bHom : E →* (Fin m → V) →* Multiplicative (ZMod (p ^ t)) :=
    ((MonoidHom.compHom π).comp lam).comp E.subtype
  let tHom : (Fin m → V) →* (Fin m → V) →* (Fin m → V) →* Multiplicative (ZMod (p ^ t)) :=
    (MonoidHom.compHom (MonoidHom.compHom π)).comp κ
  have hiff : ∀ av : E × (Fin m → V),
      toAdd (tHom av.2 av.2 av.2) + toAdd (aHom av.1) + toAdd (bHom av.1 av.2) = 0 ↔
        powE av.1 * (lam av.1 av.2 * κ av.2 av.2 av.2) ∈ (zpowGroupHom n : D →* D).range := by
    intro av
    rw [← hπker, ← toAdd_mul, ← toAdd_mul, toAdd_eq_zero, map_mul, map_mul]
    change π (κ av.2 av.2 av.2) * π (powE av.1) * π (lam av.1 av.2) = 1 ↔ _
    rw [mul_comm (π (κ av.2 av.2 av.2)), mul_assoc, mul_comm (π (κ av.2 av.2 av.2))]
  have hcount : Nat.card {av : E × (Fin m → V) //
        powE av.1 * (lam av.1 av.2 * κ av.2 av.2 av.2) ∈ (zpowGroupHom n : D →* D).range} =
      Nat.card {av : E × (Fin m → V) //
        toAdd (tHom av.2 av.2 av.2) + toAdd (aHom av.1) + toAdd (bHom av.1 av.2) = 0} :=
    (Nat.card_congr (Equiv.subtypeEquivRight hiff)).symm
  change Nat.card E * Nat.card (Fin m → V) ≤ p ^ (t + rW) * Nat.card {av : E × (Fin m → V) //
    powE av.1 * (lam av.1 av.2 * κ av.2 av.2 av.2) ∈ (zpowGroupHom n : D →* D).range}
  rw [hcount]
  have hEP : IsPGroup p E := hA.to_subgroup E
  have hVm : IsPGroup p (Fin m → V) := by
    obtain ⟨k, hk⟩ := isPGroup_iff_exists_pow_pow_eq_one.mp hV
    exact isPGroup_iff_exists_pow_pow_eq_one.mpr ⟨k, fun u => funext fun i => hk (u i)⟩
  by_cases h2t : 2 * t ≤ rW
  · refine (card_zeros_hom_cubic_ge hEP hVm t aHom bHom tHom).trans ?_
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos (by omega))
  have ht : 1 ≤ t := by omega
  let Γ : V →* (A ⧸ ι.range) →* Multiplicative (ZMod (p ^ t)) :=
    { toFun := fun v => QuotientGroup.lift ι.range (π.comp (β.flip v)) (by
        rintro _ ⟨d, rfl⟩
        change π (β (ι d) v) = 1
        rw [hβι, map_one])
      map_one' := by
        refine MonoidHom.ext fun w => ?_
        obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective ι.range w
        change π (β a 1) = 1
        rw [map_one, map_one]
      map_mul' := fun v₁ v₂ => by
        refine MonoidHom.ext fun w => ?_
        obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective ι.range w
        change π (β a (v₁ * v₂)) = π (β a v₁) * π (β a v₂)
        rw [map_mul, map_mul] }
  have hΓ : ∀ a v, Γ v (QuotientGroup.mk' ι.range a) = π (β a v) := fun _ _ => rfl
  have hfull : ∃ v w, Γ v w ^ p ^ (t - 1) ≠ 1 := by
    by_contra hall
    push Not at hall
    have hle : (⊤ : Subgroup D) ≤ ((powMonoidHom (p ^ (t - 1))).comp π).ker := by
      rw [← hβgen, Subgroup.closure_le]
      rintro _ ⟨a, v, rfl⟩
      exact hall v (QuotientGroup.mk' ι.range a)
    obtain ⟨d, hd⟩ := hπsurj (ofAdd (1 : ZMod (p ^ t)))
    have h : π d ^ p ^ (t - 1) = 1 := hle (Subgroup.mem_top d)
    rw [hd, ← ofAdd_nsmul, ofAdd_eq_one, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff,
      Nat.pow_dvd_pow_iff_le_right hp.one_lt] at h
    omega
  obtain ⟨y₀, U, b', hbt, hcard, hgen, hU⟩ := exists_split_of_pairing hV hWP ht Γ hfull
  have htb : t + b' ≤ rW := by
    refine (Nat.pow_le_pow_iff_right hp.one_lt).mp (hcard.trans ?_)
    rw [← hrW]
    obtain ⟨k, hk⟩ := htn
    refine Nat.card_le_card_of_injective (fun w => ⟨w.1, ?_⟩)
      fun a b hab => Subtype.ext (by have h := congrArg Subtype.val hab; exact h)
    change w.1 ^ n = 1
    have h : (p : ℤ) ^ t = ((p ^ t : ℕ) : ℤ) := by push_cast; rfl
    rw [hk, h, zpow_mul, zpow_natCast, w.2, one_zpow]
  -- `H` is the subgroup of `D` on which the reduction is killed by `p ^ b'`.
  let H : Subgroup D := ((powMonoidHom (p ^ b')).comp π).ker
  have hout : ∀ x y, ∀ u ∈ U, τ x y u ∈ H := fun x y u hu => by
    obtain ⟨a, ha⟩ := hτβ x y
    rw [ha]
    exact hU u hu (QuotientGroup.mk' ι.range a)
  have htwo : ∀ v₁ v₂ v₃, (v₁ ∈ U ∧ v₂ ∈ U) ∨ (v₁ ∈ U ∧ v₃ ∈ U) ∨ (v₂ ∈ U ∧ v₃ ∈ U) →
      τ v₁ v₂ v₃ ∈ H := by
    rintro v₁ v₂ v₃ (⟨h₁, h₂⟩ | ⟨_, h₃⟩ | ⟨_, h₃⟩)
    · have h := hτjac v₁ v₂ v₃
      rw [mul_assoc] at h
      rw [eq_inv_of_mul_eq_one_left h]
      exact H.inv_mem (H.mul_mem (hout v₂ v₃ v₁ h₁) (hout v₃ v₁ v₂ h₂))
    · exact hout v₁ v₂ v₃ h₃
    · exact hout v₁ v₂ v₃ h₃
  refine card_zeros_hom_split_ge hEP hV ht hbt htb y₀ U hgen aHom bHom tHom ?_ ?_
  · intro a₁ a₂ a₃
    change π (κ (Pi.mulSingle a₁ y₀) (Pi.mulSingle a₂ y₀) (Pi.mulSingle a₃ y₀)) = 1
    rw [hκ, Finset.prod_eq_one, map_one]
    refine fun r _ => Finset.prod_eq_one fun l _ => Finset.prod_eq_one fun s _ => ?_
    by_cases h₁ : r = a₁
    · by_cases h₂ : l = a₂
      · subst h₁; subst h₂
        rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same, hτself, one_zpow]
      · rw [Pi.mulSingle_eq_of_ne h₂, map_one, MonoidHom.one_apply, one_zpow]
    · rw [Pi.mulSingle_eq_of_ne h₁, map_one, MonoidHom.one_apply, MonoidHom.one_apply, one_zpow]
  · intro v₁ v₂ v₃ hv
    refine dvd_val_of_pow_eq_one hbt ?_
    have hmem : κ v₁ v₂ v₃ ∈ H := by
      rw [hκ]
      refine H.prod_mem fun r _ => H.prod_mem fun l _ => H.prod_mem fun s _ =>
        H.zpow_mem (htwo _ _ _ ?_) _
      rcases hv with ⟨h₁, h₂⟩ | ⟨h₁, h₃⟩ | ⟨h₂, h₃⟩
      · exact Or.inl ⟨h₁ r, h₂ l⟩
      · exact Or.inr (Or.inl ⟨h₁ r, h₃ s⟩)
      · exact Or.inr (Or.inr ⟨h₂ l, h₃ s⟩)
    exact hmem

end AmitClass3Rank2
