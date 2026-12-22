/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.AbelianSampling
public import AmitClass3Rank2.ScalarDensity
public import AmitClass3Rank2.SplitDensity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Densities of cubic-plus-linear equations on finite abelian `p`-groups

The scalar bounds of Sections 11.1 and 11.3, restated for homomorphisms on abstract finite abelian
`p`-groups. For `a : E →* ZMod (p ^ t)`, `b : E →* W →* ZMod (p ^ t)` and a trilinear map
`T : W →* W →* W →* ZMod (p ^ t)`, the equation is `T w w w + a x + b x w = 0`.

1. `density_of_pullback`: a density bound can be checked after a surjective homomorphism.
2. `density_of_genHom`: the equation can be checked on coordinates in generators of `E` and `W`.
3. `card_zeros_hom_cubic_ge`: density at least `p ^ (-3t)` without further hypotheses.
4. `card_zeros_hom_split_ge`: density at least `p ^ (-(t + rW))` when `W = V ^ m`, `V` is generated
   by `y₀` and `U`, the map `T` vanishes on the coordinate copies of `y₀`, and `T` is divisible by
   `p ^ (t - b)` as soon as two arguments have all their coordinates in `U`.
-/

public section

namespace AmitClass3Rank2

open MvPolynomial Multiplicative

/-- **Exact proportionality along a surjective homomorphism.** The preimage of a set under a
surjective homomorphism has the same relative size as the set itself, because every fibre has
the same cardinality. -/
theorem card_pullback_mul {H K : Type*} [Group H] [Group K] [Finite H] [Finite K]
    (φ : H →* K) (hsurj : Function.Surjective φ) (P : K → Prop) :
    Nat.card K * Nat.card {h : H // P (φ h)} = Nat.card H * Nat.card {k : K // P k} := by
  classical
  have := Fintype.ofFinite H
  have := Fintype.ofFinite K
  have h := card_filter_of_surjective_hom φ hsurj P
  rw [← Fintype.card_subtype, ← Fintype.card_subtype] at h
  simpa only [Nat.card_eq_fintype_card] using h

/-- A lower density bound holds on `H` iff it holds on a quotient through which the set factors. -/
theorem density_of_pullback {H K : Type*} [Group H] [Group K] [Finite H] [Finite K]
    (φ : H →* K) (hsurj : Function.Surjective φ) (P : K → Prop) (c : ℕ) :
    Nat.card H ≤ c * Nat.card {h : H // P (φ h)} ↔ Nat.card K ≤ c * Nat.card {k : K // P k} := by
  have hkey : Nat.card K * Nat.card {h : H // P (φ h)} =
      Nat.card H * Nat.card {k : K // P k} := card_pullback_mul φ hsurj P
  have hH : 0 < Nat.card H := Nat.card_pos
  have hK : 0 < Nat.card K := Nat.card_pos
  constructor
  · intro h
    refine Nat.le_of_mul_le_mul_left ?_ hH
    calc Nat.card H * Nat.card K
        ≤ (c * Nat.card {h : H // P (φ h)}) * Nat.card K := Nat.mul_le_mul_right _ h
      _ = c * (Nat.card K * Nat.card {h : H // P (φ h)}) := by ring
      _ = Nat.card H * (c * Nat.card {k : K // P k}) := by rw [hkey]; ring
  · intro h
    refine Nat.le_of_mul_le_mul_left ?_ hK
    calc Nat.card K * Nat.card H
        ≤ (c * Nat.card {k : K // P k}) * Nat.card H := Nat.mul_le_mul_right _ h
      _ = c * (Nat.card H * Nat.card {k : K // P k}) := by ring
      _ = Nat.card K * (c * Nat.card {h : H // P (φ h)}) := by rw [← hkey]; ring

/-- Coordinatewise reduction `(ZMod (p ^ E)) ^ N → (ZMod (p ^ t)) ^ N`. -/
private def castVec (p : ℕ) {t E : ℕ} (hle : t ≤ E) (N : ℕ) :
    Multiplicative (Fin N → ZMod (p ^ E)) →* Multiplicative (Fin N → ZMod (p ^ t)) :=
  AddMonoidHom.toMultiplicative
    ((ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ t))).toAddMonoidHom.compLeft (Fin N))

private theorem castVec_apply (p : ℕ) {t E : ℕ} (hle : t ≤ E) (N : ℕ) (z : Fin N → ZMod (p ^ E)) :
    castVec p hle N (ofAdd z) =
      ofAdd fun i => ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ t)) (z i) := rfl

private theorem castVec_surjective (p : ℕ) [Fact p.Prime] {t E : ℕ} (hle : t ≤ E) (N : ℕ) :
    Function.Surjective (castVec p hle N) := by
  have : NeZero (p ^ t) := ⟨pow_ne_zero t (Fact.out : p.Prime).ne_zero⟩
  intro z
  refine ⟨ofAdd fun i => (((toAdd z) i).val : ZMod (p ^ E)), ?_⟩
  rw [castVec_apply]
  apply toAdd.injective
  funext i
  rw [toAdd_ofAdd, map_natCast, ZMod.natCast_zmod_val]

/-- The equation on `E × W` has at least the density of its coordinate form in generators. -/
theorem density_of_genHom {p : ℕ} [Fact p.Prime] {E W : Type*} [CommGroup E] [CommGroup W]
    [Finite E] [Finite W] {t E₁ E₂ M N : ℕ} (hle₁ : t ≤ E₁) (hle₂ : t ≤ E₂)
    (gE : Fin M → E) (hgE : ∀ i, gE i ^ (p ^ E₁) = 1)
    (gW : Fin N → W) (hgW : ∀ j, gW j ^ (p ^ E₂) = 1)
    (hsurjE : haveI : NeZero (p ^ E₁) := ⟨pow_ne_zero E₁ (Fact.out : p.Prime).ne_zero⟩
      Function.Surjective (genHom gE hgE))
    (hsurjW : haveI : NeZero (p ^ E₂) := ⟨pow_ne_zero E₂ (Fact.out : p.Prime).ne_zero⟩
      Function.Surjective (genHom gW hgW))
    (aHom : E →* Multiplicative (ZMod (p ^ t)))
    (bHom : E →* W →* Multiplicative (ZMod (p ^ t)))
    (tHom : W →* W →* W →* Multiplicative (ZMod (p ^ t))) (c : ℕ)
    (hc : (p ^ t) ^ (N + M) ≤ c *
      Nat.card {zx : (Fin N → ZMod (p ^ t)) × (Fin M → ZMod (p ^ t)) //
        evalCubicLinear (p ^ t) (cubicPoly tHom gW)
          (fun i => ((toAdd (aHom (gE i))).val : ℤ)) (fun i => linPoly (bHom (gE i)) gW)
          zx.1 zx.2 = 0}) :
    Nat.card E * Nat.card W ≤ c *
      Nat.card {xw : E × W //
        toAdd (tHom xw.2 xw.2 xw.2) + toAdd (aHom xw.1) + toAdd (bHom xw.1 xw.2) = 0} := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ E₁) := ⟨pow_ne_zero E₁ hp.ne_zero⟩
  have : NeZero (p ^ E₂) := ⟨pow_ne_zero E₂ hp.ne_zero⟩
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  have : Finite (Multiplicative (Fin M → ZMod (p ^ E₁)) × Multiplicative (Fin N → ZMod (p ^ E₂))) :=
    inferInstance
  let φ₁ := MonoidHom.prodMap (genHom gE hgE) (genHom gW hgW)
  let φ₂ := MonoidHom.prodMap (castVec p hle₁ M) (castVec p hle₂ N)
  have hφ₁ : Function.Surjective φ₁ := Function.Surjective.prodMap hsurjE hsurjW
  have hφ₂ : Function.Surjective φ₂ :=
    Function.Surjective.prodMap (castVec_surjective p hle₁ M) (castVec_surjective p hle₂ N)
  let P₁ : E × W → Prop := fun xw =>
    toAdd (tHom xw.2 xw.2 xw.2) + toAdd (aHom xw.1) + toAdd (bHom xw.1 xw.2) = 0
  let P₂ : Multiplicative (Fin M → ZMod (p ^ t)) × Multiplicative (Fin N → ZMod (p ^ t)) → Prop :=
    fun xz => evalCubicLinear (p ^ t) (cubicPoly tHom gW)
      (fun i => ((toAdd (aHom (gE i))).val : ℤ)) (fun i => linPoly (bHom (gE i)) gW)
      (toAdd xz.2) (toAdd xz.1) = 0
  have heq : ∀ h, P₁ (φ₁ h) = P₂ (φ₂ h) := by
    rintro ⟨x, z⟩
    have ht := map_cubic_genHom_cast hle₂ gW hgW tHom (toAdd z)
    have hb := map_bilin_genHom_cast hle₁ hle₂ gE hgE gW hgW bHom (toAdd x) (toAdd z)
    have ha := map_genHom_cast hle₁ gE hgE aHom (toAdd x)
    have hval : toAdd (tHom (genHom gW hgW z) (genHom gW hgW z) (genHom gW hgW z)) +
        toAdd (aHom (genHom gE hgE x)) + toAdd (bHom (genHom gE hgE x) (genHom gW hgW z)) =
        evalCubicLinear (p ^ t) (cubicPoly tHom gW)
          (fun i => ((toAdd (aHom (gE i))).val : ℤ)) (fun i => linPoly (bHom (gE i)) gW)
          (fun j => ZMod.castHom (pow_dvd_pow p hle₂) (ZMod (p ^ t)) (toAdd z j))
          (fun i => ZMod.castHom (pow_dvd_pow p hle₁) (ZMod (p ^ t)) (toAdd x i)) := by
      rw [ofAdd_toAdd] at ht hb ha
      rw [ofAdd_toAdd] at hb
      have hlin : evalMod (p ^ t)
          (fun i => ZMod.castHom (pow_dvd_pow p hle₁) (ZMod (p ^ t)) (toAdd x i))
          (linPoly aHom gE) =
          ∑ i, ZMod.castHom (pow_dvd_pow p hle₁) (ZMod (p ^ t)) (toAdd x i) *
            (((toAdd (aHom (gE i))).val : ℤ) : ZMod (p ^ t)) := by
        unfold linPoly evalMod
        simp only [map_sum, map_mul, map_C, map_X, eval_C, eval_X, Int.coe_castRingHom]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [ht, hb, ha, hlin, add_assoc, ← Finset.sum_add_distrib]
      unfold evalCubicLinear
      exact congrArg _ (Finset.sum_congr rfl fun i _ => (mul_add _ _ _).symm)
    exact congrArg (· = 0) hval
  have hset : Nat.card {h // P₁ (φ₁ h)} = Nat.card {h // P₂ (φ₂ h)} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun h => (heq h).to_iff)
  have h₁ := density_of_pullback φ₁ hφ₁ P₁ c
  have h₂ := density_of_pullback φ₂ hφ₂ P₂ c
  rw [hset] at h₁
  have hgoal := h₁.mp (h₂.mpr ?_)
  · rwa [Nat.card_prod] at hgoal
  · have hcard : Nat.card (Multiplicative (Fin M → ZMod (p ^ t)) ×
        Multiplicative (Fin N → ZMod (p ^ t))) = (p ^ t) ^ (N + M) := by
      have hone : ∀ n : ℕ, Nat.card (Multiplicative (Fin n → ZMod (p ^ t))) = (p ^ t) ^ n :=
        fun n => by
          rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
      rw [Nat.card_prod, hone, hone, ← pow_add, add_comm]
    have hswap : Nat.card {xz // P₂ xz} =
        Nat.card {zx : (Fin N → ZMod (p ^ t)) × (Fin M → ZMod (p ^ t)) //
          evalCubicLinear (p ^ t) (cubicPoly tHom gW)
            (fun i => ((toAdd (aHom (gE i))).val : ℤ)) (fun i => linPoly (bHom (gE i)) gW)
            zx.1 zx.2 = 0} :=
      Nat.card_congr
        { toFun := fun xz => ⟨(toAdd xz.1.2, toAdd xz.1.1), xz.2⟩
          invFun := fun zx => ⟨(ofAdd zx.1.2, ofAdd zx.1.1), zx.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hcard, hswap]
    exact hc

/-- **Section 11.1 for homomorphisms.** The equation has density at least `p ^ (-3t)`. -/
theorem card_zeros_hom_cubic_ge {p : ℕ} [Fact p.Prime] {E W : Type*} [CommGroup E] [CommGroup W]
    [Finite E] [Finite W] (hE : IsPGroup p E) (hW : IsPGroup p W) (t : ℕ)
    (aHom : E →* Multiplicative (ZMod (p ^ t)))
    (bHom : E →* W →* Multiplicative (ZMod (p ^ t)))
    (tHom : W →* W →* W →* Multiplicative (ZMod (p ^ t))) :
    Nat.card E * Nat.card W ≤ p ^ (3 * t) *
      Nat.card {xw : E × W //
        toAdd (tHom xw.2 xw.2 xw.2) + toAdd (aHom xw.1) + toAdd (bHom xw.1 xw.2) = 0} := by
  classical
  have : NeZero (p ^ t) := ⟨pow_ne_zero t (Fact.out : p.Prime).ne_zero⟩
  have := Fintype.ofFinite E
  have := Fintype.ofFinite W
  obtain ⟨M, E₁, hle₁, gE, hgE, hsurjE⟩ := exists_surjective_genHom hE t
  obtain ⟨N, E₂, hle₂, gW, hgW, hsurjW⟩ := exists_surjective_genHom hW t
  refine density_of_genHom hle₁ hle₂ gE hgE gW hgW hsurjE hsurjW aHom bHom tHom _ ?_
  have h := card_zeros_cubic_linear_ge p N M t (cubicPoly tHom gW)
    (fun i => ((toAdd (aHom (gE i))).val : ℤ)) (fun i => linPoly (bHom (gE i)) gW)
    (isHomogeneous_cubicPoly tHom gW) fun i => isHomogeneous_linPoly (bHom (gE i)) gW
  rwa [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Coefficients of the cubic polynomial of a trilinear map. -/
private theorem coeff_cubicPoly {H : Type*} [CommGroup H] {N m : ℕ}
    (T : H →* H →* H →* Multiplicative (ZMod m)) (g : Fin N → H) (d : Fin N →₀ ℕ) :
    (cubicPoly T g).coeff d = ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
      if Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single l 1 = d then
        ((toAdd (T (g i) (g j) (g l))).val : ℤ) else 0 := by
  classical
  unfold cubicPoly
  simp only [coeff_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  have hX : ∀ q : Fin N, (X q : MvPolynomial (Fin N) ℤ) = monomial (Finsupp.single q 1) 1 :=
    fun q => by rw [← pow_one (X q : MvPolynomial (Fin N) ℤ), X_pow_eq_monomial]
  rw [hX i, hX j, hX l, C_mul_monomial, monomial_mul, monomial_mul, mul_one, mul_one, mul_one,
    coeff_monomial]

private theorem sum_single_natAdd {m N : ℕ} (q : Fin (m + N)) :
    ∑ j : Fin N, (Finsupp.single q 1 : Fin (m + N) →₀ ℕ) (Fin.natAdd m j) =
      if m ≤ q.val then 1 else 0 := by
  classical
  cases q using Fin.addCases with
  | left a =>
    have ha : ¬ m ≤ (Fin.castAdd N a).val := by have := a.isLt; dsimp; omega
    rw [ite_eq_right ha]
    refine Finset.sum_eq_zero fun j _ => Finsupp.single_eq_of_ne fun h => ?_
    have h' := congrArg Fin.val h
    have := a.isLt
    dsimp at h'; omega
  | right k =>
    have hk : m ≤ (Fin.natAdd m k).val := by dsimp; omega
    rw [ite_eq_left hk, Finset.sum_eq_single k]
    · exact Finsupp.single_eq_same
    · intro j _ hj
      exact Finsupp.single_eq_of_ne fun h => hj (Fin.natAdd_injective _ _ h)
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Section 11.3 for homomorphisms.** Let `V` be generated by `y₀` and `U`. If the trilinear map
vanishes on the coordinate copies of `y₀` and is divisible by `p ^ (t - b)` whenever two of its
arguments have all coordinates in `U`, the equation has density at least `p ^ (-(t + rW))`. -/
theorem card_zeros_hom_split_ge {p : ℕ} [Fact p.Prime] {E V : Type*} [CommGroup E] [CommGroup V]
    [Finite E] [Finite V] (hE : IsPGroup p E) (hV : IsPGroup p V) {m t b rW : ℕ}
    (ht : 1 ≤ t) (hbt : b ≤ t) (htb : t + b ≤ rW) (y₀ : V) (U : Subgroup V)
    (hgen : ∀ v : V, ∃ s : ℕ, ∃ u ∈ U, v = y₀ ^ s * u)
    (aHom : E →* Multiplicative (ZMod (p ^ t)))
    (bHom : E →* (Fin m → V) →* Multiplicative (ZMod (p ^ t)))
    (tHom : (Fin m → V) →* (Fin m → V) →* (Fin m → V) →* Multiplicative (ZMod (p ^ t)))
    (hpureS : ∀ a₁ a₂ a₃ : Fin m,
      tHom (Pi.mulSingle a₁ y₀) (Pi.mulSingle a₂ y₀) (Pi.mulSingle a₃ y₀) = 1)
    (hquadU : ∀ v₁ v₂ v₃ : Fin m → V,
      ((∀ i, v₁ i ∈ U) ∧ (∀ i, v₂ i ∈ U)) ∨ ((∀ i, v₁ i ∈ U) ∧ (∀ i, v₃ i ∈ U)) ∨
        ((∀ i, v₂ i ∈ U) ∧ (∀ i, v₃ i ∈ U)) →
      (p : ℤ) ^ (t - b) ∣ ((toAdd (tHom v₁ v₂ v₃)).val : ℤ)) :
    Nat.card E * Nat.card (Fin m → V) ≤ p ^ (t + rW) *
      Nat.card {xw : E × (Fin m → V) //
        toAdd (tHom xw.2 xw.2 xw.2) + toAdd (aHom xw.1) + toAdd (bHom xw.1 xw.2) = 0} := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  have := Fintype.ofFinite E
  have := Fintype.ofFinite V
  have hUm : IsPGroup p (Fin m → U) := by
    obtain ⟨k, hk⟩ := isPGroup_iff_exists_pow_pow_eq_one.mp (hV.to_subgroup U)
    exact isPGroup_iff_exists_pow_pow_eq_one.mpr ⟨k, fun u => funext fun i => hk (u i)⟩
  obtain ⟨e₀, he₀⟩ := isPGroup_iff_exists_pow_pow_eq_one.mp hV
  obtain ⟨M, E₁, hle₁, gE, hgE, hsurjE⟩ := exists_surjective_genHom hE t
  obtain ⟨N, E₂, hle₂, gU, hgU, hsurjU⟩ := exists_surjective_genHom hUm t
  have : NeZero (p ^ E₂) := ⟨pow_ne_zero E₂ hp.ne_zero⟩
  let e := max e₀ t
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have hkill : ∀ v : V, v ^ (p ^ e) = 1 := fun v => by
    have hpow : p ^ e = p ^ e₀ * p ^ (e - e₀) := by
      rw [← pow_add, Nat.add_sub_of_le (le_max_left e₀ t)]
    rw [hpow, pow_mul, he₀ v, one_pow]
  have hval : ∀ (v : V) (n : ℕ), v ^ ((n : ZMod (p ^ e)).val) = v ^ n := fun v n => by
    rw [ZMod.val_natCast]; exact (pow_eq_pow_mod n (hkill v)).symm
  let incU : (Fin m → U) →* (Fin m → V) := U.subtype.compLeft (Fin m)
  have hincU : ∀ u i, incU u i ∈ U := fun u i => (u i).2
  let g : Fin (m + N) → (Fin m → V) :=
    Fin.append (fun k => Pi.mulSingle k y₀) fun j => incU (gU j)
  have hg : ∀ q, g q ^ (p ^ e) = 1 := fun q => funext fun i => hkill (g q i)
  have hsurj : Function.Surjective (genHom g hg) := by
    intro v
    choose s u hu hv using fun i => hgen (v i)
    obtain ⟨z, hz⟩ := hsurjU fun i => ⟨u i, hu i⟩
    refine ⟨ofAdd (Fin.append (fun k => ((s k : ℕ) : ZMod (p ^ e)))
      fun j => (((toAdd z j).val : ℕ) : ZMod (p ^ e))), ?_⟩
    have hz' : ∏ j : Fin N, gU j ^ (toAdd z j).val = fun i => ⟨u i, hu i⟩ := by
      rw [← hz, ← ofAdd_toAdd z, genHom_apply, toAdd_ofAdd]
    rw [genHom_apply, Fin.prod_univ_add]
    funext i
    rw [Pi.mul_apply, Finset.prod_apply, Finset.prod_apply, hv i]
    simp only [g, Fin.append_left, Fin.append_right, Pi.pow_apply, hval]
    congr 1
    · rw [Finset.prod_eq_single i]
      · rw [Pi.mulSingle_eq_same]
      · intro k _ hk; rw [Pi.mulSingle_eq_of_ne hk.symm, one_pow]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have h1 := congrFun (congrArg incU hz') i
      rw [map_prod, Finset.prod_apply] at h1
      simp only [map_pow, Pi.pow_apply] at h1
      exact h1
  refine density_of_genHom hle₁ (le_max_right e₀ t) gE hgE g hg hsurjE hsurj aHom bHom tHom _ ?_
  have hmem : ∀ q : Fin (m + N), m ≤ q.val → ∀ i, g q i ∈ U := by
    intro q hq
    cases q using Fin.addCases with
    | left a => have := a.isLt; dsimp at hq; omega
    | right j => intro i; simp only [g, Fin.append_right]; exact hincU (gU j) i
  have h := card_zeros_cubic_linear_split_ge p (t - b) t b rW rfl ht hbt htb (cubicPoly tHom g)
    (fun i => ((toAdd (aHom (gE i))).val : ℤ)) (fun i => linPoly (bHom (gE i)) g)
    (isHomogeneous_cubicPoly tHom g) (fun i => isHomogeneous_linPoly (bHom (gE i)) g) ?_ ?_
  · rwa [Nat.card_eq_fintype_card, Fintype.card_subtype]
  · intro d hd
    rw [coeff_cubicPoly]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      Finset.sum_eq_zero fun l _ => ?_
    split_ifs with h
    · have hsum : ∑ q : Fin N, d (Fin.natAdd m q) = 0 := Finset.sum_eq_zero fun q _ => hd q
      rw [← h] at hsum
      simp only [Finsupp.add_apply, Finset.sum_add_distrib, sum_single_natAdd] at hsum
      have hi : i.val < m := by by_contra hc; simp [not_lt.mp hc] at hsum
      have hj : j.val < m := by by_contra hc; simp [not_lt.mp hc] at hsum
      have hl : l.val < m := by by_contra hc; simp [not_lt.mp hc] at hsum
      have hgq : ∀ (q : Fin (m + N)) (hq : q.val < m), g q = Pi.mulSingle ⟨q.val, hq⟩ y₀ := by
        intro q hq
        have hq' : q = Fin.castAdd N ⟨q.val, hq⟩ := Fin.ext rfl
        conv_lhs => rw [hq']
        exact Fin.append_left _ _ _
      rw [hgq i hi, hgq j hj, hgq l hl, hpureS, toAdd_one, ZMod.val_zero, Nat.cast_zero]
    · rfl
  · intro d hd
    rw [coeff_cubicPoly]
    refine Finset.dvd_sum fun i _ => Finset.dvd_sum fun j _ => Finset.dvd_sum fun l _ => ?_
    split_ifs with h
    · rw [← h] at hd
      simp only [Finsupp.add_apply, Finset.sum_add_distrib, sum_single_natAdd] at hd
      refine hquadU _ _ _ ?_
      by_cases hi : m ≤ i.val <;> by_cases hj : m ≤ j.val <;> by_cases hl : m ≤ l.val
      · exact Or.inl ⟨hmem i hi, hmem j hj⟩
      · exact Or.inl ⟨hmem i hi, hmem j hj⟩
      · exact Or.inr (Or.inl ⟨hmem i hi, hmem l hl⟩)
      · simp [hi, hj, hl] at hd
      · exact Or.inr (Or.inr ⟨hmem j hj, hmem l hl⟩)
      · simp [hi, hj, hl] at hd
      · simp [hi, hj, hl] at hd
      · simp [hi, hj, hl] at hd
    · exact dvd_zero _

end AmitClass3Rank2
