/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.NoncyclicAbsorbH3CoreSetup
public import AmitClass3Rank2.NoncyclicAbsorbH3P5Orbit
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import AmitClass3Rank2.PolyMap
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Case `h = 3`, `p ≥ 5` (Part 2): pure-integer Theorem N14 and pointwise Subcase 4b

Completes the hard core for `p ≥ 5` (`h = 3`, `β(V, K) = 0`, regular elliptic pencil) without `ℂ`,
Fourier characters, Jordan normal forms, or `MvPolynomial` UFD:
- Pure-integer Parseval identity `∑_{B ∈ sl₃} N(A, B)² = |O_A| k(A) p⁸ (p - 1)`;
- Univariate multiplicity bound `m_i k(B_i) ≤ 6` (and `q ≡ 0` elimination of `p = 5`);
- Cauchy-Schwarz bound `rho_regElliptic_ge` and full `orbital_density_ge_of_sq_ne_zero`;
- Pointwise Subcase 4b (`cubic_bound_p5_of_P_sq_eq_zero`), degree-6 Subcase 4a
  (`cubic_bound_p5_of_P_sq_ne_zero`), and Theorem N14 (`cubic_bound_p5`).
-/

public section

namespace AmitClass3Rank2

open Matrix Polynomial

section ParsevalAndCS

variable {p : ℕ} [Fact p.Prime]

/-- Trace-free `3 × 3` matrices `sl₃(𝔽_p)`. -/
abbrev Sl3 (p : ℕ) := {B : Matrix (Fin 3) (Fin 3) (ZMod p) // B.trace = 0}

/-- Build a traceless `3 × 3` matrix from 8 coordinates. -/
@[expose] def sl3OfVec (v : Fin 8 → ZMod p) : Matrix (Fin 3) (Fin 3) (ZMod p) :=
  ![![v 0, v 1, v 2], ![v 3, v 4, v 5], ![v 6, v 7, -(v 0 + v 4)]]

theorem trace_sl3OfVec (v : Fin 8 → ZMod p) : (sl3OfVec v).trace = 0 := by
  rw [Matrix.trace_fin_three]; simp [sl3OfVec]

/-- Explicit equivalence `Sl3 p ≃ (Fin 8 → ZMod p)`. -/
@[expose] def sl3Equiv : Sl3 p ≃ (Fin 8 → ZMod p) :=
  { toFun := fun B => ![B.1 0 0, B.1 0 1, B.1 0 2, B.1 1 0, B.1 1 1, B.1 1 2, B.1 2 0, B.1 2 1]
    invFun := fun v => ⟨sl3OfVec v, trace_sl3OfVec v⟩
    left_inv := fun B => by
      apply Subtype.ext; ext i j
      have htr := B.2; rw [Matrix.trace_fin_three] at htr
      have h22 : -(B.1 0 0 + B.1 1 1) = B.1 2 2 := by linear_combination -htr
      fin_cases i <;> fin_cases j <;> simp [sl3OfVec, h22]
    right_inv := fun v => by funext i; fin_cases i <;> rfl }

theorem card_sl3 : Fintype.card (Sl3 p) = p ^ 8 := by
  rw [Fintype.card_congr sl3Equiv]; simp [ZMod.card]

/-- Nondegeneracy of `(X, B) ↦ (X * B).trace` on `sl₃(𝔽_p)` when `3 ∤ p`. -/
theorem sl3_trace_nondeg (hp5 : 5 ≤ p) {X : Matrix (Fin 3) (Fin 3) (ZMod p)} (htr : X.trace = 0)
    (h0 : ∀ B : Sl3 p, (X * B.1).trace = 0) : X = 0 := by
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd (by decide)
      ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h))
    omega
  have hoff : ∀ i j : Fin 3, i ≠ j → X i j = 0 := by
    intro i j hij
    let E : Matrix (Fin 3) (Fin 3) (ZMod p) := Matrix.single j i 1
    have hEtr : E.trace = 0 := by
      rw [Matrix.trace_fin_three]
      fin_cases i <;> fin_cases j <;> simp_all [E, Matrix.single]
    have hval := h0 ⟨E, hEtr⟩
    rw [Matrix.trace_fin_three] at hval
    fin_cases i <;> fin_cases j <;>
      simp_all [E, Matrix.single, Matrix.mul_apply]
  have h01 : X 0 0 - X 1 1 = 0 := by
    let B : Matrix (Fin 3) (Fin 3) (ZMod p) := ![![1, 0, 0], ![0, -1, 0], ![0, 0, 0]]
    have hval := h0 ⟨B, by rw [Matrix.trace_fin_three]; simp [B]⟩
    rw [Matrix.trace_fin_three] at hval
    simp only [Matrix.mul_apply, Fin.sum_univ_three] at hval
    rw [sub_eq_add_neg]; simpa [B] using hval
  have h02 : X 0 0 - X 2 2 = 0 := by
    let B : Matrix (Fin 3) (Fin 3) (ZMod p) := ![![1, 0, 0], ![0, 0, 0], ![0, 0, -1]]
    have hval := h0 ⟨B, by rw [Matrix.trace_fin_three]; simp [B]⟩
    rw [Matrix.trace_fin_three] at hval
    simp only [Matrix.mul_apply, Fin.sum_univ_three] at hval
    rw [sub_eq_add_neg]; simpa [B] using hval
  rw [Matrix.trace_fin_three] at htr
  have h3x : (3 : ZMod p) * X 0 0 = 0 := by linear_combination htr + h01 + h02
  have hx0 : X 0 0 = 0 := (mul_eq_zero.mp h3x).resolve_left h3ne
  have hx1 : X 1 1 = 0 := by linear_combination hx0 - h01
  have hx2 : X 2 2 = 0 := by linear_combination hx0 - h02
  ext i j
  by_cases hij : i = j
  · subst hij; fin_cases i <;> simp [hx0, hx1, hx2]
  · exact hoff i j hij

/-- Trace-functional pair count on `sl₃`: independent traceless matrices give uniform traces. -/
theorem sum_sl3_trace_prod (hp5 : 5 ≤ p) {X Y : Matrix (Fin 3) (Fin 3) (ZMod p)}
    (hXtr : X.trace = 0) (hYtr : Y.trace = 0) (hXne : X ≠ 0) (hYne : Y ≠ 0) :
    (∑ B : Sl3 p,
        ((if (X * B.1).trace = 0 then (p : ℤ) else 0) - 1) *
          ((if (Y * B.1).trace = 0 then (p : ℤ) else 0) - 1)) =
      if ∃ c : (ZMod p)ˣ, Y = c.1 • X then (p : ℤ) ^ 8 * ((p : ℤ) - 1) else 0 := by
  classical
  -- Linear maps `fX, fY : Sl3 p →ₗ[ZMod p] ZMod p` via the `Fin 8 → ZMod p` equiv.
  let e8 : Sl3 p ≃ (Fin 8 → ZMod p) := sl3Equiv
  let L (Z : Matrix (Fin 3) (Fin 3) (ZMod p)) : (Fin 8 → ZMod p) →ₗ[ZMod p] ZMod p :=
    { toFun := fun v => (Z * (e8.symm v).1).trace
      map_add' := fun u v => by
        have heq : (e8.symm (u + v)).1 = (e8.symm u).1 + (e8.symm v).1 := by
          ext i j; rw [Matrix.add_apply]; fin_cases i <;> fin_cases j <;>
            simp [e8, sl3Equiv, sl3OfVec]; ring
        rw [heq, Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c v => by
        have heq : (e8.symm (c • v)).1 = c • (e8.symm v).1 := by
          ext i j; rw [Matrix.smul_apply]; fin_cases i <;> fin_cases j <;>
            simp [e8, sl3Equiv, sl3OfVec]; ring
        rw [heq, Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }
  have hL_inj : ∀ Z : Matrix (Fin 3) (Fin 3) (ZMod p), Z.trace = 0 → L Z = 0 → Z = 0 := by
    intro Z hZtr hL0
    refine sl3_trace_nondeg hp5 hZtr fun B => ?_
    have := LinearMap.congr_fun hL0 (e8 B)
    simpa [L, e8.symm_apply_apply] using this
  have hreidx : ∀ f : Sl3 p → ℤ, (∑ B : Sl3 p, f B) = ∑ v : Fin 8 → ZMod p, f (e8.symm v) :=
    fun f => Fintype.sum_equiv e8 (fun B => f B) (fun v => f (e8.symm v))
      (fun B => by rw [e8.symm_apply_apply])
  rw [hreidx]
  change (∑ v : Fin 8 → ZMod p,
    ((if L X v = 0 then (p : ℤ) else 0) - 1) * ((if L Y v = 0 then (p : ℤ) else 0) - 1)) = _
  have hLX : L X ≠ 0 := fun h => hXne (hL_inj X hXtr h)
  have hLY : L Y ≠ 0 := fun h => hYne (hL_inj Y hYtr h)
  by_cases hdep : ∃ c : (ZMod p)ˣ, Y = c.1 • X
  · simp only [hdep, ↓reduceIte]
    obtain ⟨c, rfl⟩ := hdep
    have hLY_eq : ∀ v, L (c.1 • X) v = c.1 * L X v := fun v => by
      simp [L, Matrix.trace_smul]
    have hiff : ∀ v, (L (c.1 • X) v = 0) ↔ (L X v = 0) := fun v => by
      rw [hLY_eq, mul_eq_zero]; exact ⟨fun h => h.resolve_left c.ne_zero, Or.inr⟩
    simp_rw [hiff]
    -- `L X : (Fin 8 → ZMod p) →ₗ ZMod p` is surjective, so `|ker (L X)| = p ^ 7`.
    have hsurj : Function.Surjective (L X) := by
      obtain ⟨v₀, hv₀⟩ : ∃ v₀, L X v₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hLX (LinearMap.ext hall)
      intro a; exact ⟨(a / L X v₀) • v₀, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv₀]⟩
    have hker : (Finset.univ.filter fun v : Fin 8 → ZMod p => L X v = 0).card = p ^ 7 := by
      have hrk := LinearMap.finrank_range_add_finrank_ker (L X)
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
        Module.finrank_pi, Fintype.card_fin] at hrk
      have hdim : Module.finrank (ZMod p) (LinearMap.ker (L X)) = 7 := by omega
      have hcard : Nat.card (LinearMap.ker (L X)) = p ^ 7 := by
        rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, hdim]
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
      simpa [LinearMap.mem_ker] using hcard
    have hterm : ∀ v : Fin 8 → ZMod p,
        ((if L X v = 0 then (p : ℤ) else 0) - 1) * ((if L X v = 0 then (p : ℤ) else 0) - 1) =
          (if L X v = 0 then (p : ℤ) ^ 2 - 2 * p else 0) + 1 := fun v => by
      split_ifs <;> ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, hker]
    simp only [nsmul_eq_mul, Nat.cast_pow, mul_one]
    ring
  · simp only [hdep, ↓reduceIte]
    -- `Φ v := (L X v, L Y v)` is surjective onto `ZMod p × ZMod p`, so each fiber has size `p ^ 6`.
    let Φ : (Fin 8 → ZMod p) →ₗ[ZMod p] (ZMod p × ZMod p) := (L X).prod (L Y)
    have hΦ_surj : Function.Surjective Φ := by
      -- If `range Φ ≠ ⊤`, some nonzero `(a, b)` kills `range Φ`, so `a • X + b • Y = 0`.
      by_contra hns
      have hne_top : LinearMap.range Φ ≠ ⊤ := fun h => hns (LinearMap.range_eq_top.mp h)
      have hlt : Module.finrank (ZMod p) (LinearMap.range Φ) < 2 := by
        have hle := Submodule.finrank_le (LinearMap.range Φ)
        have h2 : Module.finrank (ZMod p) (ZMod p × ZMod p) = 2 := by
          rw [Module.finrank_prod, Module.finrank_self]
        by_contra hge
        exact hne_top (Submodule.eq_top_of_finrank_eq (by omega))
      have hex_ab : ∃ a b : ZMod p, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ v, a * L X v + b * L Y v = 0 := by
        by_cases hbot : LinearMap.range Φ = ⊥
        · refine ⟨1, 0, Or.inl one_ne_zero, fun v => ?_⟩
          have hv : Φ v = 0 := (Submodule.mem_bot _).mp (hbot ▸ LinearMap.mem_range_self Φ v)
          simp [Φ] at hv; simp [hv.1]
        · obtain ⟨⟨r, s⟩, hrs_mem, hrs_ne⟩ : ∃ w ∈ LinearMap.range Φ, w ≠ 0 := by
            by_contra hall; push Not at hall
            exact hbot (eq_bot_iff.mpr fun w hw => by simp [hall w hw])
          have hdim1 : Module.finrank (ZMod p) (LinearMap.range Φ) = 1 := by
            have hle1 : 1 ≤ Module.finrank (ZMod p) (LinearMap.range Φ) := by
              rw [← finrank_span_singleton (K := ZMod p) hrs_ne]
              exact Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hrs_mem)
            omega
          have hspan : LinearMap.range Φ = Submodule.span (ZMod p) {(r, s)} := by
            refine (Submodule.eq_of_le_of_finrank_eq
              (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hrs_mem) ?_).symm
            rw [finrank_span_singleton hrs_ne, hdim1]
          refine ⟨s, -r, ?_, fun v => ?_⟩
          · by_contra hall; push Not at hall
            exact hrs_ne (Prod.ext (neg_eq_zero.mp hall.2) hall.1)
          · have hv : Φ v ∈ Submodule.span (ZMod p) {(r, s)} :=
              hspan ▸ LinearMap.mem_range_self Φ v
            obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hv
            have h1 : t * r = L X v := congrArg Prod.fst ht
            have h2 : t * s = L Y v := congrArg Prod.snd ht
            linear_combination -s * h1 + r * h2
      obtain ⟨a, b, hab, hcomb⟩ := hex_ab
      have hZ : a • X + b • Y = 0 := by
        refine hL_inj (a • X + b • Y)
          (by rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
          hXtr, hYtr, smul_zero, smul_zero, add_zero]) ?_
        refine LinearMap.ext fun v => ?_
        change ((a • X + b • Y) * (e8.symm v).1).trace = 0
        rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
          Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
        exact hcomb v
      have hb : b ≠ 0 := by
        intro hb0; rw [hb0, zero_smul, add_zero] at hZ
        have ha : a ≠ 0 := hab.resolve_right (not_not.mpr hb0)
        exact hXne (by
          have := congrArg (a⁻¹ • ·) hZ
          rwa [smul_smul, inv_mul_cancel₀ ha, one_smul, smul_zero] at this)
      have ha : a ≠ 0 := by
        intro ha0; rw [ha0, zero_smul, zero_add] at hZ
        exact hYne (by
          have := congrArg (b⁻¹ • ·) hZ
          rwa [smul_smul, inv_mul_cancel₀ hb, one_smul, smul_zero] at this)
      refine hdep ⟨Units.mk0 (-a / b) (div_ne_zero (neg_ne_zero.mpr ha) hb), ?_⟩
      have h1 : b • Y = (-a) • X := by
        have := eq_neg_of_add_eq_zero_right hZ; simpa [neg_smul] using this
      have := congrArg (b⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ hb, one_smul, smul_smul] at this
      simpa [div_eq_mul_inv, mul_comm] using this
    -- Each fiber `{v | Φ v = w}` has size `|ker Φ| = p ^ 6`.
    have hker : Nat.card (LinearMap.ker Φ) = p ^ 6 := by
      have hrk := LinearMap.finrank_range_add_finrank_ker Φ
      rw [LinearMap.range_eq_top.mpr hΦ_surj, finrank_top, Module.finrank_prod,
        Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at hrk
      have hdim : Module.finrank (ZMod p) (LinearMap.ker Φ) = 6 := by omega
      rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, hdim]
    have hfib : ∀ w : ZMod p × ZMod p,
        (Finset.univ.filter fun v : Fin 8 → ZMod p => Φ v = w).card = p ^ 6 := by
      intro w
      obtain ⟨v₀, hv₀⟩ := hΦ_surj w
      let ψ : LinearMap.ker Φ ≃ {v : Fin 8 → ZMod p // Φ v = w} :=
        { toFun := fun k => ⟨v₀ + k.1, by rw [map_add, hv₀, LinearMap.mem_ker.mp k.2, add_zero]⟩
          invFun := fun v => ⟨v.1 - v₀, by rw [LinearMap.mem_ker, map_sub, v.2, hv₀, sub_self]⟩
          left_inv := fun k => Subtype.ext (add_sub_cancel_left v₀ k.1)
          right_inv := fun v => Subtype.ext (add_sub_cancel v₀ v.1) }
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_congr ψ, hker]
    -- Group sum by `w = Φ v`:
    have hgroup : (∑ v : Fin 8 → ZMod p,
        ((if L X v = 0 then (p : ℤ) else 0) - 1) * ((if L Y v = 0 then (p : ℤ) else 0) - 1)) =
        ∑ w : ZMod p × ZMod p, (p ^ 6 : ℤ) *
          (((if w.1 = 0 then (p : ℤ) else 0) - 1) * ((if w.2 = 0 then (p : ℤ) else 0) - 1)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Φ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hcongr : ∀ v ∈ Finset.univ.filter (fun v => Φ v = w),
          ((if L X v = 0 then (p : ℤ) else 0) - 1) * ((if L Y v = 0 then (p : ℤ) else 0) - 1) =
            ((if w.1 = 0 then (p : ℤ) else 0) - 1) * ((if w.2 = 0 then (p : ℤ) else 0) - 1) := by
        intro v hv
        have heq := (Finset.mem_filter.mp hv).2
        have h1 : L X v = w.1 := congrArg Prod.fst heq
        have h2 : L Y v = w.2 := congrArg Prod.snd heq
        rw [h1, h2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, hfib w, Nat.cast_pow]
    rw [hgroup, ← Finset.mul_sum]
    simp only [Fintype.sum_prod_type]
    have hfac : (∑ x : ZMod p, ∑ y : ZMod p,
        ((if x = 0 then (p : ℤ) else 0) - 1) * ((if y = 0 then (p : ℤ) else 0) - 1)) =
        (∑ x : ZMod p, ((if x = 0 then (p : ℤ) else 0) - 1)) *
          (∑ y : ZMod p, ((if y = 0 then (p : ℤ) else 0) - 1)) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hfac]
    have hzero1 : (∑ x : ZMod p, ((if x = 0 then (p : ℤ) else 0) - 1)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul, mul_one, sub_self]
    rw [hzero1, zero_mul, mul_zero]

/-- Scale-stabilizer size `k(A) = |{c ∈ 𝔽_pˣ : c • A ∈ matOrbit A}|`. -/
@[expose] def kScale (A : Matrix (Fin 3) (Fin 3) (ZMod p)) : ℕ :=
  (Finset.univ.filter fun c : (ZMod p)ˣ => c.1 • A ∈ matOrbit A).card

theorem kScale_pos (A : Matrix (Fin 3) (Fin 3) (ZMod p)) : 1 ≤ kScale A := by
  refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  rw [Units.val_one, one_smul]
  exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩

theorem kScale_le_three {A : Matrix (Fin 3) (Fin 3) (ZMod p)} (hA : IsRegElliptic A) :
    kScale A ≤ 3 := by
  have hd : A.det ≠ 0 := isRegElliptic_det_ne_zero hA
  let S : Finset (ZMod p) := (Finset.univ.filter fun c : (ZMod p)ˣ => c.1 • A ∈ matOrbit A).image
    Units.val
  have hcard : S.card = kScale A := Finset.card_image_of_injective _ Units.val_injective
  have hsub : S ⊆ ((Polynomial.X ^ 3 - 1 : Polynomial (ZMod p)).roots).toFinset := by
    intro c hc
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨g, -, hg⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu).2
    have hdet : (u.1 • A).det = A.det := by rw [← hg, det_conj]
    rw [Matrix.det_smul, Fintype.card_fin] at hdet
    have hu3 : u.1 ^ 3 = 1 := mul_right_cancel₀ hd (by simpa using hdet)
    have hne : (Polynomial.X ^ 3 - 1 : Polynomial (ZMod p)) ≠ 0 := by
      intro h0
      have := congrArg (fun f : Polynomial (ZMod p) => f.coeff 3) h0
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_one] at this
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    simp [hu3]
  have hle := Finset.card_le_card hsub
  have hdeg : (Polynomial.X ^ 3 - 1 : Polynomial (ZMod p)).natDegree ≤ 3 := by
    compute_degree!
  calc kScale A = S.card := hcard.symm
    _ ≤ ((Polynomial.X ^ 3 - 1 : Polynomial (ZMod p)).roots).toFinset.card := hle
    _ ≤ ((Polynomial.X ^ 3 - 1 : Polynomial (ZMod p)).roots).card := Multiset.toFinset_card_le _
    _ ≤ (Polynomial.X ^ 3 - 1 : Polynomial (ZMod p)).natDegree := Polynomial.card_roots' _
    _ ≤ 3 := hdeg

theorem kScale_eq_one_of_minor2Sum_ne_zero (hp3 : 3 ≤ p)
    {A : Matrix (Fin 3) (Fin 3) (ZMod p)} (hA : IsRegElliptic A) (hq : minor2Sum A ≠ 0) :
    kScale A = 1 := by
  have h1 : (Finset.univ.filter fun c : (ZMod p)ˣ => c.1 • A ∈ matOrbit A) = {1} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hc
      obtain ⟨g, -, hg⟩ := Finset.mem_image.mp hc
      have hd : (c.1 • A).det = A.det := by rw [← hg, det_conj]
      rw [Matrix.det_smul, Fintype.card_fin] at hd
      have hc3 : c.1 ^ 3 = 1 := mul_right_cancel₀ (isRegElliptic_det_ne_zero hA) (by simpa using hd)
      have hqeq : minor2Sum (c.1 • A) = minor2Sum A := by rw [← hg, minor2Sum_conj hp3]
      rw [minor2Sum_smul] at hqeq
      have hc2 : c.1 ^ 2 = 1 := mul_right_cancel₀ hq (by simpa using hqeq)
      apply Units.ext
      calc c.1 = c.1 * c.1 ^ 2 := by rw [hc2, mul_one]
        _ = c.1 ^ 3 := by ring
        _ = 1 := hc3
    · rintro rfl
      rw [Units.val_one, one_smul]
      exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩
  rw [kScale, h1, Finset.card_singleton]

/-- **Pure-integer Parseval on `sl₃(𝔽_p)` (`int_parseval_sl3`):**
`∑_{B ∈ sl₃} N(A, B)² = |O_A| · k(A) · p⁸ (p - 1)`. -/
theorem int_parseval_sl3 (hp5 : 5 ≤ p) {A : Matrix (Fin 3) (Fin 3) (ZMod p)}
    (hA : IsRegElliptic A) :
    (∑ B : Sl3 p, (NInt A B.1) ^ 2) =
      ((matOrbit A).card : ℤ) * (kScale A : ℤ) * (p : ℤ) ^ 8 * ((p : ℤ) - 1) := by
  classical
  have hN_sum : ∀ B : Matrix (Fin 3) (Fin 3) (ZMod p),
      NInt A B = ∑ X ∈ matOrbit A, ((if (X * B).trace = 0 then (p : ℤ) else 0) - 1) := fun B => by
    unfold NInt
    rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_comm, mul_one]
  simp_rw [hN_sum, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ X ∈ matOrbit A,
      (∑ B : Sl3 p, ∑ Y ∈ matOrbit A,
        ((if (X * B.1).trace = 0 then (p : ℤ) else 0) - 1) *
          ((if (Y * B.1).trace = 0 then (p : ℤ) else 0) - 1)) =
      (kScale A : ℤ) * (p : ℤ) ^ 8 * ((p : ℤ) - 1) := by
    intro X hX
    rw [Finset.sum_comm]
    obtain ⟨gX, -, rfl⟩ := Finset.mem_image.mp hX
    have hXell : IsRegElliptic (gX.1 * A * gX⁻¹.1) := isRegElliptic_conj hA gX
    have hXne : gX.1 * A * gX⁻¹.1 ≠ 0 := fun h0 =>
      isRegElliptic_det_ne_zero hXell (by rw [h0, Matrix.det_zero])
    have hterm : ∀ Y ∈ matOrbit A,
        (∑ B : Sl3 p,
          ((if (gX.1 * A * gX⁻¹.1 * B.1).trace = 0 then (p : ℤ) else 0) - 1) *
            ((if (Y * B.1).trace = 0 then (p : ℤ) else 0) - 1)) =
        if ∃ c : (ZMod p)ˣ, Y = c.1 • (gX.1 * A * gX⁻¹.1)
          then (p : ℤ) ^ 8 * ((p : ℤ) - 1) else 0 := by
      intro Y hY
      obtain ⟨gY, -, rfl⟩ := Finset.mem_image.mp hY
      have hYell : IsRegElliptic (gY.1 * A * gY⁻¹.1) := isRegElliptic_conj hA gY
      have hYne : gY.1 * A * gY⁻¹.1 ≠ 0 := fun h0 =>
        isRegElliptic_det_ne_zero hYell (by rw [h0, Matrix.det_zero])
      exact sum_sl3_trace_prod hp5 hXell.1 hYell.1 hXne hYne
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
    have hcnt : ((matOrbit A).filter fun Y =>
        ∃ c : (ZMod p)ˣ, Y = c.1 • (gX.1 * A * gX⁻¹.1)).card = kScale A := by
      symm
      unfold kScale
      refine Finset.card_bij (fun (c : (ZMod p)ˣ) _ => c.1 • (gX.1 * A * gX⁻¹.1))
        (fun c hc => ?_) (fun c₁ _ c₂ _ heq => ?_) (fun Y hY => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        obtain ⟨g, -, hg⟩ := Finset.mem_image.mp hc
        refine ⟨Finset.mem_image.mpr ⟨gX * g, Finset.mem_univ _, ?_⟩, c, rfl⟩
        simp only [Units.val_mul, _root_.mul_inv_rev, Matrix.mul_assoc]
        calc gX.1 * (g.1 * (A * (g⁻¹.1 * gX⁻¹.1)))
            = gX.1 * (g.1 * A * g⁻¹.1) * gX⁻¹.1 := by simp only [Matrix.mul_assoc]
          _ = gX.1 * (c.1 • A) * gX⁻¹.1 := by rw [hg]
          _ = c.1 • (gX.1 * (A * gX⁻¹.1)) := by
              rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      · have h0 : (c₁.1 - c₂.1) • (gX.1 * A * gX⁻¹.1) = 0 := by rw [sub_smul, heq, sub_self]
        apply Units.ext
        exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hXne)
      · simp only [Finset.mem_filter] at hY
        obtain ⟨hY_orb, c, rfl⟩ := hY
        refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        obtain ⟨g, -, hg⟩ := Finset.mem_image.mp hY_orb
        refine Finset.mem_image.mpr ⟨gX⁻¹ * g, Finset.mem_univ _, ?_⟩
        simp only [Units.val_mul, _root_.mul_inv_rev, Matrix.mul_assoc]
        have h1 : gX⁻¹.1 * gX.1 = 1 := gX.inv_mul
        have h2 : gX.1 * gX⁻¹.1 = 1 := gX.mul_inv
        calc gX⁻¹.1 * (g.1 * (A * (g⁻¹.1 * gX.1)))
            = gX⁻¹.1 * (g.1 * A * g⁻¹.1) * gX.1 := by simp only [Matrix.mul_assoc]
          _ = gX⁻¹.1 * (c.1 • (gX.1 * A * gX⁻¹.1)) * gX.1 := by rw [hg]
          _ = c.1 • ((gX⁻¹.1 * gX.1) * A * (gX⁻¹.1 * gX.1)) := by
              simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
          _ = c.1 • A := by rw [h1, Matrix.one_mul, Matrix.mul_one]
    rw [hcnt]; ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Symmetry `N(A, B) = N(B, A)` for regular elliptic `A, B`. -/
theorem NInt_symm {A B : Matrix (Fin 3) (Fin 3) (ZMod p)}
    (hA : IsRegElliptic A) (hB : IsRegElliptic B) : NInt A B = NInt B A := by
  have hH : HInt A B = HInt B A := by
    have hcnt : countGLZero A B = countGLZero B A := by
      unfold countGLZero
      refine Finset.card_bij (fun (h : GL (Fin 3) (ZMod p)) _ => h⁻¹) (fun h hh => ?_)
        (fun _ _ _ _ h => inv_inj.mp h) (fun g hg => ⟨g⁻¹, ?_, inv_inv g⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, inv_inv] at hh ⊢
        have htr : (h⁻¹.1 * B * h.1 * A).trace = (h.1 * A * h⁻¹.1 * B).trace := by
          calc (h⁻¹.1 * B * h.1 * A).trace
              = (h⁻¹.1 * (B * (h.1 * A))).trace := by simp only [Matrix.mul_assoc]
            _ = ((B * (h.1 * A)) * h⁻¹.1).trace := Matrix.trace_mul_comm _ _
            _ = (B * (h.1 * A * h⁻¹.1)).trace := by simp only [Matrix.mul_assoc]
            _ = ((h.1 * A * h⁻¹.1) * B).trace := Matrix.trace_mul_comm _ _
        rwa [htr]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, inv_inv] at hg ⊢
        have htr : (g⁻¹.1 * A * g.1 * B).trace = (g.1 * B * g⁻¹.1 * A).trace := by
          calc (g⁻¹.1 * A * g.1 * B).trace
              = (g⁻¹.1 * (A * (g.1 * B))).trace := by simp only [Matrix.mul_assoc]
            _ = ((A * (g.1 * B)) * g⁻¹.1).trace := Matrix.trace_mul_comm _ _
            _ = (A * (g.1 * B * g⁻¹.1)).trace := by simp only [Matrix.mul_assoc]
            _ = ((g.1 * B * g⁻¹.1) * A).trace := Matrix.trace_mul_comm _ _
        rwa [htr]
    simp only [HInt, hcnt]
  rw [HInt_eq_mul_NInt hA, HInt_eq_mul_NInt hB] at hH
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpos : ((p ^ 3 - 1 : ℕ) : ℤ) ≠ 0 := by
    have : 1 < p ^ 3 := by calc 1 < 2 ^ 3 := by decide
      _ ≤ p ^ 3 := Nat.pow_le_pow_left hp 3
    exact_mod_cast (Nat.sub_pos_of_lt this).ne'
  exact mul_left_cancel₀ hpos hH

/-- Projective conjugacy orbit `O_proj(M) = {c • (g M g⁻¹) | c ∈ 𝔽_pˣ, g ∈ GL₃}` in `Sl3 p`. -/
@[expose] def Oproj (M : Matrix (Fin 3) (Fin 3) (ZMod p)) (htr : M.trace = 0) : Finset (Sl3 p) :=
  Finset.univ.image fun cg : (ZMod p)ˣ × GL (Fin 3) (ZMod p) =>
    ⟨cg.1.1 • (cg.2.1 * M * cg.2⁻¹.1), by
      rw [Matrix.trace_smul, trace_conj, htr, smul_zero]⟩

theorem mem_Oproj_iff {M : Matrix (Fin 3) (Fin 3) (ZMod p)} (htr : M.trace = 0) (B : Sl3 p) :
    B ∈ Oproj M htr ↔ ∃ (c : (ZMod p)ˣ) (g : GL (Fin 3) (ZMod p)),
      c.1 • (g.1 * M * g⁻¹.1) = B.1 := by
  simp only [Oproj, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists, Subtype.ext_iff]

theorem kScale_eq_of_mem_Oproj {M : Matrix (Fin 3) (Fin 3) (ZMod p)} (htr : M.trace = 0)
    {B : Sl3 p} (hB : B ∈ Oproj M htr) : kScale B.1 = kScale M := by
  obtain ⟨c₀, g₀, hcg⟩ := (mem_Oproj_iff htr B).mp hB
  unfold kScale
  congr 1; ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, matOrbit, Finset.mem_image]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g₀⁻¹ * g * g₀, ?_⟩
    have h1 : g₀.1 * g₀⁻¹.1 = 1 := g₀.mul_inv
    have h2 : g₀⁻¹.1 * g₀.1 = 1 := g₀.inv_mul
    have hstep : g.1 * (c₀.1 • (g₀.1 * M * g₀⁻¹.1)) * g⁻¹.1 =
        c.1 • (c₀.1 • (g₀.1 * M * g₀⁻¹.1)) := by rwa [hcg]
    have hcancel : g.1 * (g₀.1 * M * g₀⁻¹.1) * g⁻¹.1 = c.1 • (g₀.1 * M * g₀⁻¹.1) := by
      have hstep' : c₀.1 • (g.1 * (g₀.1 * M * g₀⁻¹.1) * g⁻¹.1) =
          (c₀.1 * c.1) • (g₀.1 * M * g₀⁻¹.1) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm c.1 c₀.1] at hstep
        exact hstep
      have h1 := congrArg (c₀.1⁻¹ • ·) hstep'
      rw [smul_smul, smul_smul, inv_mul_cancel₀ c₀.ne_zero, one_smul,
        ← mul_assoc c₀.1⁻¹, inv_mul_cancel₀ c₀.ne_zero, one_mul] at h1
      exact h1
    have hconj := congrArg (fun Z => g₀⁻¹.1 * Z * g₀.1) hcancel
    simp only [Units.val_mul, _root_.mul_inv_rev, inv_inv, Matrix.mul_assoc] at hconj ⊢
    calc g₀⁻¹.1 * (g.1 * (g₀.1 * (M * (g₀⁻¹.1 * (g⁻¹.1 * g₀.1)))))
        = g₀⁻¹.1 * (g.1 * (g₀.1 * M * g₀⁻¹.1) * g⁻¹.1) * g₀.1 := by simp only [Matrix.mul_assoc]
      _ = g₀⁻¹.1 * (c.1 • (g₀.1 * M * g₀⁻¹.1)) * g₀.1 := by rw [hcancel]
      _ = c.1 • ((g₀⁻¹.1 * g₀.1) * M * (g₀⁻¹.1 * g₀.1)) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
      _ = c.1 • M := by rw [h2, Matrix.one_mul, Matrix.mul_one]
  · rintro ⟨g, hg⟩
    refine ⟨g₀ * g * g₀⁻¹, ?_⟩
    rw [← hcg]
    have h1 : g₀⁻¹.1 * g₀.1 = 1 := g₀.inv_mul
    simp only [Units.val_mul, _root_.mul_inv_rev, inv_inv, Matrix.mul_assoc]
    calc g₀.1 * (g.1 * (g₀⁻¹.1 * ((c₀.1 • (g₀.1 * (M * g₀⁻¹.1))) * (g₀.1 * (g⁻¹.1 * g₀⁻¹.1)))))
        = c₀.1 • (g₀.1 * (g.1 * ((g₀⁻¹.1 * g₀.1) *
            (M * ((g₀⁻¹.1 * g₀.1) * (g⁻¹.1 * g₀⁻¹.1)))))) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul]
          simp only [Matrix.mul_assoc]
      _ = c₀.1 • (g₀.1 * ((g.1 * M * g⁻¹.1) * g₀⁻¹.1)) := by
          rw [h1, Matrix.one_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = c₀.1 • (g₀.1 * ((c.1 • M) * g₀⁻¹.1)) := by rw [hg]
      _ = c.1 • (c₀.1 • (g₀.1 * (M * g₀⁻¹.1))) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm c₀.1 c.1, ← smul_smul]

/-- `k(M) * |O_proj(M)| = (p - 1) * |O_M|` for regular elliptic `M`. -/
theorem kScale_mul_card_Oproj {M : Matrix (Fin 3) (Fin 3) (ZMod p)} (hM : IsRegElliptic M) :
    kScale M * (Oproj M hM.1).card = (p - 1) * (matOrbit M).card := by
  classical
  let f : (ZMod p)ˣ × {X // X ∈ matOrbit M} → Sl3 p := fun p =>
    ⟨p.1.1 • p.2.1, by
      obtain ⟨g, -, hg⟩ := Finset.mem_image.mp p.2.2
      rw [Matrix.trace_smul, ← hg, trace_conj, hM.1, smul_zero]⟩
  have himg : Finset.univ.image f = Oproj M hM.1 := by
    ext B
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_Oproj_iff, Prod.exists,
      Subtype.exists]
    constructor
    · rintro ⟨c, X, hX, rfl⟩
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hX
      exact ⟨c, g, rfl⟩
    · rintro ⟨c, g, hcg⟩
      refine ⟨c, g.1 * M * g⁻¹.1, Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩,
        Subtype.ext hcg⟩
  have hfib : ∀ B ∈ Oproj M hM.1,
      (Finset.univ.filter fun x : (ZMod p)ˣ × {X // X ∈ matOrbit M} => f x = B).card =
        kScale M := by
    intro B hB
    obtain ⟨c₀, g₀, hcg⟩ := (mem_Oproj_iff hM.1 B).mp hB
    let X₀ : Matrix (Fin 3) (Fin 3) (ZMod p) := g₀.1 * M * g₀⁻¹.1
    have hX₀ : X₀ ∈ matOrbit M := Finset.mem_image.mpr ⟨g₀, Finset.mem_univ _, rfl⟩
    have hX₀_ell : IsRegElliptic X₀ := isRegElliptic_conj hM g₀
    have hX₀_ne : X₀ ≠ 0 := fun h0 =>
      isRegElliptic_det_ne_zero hX₀_ell (by rw [h0, Matrix.det_zero])
    -- Bijection with `{d ∈ 𝔽_pˣ : d • X₀ ∈ matOrbit M}` (whose card is `kScale M`).
    have hk_eq : (Finset.univ.filter fun d : (ZMod p)ˣ => d.1 • X₀ ∈ matOrbit M).card =
        kScale M := by
      have := kScale_eq_of_mem_Oproj hM.1 (B := ⟨X₀, hX₀_ell.1⟩)
        ((mem_Oproj_iff hM.1 _).mpr ⟨1, g₀, by simp [X₀]⟩)
      have horb : matOrbit X₀ = matOrbit M := by
        ext Y; simp only [matOrbit, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨g, rfl⟩; refine ⟨g * g₀, ?_⟩
          simp [X₀, Units.val_mul, _root_.mul_inv_rev, Matrix.mul_assoc]
        · rintro ⟨g, rfl⟩; refine ⟨g * g₀⁻¹, ?_⟩
          simp [X₀, Units.val_mul, _root_.mul_inv_rev, Matrix.mul_assoc]
      simpa [kScale, horb] using this
    rw [← hk_eq]
    refine Finset.card_bij (fun (x : (ZMod p)ˣ × {X // X ∈ matOrbit M}) _ => (c₀⁻¹ * x.1)⁻¹)
      (fun x hx => ?_) (fun x₁ hx₁ x₂ hx₂ heq => ?_) (fun d hd => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hfx : x.1.1 • x.2.1 = c₀.1 • X₀ := (congrArg Subtype.val hx).trans hcg.symm
      have hXeq : ((c₀⁻¹ * x.1)⁻¹).1 • X₀ = x.2.1 := by
        have h1 := congrArg (x.1.1⁻¹ • ·) hfx
        rw [smul_smul, inv_mul_cancel₀ x.1.ne_zero, one_smul, smul_smul] at h1
        have hc : ((c₀⁻¹ * x.1)⁻¹).1 = x.1.1⁻¹ * c₀.1 := by
          rw [_root_.mul_inv_rev, inv_inv, Units.val_mul, Units.val_inv_eq_inv_val]
        rw [hc, ← h1]
      rw [hXeq]; exact x.2.2
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      have hc : x₁.1 = x₂.1 := mul_left_cancel (inv_inj.mp heq)
      have h1 : x₁.1.1 • x₁.2.1 = x₂.1.1 • x₂.2.1 := by
        have e1 := congrArg Subtype.val hx₁
        have e2 := congrArg Subtype.val hx₂
        exact e1.trans e2.symm
      rw [hc] at h1
      have hX : x₁.2 = x₂.2 := Subtype.ext (by
        have h2 := congrArg (x₂.1.1⁻¹ • ·) h1
        rwa [smul_smul, smul_smul, inv_mul_cancel₀ x₂.1.ne_zero, one_smul, one_smul] at h2)
      exact Prod.ext hc hX
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      refine ⟨(c₀ * d⁻¹, ⟨d.1 • X₀, hd⟩), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply Subtype.ext; change (c₀ * d⁻¹).1 • (d.1 • X₀) = B.1
        rw [← hcg, Units.val_mul, smul_smul, mul_assoc, show d⁻¹.1 * d.1 = 1 from d.inv_mul,
          mul_one]
      · simp
  have htot := Finset.card_eq_sum_card_image f Finset.univ
  rw [himg, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm] at htot
  rw [← htot, Finset.card_univ, Fintype.card_prod, Fintype.card_coe,
    ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]

/-- The `p + 1` projective-line representatives `none ↦ M₂`, `some t ↦ M₁ + t • M₂`. -/
@[expose] def lineMat (M₁ M₂ : Matrix (Fin 3) (Fin 3) (ZMod p)) :
    Option (ZMod p) → Matrix (Fin 3) (Fin 3) (ZMod p)
  | none => M₂
  | some t => M₁ + t • M₂

/-- Any degree-3 polynomial over a field with no root is irreducible. -/
theorem irreducible_of_natDegree_three_no_root {F : Type*} [Field F] {f : Polynomial F}
    (hdeg : f.natDegree = 3) (hnoroot : ∀ t : F, f.eval t ≠ 0) : Irreducible f := by
  have hf0 : f ≠ 0 := fun h0 => by simp [h0] at hdeg
  refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun a b hab => ?_⟩
  have ha0 : a ≠ 0 := fun h => hf0 (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h => hf0 (by rw [hab, h, mul_zero])
  have hsum : a.natDegree + b.natDegree = 3 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
  have hno_deg1 : ∀ g : Polynomial F, g ∣ f → g.natDegree ≠ 1 := by
    intro g hg hd1
    have hcoeff1 : g.coeff 1 ≠ 0 := by
      rw [← hd1]
      exact Polynomial.leadingCoeff_ne_zero.mpr (fun h0 => by simp [h0] at hd1)
    have hg_eq : g = Polynomial.C (g.coeff 0) + Polynomial.C (g.coeff 1) * Polynomial.X := by
      ext n
      rcases n with _ | _ | n
      · simp
      · simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
    have hrt : g.eval (-g.coeff 0 / g.coeff 1) = 0 := by
      rw [hg_eq]
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [mul_div_cancel₀ _ hcoeff1]; ring
    obtain ⟨k, hk⟩ := hg
    exact hnoroot (-g.coeff 0 / g.coeff 1) (by rw [hk, Polynomial.eval_mul, hrt, zero_mul])
  have ha1 : a.natDegree ≠ 1 := hno_deg1 a ⟨b, hab⟩
  have hb1 : b.natDegree ≠ 1 := hno_deg1 b ⟨a, hab.trans (mul_comm a b)⟩
  have h0 : a.natDegree = 0 ∨ b.natDegree = 0 := by omega
  rcases h0 with ha | hb
  · exact Or.inl (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree ha0, ha]; rfl))
  · exact Or.inr (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hb0, hb]; rfl))

/-- Univariate determinant polynomial `D(X) = det(M₁ + X • M₂)`. -/
@[expose] noncomputable def lineDetPoly (M₁ M₂ : Matrix (Fin 3) (Fin 3) (ZMod p)) :
    Polynomial (ZMod p) :=
  (Matrix.of fun i j => Polynomial.C (M₁ i j) + Polynomial.C (M₂ i j) * Polynomial.X).det

/-- Univariate `minor2Sum` polynomial `Q(X) = minor2Sum(M₁ + X • M₂)`. -/
@[expose] noncomputable def lineQPoly (M₁ M₂ : Matrix (Fin 3) (Fin 3) (ZMod p)) :
    Polynomial (ZMod p) :=
  minor2Sum (Matrix.of fun i j => Polynomial.C (M₁ i j) + Polynomial.C (M₂ i j) * Polynomial.X)

theorem eval_lineDetPoly (M₁ M₂ : Matrix (Fin 3) (Fin 3) (ZMod p)) (t : ZMod p) :
    (lineDetPoly M₁ M₂).eval t = (M₁ + t • M₂).det := by
  unfold lineDetPoly
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  ring

theorem eval_lineQPoly (M₁ M₂ : Matrix (Fin 3) (Fin 3) (ZMod p)) (t : ZMod p) :
    (lineQPoly M₁ M₂).eval t = minor2Sum (M₁ + t • M₂) := by
  unfold lineQPoly minor2Sum
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  ring

theorem lineDetPoly_deg_and_coeff3 (M₁ M₂ : Matrix (Fin 3) (Fin 3) (ZMod p)) :
    (lineDetPoly M₁ M₂).natDegree ≤ 3 ∧ (lineDetPoly M₁ M₂).coeff 3 = M₂.det := by
  unfold lineDetPoly
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  have h1 : ∀ a b : ZMod p, (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 :=
    fun a b => by compute_degree!
  constructor
  · compute_degree!
  · have hlin : ∀ a1 b1 a2 b2 a3 b3 : ZMod p,
        ((Polynomial.C a1 + Polynomial.C b1 * Polynomial.X) *
          (Polynomial.C a2 + Polynomial.C b2 * Polynomial.X) *
          (Polynomial.C a3 + Polynomial.C b3 * Polynomial.X)).coeff 3 = b1 * b2 * b3 := by
      intro a1 b1 a2 b2 a3 b3
      have hexp : (Polynomial.C a1 + Polynomial.C b1 * Polynomial.X) *
          (Polynomial.C a2 + Polynomial.C b2 * Polynomial.X) *
          (Polynomial.C a3 + Polynomial.C b3 * Polynomial.X) =
          Polynomial.C (a1 * a2 * a3) +
          Polynomial.C (b1 * a2 * a3 + a1 * b2 * a3 + a1 * a2 * b3) * Polynomial.X +
          Polynomial.C (b1 * b2 * a3 + b1 * a2 * b3 + a1 * b2 * b3) * Polynomial.X ^ 2 +
          Polynomial.C (b1 * b2 * b3) * Polynomial.X ^ 3 := by
        simp only [map_add, map_mul]; ring
      rw [hexp]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      simp
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, hlin]

theorem lineQPoly_deg_and_coeff2 (M₁ M₂ : Matrix (Fin 3) (Fin 3) (ZMod p)) :
    (lineQPoly M₁ M₂).natDegree ≤ 2 ∧ (lineQPoly M₁ M₂).coeff 2 = minor2Sum M₂ := by
  unfold lineQPoly minor2Sum
  simp only [Matrix.of_apply]
  constructor
  · compute_degree!
  · have hquad : ∀ a1 b1 a2 b2 : ZMod p,
        ((Polynomial.C a1 + Polynomial.C b1 * Polynomial.X) *
          (Polynomial.C a2 + Polynomial.C b2 * Polynomial.X)).coeff 2 = b1 * b2 := by
      intro a1 b1 a2 b2
      have hexp : (Polynomial.C a1 + Polynomial.C b1 * Polynomial.X) *
          (Polynomial.C a2 + Polynomial.C b2 * Polynomial.X) =
          Polynomial.C (a1 * a2) + Polynomial.C (b1 * a2 + a1 * b2) * Polynomial.X +
          Polynomial.C (b1 * b2) * Polynomial.X ^ 2 := by
        simp only [map_add, map_mul]; ring
      rw [hexp]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      simp
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, hquad]

theorem poly_coeff_mul_top {F : Type*} [CommRing F] {f g : Polynomial F} {m n : ℕ}
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    (f * g).coeff (m + n) = f.coeff m * g.coeff n := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, n)]
  · intro x hx hne
    have hsum : x.1 + x.2 = m + n := Finset.mem_antidiagonal.mp hx
    by_cases h1 : m < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf h1), zero_mul]
    · have h2 : n < x.2 := by
        by_contra hle; push Not at hle
        exact hne (Prod.ext (by omega) (by omega))
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg h2), mul_zero]
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr (rfl : m + n = m + n)) h

/-- **Univariate multiplicity bound (`proj_mult_bound`):**
when `∃ idx, minor2Sum (lineMat idx) ≠ 0`, every `B ∈ Sl3 p` satisfies
`#{idx : B ∈ Oproj (lineMat idx)} * k(B) ≤ 6`. -/
theorem proj_mult_bound_of_q_ne_zero (hp5 : 5 ≤ p)
    {M₁ M₂ : Matrix (Fin 3) (Fin 3) (ZMod p)}
    (hell : ∀ s t : ZMod p, ¬(s = 0 ∧ t = 0) → IsRegElliptic (s • M₁ + t • M₂))
    (hq_ex : ∃ idx : Option (ZMod p), minor2Sum (lineMat M₁ M₂ idx) ≠ 0)
    (B : Sl3 p) :
    (Finset.univ.filter fun idx : Option (ZMod p) =>
        B ∈ Oproj (lineMat M₁ M₂ idx) (by
          cases idx with
          | none => simpa [lineMat] using (hell 0 1 (by simp)).1
          | some t => simpa [lineMat] using (hell 1 t (by simp)).1)).card * kScale B.1 ≤ 6 := by
  classical
  have hp3 : 3 ≤ p := by omega
  have hline_ell : ∀ idx : Option (ZMod p), IsRegElliptic (lineMat M₁ M₂ idx) := by
    intro idx; cases idx with
    | none => simpa [lineMat] using hell 0 1 (by simp)
    | some t => simpa [lineMat] using hell 1 t (by simp)
  set hit : Finset (Option (ZMod p)) := Finset.univ.filter fun idx : Option (ZMod p) =>
    B ∈ Oproj (lineMat M₁ M₂ idx) (hline_ell idx).1
  by_cases hhit : hit.card = 0
  · rw [hhit, zero_mul]; exact Nat.zero_le 6
  obtain ⟨idx₀, hidx₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hhit)
  have hB_in₀ : B ∈ Oproj (lineMat M₁ M₂ idx₀) (hline_ell idx₀).1 := (Finset.mem_filter.mp hidx₀).2
  obtain ⟨c₀, g₀, hcg₀⟩ := (mem_Oproj_iff (hline_ell idx₀).1 B).mp hB_in₀
  have hBell : IsRegElliptic B.1 := by
    rw [← hcg₀]; exact isRegElliptic_smul (isRegElliptic_conj (hline_ell idx₀) g₀) c₀.ne_zero
  set D := lineDetPoly M₁ M₂ with hD_def
  set Q := lineQPoly M₁ M₂ with hQ_def
  have hDpair := lineDetPoly_deg_and_coeff3 M₁ M₂
  have hQpair := lineQPoly_deg_and_coeff2 M₁ M₂
  have hDdeg_le : D.natDegree ≤ 3 := hDpair.1
  have hDcoeff3 : D.coeff 3 = M₂.det := hDpair.2
  have hQdeg_le : Q.natDegree ≤ 2 := hQpair.1
  have hQcoeff2 : Q.coeff 2 = minor2Sum M₂ := hQpair.2
  have hM2_det : M₂.det ≠ 0 := isRegElliptic_det_ne_zero (hline_ell none)
  have hDdeg : D.natDegree = 3 := le_antisymm hDdeg_le (Polynomial.le_natDegree_of_ne_zero
    (by rw [hDcoeff3]; exact hM2_det))
  have hD_irred : Irreducible D := irreducible_of_natDegree_three_no_root hDdeg fun t => by
    rw [hD_def, eval_lineDetPoly]; exact isRegElliptic_det_ne_zero (hline_ell (some t))
  have hQne : Q ≠ 0 := by
    intro hQ0
    obtain ⟨idx, hq⟩ := hq_ex
    cases idx with
    | none => exact hq (by rw [lineMat, ← hQcoeff2, hQ0, Polynomial.coeff_zero])
    | some t => exact hq (by rw [lineMat, ← eval_lineQPoly, ← hQ_def, hQ0, Polynomial.eval_zero])
  -- Helper: bound `hit.card` via roots of a nonzero polynomial `F` of degree `≤ d`.
  have hcount_poly : ∀ (F : Polynomial (ZMod p)) (d : ℕ), F ≠ 0 → F.natDegree ≤ d →
      (∀ t : ZMod p, some t ∈ hit → F.eval t = 0) →
      (none ∉ hit → hit.card ≤ d) ∧ (none ∈ hit → hit.card ≤ d + 1) := by
    intro F d hFne hFd hroots
    let S : Finset (ZMod p) := Finset.univ.filter fun t : ZMod p => some t ∈ hit
    have hS_le : S.card ≤ d := by
      have hsub : S ⊆ F.roots.toFinset := fun t ht => by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hFne, Polynomial.IsRoot.def]
        exact hroots t (Finset.mem_filter.mp ht).2
      calc S.card ≤ F.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ F.roots.card := Multiset.toFinset_card_le _
        _ ≤ F.natDegree := Polynomial.card_roots' _
        _ ≤ d := hFd
    have hhit_sub : hit ⊆ insert none (S.image some) := by
      intro x hx; cases x with
      | none => exact Finset.mem_insert_self _ _
      | some t => exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
    have himg_card : (S.image some).card = S.card :=
      Finset.card_image_of_injective _ (Option.some_injective _)
    constructor
    · intro hnone
      have hsub2 : hit ⊆ S.image some := by
        intro x hx
        cases x with
        | none => exact absurd hx hnone
        | some t =>
            exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
      exact (Finset.card_le_card hsub2).trans (by rw [himg_card]; exact hS_le)
    · intro _
      exact (Finset.card_le_card hhit_sub).trans
        ((Finset.card_insert_le _ _).trans (by rw [himg_card]; omega))
  -- Split on whether `minor2Sum B.1 = 0` or `≠ 0`.
  by_cases hqB : minor2Sum B.1 = 0
  · have hk3 : kScale B.1 ≤ 3 := kScale_le_three hBell
    have hhit_q0 : ∀ idx ∈ hit, minor2Sum (lineMat M₁ M₂ idx) = 0 := by
      intro idx hidx
      obtain ⟨c, g, hcg⟩ := (mem_Oproj_iff (hline_ell idx).1 B).mp (Finset.mem_filter.mp hidx).2
      have hqeq : minor2Sum B.1 = c.1 ^ 2 * minor2Sum (lineMat M₁ M₂ idx) := by
        rw [← hcg, minor2Sum_smul, minor2Sum_conj hp3]
      rw [hqB] at hqeq
      exact (mul_eq_zero.mp hqeq.symm).resolve_left (pow_ne_zero 2 c.ne_zero)
    have hhit2 : hit.card ≤ 2 := by
      by_cases hnone : none ∈ hit
      · have hqM2 : minor2Sum M₂ = 0 := hhit_q0 none hnone
        have hQdeg1 : Q.natDegree ≤ 1 := by
          by_contra hgt; push Not at hgt
          have h2 : Q.natDegree = 2 := by omega
          have hlc : Q.coeff 2 ≠ 0 := by rw [← h2]; exact Polynomial.leadingCoeff_ne_zero.mpr hQne
          exact hlc (hQcoeff2.trans hqM2)
        exact (hcount_poly Q 1 hQne hQdeg1 (fun t ht => by
          rw [hQ_def, eval_lineQPoly]; exact hhit_q0 (some t) ht)).2 hnone
      · exact (hcount_poly Q 2 hQne hQdeg_le (fun t ht => by
          rw [hQ_def, eval_lineQPoly]; exact hhit_q0 (some t) ht)).1 hnone
    exact Nat.mul_le_mul hhit2 hk3
  · have hk1 : kScale B.1 = 1 := kScale_eq_one_of_minor2Sum_ne_zero hp3 hBell hqB
    rw [hk1, mul_one]
    have hinv_eq : ∀ idx ∈ hit,
        minor2Sum B.1 ^ 3 * (lineMat M₁ M₂ idx).det ^ 2 =
          B.1.det ^ 2 * minor2Sum (lineMat M₁ M₂ idx) ^ 3 := by
      intro idx hidx
      obtain ⟨c, g, hcg⟩ := (mem_Oproj_iff (hline_ell idx).1 B).mp (Finset.mem_filter.mp hidx).2
      have hqeq : minor2Sum B.1 = c.1 ^ 2 * minor2Sum (lineMat M₁ M₂ idx) := by
        rw [← hcg, minor2Sum_smul, minor2Sum_conj hp3]
      have hdeq : B.1.det = c.1 ^ 3 * (lineMat M₁ M₂ idx).det := by
        rw [← hcg, Matrix.det_smul, Fintype.card_fin, det_conj]
      rw [hqeq, hdeq]; ring
    let R : Polynomial (ZMod p) :=
      Polynomial.C (minor2Sum B.1 ^ 3) * D ^ 2 - Polynomial.C (B.1.det ^ 2) * Q ^ 3
    have hRne : R ≠ 0 := by
      intro hR0
      have heq : Polynomial.C (minor2Sum B.1 ^ 3) * D ^ 2 = Polynomial.C (B.1.det ^ 2) * Q ^ 3 :=
        sub_eq_zero.mp hR0
      have hdvd : D ∣ Q ^ 3 := by
        have hBdet : B.1.det ^ 2 ≠ 0 := pow_ne_zero 2 (isRegElliptic_det_ne_zero hBell)
        have h1 : D ∣ Polynomial.C (B.1.det ^ 2) * Q ^ 3 := by
          refine ⟨Polynomial.C (minor2Sum B.1 ^ 3) * D, ?_⟩
          rw [← heq]; ring
        have h2 := dvd_mul_of_dvd_right h1 (Polynomial.C ((B.1.det ^ 2)⁻¹))
        have hsimp : Polynomial.C ((B.1.det ^ 2)⁻¹) * (Polynomial.C (B.1.det ^ 2) * Q ^ 3) =
            Q ^ 3 := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hBdet, map_one, one_mul]
        rwa [hsimp] at h2
      have hD_prime : Prime D := hD_irred.prime
      have hDQ : D ∣ Q := hD_prime.dvd_of_dvd_pow hdvd
      have hle := Polynomial.natDegree_le_of_dvd hDQ hQne
      omega
    have hRdeg6 : R.natDegree ≤ 6 := by
      have h1 : (Polynomial.C (minor2Sum B.1 ^ 3) * D ^ 2).natDegree ≤ 6 := by
        refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_C, zero_add]
        exact (Polynomial.natDegree_pow_le).trans (by omega)
      have h2 : (Polynomial.C (B.1.det ^ 2) * Q ^ 3).natDegree ≤ 6 := by
        refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_C, zero_add]
        exact (Polynomial.natDegree_pow_le).trans (by omega)
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2)
    have hRcoeff6 :
        R.coeff 6 = minor2Sum B.1 ^ 3 * M₂.det ^ 2 - B.1.det ^ 2 * minor2Sum M₂ ^ 3 := by
      have hD2 : (D ^ 2).coeff 6 = M₂.det ^ 2 := by
        rw [sq, show (6 : ℕ) = 3 + 3 from rfl, poly_coeff_mul_top hDdeg_le hDdeg_le, hDcoeff3, sq]
      have hQ2 : (Q ^ 2).natDegree ≤ 4 ∧ (Q ^ 2).coeff 4 = minor2Sum M₂ ^ 2 := by
        refine ⟨(Polynomial.natDegree_pow_le).trans (by omega), ?_⟩
        rw [sq, show (4 : ℕ) = 2 + 2 from rfl, poly_coeff_mul_top hQdeg_le hQdeg_le, hQcoeff2, sq]
      have hQ3 : (Q ^ 3).coeff 6 = minor2Sum M₂ ^ 3 := by
        rw [pow_succ, show (6 : ℕ) = 4 + 2 from rfl, poly_coeff_mul_top hQ2.1 hQdeg_le,
          hQ2.2, hQcoeff2]; ring
      simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hD2, hQ3]
    have hRroots : ∀ t : ZMod p, some t ∈ hit → R.eval t = 0 := fun t ht => by
      simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, hD_def, hQ_def, eval_lineDetPoly, eval_lineQPoly]
      exact sub_eq_zero.mpr (hinv_eq (some t) ht)
    by_cases hnone : none ∈ hit
    · have hcoeff0 : R.coeff 6 = 0 := by rw [hRcoeff6]; exact sub_eq_zero.mpr (hinv_eq none hnone)
      have hRdeg5 : R.natDegree ≤ 5 := by
        by_contra hgt; push Not at hgt
        have h6 : R.natDegree = 6 := by omega
        have hlc : R.coeff 6 ≠ 0 := by rw [← h6]; exact Polynomial.leadingCoeff_ne_zero.mpr hRne
        exact hlc hcoeff0
      exact (hcount_poly R 5 hRne hRdeg5 hRroots).2 hnone
    · exact (hcount_poly R 6 hRne hRdeg6 hRroots).1 hnone

private lemma zmod5_cube_cube (d : ZMod 5) : (d ^ 3) ^ 3 = d := by
  decide +revert

/-- If `minor2Sum M = 0` for regular elliptic `M`, then `p ≠ 5` (every `d ∈ 𝔽₅` is a cube). -/
theorem ne_five_of_all_minor2Sum_zero {M : Matrix (Fin 3) (Fin 3) (ZMod p)}
    (hM : IsRegElliptic M) (hq0 : minor2Sum M = 0) : p ≠ 5 := by
  rintro rfl
  have h := (isRegElliptic_iff_cubic.mp hM).2 (M.det ^ 3)
  rw [hq0, zero_mul, add_zero, zmod5_cube_cube, sub_self] at h
  exact h rfl

/-- Elementary pure-`ℤ` Cauchy-Schwarz inequality. -/
theorem int_sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℤ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℤ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnonneg : (0 : ℤ) ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : (∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2) =
      2 * ((s.card : ℤ) * (∑ i ∈ s, (f i) ^ 2) - (∑ i ∈ s, f i) ^ 2) := by
    have h1 : ∀ i ∈ s, (∑ j ∈ s, (f i - f j) ^ 2) =
        (s.card : ℤ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := fun i _ => by
      have : ∀ j ∈ s, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 := fun j _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have h2 : (∑ i ∈ s, 2 * f i * ∑ j ∈ s, f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, sq]; ring
    rw [h2]; ring
  linarith

/-- Double-count second-moment bound over projective line `lineMat M₁ M₂`. -/
theorem sum_sq_NInt_le_of_mult (hp5 : 5 ≤ p) {M₁ M₂ A : Matrix (Fin 3) (Fin 3) (ZMod p)}
    (hell : ∀ s t : ZMod p, ¬(s = 0 ∧ t = 0) → IsRegElliptic (s • M₁ + t • M₂))
    (hA : IsRegElliptic A) (Cmult : ℕ)
    (hCmult : ∀ B : Sl3 p, (Finset.univ.filter fun idx : Option (ZMod p) =>
      B ∈ Oproj (lineMat M₁ M₂ idx) (by
        cases idx with
        | none => simpa [lineMat] using (hell 0 1 (by simp)).1
        | some t => simpa [lineMat] using (hell 1 t (by simp)).1)).card * kScale B.1 ≤ Cmult) :
    (∑ idx : Option (ZMod p), (NInt (lineMat M₁ M₂ idx) A) ^ 2) ≤
      (Cmult : ℤ) * (kScale A : ℤ) * (p : ℤ) ^ 8 := by
  classical
  have hline_ell : ∀ idx : Option (ZMod p), IsRegElliptic (lineMat M₁ M₂ idx) := by
    intro idx; cases idx with
    | none => simpa [lineMat] using hell 0 1 (by simp)
    | some t => simpa [lineMat] using hell 1 t (by simp)
  set Osz : ℕ := p ^ 3 * (p - 1) * (p ^ 2 - 1)
  have hOsz : ∀ idx : Option (ZMod p), (matOrbit (lineMat M₁ M₂ idx)).card = Osz :=
    fun idx => card_matOrbit_regElliptic (hline_ell idx)
  have hOA : (matOrbit A).card = Osz := card_matOrbit_regElliptic hA
  have hlhs : ((p - 1 : ℕ) : ℤ) * (Osz : ℤ) *
      (∑ idx : Option (ZMod p), (NInt (lineMat M₁ M₂ idx) A) ^ 2) =
      ∑ idx : Option (ZMod p), ∑ B ∈ Oproj (lineMat M₁ M₂ idx) (hline_ell idx).1,
        (kScale B.1 : ℤ) * (NInt A B.1) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have hconst : ∀ B ∈ Oproj (lineMat M₁ M₂ idx) (hline_ell idx).1,
        (kScale B.1 : ℤ) * (NInt A B.1) ^ 2 =
          (kScale (lineMat M₁ M₂ idx) : ℤ) * (NInt (lineMat M₁ M₂ idx) A) ^ 2 := by
      intro B hB
      rw [kScale_eq_of_mem_Oproj (hline_ell idx).1 hB]
      obtain ⟨c, g, hcg⟩ := (mem_Oproj_iff (hline_ell idx).1 B).mp hB
      have hBell : IsRegElliptic B.1 := by
        rw [← hcg]; exact isRegElliptic_smul (isRegElliptic_conj (hline_ell idx) g) c.ne_zero
      have hN_eq : NInt A B.1 = NInt (lineMat M₁ M₂ idx) A := by
        rw [NInt_symm hA hBell]
        have hH : HInt B.1 A = HInt (lineMat M₁ M₂ idx) A := by
          rw [← hcg, HInt_smul_left c.ne_zero, HInt_conj_left]
        rw [HInt_eq_mul_NInt hBell, HInt_eq_mul_NInt (hline_ell idx)] at hH
        have hpos : ((p ^ 3 - 1 : ℕ) : ℤ) ≠ 0 := by
          have : 1 < p ^ 3 := by calc 1 < 5 ^ 3 := by decide
            _ ≤ p ^ 3 := Nat.pow_le_pow_left hp5 3
          exact_mod_cast (Nat.sub_pos_of_lt this).ne'
        exact mul_left_cancel₀ hpos hH
      rw [hN_eq]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    have hkO := kScale_mul_card_Oproj (hline_ell idx)
    rw [hOsz idx] at hkO
    have hcast : ((Oproj (lineMat M₁ M₂ idx) (hline_ell idx).1).card : ℤ) *
        (kScale (lineMat M₁ M₂ idx) : ℤ) = ((p - 1 : ℕ) : ℤ) * (Osz : ℤ) := by
      exact_mod_cast (mul_comm _ _).trans hkO
    rw [hcast]
  have hrhs : (∑ idx : Option (ZMod p), ∑ B ∈ Oproj (lineMat M₁ M₂ idx) (hline_ell idx).1,
      (kScale B.1 : ℤ) * (NInt A B.1) ^ 2) ≤
      (Cmult : ℤ) * ∑ B : Sl3 p, (NInt A B.1) ^ 2 := by
    have hswap : (∑ idx : Option (ZMod p), ∑ B ∈ Oproj (lineMat M₁ M₂ idx) (hline_ell idx).1,
        (kScale B.1 : ℤ) * (NInt A B.1) ^ 2) =
        ∑ B : Sl3 p, (((Finset.univ.filter fun idx : Option (ZMod p) =>
          B ∈ Oproj (lineMat M₁ M₂ idx) (hline_ell idx).1).card * kScale B.1 : ℕ) : ℤ) *
            (NInt A B.1) ^ 2 := by
      have h1 : ∀ idx : Option (ZMod p),
          (∑ B ∈ Oproj (lineMat M₁ M₂ idx) (hline_ell idx).1,
            (kScale B.1 : ℤ) * (NInt A B.1) ^ 2) =
          ∑ B : Sl3 p, if B ∈ Oproj (lineMat M₁ M₂ idx) (hline_ell idx).1
            then (kScale B.1 : ℤ) * (NInt A B.1) ^ 2 else 0 := fun idx => by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        Nat.cast_mul, mul_assoc]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_le_sum fun B _ => ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCmult B) (sq_nonneg _)
  have hparseval := int_parseval_sl3 hp5 hA
  rw [hOA] at hparseval
  have hle : ((p - 1 : ℕ) : ℤ) * (Osz : ℤ) *
      (∑ idx : Option (ZMod p), (NInt (lineMat M₁ M₂ idx) A) ^ 2) ≤
      ((p - 1 : ℕ) : ℤ) * (Osz : ℤ) * ((Cmult : ℤ) * (kScale A : ℤ) * (p : ℤ) ^ 8) := by
    have h1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by zify [show 1 ≤ p by omega]
    calc _ = _ := hlhs
      _ ≤ (Cmult : ℤ) * ∑ B : Sl3 p, (NInt A B.1) ^ 2 := hrhs
      _ = (Cmult : ℤ) * ((Osz : ℤ) * (kScale A : ℤ) * (p : ℤ) ^ 8 * ((p : ℤ) - 1)) := by
          rw [hparseval]
      _ = ((p - 1 : ℕ) : ℤ) * (Osz : ℤ) * ((Cmult : ℤ) * (kScale A : ℤ) * (p : ℤ) ^ 8) := by
          rw [h1]; ring
  have hpos : (0 : ℤ) < ((p - 1 : ℕ) : ℤ) * (Osz : ℤ) := by
    have h1 : 0 < p - 1 := by omega
    have h1lt : 1 < p ^ 2 := lt_of_lt_of_le (by decide : 1 < 5 ^ 2) (Nat.pow_le_pow_left hp5 2)
    have h2 : 0 < Osz := mul_pos (mul_pos (pow_pos (by omega) 3) (by omega))
      (Nat.sub_pos_of_lt h1lt)
    exact_mod_cast Nat.mul_pos h1 h2
  exact le_of_mul_le_mul_left hle hpos

theorem poly_ineq_p5 {p : ℤ} (hp : 5 ≤ p) :
    18 * (p + 1) * p ^ 4 ≤ (p - 1) ^ 4 * (p ^ 2 - 1) ^ 2 := by
  have hfac2 : (p - 1) ^ 4 * (p ^ 2 - 1) ^ 2 = (p + 1) * ((p - 1) ^ 6 * (p + 1)) := by ring
  rw [hfac2]
  have h5 : 4 * p ≤ 5 * (p - 1) := by linarith
  have hpow : (4 * p) ^ 6 ≤ (5 * (p - 1)) ^ 6 := pow_le_pow_left₀ (by linarith) h5 6
  have h6 : 4096 * p ^ 6 ≤ 15625 * (p - 1) ^ 6 := by
    calc 4096 * p ^ 6 = (4 * p) ^ 6 := by ring
      _ ≤ (5 * (p - 1)) ^ 6 := hpow
      _ = 15625 * (p - 1) ^ 6 := by ring
  have hmul6 : 4096 * p ^ 6 * (p + 1) ≤ 15625 * ((p - 1) ^ 6 * (p + 1)) := by
    have := mul_le_mul_of_nonneg_right h6 (by linarith : (0 : ℤ) ≤ p + 1)
    linarith
  have hp2 : (25 : ℤ) ≤ p ^ 2 := by
    calc (25 : ℤ) = 5 ^ 2 := by ring
      _ ≤ p ^ 2 := pow_le_pow_left₀ (by omega) hp 2
  have h25_6 : (150 : ℤ) ≤ p ^ 2 * (p + 1) :=
    calc (150 : ℤ) = 25 * 6 := by ring
      _ ≤ p ^ 2 * (p + 1) := mul_le_mul hp2 (by linarith) (by omega) (by linarith)
  have hp4 : (0 : ℤ) ≤ p ^ 4 := pow_nonneg (by linarith) 4
  have hlow : 15625 * (18 * p ^ 4) ≤ 4096 * p ^ 6 * (p + 1) := by
    calc 15625 * (18 * p ^ 4) = 281250 * p ^ 4 := by ring
      _ ≤ (4096 * 150) * p ^ 4 := mul_le_mul_of_nonneg_right (by omega) hp4
      _ ≤ (4096 * (p ^ 2 * (p + 1))) * p ^ 4 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h25_6 (by omega)) hp4
      _ = 4096 * p ^ 6 * (p + 1) := by ring
  have hbase : 18 * p ^ 4 ≤ (p - 1) ^ 6 * (p + 1) := by linarith
  calc 18 * (p + 1) * p ^ 4 = (p + 1) * (18 * p ^ 4) := by ring
    _ ≤ (p + 1) * ((p - 1) ^ 6 * (p + 1)) := mul_le_mul_of_nonneg_left hbase (by linarith)

theorem poly_ineq_p7 {p : ℤ} (hp : 7 ≤ p) : 9 * p ^ 4 ≤ (p - 1) ^ 6 := by
  have h7 : 6 * p ≤ 7 * (p - 1) := by linarith
  have hpow : (6 * p) ^ 6 ≤ (7 * (p - 1)) ^ 6 := pow_le_pow_left₀ (by linarith) h7 6
  have h6 : 46656 * p ^ 6 ≤ 117649 * (p - 1) ^ 6 := by
    calc 46656 * p ^ 6 = (6 * p) ^ 6 := by ring
      _ ≤ (7 * (p - 1)) ^ 6 := hpow
      _ = 117649 * (p - 1) ^ 6 := by ring
  have hp2 : (49 : ℤ) ≤ p ^ 2 := by
    calc (49 : ℤ) = 7 ^ 2 := by ring
      _ ≤ p ^ 2 := pow_le_pow_left₀ (by omega) hp 2
  have hp4 : (0 : ℤ) ≤ p ^ 4 := pow_nonneg (by linarith) 4
  have hlow : 117649 * (9 * p ^ 4) ≤ 46656 * p ^ 6 := by
    calc 117649 * (9 * p ^ 4) = 1058841 * p ^ 4 := by ring
      _ ≤ (46656 * 49) * p ^ 4 := mul_le_mul_of_nonneg_right (by omega) hp4
      _ ≤ (46656 * p ^ 2) * p ^ 4 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp2 (by omega)) hp4
      _ = 46656 * p ^ 6 := by ring
  linarith

/-- **Pure-`ℤ` Cauchy-Schwarz bound for regular elliptic `A` (`rho_regElliptic_ge`):**
`p ^ 3 * countGLZeroPair M₁ M₂ A ≥ |GL₃|`. -/
theorem rho_regElliptic_ge (hp5 : 5 ≤ p) {M₁ M₂ A : Matrix (Fin 3) (Fin 3) (ZMod p)}
    (hell : ∀ s t : ZMod p, ¬(s = 0 ∧ t = 0) → IsRegElliptic (s • M₁ + t • M₂))
    (hA : IsRegElliptic A) :
    Fintype.card (GL (Fin 3) (ZMod p)) ≤ p ^ 3 * countGLZeroPair M₁ M₂ A := by
  classical
  have hline_ell : ∀ idx : Option (ZMod p), IsRegElliptic (lineMat M₁ M₂ idx) := by
    intro idx; cases idx with
    | none => simpa [lineMat] using hell 0 1 (by simp)
    | some t => simpa [lineMat] using hell 1 t (by simp)
  set Osz : ℕ := p ^ 3 * (p - 1) * (p ^ 2 - 1)
  set S : ℤ := ∑ idx : Option (ZMod p), NInt (lineMat M₁ M₂ idx) A
  have hCS : S ^ 2 ≤ ((p : ℤ) + 1) * ∑ idx : Option (ZMod p), (NInt (lineMat M₁ M₂ idx) A) ^ 2 := by
    have h := int_sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Option (ZMod p)))
      (fun idx => NInt (lineMat M₁ M₂ idx) A)
    have hcard : ((Finset.univ : Finset (Option (ZMod p))).card : ℤ) = (p : ℤ) + 1 := by
      rw [Finset.card_univ, Fintype.card_option, ZMod.card]; push_cast; ring
    simpa [S, hcard] using h
  have hOsz_int : (Osz : ℤ) = (p : ℤ) ^ 3 * ((p : ℤ) - 1) * ((p : ℤ) ^ 2 - 1) := by
    simp only [Osz]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega),
      Nat.cast_sub (one_le_pow₀ (by omega))]
    push_cast; ring
  have hpz : (5 : ℤ) ≤ p := by exact_mod_cast hp5
  have hkA3 : (kScale A : ℤ) ≤ 3 := by exact_mod_cast kScale_le_three hA
  have hS_sq : (p : ℤ) ^ 2 * S ^ 2 ≤ (((p : ℤ) - 1) * (Osz : ℤ)) ^ 2 := by
    by_cases hq_ex : ∃ idx : Option (ZMod p), minor2Sum (lineMat M₁ M₂ idx) ≠ 0
    · have hsum_le := sum_sq_NInt_le_of_mult hp5 hell hA 6
        (proj_mult_bound_of_q_ne_zero hp5 hell hq_ex)
      have h1 : (p : ℤ) ^ 2 * S ^ 2 ≤ 18 * ((p : ℤ) + 1) * (p : ℤ) ^ 10 := by
        have hp8 : (0 : ℤ) ≤ (p : ℤ) ^ 8 := pow_nonneg (by linarith) 8
        have hstep : S ^ 2 ≤ ((p : ℤ) + 1) * (6 * (kScale A : ℤ) * (p : ℤ) ^ 8) :=
          hCS.trans (mul_le_mul_of_nonneg_left (by simpa using hsum_le) (by linarith))
        have hstep2 : 6 * (kScale A : ℤ) * (p : ℤ) ^ 8 ≤ 18 * (p : ℤ) ^ 8 :=
          mul_le_mul_of_nonneg_right (by linarith) hp8
        have hstep3 : S ^ 2 ≤ ((p : ℤ) + 1) * (18 * (p : ℤ) ^ 8) :=
          hstep.trans (mul_le_mul_of_nonneg_left hstep2 (by linarith))
        calc (p : ℤ) ^ 2 * S ^ 2
            ≤ (p : ℤ) ^ 2 * (((p : ℤ) + 1) * (18 * (p : ℤ) ^ 8)) :=
              mul_le_mul_of_nonneg_left hstep3 (sq_nonneg _)
          _ = 18 * ((p : ℤ) + 1) * (p : ℤ) ^ 10 := by ring
      have h2 : 18 * ((p : ℤ) + 1) * (p : ℤ) ^ 10 ≤ (((p : ℤ) - 1) * (Osz : ℤ)) ^ 2 := by
        rw [hOsz_int]
        have hfac : (((p : ℤ) - 1) * ((p : ℤ) ^ 3 * ((p : ℤ) - 1) * ((p : ℤ) ^ 2 - 1))) ^ 2 =
            (p : ℤ) ^ 6 * (((p : ℤ) - 1) ^ 4 * ((p : ℤ) ^ 2 - 1) ^ 2) := by ring
        rw [hfac]
        have hp6 : (0 : ℤ) ≤ (p : ℤ) ^ 6 := pow_nonneg (by linarith) 6
        calc 18 * ((p : ℤ) + 1) * (p : ℤ) ^ 10
            = (p : ℤ) ^ 6 * (18 * ((p : ℤ) + 1) * (p : ℤ) ^ 4) := by ring
          _ ≤ (p : ℤ) ^ 6 * (((p : ℤ) - 1) ^ 4 * ((p : ℤ) ^ 2 - 1) ^ 2) :=
              mul_le_mul_of_nonneg_left (poly_ineq_p5 hpz) hp6
      exact h1.trans h2
    · push Not at hq_ex
      have hp5_ne : p ≠ 5 := ne_five_of_all_minor2Sum_zero (hline_ell none) (hq_ex none)
      have hp7 : 7 ≤ p := by
        have hprime : p.Prime := Fact.out
        have hp6 : p ≠ 6 := fun h => by subst h; exact absurd hprime (by decide)
        omega
      have htriv : ∀ B : Sl3 p, (Finset.univ.filter fun idx : Option (ZMod p) =>
          B ∈ Oproj (lineMat M₁ M₂ idx) (hline_ell idx).1).card * kScale B.1 ≤ 3 * (p + 1) := by
        intro B
        by_cases h0 : (Finset.univ.filter fun idx : Option (ZMod p) =>
            B ∈ Oproj (lineMat M₁ M₂ idx) (hline_ell idx).1).card = 0
        · rw [h0, zero_mul]; exact Nat.zero_le _
        obtain ⟨idx₀, hidx₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
        obtain ⟨c₀, g₀, hcg₀⟩ := (mem_Oproj_iff (hline_ell idx₀).1 B).mp
          (Finset.mem_filter.mp hidx₀).2
        have hBell : IsRegElliptic B.1 := by
          rw [← hcg₀]; exact isRegElliptic_smul (isRegElliptic_conj (hline_ell idx₀) g₀) c₀.ne_zero
        have hle1 : (Finset.univ.filter fun idx : Option (ZMod p) =>
            B ∈ Oproj (lineMat M₁ M₂ idx) (hline_ell idx).1).card ≤ p + 1 := by
          calc _ ≤ (Finset.univ : Finset (Option (ZMod p))).card := Finset.card_filter_le _ _
            _ = p + 1 := by rw [Finset.card_univ, Fintype.card_option, ZMod.card]
        have hle2 : kScale B.1 ≤ 3 := kScale_le_three hBell
        calc _ ≤ (p + 1) * 3 := Nat.mul_le_mul hle1 hle2
          _ = 3 * (p + 1) := mul_comm _ _
      have hsum_le := sum_sq_NInt_le_of_mult hp5 hell hA (3 * (p + 1)) htriv
      have h1 : (p : ℤ) ^ 2 * S ^ 2 ≤ 9 * ((p : ℤ) + 1) ^ 2 * (p : ℤ) ^ 10 := by
        have hcast : ((3 * (p + 1) : ℕ) : ℤ) = 3 * ((p : ℤ) + 1) := by push_cast; ring
        rw [hcast] at hsum_le
        have hstep : S ^ 2 ≤ ((p : ℤ) + 1) * (3 * ((p : ℤ) + 1) * (kScale A : ℤ) * (p : ℤ) ^ 8) :=
          hCS.trans (mul_le_mul_of_nonneg_left hsum_le (by linarith))
        have hpos8 : (0 : ℤ) ≤ ((p : ℤ) + 1) * (p : ℤ) ^ 8 :=
          mul_nonneg (by linarith) (pow_nonneg (by linarith) 8)
        have hstep2 : 3 * ((p : ℤ) + 1) * (kScale A : ℤ) * (p : ℤ) ^ 8 ≤
            9 * ((p : ℤ) + 1) * (p : ℤ) ^ 8 := by
          calc 3 * ((p : ℤ) + 1) * (kScale A : ℤ) * (p : ℤ) ^ 8
              = (3 * (kScale A : ℤ)) * (((p : ℤ) + 1) * (p : ℤ) ^ 8) := by ring
            _ ≤ 9 * (((p : ℤ) + 1) * (p : ℤ) ^ 8) :=
                mul_le_mul_of_nonneg_right (by linarith) hpos8
            _ = 9 * ((p : ℤ) + 1) * (p : ℤ) ^ 8 := by ring
        have hstep3 : S ^ 2 ≤ ((p : ℤ) + 1) * (9 * ((p : ℤ) + 1) * (p : ℤ) ^ 8) :=
          hstep.trans (mul_le_mul_of_nonneg_left hstep2 (by linarith))
        calc (p : ℤ) ^ 2 * S ^ 2
            ≤ (p : ℤ) ^ 2 * (((p : ℤ) + 1) * (9 * ((p : ℤ) + 1) * (p : ℤ) ^ 8)) :=
              mul_le_mul_of_nonneg_left hstep3 (sq_nonneg _)
          _ = 9 * ((p : ℤ) + 1) ^ 2 * (p : ℤ) ^ 10 := by ring
      have h2 : 9 * ((p : ℤ) + 1) ^ 2 * (p : ℤ) ^ 10 ≤ (((p : ℤ) - 1) * (Osz : ℤ)) ^ 2 := by
        rw [hOsz_int]
        have hfac : (((p : ℤ) - 1) * ((p : ℤ) ^ 3 * ((p : ℤ) - 1) * ((p : ℤ) ^ 2 - 1))) ^ 2 =
            (p : ℤ) ^ 6 * ((p : ℤ) + 1) ^ 2 * ((p : ℤ) - 1) ^ 6 := by ring
        rw [hfac]
        have hp7z : (7 : ℤ) ≤ p := by exact_mod_cast hp7
        have hnonneg : (0 : ℤ) ≤ (p : ℤ) ^ 6 * ((p : ℤ) + 1) ^ 2 :=
          mul_nonneg (pow_nonneg (by linarith) 6) (sq_nonneg _)
        calc 9 * ((p : ℤ) + 1) ^ 2 * (p : ℤ) ^ 10
            = (p : ℤ) ^ 6 * ((p : ℤ) + 1) ^ 2 * (9 * (p : ℤ) ^ 4) := by ring
          _ ≤ (p : ℤ) ^ 6 * ((p : ℤ) + 1) ^ 2 * ((p : ℤ) - 1) ^ 6 :=
              mul_le_mul_of_nonneg_left (poly_ineq_p7 hp7z) hnonneg
      exact h1.trans h2
  -- Conclude `(p - 1) * Osz + p * S ≥ 0`, hence `p ^ 3 * countGLZeroPair ≥ |GL₃|`.
  have hOsz_nonneg : (0 : ℤ) ≤ ((p : ℤ) - 1) * (Osz : ℤ) :=
    mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hlin : 0 ≤ ((p : ℤ) - 1) * (Osz : ℤ) + (p : ℤ) * S := by
    by_contra hlt; push Not at hlt
    have hneg : ((p : ℤ) - 1) * (Osz : ℤ) < -((p : ℤ) * S) := by linarith
    have hsq_gt : (((p : ℤ) - 1) * (Osz : ℤ)) ^ 2 < (-((p : ℤ) * S)) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hneg.le hOsz_nonneg
      have h2 := mul_lt_mul_of_pos_right hneg (lt_of_le_of_lt hOsz_nonneg hneg)
      calc (((p : ℤ) - 1) * (Osz : ℤ)) ^ 2
          = (((p : ℤ) - 1) * (Osz : ℤ)) * (((p : ℤ) - 1) * (Osz : ℤ)) := sq _
        _ ≤ (((p : ℤ) - 1) * (Osz : ℤ)) * (-((p : ℤ) * S)) := h1
        _ < (-((p : ℤ) * S)) * (-((p : ℤ) * S)) := h2
        _ = (-((p : ℤ) * S)) ^ 2 := (sq _).symm
    have heq : (-((p : ℤ) * S)) ^ 2 = (p : ℤ) ^ 2 * S ^ 2 := by ring
    linarith
  have hid := proj_line_int_identity M₁ M₂ A
  have hsum_H : (∑ t : ZMod p, HInt (M₁ + t • M₂) A) + HInt M₂ A =
      ((p ^ 3 - 1 : ℕ) : ℤ) * S := by
    have hopt : S = (∑ t : ZMod p, NInt (M₁ + t • M₂) A) + NInt M₂ A := by
      simp only [S, Fintype.sum_option, lineMat, add_comm]
    rw [hopt, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun t _ => HInt_eq_mul_NInt (hline_ell (some t)) A
    · exact HInt_eq_mul_NInt (hline_ell none) A
  have hGL_eq : (Fintype.card (GL (Fin 3) (ZMod p)) : ℤ) = ((p ^ 3 - 1 : ℕ) : ℤ) * (Osz : ℤ) := by
    have hc := card_GL3 (p := p)
    rw [Nat.card_eq_fintype_card] at hc
    rw [hc, hOsz_int]
    have h1 : 1 ≤ p ^ 3 := one_le_pow₀ (by omega)
    have h2 : p ≤ p ^ 3 := Nat.le_self_pow (by decide) p
    have h3 : p ^ 2 ≤ p ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3]
    push_cast; ring
  have hfinal : (Fintype.card (GL (Fin 3) (ZMod p)) : ℤ) ≤
      (p : ℤ) ^ 3 * (countGLZeroPair M₁ M₂ A : ℤ) := by
    have hp3_pos : (0 : ℤ) ≤ ((p ^ 3 - 1 : ℕ) : ℤ) := Nat.cast_nonneg _
    have hstep : (p : ℤ) ^ 3 * (countGLZeroPair M₁ M₂ A : ℤ) -
        (Fintype.card (GL (Fin 3) (ZMod p)) : ℤ) =
        ((p ^ 3 - 1 : ℕ) : ℤ) * (((p : ℤ) - 1) * (Osz : ℤ) + (p : ℤ) * S) := by
      linear_combination (p : ℤ) * hid + (p : ℤ) * hsum_H + ((p : ℤ) - 1) * hGL_eq
    have hmul_nn : (0 : ℤ) ≤ ((p ^ 3 - 1 : ℕ) : ℤ) * (((p : ℤ) - 1) * (Osz : ℤ) + (p : ℤ) * S) :=
      mul_nonneg hp3_pos hlin
    linarith
  exact_mod_cast hfinal

/-- **Lemma P5.7 (`orbital_density_ge_of_sq_ne_zero`):**
for EVERY `A ∈ sl₃(𝔽_p)` (`5 ≤ p`) with `A ^ 2 ≠ 0`, `|GL₃| ≤ p ^ 3 * countGLZeroPair M₁ M₂ A`. -/
theorem orbital_density_ge_of_sq_ne_zero (hp5 : 5 ≤ p)
    {M₁ M₂ A : Matrix (Fin 3) (Fin 3) (ZMod p)}
    (hell : ∀ s t : ZMod p, ¬(s = 0 ∧ t = 0) → IsRegElliptic (s • M₁ + t • M₂))
    (htr : A.trace = 0) (hsq : A ^ 2 ≠ 0) :
    Fintype.card (GL (Fin 3) (ZMod p)) ≤ p ^ 3 * countGLZeroPair M₁ M₂ A := by
  have hpz : (5 : ℤ) ≤ p := by exact_mod_cast hp5
  have hp23 : (p : ℤ) ^ 2 ≤ (p : ℤ) ^ 3 := by
    calc (p : ℤ) ^ 2 = (p : ℤ) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (p : ℤ) ^ 2 * p := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = (p : ℤ) ^ 3 := by ring
  rcases sl3_sq_ne_zero_trichotomy hp5 htr hsq with hA_ell | ⟨g, hg⟩ | ⟨g, μ, A₂, hg, hdet⟩
  · exact rho_regElliptic_ge hp5 hell hA_ell
  · have hid := proj_line_int_identity M₁ M₂ A
    have hpos_t : ∀ t : ZMod p, 0 < HInt (M₁ + t • M₂) A := fun t => by
      rw [← HInt_conj_right g, hg]; exact HInt_J3_pos (by simpa using hell 1 t (by simp))
    have hpos_2 : 0 < HInt M₂ A := by
      rw [← HInt_conj_right g, hg]; exact HInt_J3_pos (by simpa using hell 0 1 (by simp))
    have hsum_pos : (0 : ℤ) ≤ ∑ t : ZMod p, HInt (M₁ + t • M₂) A :=
      Finset.sum_nonneg fun t _ => le_of_lt (hpos_t t)
    have hle : (Fintype.card (GL (Fin 3) (ZMod p)) : ℤ) ≤
        (p : ℤ) ^ 2 * (countGLZeroPair M₁ M₂ A : ℤ) := by linarith
    have hle3 : (Fintype.card (GL (Fin 3) (ZMod p)) : ℤ) ≤
        (p : ℤ) ^ 3 * (countGLZeroPair M₁ M₂ A : ℤ) :=
      hle.trans (mul_le_mul_of_nonneg_right hp23 (Nat.cast_nonneg _))
    exact_mod_cast hle3
  · have hid := proj_line_int_identity M₁ M₂ A
    have hz_t : ∀ t : ZMod p, HInt (M₁ + t • M₂) A = 0 := fun t => by
      rw [← HInt_conj_right g, hg]
      exact HInt_blockDiag12_eq_zero (by simpa using hell 1 t (by simp)) μ A₂ hdet
    have hz_2 : HInt M₂ A = 0 := by
      rw [← HInt_conj_right g, hg]
      exact HInt_blockDiag12_eq_zero (by simpa using hell 0 1 (by simp)) μ A₂ hdet
    rw [Finset.sum_eq_zero (fun t _ => hz_t t), hz_2, add_zero, add_zero] at hid
    have hle3 : (Fintype.card (GL (Fin 3) (ZMod p)) : ℤ) ≤
        (p : ℤ) ^ 3 * (countGLZeroPair M₁ M₂ A : ℤ) := by
      have hle : (Fintype.card (GL (Fin 3) (ZMod p)) : ℤ) ≤
          (p : ℤ) ^ 2 * (countGLZeroPair M₁ M₂ A : ℤ) := by linarith
      exact hle.trans (mul_le_mul_of_nonneg_right hp23 (Nat.cast_nonneg _))
    exact_mod_cast hle3

end ParsevalAndCS

section Subcase4

variable {p : ℕ} [Fact p.Prime]

/-- Any `3 × 3` matrix with `A ^ 2 = 0` has every `2 × 2` minor equal to `0`. -/
theorem minor2x2_eq_zero_of_sq_eq_zero {A : Matrix (Fin 3) (Fin 3) (ZMod p)} (hsq : A ^ 2 = 0)
    (i₁ i₂ j₁ j₂ : Fin 3) : A i₁ j₁ * A i₂ j₂ = A i₁ j₂ * A i₂ j₁ := by
  by_contra hne
  let u₁ : Fin 3 → ZMod p := fun k => A k j₁
  let u₂ : Fin 3 → ZMod p := fun k => A k j₂
  let w : Fin 3 → ZMod p := cross3 u₁ u₂
  have hw : w ≠ 0 := by
    intro h0
    have hsub : A i₁ j₁ * A i₂ j₂ - A i₁ j₂ * A i₂ j₁ ≠ 0 := sub_ne_zero.mpr hne
    have hc0 := congrFun h0 0
    have hc1 := congrFun h0 1
    have hc2 := congrFun h0 2
    simp only [w, u₁, u₂, cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply] at hc0 hc1 hc2
    fin_cases i₁ <;> fin_cases i₂ <;> simp_all <;>
      exact hsub (by first | ring | linear_combination hc0 | linear_combination -hc0
                           | linear_combination hc1 | linear_combination -hc1
                           | linear_combination hc2 | linear_combination -hc2)
  have hrow_mul : ∀ r : Fin 3, ∃ α : ZMod p, (fun k => A r k) = α • w := by
    intro r
    have hdot1 : (fun k => A r k) ⬝ᵥ u₁ = 0 := by
      have h := congrFun (congrFun hsq r) j₁
      simpa [sq, Matrix.mul_apply, dotProduct, u₁] using h
    have hdot2 : (fun k => A r k) ⬝ᵥ u₂ = 0 := by
      have h := congrFun (congrFun hsq r) j₂
      simpa [sq, Matrix.mul_apply, dotProduct, u₂] using h
    have hvtp : cross3 w (fun k => A r k) = 0 := by
      funext i
      fin_cases i <;>
        simp [w, cross3, dotProduct, Fin.sum_univ_three] at hdot1 hdot2 ⊢ <;>
        first | linear_combination u₂ 0 * hdot1 - u₁ 0 * hdot2
              | linear_combination u₂ 1 * hdot1 - u₁ 1 * hdot2
              | linear_combination u₂ 2 * hdot1 - u₁ 2 * hdot2
    exact (cross3_eq_zero_iff hw).mp hvtp
  obtain ⟨α₁, hα₁⟩ := hrow_mul i₁
  obtain ⟨α₂, hα₂⟩ := hrow_mul i₂
  have e11 : A i₁ j₁ = α₁ * w j₁ := congrFun hα₁ j₁
  have e12 : A i₁ j₂ = α₁ * w j₂ := congrFun hα₁ j₂
  have e21 : A i₂ j₁ = α₂ * w j₁ := congrFun hα₂ j₁
  have e22 : A i₂ j₂ = α₂ * w j₂ := congrFun hα₂ j₂
  apply hne
  rw [e11, e12, e21, e22]; ring

/-- Over `ZMod p` (`5 ≤ p`), a degree-`≤ 2` polynomial vanishing outside a set of size `≤ 2`
is identically `0` (in particular its constant term is `0`). -/
theorem quad_const_eq_zero_of_almost_all (hp5 : 5 ≤ p) {a b c : ZMod p}
    {S : Finset (ZMod p)} (hS : S.card ≤ 2)
    (h0 : ∀ t : ZMod p, t ∉ S → a + b * t + c * t ^ 2 = 0) : a = 0 := by
  classical
  let f : Polynomial (ZMod p) :=
    Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2
  have hf : f = 0 := by
    by_contra hne
    have hdeg : f.natDegree ≤ 2 := by dsimp only [f]; compute_degree!
    have hsub : (Finset.univ \ S) ⊆ f.roots.toFinset := by
      intro t ht
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      simpa [f, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
        Polynomial.eval_X] using h0 t (Finset.mem_sdiff.mp ht).2
    have hcard_compl : p - 2 ≤ (Finset.univ \ S).card := by
      have h1 : (Finset.univ : Finset (ZMod p)).card ≤ (Finset.univ \ S).card + S.card := by
        have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (ZMod p)) S
        rw [Finset.univ_inter] at this
        omega
      rw [Finset.card_univ, ZMod.card] at h1
      omega
    have hroots_le : f.roots.toFinset.card ≤ 2 :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' f).trans hdeg)
    have hle := (Finset.card_le_card hsub).trans hroots_le
    omega
  have := congrArg (fun g : Polynomial (ZMod p) => g.coeff 0) hf
  simpa [f, Polynomial.coeff_C, Polynomial.coeff_X] using this

/-- If `P(t) * Q(t) = 0` for all `t : ZMod p` (`5 ≤ p`), where `P, Q` have degree `≤ 2`
and `P` is nonzero at some `t₀`, then `Q(0) = 0`. -/
theorem quad_mul_quad_const_zero (hp5 : 5 ≤ p) {u₀ u₁ u₂ v₀ v₁ v₂ : ZMod p}
    (hprod : ∀ t : ZMod p, (u₀ + u₁ * t + u₂ * t ^ 2) * (v₀ + v₁ * t + v₂ * t ^ 2) = 0)
    (hu : ∃ t₀ : ZMod p, u₀ + u₁ * t₀ + u₂ * t₀ ^ 2 ≠ 0) : v₀ = 0 := by
  classical
  let P : Polynomial (ZMod p) :=
    Polynomial.C u₀ + Polynomial.C u₁ * Polynomial.X + Polynomial.C u₂ * Polynomial.X ^ 2
  have hPne : P ≠ 0 := by
    obtain ⟨t₀, ht₀⟩ := hu
    intro h0; apply ht₀
    have := congrArg (Polynomial.eval t₀) h0
    simpa [P] using this
  have hPdeg : P.natDegree ≤ 2 := by dsimp only [P]; compute_degree!
  have hS : P.roots.toFinset.card ≤ 2 :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hPdeg)
  refine quad_const_eq_zero_of_almost_all hp5 (b := v₁) (c := v₂) hS fun t ht => ?_
  have hPt : u₀ + u₁ * t + u₂ * t ^ 2 ≠ 0 := by
    intro h0; apply ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
    simpa [P] using h0
  exact (mul_eq_zero.mp (hprod t)).resolve_left hPt

/-- **Lemma P5.9 (`cubic_bound_p5_of_P_sq_eq_zero` — Pointwise Subcase 4b):**
if `P₀(Z) ^ 2 = 0` for every `Z`, then `P₀(Z) = 0` on a codimension-`≤ 3` subspace,
yielding `|Z| ≤ p ^ 3 * #{P₀(Z) = 0}`. -/
theorem cubic_bound_p5_of_P_sq_eq_zero (hp5 : 5 ≤ p) {m : ℕ}
    {d : Fin m → Fin m → Fin m → ZMod p}
    (halt : ∀ r l s, d l r s = -d r l s) (hdiag : ∀ r s, d r r s = 0)
    (hcyc : ∀ r l s, d r l s + d l s r + d s r l = 0)
    (hsq0 : ∀ Z : Fin 3 → Fin m → ZMod p, (h3CubicP d Z) ^ 2 = 0) :
    Nat.card (Fin 3 → Fin m → ZMod p) ≤
      p ^ 3 * Nat.card {Z : Fin 3 → Fin m → ZMod p // h3CubicP d Z = 0} := by
  classical
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd (by decide)
      ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h))
    omega
  let q : (Fin m → ZMod p) → (Fin m → ZMod p) → ZMod p := fun a b => h3Phi d a b a
  -- Case 1: `q ≡ 0`. Polarization + `hcyc` forces `d = 0`, so `P₀ ≡ 0`.
  by_cases hq_zero : ∀ a b : Fin m → ZMod p, q a b = 0
  · have hd0 : ∀ r l s : Fin m, d r l s = 0 := by
      intro r l s
      have hpol : ∀ a b c : Fin m → ZMod p, h3Phi d a b c + h3Phi d c b a = 0 := fun a b c => by
        have h := hq_zero (a + c) b
        change h3Phi d (a + c) b (a + c) = 0 at h
        rw [h3Phi_add_left, h3Phi_add_right, h3Phi_add_right] at h
        have ha : h3Phi d a b a = 0 := hq_zero a b
        have hc : h3Phi d c b c = 0 := hq_zero c b
        rw [ha, hc] at h
        linear_combination h
      have hbasis : ∀ i j k : Fin m,
          h3Phi d (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) = d i j k := by
        intro i j k
        unfold h3Phi
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · rw [Finset.sum_eq_single k]
            · simp
            · intro s' _ hs'; simp [Pi.single_eq_of_ne hs']
            · intro h; exact absurd (Finset.mem_univ k) h
          · intro l' _ hl'; exact Finset.sum_eq_zero fun _ _ => by simp [Pi.single_eq_of_ne hl']
          · intro h; exact absurd (Finset.mem_univ j) h
        · intro r' _ hr'
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            simp [Pi.single_eq_of_ne hr']
        · intro h; exact absurd (Finset.mem_univ i) h
      have hswap : ∀ i j k : Fin m, d j k i = d i j k := fun i j k => by
        have h3 := hpol (Pi.single i 1) (Pi.single j 1) (Pi.single k 1)
        rw [hbasis, hbasis] at h3
        have h4 : d k j i = -d i j k := eq_neg_of_add_eq_zero_right h3
        rw [halt j k i] at h4
        exact neg_inj.mp h4
      have h3d : (3 : ZMod p) * d r l s = 0 := by
        have hc := hcyc r l s
        rw [hswap r l s, hswap l s r, hswap r l s] at hc
        linear_combination hc
      exact (mul_eq_zero.mp h3d).resolve_left h3ne
    have hP0 : ∀ Z : Fin 3 → Fin m → ZMod p, h3CubicP d Z = 0 := fun Z => by
      ext α γ; simp [h3CubicP, h3Phi, hd0]
    let φ : {Z : Fin 3 → Fin m → ZMod p // h3CubicP d Z = 0} ≃ (Fin 3 → Fin m → ZMod p) :=
      { toFun := Subtype.val
        invFun := fun Z => ⟨Z, hP0 Z⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcard : Nat.card {Z : Fin 3 → Fin m → ZMod p // h3CubicP d Z = 0} =
        Nat.card (Fin 3 → Fin m → ZMod p) := Nat.card_congr φ
    rw [hcard]
    exact Nat.le_mul_of_pos_left _ (pow_pos (Fact.out : p.Prime).pos 3)
  -- Case 2: `∃ a₀ b, q a₀ b ≠ 0`. Recover nonzero linear `ℓ₀` with `ℓ₀(b) = 0 ⇒ Φ(c, a, b) = 0`.
  · push Not at hq_zero
    obtain ⟨a₀, c₀', hc₀'⟩ := hq_zero
    let L₀ : (Fin m → ZMod p) → ZMod p := fun b => q a₀ b
    let c₀ : Fin m → ZMod p := (L₀ c₀')⁻¹ • c₀'
    have hL₀_add : ∀ x y, L₀ (x + y) = L₀ x + L₀ y := fun x y => h3Phi_add_mid d a₀ x y a₀
    have hL₀_smul : ∀ t x, L₀ (t • x) = t * L₀ x := fun t x => h3Phi_smul_mid d t a₀ x a₀
    have hL₀_c₀ : L₀ c₀ = 1 := by
      rw [hL₀_smul, inv_mul_cancel₀ hc₀']
    have hL₀_a₀ : L₀ a₀ = 0 := h3Phi_self d halt hdiag a₀ a₀
    -- Key `2 × 2` minor `(1, 2) × (0, 1)` of `P₀(![a, b, c])`: `q a b * Φ c a b = q b a * q a c`.
    have hminor : ∀ a b c : Fin m → ZMod p, q a b * h3Phi d c a b = q b a * q a c := by
      intro a b c
      have hm := minor2x2_eq_zero_of_sq_eq_zero (hsq0 ![a, b, c]) 1 2 0 1
      simp only [h3CubicP, Matrix.of_apply] at hm
      change h3Phi d c a a * h3Phi d a b b = h3Phi d c a b * h3Phi d a b a at hm
      rw [h3Phi_skew d halt a c a, h3Phi_skew d halt b a b] at hm
      change (-q a c) * (-q b a) = h3Phi d c a b * q a b at hm
      linear_combination -hm
    -- Define `ℓ₀ b := -Φ c₀ a₀ b` (linear in `b`).
    let ℓ₀ : (Fin m → ZMod p) → ZMod p := fun b => -h3Phi d c₀ a₀ b
    have hℓ₀_add : ∀ x y, ℓ₀ (x + y) = ℓ₀ x + ℓ₀ y := fun x y => by
      simp only [ℓ₀, h3Phi_add_right]; ring
    have hℓ₀_smul : ∀ t x, ℓ₀ (t • x) = t * ℓ₀ x := fun t x => by
      simp only [ℓ₀, h3Phi_smul_right]; ring
    -- Step 2a: `q b a₀ = -L₀ b * ℓ₀ b`, and `Φ c a₀ b = -L₀ c * ℓ₀ b`, and `ℓ₀ a₀ = 1`.
    have hq_ba0 : ∀ b, q b a₀ = -L₀ b * ℓ₀ b := fun b => by
      have hm := hminor a₀ b c₀
      have hneg : h3Phi d c₀ a₀ b = -ℓ₀ b := (neg_neg _).symm
      rw [hneg] at hm
      change L₀ b * (-ℓ₀ b) = q b a₀ * L₀ c₀ at hm
      rw [hL₀_c₀, mul_one] at hm
      linear_combination -hm
    have hΦ_a0_nz : ∀ b c, L₀ b ≠ 0 → h3Phi d c a₀ b = -L₀ c * ℓ₀ b := fun b c hLb => by
      have hm := hminor a₀ b c
      change L₀ b * h3Phi d c a₀ b = q b a₀ * L₀ c at hm
      rw [hq_ba0 b] at hm
      exact mul_left_cancel₀ hLb (by linear_combination hm)
    have hΦ_a0 : ∀ b c, h3Phi d c a₀ b = -L₀ c * ℓ₀ b := fun b c => by
      by_cases hLb : L₀ b ≠ 0
      · exact hΦ_a0_nz b c hLb
      · push Not at hLb
        have h1 := hΦ_a0_nz (b + c₀) c (by rw [hL₀_add, hLb, hL₀_c₀, zero_add]; exact one_ne_zero)
        have h2 := hΦ_a0_nz c₀ c (by rw [hL₀_c₀]; exact one_ne_zero)
        rw [h3Phi_add_right, hℓ₀_add] at h1
        linear_combination h1 - h2
    have hℓ₀_a₀ : ℓ₀ a₀ = 1 := by
      have h := hΦ_a0 a₀ c₀
      rw [hL₀_c₀] at h
      have h1 : h3Phi d c₀ a₀ a₀ = -L₀ c₀ := by
        rw [h3Phi_skew d halt a₀ c₀ a₀]
      rw [hL₀_c₀] at h1
      linear_combination h - h1
    -- Step 2b: minor `(0, 2) × (0, 1)` of `P₀(![a, b, a₀])` gives `ℓ₀ a q b a + ℓ₀ b q a b = 0`.
    have hq_skew : ∀ a b, ℓ₀ a * q b a + ℓ₀ b * q a b = 0 := by
      intro a b
      have hmul : ∀ b', L₀ b' * (ℓ₀ a * q b' a + ℓ₀ b' * q a b') = 0 := by
        intro b'
        have hm := minor2x2_eq_zero_of_sq_eq_zero (hsq0 ![a, b', a₀]) 0 2 0 1
        simp only [h3CubicP, Matrix.of_apply] at hm
        change h3Phi d b' a₀ a * h3Phi d a b' b' = h3Phi d b' a₀ b' * h3Phi d a b' a at hm
        rw [hΦ_a0 a b', hΦ_a0 b' b', h3Phi_skew d halt b' a b'] at hm
        change (-L₀ b' * ℓ₀ a) * (-q b' a) = (-L₀ b' * ℓ₀ b') * q a b' at hm
        linear_combination hm
      -- Expand in `t ↦ b + t • c₀`: `L₀(b + t c₀) = L₀ b + t`, other factor is deg `≤ 2` in `t`.
      have hpoly : ∀ t : ZMod p, (L₀ b + 1 * t + 0 * t ^ 2) *
          ((ℓ₀ a * q b a + ℓ₀ b * q a b) +
            (ℓ₀ a * (h3Phi d b a c₀ + h3Phi d c₀ a b) + ℓ₀ b * q a c₀ + ℓ₀ c₀ * q a b) * t +
            (ℓ₀ a * q c₀ a + ℓ₀ c₀ * q a c₀) * t ^ 2) = 0 := fun t => by
        have h := hmul (b + t • c₀)
        have hL : L₀ (b + t • c₀) = L₀ b + t := by rw [hL₀_add, hL₀_smul, hL₀_c₀, mul_one]
        have hℓ : ℓ₀ (b + t • c₀) = ℓ₀ b + t * ℓ₀ c₀ := by rw [hℓ₀_add, hℓ₀_smul]
        have hq1 : q (b + t • c₀) a = q b a + t * (h3Phi d b a c₀ + h3Phi d c₀ a b) +
            t ^ 2 * q c₀ a := by
          simp only [q, h3Phi_add_left, h3Phi_add_right, h3Phi_smul_left, h3Phi_smul_right]; ring
        have hq2 : q a (b + t • c₀) = q a b + t * q a c₀ := by
          simp only [q, h3Phi_add_mid, h3Phi_smul_mid]
        rw [hL, hℓ, hq1, hq2] at h
        linear_combination h
      exact quad_mul_quad_const_zero hp5 hpoly ⟨1 - L₀ b, by ring_nf; exact one_ne_zero⟩
    -- Step 2c: `q b a * (ℓ₀ a * Φ c a b + ℓ₀ b * q a c) = 0` for all `a, b, c`.
    have hkey_mul : ∀ a b c, q b a * (ℓ₀ a * h3Phi d c a b + ℓ₀ b * q a c) = 0 := fun a b c => by
      have hm := hminor a b c
      have hs := hq_skew a b
      linear_combination h3Phi d c a b * hs - ℓ₀ b * hm
    -- Step 2d: Cancel `q b a` first for `a` with `∃ b₀, q b₀ a ≠ 0`.
    have hkey_good_a : ∀ a b c, (∃ b₀, q b₀ a ≠ 0) →
        ℓ₀ a * h3Phi d c a b + ℓ₀ b * q a c = 0 := by
      rintro a b c ⟨b₀, hb₀⟩
      let δ := b₀ - b
      have hpoly : ∀ t : ZMod p,
          (q b a + (h3Phi d b a δ + h3Phi d δ a b) * t + q δ a * t ^ 2) *
          ((ℓ₀ a * h3Phi d c a b + ℓ₀ b * q a c) +
            (ℓ₀ a * h3Phi d c a δ + ℓ₀ δ * q a c) * t + 0 * t ^ 2) = 0 := fun t => by
        have h := hkey_mul a (b + t • δ) c
        have hq1 : q (b + t • δ) a = q b a + (h3Phi d b a δ + h3Phi d δ a b) * t +
            q δ a * t ^ 2 := by
          simp only [q, h3Phi_add_left, h3Phi_add_right, h3Phi_smul_left, h3Phi_smul_right]; ring
        have hΦ1 : h3Phi d c a (b + t • δ) = h3Phi d c a b + t * h3Phi d c a δ := by
          rw [h3Phi_add_right, h3Phi_smul_right]
        have hℓ1 : ℓ₀ (b + t • δ) = ℓ₀ b + t * ℓ₀ δ := by rw [hℓ₀_add, hℓ₀_smul]
        rw [hq1, hΦ1, hℓ1] at h
        linear_combination h
      refine quad_mul_quad_const_zero hp5 hpoly ⟨1, ?_⟩
      have h1 : q b a + (h3Phi d b a δ + h3Phi d δ a b) * 1 + q δ a * 1 ^ 2 =
          q (b + (1 : ZMod p) • δ) a := by
        simp only [q, h3Phi_add_left, h3Phi_add_right, h3Phi_smul_left, h3Phi_smul_right]; ring
      rw [h1, one_smul, show b + δ = b₀ from add_sub_cancel b b₀]
      exact hb₀
    -- Pick `b₁` with `L₀ b₁ ≠ 0 ∧ ℓ₀ b₁ ≠ 0`, so `q b₁ a₀ ≠ 0`.
    have hb₁_ex : ∃ b₁, q b₁ a₀ ≠ 0 := by
      by_cases h : ℓ₀ c₀ ≠ 0
      · refine ⟨c₀, ?_⟩; rw [hq_ba0, hL₀_c₀]; simpa using h
      · push Not at h
        refine ⟨a₀ + c₀, ?_⟩
        rw [hq_ba0, hL₀_add, hL₀_a₀, hL₀_c₀, hℓ₀_add, hℓ₀_a₀, h]
        simp
    obtain ⟨b₁, hb₁⟩ := hb₁_ex
    -- Step 2e: Extend `ℓ₀ a * Φ c a b + ℓ₀ b * q a c = 0` to ALL `a, b, c` via `a + t • (a₀ - a)`.
    have hkey : ∀ a b c, ℓ₀ a * h3Phi d c a b + ℓ₀ b * q a c = 0 := by
      intro a b c
      let δ := a₀ - a
      have hpoly : ∀ t : ZMod p,
          (q b₁ a + q b₁ δ * t + 0 * t ^ 2) *
          ((ℓ₀ a * h3Phi d c a b + ℓ₀ b * q a c) +
            (ℓ₀ a * h3Phi d c δ b + ℓ₀ δ * h3Phi d c a b +
              ℓ₀ b * (h3Phi d a c δ + h3Phi d δ c a)) * t +
            (ℓ₀ δ * h3Phi d c δ b + ℓ₀ b * q δ c) * t ^ 2) = 0 := fun t => by
        by_cases hq_t : q b₁ (a + t • δ) = 0
        · have hlin : q b₁ a + q b₁ δ * t + 0 * t ^ 2 = q b₁ (a + t • δ) := by
            simp only [q, h3Phi_add_mid, h3Phi_smul_mid]; ring
          rw [hlin, hq_t, zero_mul]
        · have h := hkey_good_a (a + t • δ) b c ⟨b₁, hq_t⟩
          have hℓ : ℓ₀ (a + t • δ) = ℓ₀ a + t * ℓ₀ δ := by rw [hℓ₀_add, hℓ₀_smul]
          have hΦ : h3Phi d c (a + t • δ) b = h3Phi d c a b + t * h3Phi d c δ b := by
            rw [h3Phi_add_mid, h3Phi_smul_mid]
          have hq : q (a + t • δ) c = q a c + t * (h3Phi d a c δ + h3Phi d δ c a) +
              t ^ 2 * q δ c := by
            simp only [q, h3Phi_add_left, h3Phi_add_right, h3Phi_smul_left, h3Phi_smul_right]; ring
          rw [hℓ, hΦ, hq] at h
          have h2 : (ℓ₀ a * h3Phi d c a b + ℓ₀ b * q a c) +
              (ℓ₀ a * h3Phi d c δ b + ℓ₀ δ * h3Phi d c a b +
                ℓ₀ b * (h3Phi d a c δ + h3Phi d δ c a)) * t +
              (ℓ₀ δ * h3Phi d c δ b + ℓ₀ b * q δ c) * t ^ 2 = 0 := by linear_combination h
          rw [h2, mul_zero]
      refine quad_mul_quad_const_zero hp5 hpoly ⟨1, ?_⟩
      have h1 : q b₁ a + q b₁ δ * 1 + 0 * 1 ^ 2 = q b₁ (a + (1 : ZMod p) • δ) := by
        simp only [q, h3Phi_add_mid, h3Phi_smul_mid]; ring
      rw [h1, one_smul, show a + δ = a₀ from add_sub_cancel a a₀]
      exact hb₁
    -- Step 2f: `ℓ₀ b = 0 ⇒ ∀ a c, Φ c a b = 0`.
    have hkill : ∀ b, ℓ₀ b = 0 → ∀ a c, h3Phi d c a b = 0 := by
      intro b hb a c
      have hnz : ∀ a', ℓ₀ a' ≠ 0 → h3Phi d c a' b = 0 := fun a' ha' => by
        have h := hkey a' b c
        rw [hb, zero_mul, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_left ha'
      by_cases ha : ℓ₀ a ≠ 0
      · exact hnz a ha
      · push Not at ha
        have h1 := hnz (a + a₀) (by rw [hℓ₀_add, ha, hℓ₀_a₀, zero_add]; exact one_ne_zero)
        have h2 := hnz a₀ (by rw [hℓ₀_a₀]; exact one_ne_zero)
        rw [h3Phi_add_mid] at h1
        linear_combination h1 - h2
    -- Count `{Z | ∀ α, ℓ₀ (Z α) = 0}`: bijection with `Fin 3 → {v | ℓ₀ v = 0}`, index `p ^ 3`.
    let Kℓ : Type := {v : Fin m → ZMod p // ℓ₀ v = 0}
    have hcard_Kℓ : p * Nat.card Kℓ = Nat.card (Fin m → ZMod p) := by
      let φ : (ZMod p × Kℓ) ≃ (Fin m → ZMod p) :=
        { toFun := fun ⟨t, v⟩ => t • a₀ + v.1
          invFun := fun x => (ℓ₀ x, ⟨x - ℓ₀ x • a₀, by
            rw [show x - ℓ₀ x • a₀ = x + (-ℓ₀ x) • a₀ by ext i; simp; ring,
              hℓ₀_add, hℓ₀_smul, hℓ₀_a₀]; ring⟩)
          left_inv := fun ⟨t, v⟩ => Prod.ext
            (by dsimp only; rw [hℓ₀_add, hℓ₀_smul, hℓ₀_a₀, v.2]; ring)
            (Subtype.ext (by
              dsimp only
              have ht : ℓ₀ (t • a₀ + v.1) = t := by rw [hℓ₀_add, hℓ₀_smul, hℓ₀_a₀, v.2]; ring
              rw [ht, add_sub_cancel_left]))
          right_inv := fun x => add_sub_cancel _ _ }
      rw [← Nat.card_congr φ, Nat.card_prod, Nat.card_eq_fintype_card (α := ZMod p), ZMod.card]
    have hinj : Nat.card (Fin 3 → Kℓ) ≤
        Nat.card {Z : Fin 3 → Fin m → ZMod p // h3CubicP d Z = 0} := by
      refine Nat.card_le_card_of_injective (fun Z => ⟨fun α => (Z α).1, ?_⟩) ?_
      · ext α γ
        exact hkill (Z γ).1 (Z γ).2 (Z (α + 2)).1 (Z (α + 1)).1
      · intro Z₁ Z₂ h
        funext α
        exact Subtype.ext (congrFun (congrArg Subtype.val h) α)
    have hpow : p ^ 3 * Nat.card (Fin 3 → Kℓ) = Nat.card (Fin 3 → Fin m → ZMod p) := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rw [← mul_pow]
      have h' : p * Fintype.card Kℓ = Fintype.card (Fin m → ZMod p) := by
        simpa [Nat.card_eq_fintype_card] using hcard_Kℓ
      rw [h']
      simp only [Fintype.card_fun, Fintype.card_fin]
    rw [← hpow]
    exact Nat.mul_le_mul_left _ hinj

theorem h3CubicP_trace_zero_of_cyc {m : ℕ}
    {d : Fin m → Fin m → Fin m → ZMod p}
    (hcyc : ∀ r l s, d r l s + d l s r + d s r l = 0)
    (Z : Fin 3 → Fin m → ZMod p) : (h3CubicP d Z).trace = 0 := by
  rw [Matrix.trace_fin_three]
  simp only [h3CubicP, Matrix.of_apply, Fin.reduceAdd, h3Phi]
  have h2 : (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m, d r l s * Z 2 r * Z 0 l * Z 1 s) =
      ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m, d l s r * Z 1 r * Z 2 l * Z 0 s := by
    calc ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m, d r l s * Z 2 r * Z 0 l * Z 1 s
        = ∑ l : Fin m, ∑ s : Fin m, ∑ r : Fin m, d l s r * Z 2 l * Z 0 s * Z 1 r := rfl
      _ = ∑ l : Fin m, ∑ r : Fin m, ∑ s : Fin m, d l s r * Z 2 l * Z 0 s * Z 1 r :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m, d l s r * Z 2 l * Z 0 s * Z 1 r :=
          Finset.sum_comm
      _ = ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m, d l s r * Z 1 r * Z 2 l * Z 0 s :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring
  have h3 : (∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m, d r l s * Z 0 r * Z 1 l * Z 2 s) =
      ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m, d s r l * Z 1 r * Z 2 l * Z 0 s := by
    calc ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m, d r l s * Z 0 r * Z 1 l * Z 2 s
        = ∑ s : Fin m, ∑ r : Fin m, ∑ l : Fin m, d s r l * Z 0 s * Z 1 r * Z 2 l := rfl
      _ = ∑ r : Fin m, ∑ s : Fin m, ∑ l : Fin m, d s r l * Z 0 s * Z 1 r * Z 2 l :=
          Finset.sum_comm
      _ = ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m, d s r l * Z 0 s * Z 1 r * Z 2 l :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m, d s r l * Z 1 r * Z 2 l * Z 0 s :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring
  rw [h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun s _ => ?_
  have hc := hcyc r l s
  linear_combination hc * Z 1 r * Z 2 l * Z 0 s

/-- **Subcase 4a (`cubic_bound_p5_of_P_sq_ne_zero`):** when `∃ Z₀, P₀(Z₀)² ≠ 0`, degree-`≤ 6`
support bound (`p ≥ 5`) + `GL₃` orbital average yield `|Z| ≤ p ^ 5 * #{tr(M₁ P₀) = tr(M₂ P₀) = 0}`.
-/
theorem cubic_bound_p5_of_P_sq_ne_zero (hp5 : 5 ≤ p)
    {M₁ M₂ : Matrix (Fin 3) (Fin 3) (ZMod p)}
    (hell : ∀ s t : ZMod p, ¬(s = 0 ∧ t = 0) → IsRegElliptic (s • M₁ + t • M₂))
    {m : ℕ} {d : Fin m → Fin m → Fin m → ZMod p}
    (halt : ∀ r l s, d l r s = -d r l s) (hdiag : ∀ r s, d r r s = 0)
    (hcyc : ∀ r l s, d r l s + d l s r + d s r l = 0)
    (hsq_ex : ∃ Z₀ : Fin 3 → Fin m → ZMod p, (h3CubicP d Z₀) ^ 2 ≠ 0) :
    Nat.card (Fin 3 → Fin m → ZMod p) ≤
      p ^ 5 * Nat.card {Z : Fin 3 → Fin m → ZMod p //
        (M₁ * h3CubicP d Z).trace = 0 ∧ (M₂ * h3CubicP d Z).trace = 0} := by
  classical
  obtain ⟨Z₀, hZ₀⟩ := hsq_ex
  have hij_ex : ∃ i₀ j₀ : Fin 3, ((h3CubicP d Z₀) ^ 2) i₀ j₀ ≠ 0 := by
    by_contra hall; push Not at hall
    apply hZ₀; ext i j; exact hall i j
  obtain ⟨i₀, j₀, hij₀⟩ := hij_ex
  let coord (α : Fin 3) (r : Fin m) : (Fin 3 → Fin m → ZMod p) →ₗ[ZMod p] ZMod p :=
    { toFun := fun Z => Z α r
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hpolyP : ∀ α γ : Fin 3,
      IsPolyMap p 3 (fun Z : Multiplicative (Fin 3 → Fin m → ZMod p) =>
        h3CubicP d (Multiplicative.toAdd Z) α γ) := by
    intro α γ
    change IsPolyMap p 3 (fun Z : Multiplicative (Fin 3 → Fin m → ZMod p) =>
      ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
        d r l s * (Multiplicative.toAdd Z) (α + 1) r * (Multiplicative.toAdd Z) (α + 2) l *
          (Multiplicative.toAdd Z) γ s)
    refine IsPolyMap.sum Finset.univ fun r _ => IsPolyMap.sum Finset.univ fun l _ =>
      IsPolyMap.sum Finset.univ fun s _ => ?_
    have h1 := (IsPolyMap.const (H := Multiplicative (Fin 3 → Fin m → ZMod p)) (d r l s)).mul
      (isPolyMap_linearMap (coord (α + 1) r))
    have h2 := h1.mul (isPolyMap_linearMap (coord (α + 2) l))
    exact h2.mul (isPolyMap_linearMap (coord γ s))
  have hpolySq : IsPolyMap p 6 (fun Z : Multiplicative (Fin 3 → Fin m → ZMod p) =>
      ((h3CubicP d (Multiplicative.toAdd Z)) ^ 2) i₀ j₀) := by
    have heq : (fun Z : Multiplicative (Fin 3 → Fin m → ZMod p) =>
        ((h3CubicP d (Multiplicative.toAdd Z)) ^ 2) i₀ j₀) =
        fun Z => ∑ k : Fin 3,
          h3CubicP d (Multiplicative.toAdd Z) i₀ k * h3CubicP d (Multiplicative.toAdd Z) k j₀ :=
      funext fun Z => by rw [sq, Matrix.mul_apply]
    rw [heq]
    exact IsPolyMap.sum Finset.univ fun k _ => (hpolyP i₀ k).mul (hpolyP k j₀)
  let f0 : Empty → Multiplicative (Fin 3 → Fin m → ZMod p) → ZMod p := Empty.elim
  let k0 : Empty → ℕ := Empty.elim
  have hsupp := card_zeros_system_ne_ge
    (H := Multiplicative (Fin 3 → Fin m → ZMod p)) isPGroup_multiplicative_zmod
    (ι := Empty) (f := f0) (k := k0) (fun j => j.elim)
    hpolySq (r := 2) (by omega) (Multiplicative.ofAdd Z₀) (fun j => j.elim) hij₀
  rw [Fintype.sum_empty, add_zero] at hsupp
  let G : Finset (Fin 3 → Fin m → ZMod p) :=
    Finset.univ.filter fun Z => (h3CubicP d Z) ^ 2 ≠ 0
  have hG_bound : Nat.card (Fin 3 → Fin m → ZMod p) ≤ p ^ 2 * G.card := by
    have hcard_dom : Nat.card (Multiplicative (Fin 3 → Fin m → ZMod p)) =
        Nat.card (Fin 3 → Fin m → ZMod p) := Nat.card_congr Multiplicative.toAdd
    rw [hcard_dom] at hsupp
    refine hsupp.trans (Nat.mul_le_mul_left _ ?_)
    let ιh : {h : Multiplicative (Fin 3 → Fin m → ZMod p) //
          (∀ j : Empty, f0 j h = 0) ∧
            ((h3CubicP d (Multiplicative.toAdd h)) ^ 2) i₀ j₀ ≠ 0} →
        {Z : Fin 3 → Fin m → ZMod p // (h3CubicP d Z) ^ 2 ≠ 0} :=
      fun h => ⟨Multiplicative.toAdd h.1, fun h0 => h.2.2 (by rw [h0]; rfl)⟩
    have hinj : Nat.card {h : Multiplicative (Fin 3 → Fin m → ZMod p) //
          (∀ j : Empty, f0 j h = 0) ∧
            ((h3CubicP d (Multiplicative.toAdd h)) ^ 2) i₀ j₀ ≠ 0} ≤
        Nat.card {Z : Fin 3 → Fin m → ZMod p // (h3CubicP d Z) ^ 2 ≠ 0} := by
      refine Nat.card_le_card_of_injective ιh fun h₁ h₂ heq => ?_
      have hv : (ιh h₁).1 = (ιh h₂).1 := congrArg Subtype.val heq
      exact Subtype.ext (Multiplicative.toAdd.injective hv)
    refine hinj.trans (le_of_eq ?_)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let S : Finset (Fin 3 → Fin m → ZMod p) :=
    Finset.univ.filter fun Z =>
      (M₁ * h3CubicP d Z).trace = 0 ∧ (M₂ * h3CubicP d Z).trace = 0
  let act (h : GL (Fin 3) (ZMod p)) (Z : Fin 3 → Fin m → ZMod p) : Fin 3 → Fin m → ZMod p :=
    fun α i => ∑ β : Fin 3, h.1 β α * Z β i
  have hact_inv : ∀ (h : GL (Fin 3) (ZMod p)) (Z : Fin 3 → Fin m → ZMod p),
      act h⁻¹ (act h Z) = Z := by
    intro h Z; funext α i
    simp only [act, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ γ : Fin 3, (∑ β : Fin 3, h⁻¹.1 β α * (h.1 γ β * Z γ i)) =
        (h.1 * h⁻¹.1) γ α * Z γ i := fun γ => by
      rw [Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun β _ => by ring
    simp_rw [h1, show h.1 * h⁻¹.1 = 1 from h.mul_inv, Matrix.one_apply]
    simp
  have hact_inv' : ∀ (h : GL (Fin 3) (ZMod p)) (Z : Fin 3 → Fin m → ZMod p),
      act h (act h⁻¹ Z) = Z := fun h Z => by simpa [inv_inv] using hact_inv h⁻¹ Z
  have hact_mem : ∀ (h : GL (Fin 3) (ZMod p)) (Z : Fin 3 → Fin m → ZMod p),
      act h Z ∈ S ↔ (h.1 * M₁ * h⁻¹.1 * h3CubicP d Z).trace = 0 ∧
        (h.1 * M₂ * h⁻¹.1 * h3CubicP d Z).trace = 0 := by
    intro h Z
    have hdet : h.1.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det h.1).mp h.isUnit |>.ne_zero
    have ht1 := trace_mul_h3CubicP_mul_transpose_gl d halt hdiag h M₁ Z
    have ht2 := trace_mul_h3CubicP_mul_transpose_gl d halt hdiag h M₂ Z
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, act, ht1, ht2, mul_eq_zero,
      hdet, false_or]
  have hdouble : Fintype.card (GL (Fin 3) (ZMod p)) * S.card =
      ∑ Z : Fin 3 → Fin m → ZMod p, countGLZeroPair M₁ M₂ (h3CubicP d Z) := by
    have hlhs : Fintype.card (GL (Fin 3) (ZMod p)) * S.card =
        ∑ h : GL (Fin 3) (ZMod p),
          (Finset.univ.filter fun Z : Fin 3 → Fin m → ZMod p => act h Z ∈ S).card := by
      have hfib : ∀ h : GL (Fin 3) (ZMod p),
          (Finset.univ.filter fun Z : Fin 3 → Fin m → ZMod p => act h Z ∈ S).card = S.card := by
        intro h
        refine Finset.card_bij (fun Z _ => act h Z) (fun Z hZ => (Finset.mem_filter.mp hZ).2)
          (fun Z₁ _ Z₂ _ heq => by
            have := congrArg (act h⁻¹) heq; rwa [hact_inv, hact_inv] at this)
          (fun W hW => ⟨act h⁻¹ W, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rwa [hact_inv']⟩, hact_inv' h W⟩)
      rw [Finset.sum_congr rfl (fun h _ => hfib h), Finset.sum_const, Finset.card_univ,
        smul_eq_mul]
    rw [hlhs]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Z _ => ?_
    rw [← Finset.card_filter]
    unfold countGLZeroPair
    congr 1; ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hact_mem]
  have hG_avg : Fintype.card (GL (Fin 3) (ZMod p)) * G.card ≤
      p ^ 3 * (Fintype.card (GL (Fin 3) (ZMod p)) * S.card) := by
    calc Fintype.card (GL (Fin 3) (ZMod p)) * G.card
        = ∑ _Z ∈ G, Fintype.card (GL (Fin 3) (ZMod p)) := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ Z ∈ G, p ^ 3 * countGLZeroPair M₁ M₂ (h3CubicP d Z) :=
            Finset.sum_le_sum fun Z hZ =>
              orbital_density_ge_of_sq_ne_zero hp5 hell (h3CubicP_trace_zero_of_cyc hcyc Z)
                (Finset.mem_filter.mp hZ).2
      _ = p ^ 3 * ∑ Z ∈ G, countGLZeroPair M₁ M₂ (h3CubicP d Z) := (Finset.mul_sum _ _ _).symm
      _ ≤ p ^ 3 * ∑ Z : Fin 3 → Fin m → ZMod p, countGLZeroPair M₁ M₂ (h3CubicP d Z) :=
            Nat.mul_le_mul_left _ (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
      _ = p ^ 3 * (Fintype.card (GL (Fin 3) (ZMod p)) * S.card) := by rw [hdouble]
  have hGL_pos : 0 < Fintype.card (GL (Fin 3) (ZMod p)) := Fintype.card_pos
  have hGS : G.card ≤ p ^ 3 * S.card := Nat.le_of_mul_le_mul_left (by
    calc Fintype.card (GL (Fin 3) (ZMod p)) * G.card
        ≤ p ^ 3 * (Fintype.card (GL (Fin 3) (ZMod p)) * S.card) := hG_avg
      _ = Fintype.card (GL (Fin 3) (ZMod p)) * (p ^ 3 * S.card) := by ring) hGL_pos
  have hS_card : S.card = Nat.card {Z : Fin 3 → Fin m → ZMod p //
      (M₁ * h3CubicP d Z).trace = 0 ∧ (M₂ * h3CubicP d Z).trace = 0} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← hS_card]
  calc Nat.card (Fin 3 → Fin m → ZMod p) ≤ p ^ 2 * G.card := hG_bound
    _ ≤ p ^ 2 * (p ^ 3 * S.card) := Nat.mul_le_mul_left _ hGS
    _ = p ^ 5 * S.card := by ring

/-- **Theorem N14 (pure-`ℤ`, all `p ≥ 5`):**
for every elliptic pencil `⟨M₁, M₂⟩ ⊂ sl₃(𝔽_p)` and alternating cyclic-free `d`,
`|Z| ≤ p ^ 5 * #{Z | tr(M₁ P₀(Z)) = tr(M₂ P₀(Z)) = 0}`. -/
theorem cubic_bound_p5 (hp5 : 5 ≤ p)
    {M₁ M₂ : Matrix (Fin 3) (Fin 3) (ZMod p)}
    (hell : ∀ s t : ZMod p, ¬(s = 0 ∧ t = 0) → IsRegElliptic (s • M₁ + t • M₂))
    {m : ℕ} {d : Fin m → Fin m → Fin m → ZMod p}
    (halt : ∀ r l s, d l r s = -d r l s) (hdiag : ∀ r s, d r r s = 0)
    (hcyc : ∀ r l s, d r l s + d l s r + d s r l = 0) :
    Nat.card (Fin 3 → Fin m → ZMod p) ≤
      p ^ 5 * Nat.card {Z : Fin 3 → Fin m → ZMod p //
        (M₁ * h3CubicP d Z).trace = 0 ∧ (M₂ * h3CubicP d Z).trace = 0} := by
  by_cases hsq_ex : ∃ Z₀ : Fin 3 → Fin m → ZMod p, (h3CubicP d Z₀) ^ 2 ≠ 0
  · exact cubic_bound_p5_of_P_sq_ne_zero hp5 hell halt hdiag hcyc hsq_ex
  · push Not at hsq_ex
    have h4b := cubic_bound_p5_of_P_sq_eq_zero hp5 halt hdiag hcyc hsq_ex
    let ιZ : {Z : Fin 3 → Fin m → ZMod p // h3CubicP d Z = 0} →
        {Z : Fin 3 → Fin m → ZMod p //
          (M₁ * h3CubicP d Z).trace = 0 ∧ (M₂ * h3CubicP d Z).trace = 0} :=
      fun Z => ⟨Z.1, by simp [Z.2]⟩
    have hinj : Nat.card {Z : Fin 3 → Fin m → ZMod p // h3CubicP d Z = 0} ≤
        Nat.card {Z : Fin 3 → Fin m → ZMod p //
          (M₁ * h3CubicP d Z).trace = 0 ∧ (M₂ * h3CubicP d Z).trace = 0} := by
      refine Nat.card_le_card_of_injective ιZ fun Z₁ Z₂ h => ?_
      have hv : (ιZ Z₁).1 = (ιZ Z₂).1 := congrArg Subtype.val h
      exact Subtype.ext hv
    have hp35 : p ^ 3 ≤ p ^ 5 := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by decide)
    exact h4b.trans (Nat.mul_le_mul hp35 hinj)

end Subcase4

end AmitClass3Rank2
