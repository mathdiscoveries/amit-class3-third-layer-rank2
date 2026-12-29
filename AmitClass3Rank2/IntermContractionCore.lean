/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.IntermBilinear
public import AmitClass3Rank2.SupportBound

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Branch 3, §27.2 Core: Contraction quotient, free cover, degree drop, and elementary bound

Foundational infrastructure for estimate `(27.2)` ("one unfilled cyclic coordinate") and §27.3:

1. `exists_restrict_deg_drop_one`, `exists_restrict_deg_drop` (Lemma 0.3): subspace support
   factorization and exact reduced-degree drop, reusing `SupportBound.exists_reduced_slices`.
2. `card_affine_bilin_zmod_pow` (Lemma 6.3): two-vector affine bilinear lifting over `ZMod (p^k)`.
3. `HasPolyDeg` toolbox: `MvPolynomial (Fin K) (ZMod p)` degree tracking, common-zero density,
   regular-point `j₀`-averaging (`j₀ ≥ 1` and `j₀ ≥ 2`), and singular-point degree-drop
   density.
4. `exists_orderOf_eq_exponent_pgroup` gives an element of order equal to the exponent of a
   finite `p`-group. For `n > 0` and `v ^ n = 1` in an abelian group, `zmodPowHom` sends
   `ofAdd x` to `v ^ x.val` for `x : ZMod n`. For prime `p`, `mulPowHom` embeds `ZMod (p ^ l)`
   into `ZMod (p ^ (a + l))` by multiplication by `p ^ a`.
   For a finite abelian `p`-group `F` with `pF` cyclic and nontrivial,
   `exists_cyclic_compl_of_pow_p_cyclic` splits off a cyclic direct factor.
5. `ContrF = E ⧸ (nA · pJ̃)`, `sliceValueContrF`, `card_HSub_fixedY_of_wF` (Lemmas 1.1–1.3):
   exact denominator removal and descent to `Ω × V^(mW - 1)`.
6. `ContractionCover`, `BoxDomain`, `evalBox`, `card_HSub_fixedY_of_forall_box` (Lemmas 2.1–2.3):
   constant-fibre free cover without the structure theorem, `y`-row boxes, and `GL`-base change.
7. `exists_adapted_espace_functionals`, `box_bound_of_pF_bot`, `pF_bot_of_rho_eq_t`
   (Lemmas 3.1–3.2): adapted `E ⧸ pE` functionals and the elementary `F` / full-rank bound.
-/

public section

namespace AmitClass3Rank2

open MvPolynomial Multiplicative
open scoped commutatorElement

/-! ### 1. Lemma 0.3: Subspace support degree drop -/

/-- **One-variable support drop (Lemma 0.3 base step):** if `P` in `N + 1` variables vanishes
whenever coordinate `0` is nonzero, and is nonzero somewhere at coordinate `0 = 0`, then its
restriction `x ↦ eval (Fin.cons 0 x) P` is represented by a polynomial `R` of degree
`R.totalDegree + (p - 1) ≤ P.totalDegree`. -/
theorem exists_restrict_deg_drop_one {p : ℕ} [Fact p.Prime] {N : ℕ}
    (P : MvPolynomial (Fin (N + 1)) (ZMod p))
    (hsupp : ∀ (a : ZMod p) (x : Fin N → ZMod p), a ≠ 0 → eval (Fin.cons a x) P = 0)
    (hne : ∃ x : Fin N → ZMod p, eval (Fin.cons 0 x) P ≠ 0) :
    ∃ R : MvPolynomial (Fin N) (ZMod p),
      R.totalDegree + (p - 1) ≤ P.totalDegree ∧
      ∀ x : Fin N → ZMod p, eval x R = eval (Fin.cons 0 x) P := by
  classical
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨Q, hdeg, hev⟩ := exists_reduced_slices P
  have hQeq : ∀ x : Fin N → ZMod p, eval x (Q (p - 1)) = -eval (Fin.cons 0 x) P := by
    intro x
    let g : Polynomial (ZMod p) :=
      ∑ j ∈ Finset.range p, Polynomial.C (eval x (Q j)) * Polynomial.X ^ j
    let h : Polynomial (ZMod p) :=
      Polynomial.C (eval (Fin.cons 0 x) P) * (1 - Polynomial.X ^ (p - 1))
    have hdiff_eval : ∀ a : ZMod p, (g - h).eval a = 0 := by
      intro a
      rw [Polynomial.eval_sub, sub_eq_zero]
      have hga : g.eval a = eval (Fin.cons a x) P := by
        rw [hev a x]; simp [g, Polynomial.eval_finsetSum]
      rw [hga]
      by_cases ha : a = 0
      · subst ha
        simp [h, zero_pow (show p - 1 ≠ 0 by omega)]
      · rw [hsupp a x ha]
        simp [h, ZMod.pow_card_sub_one_eq_one ha]
    have hdeg_g : g.natDegree < p := by
      have hle : g.natDegree ≤ p - 1 :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj =>
          (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
            (by have := Finset.mem_range.mp hj; omega)
      omega
    have hdeg_h : h.natDegree < p := by
      have h1 : (1 - Polynomial.X ^ (p - 1) : Polynomial (ZMod p)).natDegree ≤ p - 1 := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · simp
        · simp
      exact lt_of_le_of_lt ((Polynomial.natDegree_C_mul_le _ _).trans h1) (by omega)
    have hgh : g = h := by
      by_contra hne_gh
      have hsub_ne : g - h ≠ 0 := sub_ne_zero.mpr hne_gh
      have hdeg_sub : (g - h).natDegree < p :=
        lt_of_le_of_lt (Polynomial.natDegree_sub_le g h) (max_lt hdeg_g hdeg_h)
      have hroots : p ≤ (g - h).roots.card := by
        calc p = (Finset.univ : Finset (ZMod p)).card := by rw [Finset.card_univ, ZMod.card]
          _ ≤ (g - h).roots.toFinset.card := Finset.card_le_card fun a _ =>
              Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hsub_ne).mpr (hdiff_eval a))
          _ ≤ (g - h).roots.card := Multiset.toFinset_card_le _
      have hle := Polynomial.card_roots' (g - h)
      omega
    have hcoeff : g.coeff (p - 1) = h.coeff (p - 1) := congrArg (fun f => f.coeff (p - 1)) hgh
    have hgc : g.coeff (p - 1) = eval x (Q (p - 1)) := by
      simp [g, Polynomial.finsetSum_coeff, Finset.mem_range.mpr (show p - 1 < p by omega)]
    have hhc : h.coeff (p - 1) = -eval (Fin.cons 0 x) P := by
      simp [h, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_one,
        Polynomial.coeff_X_pow, show p - 1 ≠ 0 by omega]
    rw [← hgc, ← hhc, hcoeff]
  have hQne : Q (p - 1) ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ := hne
    have h1 := hQeq x
    rw [h0, map_zero] at h1
    exact hx (neg_eq_zero.mp h1.symm)
  refine ⟨-Q (p - 1), ?_, fun x => by rw [map_neg, hQeq x, neg_neg]⟩
  rw [totalDegree_neg]
  exact hdeg (p - 1) hQne

/-- **Multi-variable support drop (Lemma 0.3):** if `P` in `c + N` variables vanishes whenever
any of the first `c` coordinates is nonzero, and is nonzero at some `(0, x)`, then the
restriction `x ↦ eval (Fin.append 0 x) P` is represented by `R` with
`R.totalDegree + c * (p - 1) ≤ P.totalDegree`. -/
theorem exists_restrict_deg_drop {p : ℕ} [Fact p.Prime] :
    ∀ (c N : ℕ) (P : MvPolynomial (Fin (c + N)) (ZMod p)),
      (∀ (y : Fin c → ZMod p) (x : Fin N → ZMod p), y ≠ 0 →
        eval (Fin.append y x) P = 0) →
      (∃ x : Fin N → ZMod p, eval (Fin.append 0 x) P ≠ 0) →
      ∃ R : MvPolynomial (Fin N) (ZMod p),
        R.totalDegree + c * (p - 1) ≤ P.totalDegree ∧
        ∀ x : Fin N → ZMod p, eval x R = eval (Fin.append 0 x) P
  | 0, N, P, _, _ => by
    let e : Fin (0 + N) ≃ Fin N := finCongr (Nat.zero_add N)
    refine ⟨rename e P, ?_, fun x => ?_⟩
    · rw [zero_mul, add_zero]; exact totalDegree_rename_le e P
    · rw [eval_rename]
      congr 1; congr 1; funext i
      have h0 : Fin.append (0 : Fin 0 → ZMod p) x i = x (e i) := by
        simp [Fin.append, Fin.addCases, e]
      exact h0.symm
  | c + 1, N, P, hsupp, ⟨x₀, hx₀⟩ => by
    let eHead : Fin ((c + 1) + N) ≃ Fin ((c + N) + 1) :=
      { toFun := fun i => ⟨i.val, by omega⟩
        invFun := fun i => ⟨i.val, by omega⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let P1 : MvPolynomial (Fin ((c + N) + 1)) (ZMod p) := rename eHead P
    have hP1_deg : P1.totalDegree ≤ P.totalDegree := totalDegree_rename_le eHead P
    have hP1_eval : ∀ (a : ZMod p) (y : Fin c → ZMod p) (x : Fin N → ZMod p),
        eval (Fin.cons a (Fin.append y x) : Fin ((c + N) + 1) → ZMod p) P1 =
        eval (Fin.append (Fin.cons a y) x) P := by
      intro a y x
      rw [eval_rename]
      congr 1; congr 1; funext i
      change (Fin.cons a (Fin.append y x) : Fin ((c + N) + 1) → ZMod p) (eHead i) =
        Fin.append (Fin.cons a y) x i
      cases i using Fin.addCases with
      | left j =>
        cases j using Fin.cases with
        | zero =>
          have h0 : eHead (Fin.castAdd N 0) = 0 := by ext; rfl
          rw [h0, Fin.cons_zero]; simp [Fin.append]
        | succ k =>
          have h1 : eHead (Fin.castAdd N k.succ) = (Fin.castAdd N k).succ := by ext; simp [eHead]
          rw [h1, Fin.cons_succ]
          simp [Fin.append]
      | right j =>
        have h1 : eHead (Fin.natAdd (c + 1) j) = (Fin.natAdd c j).succ := by
          ext; simp [eHead]; omega
        rw [h1, Fin.cons_succ]
        simp [Fin.append]
    have hsupp1 : ∀ (a : ZMod p) (yx : Fin (c + N) → ZMod p), a ≠ 0 →
        eval (Fin.cons a yx) P1 = 0 := by
      intro a yx ha
      let y : Fin c → ZMod p := fun i => yx (Fin.castAdd N i)
      let x : Fin N → ZMod p := fun j => yx (Fin.natAdd c j)
      have hyx : yx = Fin.append y x := by
        funext i; cases i using Fin.addCases <;> simp [y, x, Fin.append]
      rw [hyx, hP1_eval]
      exact hsupp (Fin.cons a y) x (fun h0 => ha (by simpa using congrFun h0 0))
    have hne1 : ∃ yx : Fin (c + N) → ZMod p, eval (Fin.cons 0 yx) P1 ≠ 0 := by
      refine ⟨Fin.append 0 x₀, ?_⟩
      rw [hP1_eval]
      have h0eq : Fin.cons (0 : ZMod p) (0 : Fin c → ZMod p) = (0 : Fin (c + 1) → ZMod p) := by
        funext i; cases i using Fin.cases <;> rfl
      rwa [h0eq]
    obtain ⟨R1, hR1_deg, hR1_eval⟩ := exists_restrict_deg_drop_one P1 hsupp1 hne1
    have hsupp_R1 : ∀ (y : Fin c → ZMod p) (x : Fin N → ZMod p), y ≠ 0 →
        eval (Fin.append y x) R1 = 0 := by
      intro y x hy
      rw [hR1_eval, hP1_eval]
      exact hsupp (Fin.cons 0 y) x fun h0 => hy (funext fun i => by
        have := congrFun h0 i.succ; simpa using this)
    have hne_R1 : ∃ x : Fin N → ZMod p, eval (Fin.append 0 x) R1 ≠ 0 := by
      refine ⟨x₀, ?_⟩
      rw [hR1_eval, hP1_eval]
      have h0eq : Fin.cons (0 : ZMod p) (0 : Fin c → ZMod p) = (0 : Fin (c + 1) → ZMod p) := by
        funext i; cases i using Fin.cases <;> rfl
      rwa [h0eq]
    obtain ⟨R, hR_deg, hR_eval⟩ := exists_restrict_deg_drop c N R1 hsupp_R1 hne_R1
    refine ⟨R, ?_, fun x => ?_⟩
    · have : (c + 1) * (p - 1) = c * (p - 1) + (p - 1) := by ring
      omega
    · rw [hR_eval, hR1_eval, hP1_eval]
      have h0eq : Fin.cons (0 : ZMod p) (0 : Fin c → ZMod p) = (0 : Fin (c + 1) → ZMod p) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [h0eq]

/-! ### 2. Lemma 6.3: Two-vector affine bilinear lifting over `ZMod (p ^ k)` -/

/-- An element of `ZMod (p ^ k)` (`1 ≤ k`) whose reduction mod `p` is nonzero is a unit. -/
theorem isUnit_of_cast_zmod_ne_zero {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (z : ZMod (p ^ k))
    (hz : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) z ≠ 0) : IsUnit z := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val z, ZMod.isUnit_iff_coprime]
  refine (Nat.coprime_pow_right_iff (show 0 < k by omega) z.val p).mpr ?_
  rw [Nat.coprime_comm]
  refine hp.coprime_iff_not_dvd.mpr fun hdvd => hz ?_
  have h1 : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) z = (z.val : ZMod p) := by
    have := ZMod.natCast_zmod_val z
    conv_lhs => rw [← this, map_natCast]
  rw [h1, ZMod.natCast_eq_zero_iff]
  exact hdvd

/-- Over `R = ZMod (p ^ k)` (`k ≥ 1`), for any `c₀, a₁, a₂, b₁, b₂, γ : R` with `γ` a
unit,
the number of solutions `(x₁, x₂, y₁, y₂) ∈ R⁴` to
`c₀ + a₁ x₁ + a₂ x₂ + (b₁ - γ x₂) y₁ + (b₂ + γ x₁) y₂ = 0` is at least
`(p² - 1) * p ^ (3 * k - 2)` (equivalently `(1 - p⁻²) p⁻ᵏ` of `|R|⁴ = p ^ (4 * k)`). -/
theorem card_affine_bilin_zmod_pow {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (c₀ a₁ a₂ b₁ b₂ γ : ZMod (p ^ k)) (hγ : IsUnit γ) :
    (p ^ 2 - 1) * p ^ (3 * k - 2) ≤
      (Finset.univ.filter fun q :
          ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k) =>
        c₀ + a₁ * q.1 + a₂ * q.2.1 + (b₁ - γ * q.2.1) * q.2.2.1 +
          (b₂ + γ * q.1) * q.2.2.2 = 0).card := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let proj : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
  have hproj_surj : Function.Surjective proj := ZMod.ringHom_surjective proj
  have hγ_p : proj γ ≠ 0 := by
    obtain ⟨u, rfl⟩ := hγ
    intro h0
    have h1 : proj (u : ZMod (p ^ k)) * proj ((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  let goodX : Finset (ZMod (p ^ k) × ZMod (p ^ k)) :=
    Finset.univ.filter fun x => proj (b₁ - γ * x.2) ≠ 0 ∨ proj (b₂ + γ * x.1) ≠ 0
  have hbad_card : (Finset.univ.filter fun x : ZMod (p ^ k) × ZMod (p ^ k) =>
      proj (b₁ - γ * x.2) = 0 ∧ proj (b₂ + γ * x.1) = 0).card = p ^ (2 * k - 2) := by
    have hfib : ∀ t : ZMod p, (Finset.univ.filter fun x : ZMod (p ^ k) => proj x = t).card =
        p ^ (k - 1) := by
      intro t
      have hcard_ker : (Finset.univ.filter fun x : ZMod (p ^ k) => proj x = 0).card =
          p ^ (k - 1) := by
        have hmul : (Finset.univ.filter fun x : ZMod (p ^ k) => proj x = 0).card * p = p ^ k := by
          have hbij : (Finset.univ.filter fun x : ZMod (p ^ k) => proj x = 0).card =
              Nat.card (proj.toAddMonoidHom.ker) := by
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
            congr 1
          have hq : Nat.card (ZMod (p ^ k) ⧸ proj.toAddMonoidHom.ker) = p := by
            rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective
              proj.toAddMonoidHom hproj_surj).toEquiv, Nat.card_zmod]
          have htot := AddSubgroup.card_mul_index proj.toAddMonoidHom.ker
          have hidx : proj.toAddMonoidHom.ker.index =
              Nat.card (ZMod (p ^ k) ⧸ proj.toAddMonoidHom.ker) := rfl
          rw [Nat.card_zmod, hidx, hq] at htot
          rwa [hbij]
        have hpow : p ^ k = p ^ (k - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hk]
        exact Nat.eq_of_mul_eq_mul_right hp.pos (hmul.trans hpow)
      obtain ⟨x₀, hx₀⟩ := hproj_surj t
      rw [← hcard_ker]
      refine Finset.card_bij (fun x _ => x - x₀) (fun x hx => ?_) (fun x₁ _ x₂ _ h => ?_)
        (fun y hy => ⟨y + x₀, ?_, by ring⟩)
      · rw [Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_univ _, by rw [map_sub, hx.2, hx₀, sub_self]⟩
      · exact sub_left_inj.mp h
      · rw [Finset.mem_filter] at hy ⊢
        exact ⟨Finset.mem_univ _, by rw [map_add, hy.2, hx₀, zero_add]⟩
    have h1 : (Finset.univ.filter fun x : ZMod (p ^ k) × ZMod (p ^ k) =>
          proj (b₁ - γ * x.2) = 0 ∧ proj (b₂ + γ * x.1) = 0) =
        (Finset.univ.filter fun x₁ : ZMod (p ^ k) => proj x₁ = -(proj γ)⁻¹ * proj b₂) ×ˢ
        (Finset.univ.filter fun x₂ : ZMod (p ^ k) => proj x₂ = (proj γ)⁻¹ * proj b₁) := by
      ext ⟨x₁, x₂⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, map_sub,
        map_add, map_mul]
      constructor
      · rintro ⟨h1', h2'⟩
        constructor
        · have : proj γ * proj x₁ = -proj b₂ := eq_neg_of_add_eq_zero_right h2'
          rw [← inv_mul_cancel_left₀ hγ_p (proj x₁), this]; ring
        · have : proj γ * proj x₂ = proj b₁ := (sub_eq_zero.mp h1').symm
          rw [← inv_mul_cancel_left₀ hγ_p (proj x₂), this]
      · rintro ⟨h1', h2'⟩
        constructor
        · rw [h2', ← mul_assoc, mul_inv_cancel₀ hγ_p, one_mul, sub_self]
        · rw [h1']
          calc proj b₂ + proj γ * (-(proj γ)⁻¹ * proj b₂)
              = proj b₂ - (proj γ * (proj γ)⁻¹) * proj b₂ := by ring
            _ = 0 := by rw [mul_inv_cancel₀ hγ_p, one_mul, sub_self]
    rw [h1, Finset.card_product, hfib, hfib, ← pow_add]
    congr 1; omega
  have hgood_card : goodX.card = (p ^ 2 - 1) * p ^ (2 * k - 2) := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (ZMod (p ^ k) × ZMod (p ^ k))))
      (fun x => proj (b₁ - γ * x.2) ≠ 0 ∨ proj (b₂ + γ * x.1) ≠ 0)
    have hnot : (Finset.univ.filter fun x : ZMod (p ^ k) × ZMod (p ^ k) =>
        ¬ (proj (b₁ - γ * x.2) ≠ 0 ∨ proj (b₂ + γ * x.1) ≠ 0)).card =
        p ^ (2 * k - 2) := by
      rw [← hbad_card]
      congr 1; ext x; simp [not_or]
    have huniv : (Finset.univ : Finset (ZMod (p ^ k) × ZMod (p ^ k))).card = p ^ (2 * k) := by
      rw [Finset.card_univ, Fintype.card_prod, ZMod.card, ← pow_add]; congr 1; omega
    have hpow : p ^ (2 * k) = p ^ 2 * p ^ (2 * k - 2) := by
      rw [← pow_add]; congr 1; omega
    have h1 : goodX.card + p ^ (2 * k - 2) = p ^ 2 * p ^ (2 * k - 2) := by
      calc goodX.card + p ^ (2 * k - 2)
          = goodX.card + (Finset.univ.filter fun x : ZMod (p ^ k) × ZMod (p ^ k) =>
              ¬ (proj (b₁ - γ * x.2) ≠ 0 ∨ proj (b₂ + γ * x.1) ≠ 0)).card := by
            rw [hnot]
        _ = (Finset.univ : Finset (ZMod (p ^ k) × ZMod (p ^ k))).card := htot
        _ = p ^ (2 * k) := huniv
        _ = p ^ 2 * p ^ (2 * k - 2) := hpow
    rw [Nat.sub_mul, one_mul]
    omega
  have hfib_y : ∀ x ∈ goodX,
      (Finset.univ.filter fun y : ZMod (p ^ k) × ZMod (p ^ k) =>
        c₀ + a₁ * x.1 + a₂ * x.2 + (b₁ - γ * x.2) * y.1 +
          (b₂ + γ * x.1) * y.2 = 0).card =
      p ^ k := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with h1 | h2
    · obtain ⟨u, hu⟩ := isUnit_of_cast_zmod_ne_zero hk _ h1
      have hcard : (Finset.univ.filter fun y : ZMod (p ^ k) × ZMod (p ^ k) =>
            c₀ + a₁ * x.1 + a₂ * x.2 + (b₁ - γ * x.2) * y.1 +
          (b₂ + γ * x.1) * y.2 = 0).card =
          (Finset.univ : Finset (ZMod (p ^ k))).card := by
        refine Finset.card_bij (fun y _ => y.2) (fun _ _ => Finset.mem_univ _)
          (fun y₁ hy₁ y₂ hy₂ heq => ?_) (fun y₂ _ => ?_)
        · have hy1 := (Finset.mem_filter.mp hy₁).2
          have hy2 := (Finset.mem_filter.mp hy₂).2
          rw [← hu] at hy1 hy2
          have hsub : (u : ZMod (p ^ k)) * (y₁.1 - y₂.1) = 0 := by
            rw [heq] at hy1; linear_combination hy1 - hy2
          have h1' : y₁.1 = y₂.1 := sub_eq_zero.mp (by
            have := congrArg (fun z => ((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) * z) hsub
            simpa [← mul_assoc] using this)
          exact Prod.ext h1' heq
        · refine ⟨(-((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) *
              (c₀ + a₁ * x.1 + a₂ * x.2 + (b₂ + γ * x.1) * y₂), y₂),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          rw [← hu]
          calc c₀ + a₁ * x.1 + a₂ * x.2 +
                (u : ZMod (p ^ k)) *
                  (-((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) *
                    (c₀ + a₁ * x.1 + a₂ * x.2 + (b₂ + γ * x.1) * y₂)) +
                (b₂ + γ * x.1) * y₂
              = c₀ + a₁ * x.1 + a₂ * x.2 -
                  ((u : ZMod (p ^ k)) * ((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))) *
                    (c₀ + a₁ * x.1 + a₂ * x.2 + (b₂ + γ * x.1) * y₂) +
                (b₂ + γ * x.1) * y₂ := by ring
            _ = 0 := by rw [Units.mul_inv, one_mul]; ring
      rwa [Finset.card_univ, ZMod.card] at hcard
    · obtain ⟨u, hu⟩ := isUnit_of_cast_zmod_ne_zero hk _ h2
      have hcard : (Finset.univ.filter fun y : ZMod (p ^ k) × ZMod (p ^ k) =>
            c₀ + a₁ * x.1 + a₂ * x.2 + (b₁ - γ * x.2) * y.1 +
          (b₂ + γ * x.1) * y.2 = 0).card =
          (Finset.univ : Finset (ZMod (p ^ k))).card := by
        refine Finset.card_bij (fun y _ => y.1) (fun _ _ => Finset.mem_univ _)
          (fun y₁ hy₁ y₂ hy₂ heq => ?_) (fun y₁ _ => ?_)
        · have hy1 := (Finset.mem_filter.mp hy₁).2
          have hy2 := (Finset.mem_filter.mp hy₂).2
          rw [← hu] at hy1 hy2
          have hsub : (u : ZMod (p ^ k)) * (y₁.2 - y₂.2) = 0 := by
            rw [heq] at hy1; linear_combination hy1 - hy2
          have h2' : y₁.2 = y₂.2 := sub_eq_zero.mp (by
            have := congrArg (fun z => ((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) * z) hsub
            simpa [← mul_assoc] using this)
          exact Prod.ext heq h2'
        · refine ⟨(y₁, -((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) *
              (c₀ + a₁ * x.1 + a₂ * x.2 + (b₁ - γ * x.2) * y₁)),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          rw [← hu]
          calc c₀ + a₁ * x.1 + a₂ * x.2 + (b₁ - γ * x.2) * y₁ +
                (u : ZMod (p ^ k)) *
                  (-((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) *
                    (c₀ + a₁ * x.1 + a₂ * x.2 + (b₁ - γ * x.2) * y₁))
              = c₀ + a₁ * x.1 + a₂ * x.2 + (b₁ - γ * x.2) * y₁ -
                  ((u : ZMod (p ^ k)) * ((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))) *
                    (c₀ + a₁ * x.1 + a₂ * x.2 + (b₁ - γ * x.2) * y₁) := by ring
            _ = 0 := by rw [Units.mul_inv, one_mul]; ring
      rwa [Finset.card_univ, ZMod.card] at hcard
  have hsum : (p ^ 2 - 1) * p ^ (3 * k - 2) =
      ∑ x ∈ goodX, (Finset.univ.filter fun y : ZMod (p ^ k) × ZMod (p ^ k) =>
        c₀ + a₁ * x.1 + a₂ * x.2 + (b₁ - γ * x.2) * y.1 +
          (b₂ + γ * x.1) * y.2 = 0).card := by
    rw [Finset.sum_congr rfl hfib_y, Finset.sum_const, smul_eq_mul, hgood_card, mul_assoc,
      ← pow_add]
    congr 2; omega
  rw [hsum, ← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn (fun q => (q.1.1, q.1.2, q.2.1, q.2.2)) ?_ ?_
  · rintro ⟨x, y⟩ hxy
    have hmem := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_coe.mp hxy)).2).2
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
  · rintro ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩ _ ⟨⟨x1', x2'⟩, ⟨y1', y2'⟩⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl, rfl⟩; rfl

/-! ### 3. Polynomial degree toolbox on `Fin K → ZMod p` -/

/-- A function `(Fin K → ZMod p) → ZMod p` is represented by an `MvPolynomial` of total degree
at most `d`. -/
@[expose] def HasPolyDeg {p K : ℕ} (d : ℕ) (f : (Fin K → ZMod p) → ZMod p) : Prop :=
  ∃ P : MvPolynomial (Fin K) (ZMod p), P.totalDegree ≤ d ∧ ∀ x, eval x P = f x

namespace HasPolyDeg

variable {p K : ℕ}

theorem const (c : ZMod p) : HasPolyDeg (p := p) (K := K) 0 (fun _ => c) :=
  ⟨C c, (totalDegree_C c).le, fun _ => eval_C c⟩

theorem coord [Fact p.Prime] (i : Fin K) : HasPolyDeg (p := p) (K := K) 1 (fun x => x i) :=
  ⟨X i, (totalDegree_X i).le, fun _ => eval_X i⟩

theorem mono {d d' : ℕ} {f : (Fin K → ZMod p) → ZMod p} (hf : HasPolyDeg d f) (h : d ≤ d') :
    HasPolyDeg d' f := by
  obtain ⟨P, hP, hev⟩ := hf
  exact ⟨P, hP.trans h, hev⟩

theorem add {d : ℕ} {f g : (Fin K → ZMod p) → ZMod p} (hf : HasPolyDeg d f)
    (hg : HasPolyDeg d g) : HasPolyDeg d (fun x => f x + g x) := by
  obtain ⟨P, hP, hPe⟩ := hf
  obtain ⟨Q, hQ, hQe⟩ := hg
  exact ⟨P + Q, (totalDegree_add P Q).trans (max_le hP hQ), fun x => by
    rw [map_add, hPe, hQe]⟩

theorem neg {d : ℕ} {f : (Fin K → ZMod p) → ZMod p} (hf : HasPolyDeg d f) :
    HasPolyDeg d (fun x => -f x) := by
  obtain ⟨P, hP, hPe⟩ := hf
  exact ⟨-P, (totalDegree_neg P).le.trans hP, fun x => by rw [map_neg, hPe]⟩

theorem smul {d : ℕ} (c : ZMod p) {f : (Fin K → ZMod p) → ZMod p} (hf : HasPolyDeg d f) :
    HasPolyDeg d (fun x => c * f x) := by
  obtain ⟨P, hP, hPe⟩ := hf
  refine ⟨C c * P, (totalDegree_mul (C c) P).trans ?_, fun x => by
    rw [map_mul, eval_C, hPe]⟩
  rw [totalDegree_C, zero_add]; exact hP

theorem mul {d₁ d₂ : ℕ} {f g : (Fin K → ZMod p) → ZMod p} (hf : HasPolyDeg d₁ f)
    (hg : HasPolyDeg d₂ g) : HasPolyDeg (d₁ + d₂) (fun x => f x * g x) := by
  obtain ⟨P, hP, hPe⟩ := hf
  obtain ⟨Q, hQ, hQe⟩ := hg
  exact ⟨P * Q, (totalDegree_mul P Q).trans (Nat.add_le_add hP hQ), fun x => by
    rw [map_mul, hPe, hQe]⟩

theorem pow {d : ℕ} {f : (Fin K → ZMod p) → ZMod p} (hf : HasPolyDeg d f) (k : ℕ) :
    HasPolyDeg (k * d) (fun x => f x ^ k) := by
  obtain ⟨P, hP, hPe⟩ := hf
  exact ⟨P ^ k, (totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP), fun x => by
    rw [map_pow, hPe]⟩

theorem sum {ι : Type*} (s : Finset ι) {d : ℕ} {f : ι → (Fin K → ZMod p) → ZMod p}
    (hf : ∀ i ∈ s, HasPolyDeg d (f i)) : HasPolyDeg d (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (p := p) (K := K) 0).mono (Nat.zero_le d)
  | insert a s ha ih =>
    have h := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rwa [heq]

theorem prod {ι : Type*} (s : Finset ι) {d : ι → ℕ}
    {f : ι → (Fin K → ZMod p) → ZMod p}
    (hf : ∀ i ∈ s, HasPolyDeg (d i) (f i)) :
    HasPolyDeg (∑ i ∈ s, d i) (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (p := p) (K := K) 1
  | insert a s ha ih =>
    have h := (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha]
    have heq : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x :=
      funext fun x => Finset.prod_insert ha
    rwa [heq]

theorem linear [Fact p.Prime] (L : (Fin K → ZMod p) →ₗ[ZMod p] ZMod p) :
    HasPolyDeg 1 (fun x => L x) := by
  have hfun : (fun x : Fin K → ZMod p => L x) =
      fun x => ∑ i : Fin K, L (Pi.single i 1) * x i := funext fun x => by
    have hx : x = ∑ i : Fin K, x i • (Pi.single i (1 : ZMod p) : Fin K → ZMod p) := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
      · intro h; exact absurd (Finset.mem_univ j) h
    conv_lhs => rw [hx, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [hfun]
  exact sum Finset.univ fun i _ => (coord i).smul (L (Pi.single i 1))

theorem bilin [Fact p.Prime]
    (B : (Fin K → ZMod p) →ₗ[ZMod p] (Fin K → ZMod p) →ₗ[ZMod p] ZMod p) :
    HasPolyDeg 2 (fun x => B x x) := by
  have hfun : (fun x : Fin K → ZMod p => B x x) =
      fun x => ∑ i : Fin K, (x i * B (Pi.single i 1) x) := funext fun x => by
    have hx : x = ∑ i : Fin K, x i • (Pi.single i (1 : ZMod p) : Fin K → ZMod p) := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
      · intro h; exact absurd (Finset.mem_univ j) h
    calc B x x = B (∑ i : Fin K, x i • Pi.single i 1) x := congrArg (fun u => B u x) hx
      _ = ∑ i : Fin K, B (x i • Pi.single i 1) x := by rw [map_sum, LinearMap.sum_apply]
      _ = ∑ i : Fin K, x i * B (Pi.single i 1) x :=
          Finset.sum_congr rfl fun i _ => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [hfun]
  exact sum Finset.univ fun i _ => (coord i).mul (linear (B (Pi.single i 1)))

theorem trilin [Fact p.Prime]
    (T : (Fin K → ZMod p) →ₗ[ZMod p] (Fin K → ZMod p) →ₗ[ZMod p]
      (Fin K → ZMod p) →ₗ[ZMod p] ZMod p) :
    HasPolyDeg 3 (fun x => T x x x) := by
  have hfun : (fun x : Fin K → ZMod p => T x x x) =
      fun x => ∑ i : Fin K, (x i * T (Pi.single i 1) x x) := funext fun x => by
    have hx : x = ∑ i : Fin K, x i • (Pi.single i (1 : ZMod p) : Fin K → ZMod p) := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
      · intro h; exact absurd (Finset.mem_univ j) h
    calc T x x x = T (∑ i : Fin K, x i • Pi.single i 1) x x := congrArg (fun u => T u x x) hx
      _ = ∑ i : Fin K, T (x i • Pi.single i 1) x x := by
          rw [map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
      _ = ∑ i : Fin K, x i * T (Pi.single i 1) x x :=
          Finset.sum_congr rfl fun i _ => by
            rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hfun]
  exact sum Finset.univ fun i _ => (coord i).mul (bilin (T (Pi.single i 1)))

/-- Zero-set indicator polynomial of a finite family of polynomial functions over `ZMod p`. -/
theorem exists_indicator [Fact p.Prime] {ι : Type*} [Fintype ι] {d : ι → ℕ}
    {f : ι → (Fin K → ZMod p) → ZMod p} (hf : ∀ i, HasPolyDeg (d i) (f i)) :
    ∃ P : MvPolynomial (Fin K) (ZMod p),
      P.totalDegree ≤ (∑ i, d i) * (p - 1) ∧
      ∀ x, eval x P = if (∀ i, f i x = 0) then 1 else 0 := by
  classical
  have hp : p.Prime := Fact.out
  have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
  have h1 : ∀ i, HasPolyDeg ((p - 1) * d i) (fun x => (1 : ZMod p) + -(f i x ^ (p - 1))) :=
    fun i => ((const 1).mono (Nat.zero_le _)).add ((hf i).pow (p - 1)).neg
  obtain ⟨P, hP, hPe⟩ := prod (d := fun i => (p - 1) * d i) Finset.univ fun i _ => h1 i
  refine ⟨P, hP.trans_eq (by rw [← Finset.mul_sum, mul_comm]), fun x => ?_⟩
  rw [hPe]
  split_ifs with hx
  · exact Finset.prod_eq_one fun i _ => by rw [hx i, zero_pow hp1, neg_zero, add_zero]
  · push Not at hx
    obtain ⟨i, hi⟩ := hx
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by
      rw [ZMod.pow_card_sub_one_eq_one hi, add_neg_cancel])

/-- Common-zero density bound for a finite family of polynomial functions sharing a zero. -/
theorem card_zeros_ge [Fact p.Prime] {ι : Type*} [Fintype ι] {d : ι → ℕ}
    {f : ι → (Fin K → ZMod p) → ZMod p} (hf : ∀ i, HasPolyDeg (d i) (f i))
    {x₀ : Fin K → ZMod p} (hx₀ : ∀ i, f i x₀ = 0) :
    p ^ K ≤ p ^ (∑ i, d i) *
      (Finset.univ.filter fun x : Fin K → ZMod p => ∀ i, f i x = 0).card := by
  classical
  obtain ⟨P, hP, hPe⟩ := exists_indicator hf
  have hne : eval x₀ P ≠ 0 := by rw [hPe]; simp [hx₀]
  have hsupp := card_le_mul_card_support P hP ⟨x₀, hne⟩
  refine hsupp.trans_eq (congrArg _ (congrArg Finset.card ?_))
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hPe]
  split_ifs with h <;> simp [h]

open Classical in
/-- Regular-point density (Lemma 5.2) via `j₀`-averaging: given indicator `P` of degree
`≤ D * (p - 1)` and linear map `L : (Fin K → ZMod p) →ₗ U`, let
`U₀ = span {L x | eval x P ≠ 0}` have dimension `j₀`.
- If `1 ≤ j₀`, then `p ^ K ≤ p ^ (D + 1) * #{x | eval x P ≠ 0 ∧ L x ≠ 0}`.
- If `2 ≤ j₀`, then `(p + 1) * p ^ K ≤ p ^ (D + 2) * #{x | eval x P ≠ 0 ∧ L x ≠ 0}`. -/
theorem card_reg_ge [Fact p.Prime] {U : Type*} [AddCommGroup U] [Module (ZMod p) U] [Finite U]
    {D : ℕ} (P : MvPolynomial (Fin K) (ZMod p)) (hP : P.totalDegree ≤ D * (p - 1))
    (L : (Fin K → ZMod p) →ₗ[ZMod p] U) :
    let U₀ : Submodule (ZMod p) U :=
      Submodule.span (ZMod p) {u : U | ∃ x, eval x P ≠ 0 ∧ L x = u}
    let j₀ := Module.finrank (ZMod p) U₀
    let Sreg := Finset.univ.filter fun x : Fin K → ZMod p => eval x P ≠ 0 ∧ L x ≠ 0
    (1 ≤ j₀ → p ^ K ≤ p ^ (D + 1) * Sreg.card) ∧
    (2 ≤ j₀ → (p + 1) * p ^ K ≤ p ^ (D + 2) * Sreg.card) := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  dsimp only
  set U₀ : Submodule (ZMod p) U :=
    Submodule.span (ZMod p) {u : U | ∃ x, eval x P ≠ 0 ∧ L x = u}
  set j₀ := Module.finrank (ZMod p) U₀
  set Sreg := Finset.univ.filter fun x : Fin K → ZMod p => eval x P ≠ 0 ∧ L x ≠ 0
  have : Finite (U₀ →ₗ[ZMod p] ZMod p) :=
    Finite.of_injective (fun ℓ : U₀ →ₗ[ZMod p] ZMod p => (ℓ : U₀ → ZMod p))
      DFunLike.coe_injective
  have := Fintype.ofFinite U₀
  have := Fintype.ofFinite (U₀ →ₗ[ZMod p] ZMod p)
  obtain ⟨U₁, hU₁⟩ := Submodule.exists_isCompl U₀
  let proj₀ : U →ₗ[ZMod p] U₀ := Submodule.projectionOnto U₀ U₁ hU₁
  -- Each nonzero `ℓ : U₀ →ₗ ZMod p` gives
  -- `p^K ≤ p^(D+1) * #{x ∈ Sreg | ℓ(proj₀(L x)) ≠ 0}`.
  have hℓ : ∀ ℓ : U₀ →ₗ[ZMod p] ZMod p, ℓ ≠ 0 →
      p ^ K ≤ p ^ (D + 1) *
        (Sreg.filter fun x => ℓ (proj₀ (L x)) ≠ 0).card := by
    intro ℓ hℓ0
    have hex : ∃ x : Fin K → ZMod p, eval x P ≠ 0 ∧ ℓ (proj₀ (L x)) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hℓ0
      refine LinearMap.ext fun u => ?_
      rcases u with ⟨u, hu⟩
      change ℓ ⟨u, hu⟩ = 0
      refine Submodule.span_induction (p := fun a ha => ℓ ⟨a, ha⟩ = 0) ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨x, hxP, rfl⟩
        have hproj : proj₀ (L x) = ⟨L x, Submodule.subset_span ⟨x, hxP, rfl⟩⟩ :=
          Submodule.projectionOnto_apply_left hU₁
            ⟨L x, Submodule.subset_span ⟨x, hxP, rfl⟩⟩
        have h0 := hall x hxP
        rwa [hproj] at h0
      · exact map_zero ℓ
      · intro a b ha hb hia hib
        have hsum : (⟨a + b, U₀.add_mem ha hb⟩ : U₀) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
        rw [hsum, map_add, hia, hib, add_zero]
      · intro c a ha hia
        have hsmul : (⟨c • a, U₀.smul_mem c ha⟩ : U₀) = c • ⟨a, ha⟩ := rfl
        rw [hsmul, map_smul, hia, smul_zero]
    obtain ⟨x₁, hx₁P, hx₁ℓ⟩ := hex
    obtain ⟨Qℓ, hQℓ_deg, hQℓ_ev⟩ := linear ((ℓ.comp proj₀).comp L)
    have hdegPQ : (P * Qℓ).totalDegree ≤ (D + 1) * (p - 1) := by
      have h1 := (totalDegree_mul P Qℓ).trans (Nat.add_le_add hP hQℓ_deg)
      have h2 : (D + 1) * (p - 1) = D * (p - 1) + (p - 1) := by ring
      omega
    have hnePQ : eval x₁ (P * Qℓ) ≠ 0 := by
      rw [map_mul, hQℓ_ev]
      exact mul_ne_zero hx₁P hx₁ℓ
    refine (card_le_mul_card_support (P * Qℓ) hdegPQ ⟨x₁, hnePQ⟩).trans
      (Nat.mul_le_mul_left _ (Finset.card_le_card fun x hx => ?_))
    rw [Finset.mem_filter] at hx
    have hmul := hx.2
    rw [map_mul, hQℓ_ev] at hmul
    have hxP : eval x P ≠ 0 := left_ne_zero_of_mul hmul
    have hxℓ : ℓ (proj₀ (L x)) ≠ 0 := right_ne_zero_of_mul hmul
    have hxL : L x ≠ 0 := fun h0 => hxℓ (by rw [h0, map_zero, map_zero])
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxP, hxL⟩, hxℓ⟩
  have hdual_finrank : Module.finrank (ZMod p) (U₀ →ₗ[ZMod p] ZMod p) = j₀ := by
    let bU := Module.finBasis (ZMod p) U₀
    let eD : (U₀ →ₗ[ZMod p] ZMod p) ≃ₗ[ZMod p] (Fin j₀ → ZMod p) :=
      { toFun := fun ℓ i => ℓ (bU i)
        invFun := fun c => ∑ i : Fin j₀, c i • bU.coord i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun ℓ => bU.ext fun i => by
          rw [LinearMap.sum_apply, Finset.sum_eq_single i]
          · simp [bU.coord_apply, bU.repr_self]
          · intro j _ hji
            simp [bU.coord_apply, bU.repr_self, Finsupp.single_eq_of_ne hji]
          · intro h; exact absurd (Finset.mem_univ i) h
        right_inv := fun c => funext fun i => by
          dsimp only
          rw [LinearMap.sum_apply, Finset.sum_eq_single i]
          · simp [bU.coord_apply, bU.repr_self]
          · intro j _ hji
            simp [bU.coord_apply, bU.repr_self, Finsupp.single_eq_of_ne hji]
          · intro h; exact absurd (Finset.mem_univ i) h }
    rw [eD.finrank_eq, Module.finrank_fin_fun]
  have hdual_card : Nat.card (U₀ →ₗ[ZMod p] ZMod p) = p ^ j₀ := by
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := U₀ →ₗ[ZMod p] ZMod p)
    rw [Nat.card_zmod, hdual_finrank] at h1
    exact h1
  have hcount_u : ∀ u : U₀, u ≠ 0 → 1 ≤ j₀ →
      (Finset.univ.filter fun ℓ : U₀ →ₗ[ZMod p] ZMod p => ℓ u ≠ 0).card =
        (p - 1) * p ^ (j₀ - 1) := by
    intro u hu hj₀
    let ev : (U₀ →ₗ[ZMod p] ZMod p) →ₗ[ZMod p] ZMod p :=
      { toFun := fun ℓ => ℓ u
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hev_surj : Function.Surjective ev := by
      obtain ⟨Cu, hCu⟩ := Submodule.exists_isCompl (ZMod p ∙ u)
      let pCu : U₀ →ₗ[ZMod p] (ZMod p ∙ u) := Submodule.projectionOnto (ZMod p ∙ u) Cu hCu
      let b1 : Module.Basis (Fin 1) (ZMod p) (ZMod p ∙ u) :=
        (Module.Basis.singleton (Fin 1) (ZMod p)).map
          (LinearEquiv.toSpanNonzeroSingleton (ZMod p) U₀ u hu)
      intro c
      let ℓ₀ : U₀ →ₗ[ZMod p] ZMod p := (c • (b1.coord 0)).comp pCu
      refine ⟨ℓ₀, ?_⟩
      change c * b1.coord 0 (pCu u) = c
      have hpu : pCu u = ⟨u, Submodule.mem_span_singleton_self u⟩ :=
        Submodule.projectionOnto_apply_left hCu ⟨u, Submodule.mem_span_singleton_self u⟩
      have hb0 : b1 0 = ⟨u, Submodule.mem_span_singleton_self u⟩ := by
        simp [b1]
      rw [hpu, ← hb0, b1.coord_apply, b1.repr_self, Finsupp.single_eq_same, mul_one]
    have hker_dim : Module.finrank (ZMod p) (LinearMap.ker ev) = j₀ - 1 := by
      have h1 := LinearMap.finrank_range_add_finrank_ker ev
      rw [LinearMap.range_eq_top.mpr hev_surj, finrank_top, Module.finrank_self,
        hdual_finrank] at h1
      omega
    have hker_card : (Finset.univ.filter fun ℓ : U₀ →ₗ[ZMod p] ZMod p => ℓ u = 0).card =
        p ^ (j₀ - 1) := by
      have h1 : (Finset.univ.filter fun ℓ : U₀ →ₗ[ZMod p] ZMod p => ℓ u = 0).card =
          Nat.card (LinearMap.ker ev) := by
        rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)
      rw [h1, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, hker_dim]
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (U₀ →ₗ[ZMod p] ZMod p))) (fun ℓ => ℓ u ≠ 0)
    have hnot : (Finset.univ.filter fun ℓ : U₀ →ₗ[ZMod p] ZMod p => ¬ ℓ u ≠ 0).card =
        p ^ (j₀ - 1) := by
      rw [← hker_card]; congr 1; ext ℓ; simp
    have huniv : (Finset.univ : Finset (U₀ →ₗ[ZMod p] ZMod p)).card = p ^ j₀ := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hdual_card]
    have hpow : p ^ j₀ = p * p ^ (j₀ - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hj₀]
    rw [hnot, huniv, hpow] at htot
    rw [Nat.sub_mul, one_mul]
    omega
  -- Double count `(ℓ, x)` with `ℓ ≠ 0`, `x ∈ Sreg`, `ℓ (proj₀ (L x)) ≠ 0`.
  have hdouble : 1 ≤ j₀ →
      (p ^ j₀ - 1) * p ^ K ≤ p ^ (D + 1) * ((p - 1) * p ^ (j₀ - 1)) * Sreg.card := by
    intro hj₀
    let nzDual : Finset (U₀ →ₗ[ZMod p] ZMod p) := Finset.univ.filter fun ℓ => ℓ ≠ 0
    have hnz_card : nzDual.card = p ^ j₀ - 1 := by
      have h1 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (U₀ →ₗ[ZMod p] ZMod p))) (fun ℓ => ℓ ≠ 0)
      have hzero :
          (Finset.univ.filter fun ℓ : U₀ →ₗ[ZMod p] ZMod p => ¬ ℓ ≠ 0).card = 1 := by
        have : (Finset.univ.filter fun ℓ : U₀ →ₗ[ZMod p] ZMod p => ¬ ℓ ≠ 0) = {0} := by
          ext ℓ; simp
        rw [this, Finset.card_singleton]
      have huniv : (Finset.univ : Finset (U₀ →ₗ[ZMod p] ZMod p)).card = p ^ j₀ := by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hdual_card]
      have hpos : 1 ≤ p ^ j₀ := Nat.one_le_pow _ _ hp.pos
      change nzDual.card + _ = _ at h1
      rw [hzero, huniv] at h1
      omega
    have hL : (p ^ j₀ - 1) * p ^ K ≤
        p ^ (D + 1) *
          ∑ ℓ ∈ nzDual, (Sreg.filter fun x => ℓ (proj₀ (L x)) ≠ 0).card := by
      rw [← hnz_card, ← smul_eq_mul, Finset.mul_sum]
      exact Finset.card_nsmul_le_sum _ _ _ fun ℓ hℓm => hℓ ℓ (Finset.mem_filter.mp hℓm).2
    have hswap : (∑ ℓ ∈ nzDual, (Sreg.filter fun x => ℓ (proj₀ (L x)) ≠ 0).card) =
        ∑ x ∈ Sreg, (nzDual.filter fun ℓ => ℓ (proj₀ (L x)) ≠ 0).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have hR : (∑ x ∈ Sreg, (nzDual.filter fun ℓ => ℓ (proj₀ (L x)) ≠ 0).card) =
        Sreg.card * ((p - 1) * p ^ (j₀ - 1)) := by
      rw [← smul_eq_mul]
      refine Finset.sum_const_nat fun x hx => ?_
      have hxP : eval x P ≠ 0 := (Finset.mem_filter.mp hx).2.1
      have hxL : L x ≠ 0 := (Finset.mem_filter.mp hx).2.2
      have hmem : L x ∈ U₀ := Submodule.subset_span ⟨x, hxP, rfl⟩
      have hproj : proj₀ (L x) = ⟨L x, hmem⟩ :=
        Submodule.projectionOnto_apply_left hU₁ ⟨L x, hmem⟩
      have hne0 : proj₀ (L x) ≠ 0 := by
        rw [hproj]; intro h0; exact hxL (congrArg Subtype.val h0)
      have heq_f : (nzDual.filter fun ℓ => ℓ (proj₀ (L x)) ≠ 0) =
          Finset.univ.filter fun ℓ : U₀ →ₗ[ZMod p] ZMod p => ℓ (proj₀ (L x)) ≠ 0 := by
        ext ℓ
        simp only [nzDual, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro h h0; subst h0; exact h rfl
      rw [heq_f, hcount_u _ hne0 hj₀]
    rw [hswap, hR] at hL
    linarith [hL]
  refine ⟨fun hj₀ => ?_, fun hj₀ => ?_⟩
  · have hd := hdouble hj₀
    have hle : (p - 1) * p ^ (j₀ - 1) ≤ p ^ j₀ - 1 := by
      have hpow : p * p ^ (j₀ - 1) = p ^ j₀ := by rw [← pow_succ', Nat.sub_add_cancel hj₀]
      have hpos : 1 ≤ p ^ (j₀ - 1) := Nat.one_le_pow _ _ hp.pos
      rw [Nat.sub_mul, one_mul, hpow]
      omega
    have hpos : 0 < (p - 1) * p ^ (j₀ - 1) := Nat.mul_pos (by omega) (pow_pos hp.pos _)
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc (p - 1) * p ^ (j₀ - 1) * p ^ K
        ≤ (p ^ j₀ - 1) * p ^ K := Nat.mul_le_mul_right _ hle
      _ ≤ p ^ (D + 1) * ((p - 1) * p ^ (j₀ - 1)) * Sreg.card := hd
      _ = (p - 1) * p ^ (j₀ - 1) * (p ^ (D + 1) * Sreg.card) := by ring
  · have hd := hdouble (by omega)
    have hle : (p + 1) * ((p - 1) * p ^ (j₀ - 2)) ≤ p ^ j₀ - 1 := by
      have h1 : (p + 1) * (p - 1) = p ^ 2 - 1 := by
        zify [show 1 ≤ p by omega, show 1 ≤ p ^ 2 by nlinarith]; ring
      have h2 : p ^ 2 * p ^ (j₀ - 2) = p ^ j₀ := by rw [← pow_add]; congr 1; omega
      have hpos : 1 ≤ p ^ (j₀ - 2) := Nat.one_le_pow _ _ hp.pos
      rw [← mul_assoc, h1, Nat.sub_mul, one_mul, h2]
      omega
    have hmul_p : p * ((p - 1) * p ^ (j₀ - 2)) = (p - 1) * p ^ (j₀ - 1) := by
      have hpow : p * p ^ (j₀ - 2) = p ^ (j₀ - 1) := by
        rw [← pow_succ']; congr 1; omega
      calc p * ((p - 1) * p ^ (j₀ - 2)) = (p - 1) * (p * p ^ (j₀ - 2)) := by ring
        _ = (p - 1) * p ^ (j₀ - 1) := by rw [hpow]
    have hpos : 0 < (p - 1) * p ^ (j₀ - 2) := Nat.mul_pos (by omega) (pow_pos hp.pos _)
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc (p - 1) * p ^ (j₀ - 2) * ((p + 1) * p ^ K)
        = (p + 1) * ((p - 1) * p ^ (j₀ - 2)) * p ^ K := by ring
      _ ≤ (p ^ j₀ - 1) * p ^ K := Nat.mul_le_mul_right _ hle
      _ ≤ p ^ (D + 1) * ((p - 1) * p ^ (j₀ - 1)) * Sreg.card := hd
      _ = p ^ (D + 1) * (p * ((p - 1) * p ^ (j₀ - 2))) * Sreg.card := by rw [hmul_p]
      _ = (p - 1) * p ^ (j₀ - 2) * (p ^ (D + 2) * Sreg.card) := by rw [pow_succ]; ring

/-- Singular-point density via `exists_restrict_deg_drop` (Lemma 6.2): if `P` has degree
`≤ D * (p - 1)`, vanishes whenever the first `c` coordinates are nonzero, is nonzero at `0`,
and `g₁` on the remaining `K'` coordinates has degree `≤ dg` with `g₁ 0 = 0`, then
`p ^ (c + K') ≤ p ^ (D + dg) *`
`#{x' : Fin K' → ZMod p | eval (Fin.append 0 x') P ≠ 0 ∧ g₁ x' = 0}`.
-/
theorem card_sing_ge [Fact p.Prime] {c K' D dg : ℕ}
    (P : MvPolynomial (Fin (c + K')) (ZMod p)) (hP : P.totalDegree ≤ D * (p - 1))
    (hsupp : ∀ (y : Fin c → ZMod p) (x : Fin K' → ZMod p),
      y ≠ 0 → eval (Fin.append y x) P = 0)
    (hP0 : eval (Fin.append (0 : Fin c → ZMod p) (0 : Fin K' → ZMod p)) P ≠ 0)
    (g₁ : (Fin K' → ZMod p) → ZMod p) (hg₁ : HasPolyDeg dg g₁) (hg₁0 : g₁ 0 = 0) :
    p ^ (c + K') ≤ p ^ (D + dg) *
      (Finset.univ.filter fun x : Fin K' → ZMod p =>
        eval (Fin.append 0 x) P ≠ 0 ∧ g₁ x = 0).card := by
  classical
  have hp : p.Prime := Fact.out
  have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
  obtain ⟨R, hRdeg, hRev⟩ := exists_restrict_deg_drop c K' P hsupp ⟨0, hP0⟩
  obtain ⟨G₁, hG₁deg, hG₁ev⟩ := hg₁
  have hc_le : c ≤ D := by
    have h1 : c * (p - 1) ≤ D * (p - 1) := by omega
    exact Nat.le_of_mul_le_mul_right h1 (by omega)
  have hRdeg' : R.totalDegree ≤ (D - c) * (p - 1) := by
    have hmul : (D - c) * (p - 1) + c * (p - 1) = D * (p - 1) := by
      rw [← add_mul, Nat.sub_add_cancel hc_le]
    omega
  let J : MvPolynomial (Fin K') (ZMod p) := R * (1 - G₁ ^ (p - 1))
  have h1G_deg : (1 - G₁ ^ (p - 1)).totalDegree ≤ dg * (p - 1) := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [show (1 : MvPolynomial (Fin K') (ZMod p)) = C 1 from (map_one C).symm, totalDegree_C]
      exact Nat.zero_le _
    · refine (totalDegree_pow _ _).trans ?_
      rw [mul_comm]; exact Nat.mul_le_mul_right _ hG₁deg
  have hJ_deg : J.totalDegree ≤ (D + dg - c) * (p - 1) := by
    refine (totalDegree_mul _ _).trans ?_
    calc R.totalDegree + (1 - G₁ ^ (p - 1)).totalDegree
        ≤ (D - c) * (p - 1) + dg * (p - 1) := Nat.add_le_add hRdeg' h1G_deg
      _ = (D - c + dg) * (p - 1) := (add_mul _ _ _).symm
      _ = (D + dg - c) * (p - 1) := by congr 1; omega
  have hJ0 : eval 0 J ≠ 0 := by
    simp only [J, map_mul, map_sub, map_one, map_pow, hRev, hG₁ev, hg₁0,
      zero_pow (show p - 1 ≠ 0 by omega), sub_zero, mul_one]
    exact hP0
  have hsuppJ := card_le_mul_card_support J hJ_deg ⟨0, hJ0⟩
  have hfilter : (Finset.univ.filter fun x : Fin K' → ZMod p => eval x J ≠ 0) =
      Finset.univ.filter fun x : Fin K' → ZMod p =>
        eval (Fin.append 0 x) P ≠ 0 ∧ g₁ x = 0 := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, J, map_mul, map_sub, map_one,
      map_pow, hRev, hG₁ev]
    by_cases hg : g₁ x = 0
    · simp [hg, zero_pow (show p - 1 ≠ 0 by omega)]
    · rw [ZMod.pow_card_sub_one_eq_one hg, sub_self, mul_zero]; simp [hg]
  rw [hfilter] at hsuppJ
  calc p ^ (c + K') = p ^ c * p ^ K' := pow_add p c K'
    _ ≤ p ^ c * (p ^ (D + dg - c) * (Finset.univ.filter fun x : Fin K' → ZMod p =>
          eval (Fin.append 0 x) P ≠ 0 ∧ g₁ x = 0).card) := Nat.mul_le_mul_left _ hsuppJ
    _ = p ^ (c + (D + dg - c)) * _ := by rw [← mul_assoc, ← pow_add]
    _ = p ^ (D + dg) * _ := by congr 2; omega

end HasPolyDeg

/-! ### 4. Exponent attainment, modular power homomorphisms, and cyclic `pF` splitting -/

/-- Every finite `p`-group has an element whose order equals `Monoid.exponent Y`, and that
exponent is a power of `p`. -/
theorem exists_orderOf_eq_exponent_pgroup {p : ℕ} [Fact p.Prime] {Y : Type*} [Group Y] [Finite Y]
    (hY : IsPGroup p Y) :
    ∃ (y : Y) (e : ℕ), orderOf y = Monoid.exponent Y ∧ Monoid.exponent Y = p ^ e := by
  classical
  have := Fintype.ofFinite Y
  have hp : p.Prime := Fact.out
  obtain ⟨y, _, hy_max⟩ := Finset.exists_max_image (Finset.univ : Finset Y) orderOf
    Finset.univ_nonempty
  have hpow : ∀ x : Y, ∃ k : ℕ, orderOf x = p ^ k := fun x => by
    obtain ⟨n, hn⟩ := hY x
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hn)
    exact ⟨k, hk⟩
  obtain ⟨e, he⟩ := hpow y
  have hdvd_all : ∀ x : Y, orderOf x ∣ orderOf y := fun x => by
    obtain ⟨k, hk⟩ := hpow x
    have hle : p ^ k ≤ p ^ e := by rw [← hk, ← he]; exact hy_max x (Finset.mem_univ x)
    have hke : k ≤ e := (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
    rw [hk, he]
    exact Nat.pow_dvd_pow p hke
  have hexp_eq : Monoid.exponent Y = orderOf y := by
    apply Nat.dvd_antisymm
    · exact Monoid.exponent_dvd_of_forall_pow_eq_one fun x =>
        orderOf_dvd_iff_pow_eq_one.mp (hdvd_all x)
    · exact Monoid.order_dvd_exponent y
  exact ⟨y, e, hexp_eq.symm, hexp_eq.trans he⟩

/-- Homomorphism `Multiplicative (ZMod n) →* M` sending `ofAdd x ↦ v ^ x.val` when
`v ^ n = 1`. -/
@[expose] def zmodPowHom {M : Type*} [CommGroup M] {n : ℕ} [NeZero n] (v : M) (hv : v ^ n = 1) :
    Multiplicative (ZMod n) →* M where
  toFun x := v ^ (toAdd x).val
  map_one' := by rw [toAdd_one, ZMod.val_zero, pow_zero]
  map_mul' x y := by
    rw [toAdd_mul, ZMod.val_add, ← pow_add]
    have hmod := Nat.div_add_mod ((toAdd x).val + (toAdd y).val) n
    conv_rhs => rw [← hmod, pow_add, pow_mul, hv, one_pow, one_mul]

theorem zmodPowHom_ofAdd {M : Type*} [CommGroup M] {n : ℕ} [NeZero n] (v : M) (hv : v ^ n = 1)
    (x : ZMod n) : zmodPowHom v hv (ofAdd x) = v ^ x.val := rfl

/-- Canonical injective homomorphism `ZMod (p ^ l) →+ ZMod (p ^ N)` multiplying by `p ^ a`
when `a + l = N`. -/
@[expose] def mulPowHom {p a l N : ℕ} [Fact p.Prime] (h : a + l = N) :
    ZMod (p ^ l) →+ ZMod (p ^ N) where
  toFun z := ((p ^ a * z.val : ℕ) : ZMod (p ^ N))
  map_zero' := by simp
  map_add' x y := by
    have hp : p.Prime := Fact.out
    have : NeZero (p ^ l) := ⟨pow_ne_zero l hp.ne_zero⟩
    have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.ne_zero⟩
    have hdiv := Nat.div_add_mod (x.val + y.val) (p ^ l)
    have hN : p ^ N = p ^ a * p ^ l := by rw [← h, pow_add]
    have h1 : p ^ a * (x.val + y.val) =
        p ^ N * ((x.val + y.val) / p ^ l) + p ^ a * (x + y).val := by
      calc p ^ a * (x.val + y.val)
          = p ^ a * (p ^ l * ((x.val + y.val) / p ^ l) + (x.val + y.val) % p ^ l) := by rw [hdiv]
        _ = (p ^ a * p ^ l) * ((x.val + y.val) / p ^ l) + p ^ a * ((x.val + y.val) % p ^ l) := by
            ring
        _ = p ^ N * ((x.val + y.val) / p ^ l) + p ^ a * (x + y).val := by
            rw [hN, ZMod.val_add]
    change ((p ^ a * (x + y).val : ℕ) : ZMod (p ^ N)) =
      ((p ^ a * x.val : ℕ) : ZMod (p ^ N)) + ((p ^ a * y.val : ℕ) : ZMod (p ^ N))
    symm
    rw [← Nat.cast_add, ← mul_add, h1, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      zero_add]

theorem mulPowHom_injective {p a l N : ℕ} [Fact p.Prime] (h : a + l = N) :
    Function.Injective (mulPowHom (p := p) h) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ l) := ⟨pow_ne_zero l hp.ne_zero⟩
  have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.ne_zero⟩
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  have hdvd : p ^ N ∣ p ^ a * z.val := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have hdvd' : p ^ a * p ^ l ∣ p ^ a * z.val := by
    have hN : p ^ a * p ^ l = p ^ N := by rw [← pow_add, h]
    exact hN.symm ▸ hdvd
  have hdvd'' : p ^ l ∣ z.val := (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos a)).mp hdvd'
  have h0 : z.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd'' z.val_lt
  exact ZMod.val_injective (p ^ l) (by rwa [ZMod.val_zero])

theorem mulPowHom_div {p a l N : ℕ} [Fact p.Prime] (h : a + l = N) (z : ZMod (p ^ N))
    (hz : p ^ a ∣ z.val) :
    mulPowHom (p := p) h ((z.val / p ^ a : ℕ) : ZMod (p ^ l)) = z := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ l) := ⟨pow_ne_zero l hp.ne_zero⟩
  have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.ne_zero⟩
  have hN : p ^ N = p ^ a * p ^ l := by rw [← h, pow_add]
  have hlt : z.val / p ^ a < p ^ l := by
    have hzv : z.val < p ^ a * p ^ l := hN ▸ z.val_lt
    exact (Nat.div_lt_iff_lt_mul (pow_pos hp.pos a)).mpr (by rwa [mul_comm])
  change ((p ^ a * (((z.val / p ^ a : ℕ) : ZMod (p ^ l)).val) : ℕ) : ZMod (p ^ N)) = z
  rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel' hz, ZMod.natCast_zmod_val]

theorem mulPowHom_cast {p a l N : ℕ} [Fact p.Prime] (h : a + l = N) (w : ZMod (p ^ N)) :
    mulPowHom (p := p) h (ZMod.castHom (pow_dvd_pow p (show l ≤ N by omega)) (ZMod (p ^ l)) w) =
      (p ^ a : ZMod (p ^ N)) * w := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ l) := ⟨pow_ne_zero l hp.ne_zero⟩
  have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.ne_zero⟩
  change ((p ^ a *
    (ZMod.castHom (pow_dvd_pow p (show l ≤ N by omega)) (ZMod (p ^ l)) w).val : ℕ) :
    ZMod (p ^ N)) = (p ^ a : ZMod (p ^ N)) * w
  have hcast : ZMod.castHom (pow_dvd_pow p (show l ≤ N by omega)) (ZMod (p ^ l)) w =
      (w.val : ZMod (p ^ l)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val w, map_natCast]
  rw [hcast, ZMod.val_natCast]
  have h1 : p ^ a * w.val = p ^ N * (w.val / p ^ l) + p ^ a * (w.val % p ^ l) := by
    have hN : p ^ a * p ^ l = p ^ N := by rw [← pow_add, h]
    calc p ^ a * w.val = p ^ a * (p ^ l * (w.val / p ^ l) + w.val % p ^ l) := by
          rw [Nat.div_add_mod]
      _ = (p ^ a * p ^ l) * (w.val / p ^ l) + p ^ a * (w.val % p ^ l) := by ring
      _ = p ^ N * (w.val / p ^ l) + p ^ a * (w.val % p ^ l) := by rw [hN]
  have h2 : ((p ^ a * w.val : ℕ) : ZMod (p ^ N)) =
      ((p ^ a * (w.val % p ^ l) : ℕ) : ZMod (p ^ N)) := by
    rw [h1, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  rw [← h2, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]

theorem dvd_val_of_nsmul_eq_zero {p N : ℕ} [Fact p.Prime] (hN : 1 ≤ N) (z : ZMod (p ^ N))
    (hz : p • z = 0) : p ^ (N - 1) ∣ z.val := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.ne_zero⟩
  have h0 : ((p * z.val : ℕ) : ZMod (p ^ N)) = 0 := by
    simpa [nsmul_eq_mul, ZMod.natCast_zmod_val] using hz
  have hdvd : p ^ N ∣ p * z.val := (ZMod.natCast_eq_zero_iff _ _).mp h0
  have hdvd' : p * p ^ (N - 1) ∣ p * z.val := by
    have hN' : p * p ^ (N - 1) = p ^ N := by rw [← pow_succ', Nat.sub_add_cancel hN]
    exact hN'.symm ▸ hdvd
  exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd'

/-- **Direct-sum splitting of `F` when `pF` is cyclic and nontrivial (Lemma 4.1(3)):**
NO structure theorem needed! Pick `c ∈ F` with `c ^ p` generating `pF`, let `C = ⟨c⟩`,
and pick an `𝔽_p`-complement `F₀` of `C[p]` inside `F[p]`. Then
`F ≃* Multiplicative (ZMod (p^N)) × F₀`
with `2 ≤ N` and `∀ x : F₀, x ^ p = 1`. -/
theorem exists_cyclic_compl_of_pow_p_cyclic {p : ℕ} [Fact p.Prime] {F : Type*} [CommGroup F]
    [Finite F] (hF : IsPGroup p F)
    (hcyc : IsCyclic (powMonoidHom p : F →* F).range)
    (hne : (powMonoidHom p : F →* F).range ≠ ⊥) :
    ∃ (N : ℕ) (F₀ : Subgroup F),
      Nonempty (F ≃* Multiplicative (ZMod (p ^ N)) × F₀) ∧
      2 ≤ N ∧ (∀ x : F₀, x ^ p = 1) ∧
      Nat.card (powMonoidHom p : F →* F).range = p ^ (N - 1) ∧
      Nat.card F = p ^ N * Nat.card F₀ := by
  classical
  have hp : p.Prime := Fact.out
  let pF := (powMonoidHom p : F →* F).range
  obtain ⟨z, hz_gen⟩ := hcyc.exists_generator
  have hz_ne1 : z ≠ 1 := by
    intro h1
    apply hne
    rw [eq_bot_iff]
    rintro x hx
    obtain ⟨k, hk⟩ := hz_gen ⟨x, hx⟩
    change z ^ k = ⟨x, hx⟩ at hk
    rw [h1, one_zpow] at hk
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val hk).symm
  obtain ⟨c, hc⟩ : ∃ c : F, c ^ p = z.1 := z.2
  have hz_pg : IsPGroup p pF := hF.to_subgroup pF
  obtain ⟨k, hk_ord⟩ : ∃ k : ℕ, orderOf z = p ^ k := by
    obtain ⟨n, hn⟩ := hz_pg z
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hn)
    exact ⟨k, hk⟩
  have hk_pos : 1 ≤ k := by
    by_contra h0; push Not at h0
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero] at hk_ord
    exact hz_ne1 (orderOf_eq_one_iff.mp hk_ord)
  let N : ℕ := k + 1
  have hN2 : 2 ≤ N := by omega
  have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.ne_zero⟩
  have hc_pow : c ^ (p ^ N) = 1 := by
    change c ^ (p ^ (k + 1)) = 1
    rw [pow_succ', pow_mul, hc]
    have h1 := pow_orderOf_eq_one z
    rw [hk_ord] at h1
    exact congrArg Subtype.val h1
  have hc_ord : orderOf c = p ^ N := by
    obtain ⟨n, hn⟩ := hF c
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hn)
    have hj_le : j ≤ N := (Nat.pow_le_pow_iff_right hp.one_lt).mp
      (by rw [← hj]; exact Nat.le_of_dvd (pow_pos hp.pos N) (orderOf_dvd_of_pow_eq_one hc_pow))
    have hj_ge : N ≤ j := by
      by_contra hlt; push Not at hlt
      have hle' : j ≤ k := by omega
      have h1 : c ^ (p ^ k) = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (by rw [hj]; exact Nat.pow_dvd_pow p hle')
      have h2 : z ^ (p ^ (k - 1)) = 1 := Subtype.ext (by
        rw [Subgroup.coe_pow, Subgroup.coe_one, ← hc, ← pow_mul, ← pow_succ',
          Nat.sub_add_cancel hk_pos]
        exact h1)
      have hdvd : p ^ k ∣ p ^ (k - 1) := by
        rw [← hk_ord]; exact orderOf_dvd_of_pow_eq_one h2
      have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
      omega
    rw [hj, le_antisymm hj_le hj_ge]
  have hpF_card : Nat.card pF = p ^ (N - 1) := by
    have htop : Subgroup.zpowers z = ⊤ := eq_top_iff.mpr fun x _ => hz_gen x
    calc Nat.card pF = Nat.card (⊤ : Subgroup pF) :=
          (Nat.card_congr Subgroup.topEquiv.toEquiv).symm
      _ = Nat.card (Subgroup.zpowers z) := by rw [htop]
      _ = orderOf z := Nat.card_zpowers z
      _ = p ^ (N - 1) := by rw [hk_ord]; rfl
  let C : Subgroup F := Subgroup.zpowers c
  let Fp : Subgroup F := (powMonoidHom p : F →* F).ker
  -- `C ⊔ Fp = ⊤`.
  have hsup : C ⊔ Fp = ⊤ := by
    rw [eq_top_iff]; intro x _
    obtain ⟨m, hm⟩ := hz_gen ⟨x ^ p, ⟨x, rfl⟩⟩
    have hxm : x ^ p = (c ^ m) ^ p := by
      have hm' : z.1 ^ m = x ^ p := by
        have := congrArg Subtype.val hm
        simpa [Subgroup.coe_zpow] using this
      rw [← hm', ← hc, ← zpow_natCast, ← zpow_mul, mul_comm (p : ℤ),
        zpow_mul, zpow_natCast]
    have hker : x * (c ^ m)⁻¹ ∈ Fp := by
      rw [MonoidHom.mem_ker, powMonoidHom_apply, mul_pow, inv_pow, hxm, mul_inv_cancel]
    have heq : x = c ^ m * (x * (c ^ m)⁻¹) := by rw [mul_comm (c ^ m), inv_mul_cancel_right]
    rw [heq]
    exact Subgroup.mul_mem_sup (Subgroup.mem_zpowers_iff.mpr ⟨m, rfl⟩) hker
  -- Use `ModPVec p Fp` (bijective with `Fp` since `Fp` has exponent `p`) to pick a complement
  -- `F₀` of `C ⊓ Fp` inside `Fp`.
  have hFp_pow : ∀ x : Fp, x ^ p = 1 := fun x =>
    Subtype.ext (MonoidHom.mem_ker.mp x.2)
  have hmk_inj : Function.Injective (ModPVec.mk p (M := Fp)) := fun x y hxy => by
    have h0 : ModPVec.mk p (x * y⁻¹) = 0 := by
      rw [ModPVec.mk_mul, ModPVec.mk_inv, hxy, add_neg_cancel]
    obtain ⟨z, hz⟩ := (ModPVec.mk_eq_zero_iff p _).mp h0
    rw [hFp_pow z] at hz
    exact eq_of_mul_inv_eq_one hz.symm
  let Cinf : Submodule (ZMod p) (ModPVec p Fp) :=
    { carrier := {v | ∃ x : Fp, x.1 ∈ C ∧ ModPVec.mk p x = v}
      zero_mem' := ⟨1, C.one_mem, ModPVec.mk_one p⟩
      add_mem' := by
        rintro _ _ ⟨x, hxC, rfl⟩ ⟨y, hyC, rfl⟩
        exact ⟨x * y, C.mul_mem hxC hyC, (ModPVec.mk_mul p x y).symm⟩
      smul_mem' := by
        rintro a _ ⟨x, hxC, rfl⟩
        refine ⟨x ^ a.val, C.pow_mem hxC a.val, ?_⟩
        rw [ModPVec.mk_pow, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val] }
  obtain ⟨F₀_mod, hF₀_compl⟩ := Submodule.exists_isCompl Cinf
  let F₀ : Subgroup F :=
    { carrier := {x : F | ∃ hx : x ∈ Fp, ModPVec.mk p (⟨x, hx⟩ : Fp) ∈ F₀_mod}
      one_mem' := ⟨Fp.one_mem, by
        change ModPVec.mk p (1 : Fp) ∈ F₀_mod
        rw [ModPVec.mk_one]; exact F₀_mod.zero_mem⟩
      mul_mem' := fun ⟨hx, hxm⟩ ⟨hy, hym⟩ => ⟨Fp.mul_mem hx hy, by
        change ModPVec.mk p ((⟨_, hx⟩ : Fp) * ⟨_, hy⟩) ∈ F₀_mod
        rw [ModPVec.mk_mul]; exact F₀_mod.add_mem hxm hym⟩
      inv_mem' := fun ⟨hx, hxm⟩ => ⟨Fp.inv_mem hx, by
        change ModPVec.mk p (⟨_, hx⟩ : Fp)⁻¹ ∈ F₀_mod
        rw [ModPVec.mk_inv]; exact F₀_mod.neg_mem hxm⟩ }
  have hF₀_pow : ∀ x : F₀, x ^ p = 1 := fun x =>
    Subtype.ext (MonoidHom.mem_ker.mp x.2.1)
  have hCF₀_inf : C ⊓ F₀ = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxC, hxFp, hxF₀⟩
    have hmem : ModPVec.mk p (⟨x, hxFp⟩ : Fp) ∈ Cinf ⊓ F₀_mod :=
      ⟨⟨⟨x, hxFp⟩, hxC, rfl⟩, hxF₀⟩
    rw [hF₀_compl.inf_eq_bot, Submodule.mem_bot] at hmem
    have h1 : (⟨x, hxFp⟩ : Fp) = 1 := hmk_inj (hmem.trans (ModPVec.mk_one p).symm)
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val h1)
  have hCF₀_sup : C ⊔ F₀ = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx : x ∈ C ⊔ Fp := by rw [hsup]; trivial
    obtain ⟨c₁, hc₁, y, hyFp, rfl⟩ := Subgroup.mem_sup.mp hx
    have hmem : ModPVec.mk p (⟨y, hyFp⟩ : Fp) ∈ Cinf ⊔ F₀_mod := by
      rw [hF₀_compl.sup_eq_top]; trivial
    obtain ⟨u, ⟨u', hu'C, rfl⟩, v, hv, huv⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨v', rfl⟩ := ModPVec.mk_surjective p (M := Fp) v
    have hy_eq : (⟨y, hyFp⟩ : Fp) = u' * v' :=
      hmk_inj ((ModPVec.mk_mul p u' v').trans huv).symm
    have hy_val : y = u'.1 * v'.1 := congrArg Subtype.val hy_eq
    rw [hy_val, ← mul_assoc]
    exact Subgroup.mul_mem_sup (C.mul_mem hc₁ hu'C) ⟨v'.2, hv⟩
  let φ : Multiplicative (ZMod (p ^ N)) × F₀ →* F :=
    (zmodPowHom c hc_pow).comp (MonoidHom.fst _ _) * F₀.subtype.comp (MonoidHom.snd _ _)
  have hφ_inj : Function.Injective φ := by
    refine (injective_iff_map_eq_one φ).mpr ?_
    rintro ⟨a, b⟩ hab
    have h1 : c ^ (toAdd a).val * b.1 = 1 := hab
    have hb_in_C : b.1 ∈ C := by
      have : b.1 = (c ^ (toAdd a).val)⁻¹ := eq_inv_of_mul_eq_one_right h1
      rw [this]; exact C.inv_mem (C.pow_mem (Subgroup.mem_zpowers c) _)
    have hb1 : b = 1 := Subtype.ext (by
      have : b.1 ∈ C ⊓ F₀ := ⟨hb_in_C, b.2⟩
      rw [hCF₀_inf] at this; exact Subgroup.mem_bot.mp this)
    rw [hb1, Subgroup.coe_one, mul_one] at h1
    have hdvd : p ^ N ∣ (toAdd a).val := by
      have hord := orderOf_dvd_of_pow_eq_one h1
      rwa [hc_ord] at hord
    have ha0 : (toAdd a).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (toAdd a).val_lt
    have ha1 : a = 1 := toAdd.injective (ZMod.val_injective (p ^ N)
      (by rwa [toAdd_one, ZMod.val_zero]))
    exact Prod.ext ha1 hb1
  have hφ_surj : Function.Surjective φ := by
    intro x
    have hx : x ∈ C ⊔ F₀ := by rw [hCF₀_sup]; trivial
    obtain ⟨c₁, hc₁, b, hb, rfl⟩ := Subgroup.mem_sup.mp hx
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hc₁
    let a : ZMod (p ^ N) := (m : ZMod (p ^ N))
    refine ⟨(ofAdd a, ⟨b, hb⟩), ?_⟩
    change c ^ a.val * b = c ^ m * b
    congr 1
    have hmod : ((a.val : ℤ) : ZMod (p ^ N)) = (m : ZMod (p ^ N)) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hdvd : (orderOf c : ℤ) ∣ (a.val : ℤ) - m := by
      rw [hc_ord]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by rw [Int.cast_sub, hmod, sub_self])
    have hdiff : c ^ ((a.val : ℤ) - m) = 1 := orderOf_dvd_iff_zpow_eq_one.mp hdvd
    rw [zpow_sub, mul_inv_eq_one, zpow_natCast] at hdiff
    exact hdiff
  let e : F ≃* Multiplicative (ZMod (p ^ N)) × F₀ :=
    (MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm
  refine ⟨N, F₀, ⟨e⟩, hN2, hF₀_pow, hpF_card, ?_⟩
  rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-! ### 5. The contraction quotient `F = E ⧸ (nA · pJ̃)` and Lemma 1.1–1.3 -/

section ContractionQuotient

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
  (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
  (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
  {r : ℕ} (hr : 1 ≤ r)

/-- Every element of `A = commutator G` lies in `HSub p G r`. -/
theorem commutator_le_HSub (p : ℕ) {G : Type*} [Group G] (r : ℕ) :
    commutator G ≤ HSub p G r := by
  intro a ha
  rw [mem_HSub_iff]
  have ha1 : QuotientGroup.mk' (commutator G) a = 1 := (QuotientGroup.eq_one_iff a).mpr ha
  exact ⟨⟨1, by rw [one_pow, ha1]⟩, by rw [ha1, one_pow]⟩

/-- `nA` inside `E = pʳA · D`: the image of `a ↦ a ^ n` for `a ∈ A`. -/
@[expose] def nASubE {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n) : Subgroup (ESub p h3 r) :=
  (powNHomH h3 eD hr hn).comp (Subgroup.inclusion (commutator_le_HSub p r)) |>.range

/-- `J̃ = {[y, v] ^ (pʳ u) : v ∈ V}` inside `E`. -/
@[expose] def JtildeSubE (u : ℤ) (yV : G ⧸ commutator G) : Subgroup (ESub p h3 r) :=
  letI := ESubCommGroup p h3 r
  ((zpowGroupHom u).comp (pairPowE p h3 eD hr yV)).range

/-- `pJ̃` inside `E`. -/
@[expose] def pJtildeSubE (u : ℤ) (yV : G ⧸ commutator G) : Subgroup (ESub p h3 r) :=
  letI := ESubCommGroup p h3 r
  (JtildeSubE h3 eD hr u yV).map (powMonoidHom p : ESub p h3 r →* ESub p h3 r)

/-- Denominator subgroup `K_F = nA · pJ̃ ≤ E`. -/
@[expose] def contrKer {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n) (u : ℤ)
    (yV : G ⧸ commutator G) : Subgroup (ESub p h3 r) :=
  nASubE h3 eD hr hn ⊔ pJtildeSubE h3 eD hr u yV

/-- The contraction quotient `F = E ⧸ (nA · pJ̃)`. -/
abbrev ContrF {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n) (u : ℤ)
    (yV : G ⧸ commutator G) : Type _ :=
  letI := ESubCommGroup p h3 r
  ESub p h3 r ⧸ contrKer h3 eD hr hn u yV

instance contrF_commGroup {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n) (u : ℤ)
    (yV : G ⧸ commutator G) : CommGroup (ContrF h3 eD hr hn u yV) :=
  letI := ESubCommGroup p h3 r
  QuotientGroup.Quotient.commGroup _

/-- Canonical projection `q_{E→F} : E →* F`. -/
@[expose] def contrMk {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n) (u : ℤ)
    (yV : G ⧸ commutator G) : ESub p h3 r →* ContrF h3 eD hr hn u yV :=
  letI := ESubCommGroup p h3 r
  QuotientGroup.mk' (contrKer h3 eD hr hn u yV)

/-- `K_F = nA · pJ̃ ≤ pE` (Lemma 1.3(1)): since `pʳ⁺¹ ∣ n`,
`nA = (pʳA)^(n/pʳ) ⊆ pE`. -/
theorem contrKer_le_pE {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n) (u : ℤ)
    (yV : G ⧸ commutator G) :
    letI := ESubCommGroup p h3 r
    contrKer h3 eD hr hn u yV ≤ (powMonoidHom p : ESub p h3 r →* ESub p h3 r).range := by
  let := ESubCommGroup p h3 r
  let := derivedCommGroup h3
  refine sup_le ?_ ?_
  · rintro e ⟨a, rfl⟩
    obtain ⟨t, ht⟩ := hn
    let e0 : ESub p h3 r := ⟨(a ^ t) ^ (p ^ r), Subgroup.mem_sup_left ⟨a ^ t, rfl⟩⟩
    refine ⟨e0, Subtype.ext (Subtype.ext ?_)⟩
    change (((a ^ t) ^ (p ^ r) : commutator G) : G) ^ p = (a : G) ^ n
    rw [Subgroup.coe_pow, Subgroup.coe_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
      ← zpow_mul, ht]
    congr 1; push_cast; ring
  · rintro e ⟨e', _, rfl⟩
    exact ⟨e', rfl⟩

/-- `E ⧸ pE ≃ₗ F ⧸ pF` (Lemma 1.3(1)): since `K_F ≤ pE`, mod-`p` quotients are canonically
isomorphic. -/
@[expose] noncomputable def espaceEquivContrFModP {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n)
    (u : ℤ) (yV : G ⧸ commutator G) :
    Espace p h3 r ≃ₗ[ZMod p] ModPVec p (ContrF h3 eD hr hn u yV) := by
  let := ESubCommGroup p h3 r
  let fwd : Espace p h3 r →ₗ[ZMod p] ModPVec p (ContrF h3 eD hr hn u yV) :=
    ModPVec.liftLinear ((ModPVec.mkHom p (ContrF h3 eD hr hn u yV)).comp (contrMk h3 eD hr hn u yV))
  have hsurj : Function.Surjective fwd := fun z => by
    obtain ⟨f, rfl⟩ := ModPVec.mk_surjective p (M := ContrF h3 eD hr hn u yV) z
    obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective (contrKer h3 eD hr hn u yV) f
    exact ⟨espaceMk p h3 r e, rfl⟩
  have hinj : Function.Injective fwd := by
    refine (injective_iff_map_eq_zero fwd).mpr fun x hx => ?_
    obtain ⟨e, rfl⟩ := ModPVec.mk_surjective p (M := ESub p h3 r) x
    obtain ⟨q, hq⟩ := (ModPVec.mk_eq_zero_iff p (contrMk h3 eD hr hn u yV e)).mp hx
    obtain ⟨e', rfl⟩ := QuotientGroup.mk'_surjective (contrKer h3 eD hr hn u yV) q
    have hker : e * (e' ^ p)⁻¹ ∈ contrKer h3 eD hr hn u yV := by
      refine (QuotientGroup.eq_one_iff _).mp ?_
      change contrMk h3 eD hr hn u yV (e * (e' ^ p)⁻¹) = 1
      rw [map_mul, map_inv, map_pow]
      have hq' : contrMk h3 eD hr hn u yV e' ^ p = contrMk h3 eD hr hn u yV e := hq
      rw [hq', mul_inv_cancel]
    obtain ⟨e'', he''⟩ := contrKer_le_pE h3 eD hr hn u yV hker
    refine (ModPVec.mk_eq_zero_iff p e).mpr ⟨e'' * e', ?_⟩
    rw [mul_pow, powMonoidHom_apply] at *
    rw [he'', inv_mul_cancel_right]
  exact LinearEquiv.ofBijective fwd ⟨hinj, hsurj⟩

theorem espaceEquivContrFModP_mk {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n) (u : ℤ)
    (yV : G ⧸ commutator G) (e : ESub p h3 r) :
    espaceEquivContrFModP h3 eD hr hn u yV (espaceMk p h3 r e) =
      ModPVec.mk p (contrMk h3 eD hr hn u yV e) := rfl

theorem finrank_contrF_modP [Finite G] {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n) (u : ℤ)
    (yV : G ⧸ commutator G) :
    Module.finrank (ZMod p) (ModPVec p (ContrF h3 eD hr hn u yV)) =
      tI p h3 r + deltaI p h3 r := by
  rw [← (espaceEquivContrFModP h3 eD hr hn u yV).finrank_eq, finrank_Espace h3 eD r]

include eD hr in
/-- Exponent bound `exp E ∣ exp V` (Lemma 0.1(3)): if `v ^ (p ^ M) = 1` for all `v : V` and
`1 ≤ M`, then `e ^ (p ^ M) = 1` for all `e : ESub p h3 r`. -/
theorem pow_eq_one_ESub_of_V {M : ℕ} (hM : 1 ≤ M)
    (hV : ∀ v : G ⧸ commutator G, v ^ (p ^ M) = 1) (e : ESub p h3 r) :
    e ^ (p ^ M) = 1 := by
  let := commutatorQuotientCommGroup G
  let := derivedCommGroup h3
  let := derivedThirdQuotCommGroup h3
  have hW : ∀ w : commutator G ⧸ derivedThirdLayer G, w ^ (p ^ M) = 1 := fun w => by
    have hw : w ∈ Subgroup.closure {y | ∃ u v : G ⧸ commutator G, pairW h3 u v = y} := by
      rw [closure_pairW_eq_top h3]; trivial
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨u, v, rfl⟩
      rw [← pairW_pow_left h3, hV u, map_one (pairW h3), MonoidHom.one_apply]
    · exact one_pow _
    · intro a b _ _ ha hb; rw [mul_pow, ha, hb, mul_one]
    · intro a _ ha; rw [inv_pow, ha, inv_one]
  obtain ⟨_, ⟨a, rfl⟩, d, hd, he⟩ := Subgroup.mem_sup.mp e.2
  refine Subtype.ext ?_
  change e.1 ^ (p ^ M) = 1
  rw [← he, mul_pow, powMonoidHom_apply]
  have haM : a ^ (p ^ M) ∈ derivedThirdLayer G := by
    refine (QuotientGroup.eq_one_iff _).mp ?_
    change QuotientGroup.mk' (derivedThirdLayer G) (a ^ (p ^ M)) = 1
    rw [map_pow]; exact hW _
  have h1 : (a ^ (p ^ r)) ^ (p ^ M) = 1 := by
    rw [← pow_mul, mul_comm (p ^ r), pow_mul]
    have h3l := thirdLayer_pow_eq_one eD hr ⟨(a ^ (p ^ M) : commutator G).1, haM⟩
    refine Subtype.ext ?_
    have := congrArg Subtype.val h3l
    simpa [Subgroup.coe_pow] using this
  have h2 : d ^ (p ^ M) = 1 := by
    have h3l := thirdLayer_pow_eq_one eD hM ⟨d.1, hd⟩
    refine Subtype.ext ?_
    have := congrArg Subtype.val h3l
    simpa [Subgroup.coe_pow] using this
  rw [h1, h2, mul_one]

/-- Shifting `x ∈ H` by `a ∈ A` multiplies `sliceValueHabE` by `powNHomH a` when
`p ∣ W.b i`. -/
theorem sliceValueHabE_shift_A {mW q : ℕ} (hq : 2 * q ≤ mW) (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i)
    (x : HSub p G r) (a : commutator G) (v : Fin mW → G ⧸ commutator G) :
    let aH : HSub p G r := ⟨a.1, commutator_le_HSub p r a.2⟩
    sliceValueHabE h3 eD hr hq W hpr1_n f (habMk p r (x * aH)) v =
      sliceValueHabE h3 eD hr hq W hpr1_n f (habMk p r x) v * powNHomH h3 eD hr hpr1_n aH := by
  let := commutatorQuotientCommGroup G
  let := commutatorQuotientCommGroup (HSub p G r)
  let := ESubCommGroup p h3 r
  dsimp only
  let aH : HSub p G r := ⟨a.1, commutator_le_HSub p r a.2⟩
  unfold sliceValueHabE slicePoly
  rw [map_mul (habMk p r), map_mul (powNHomHab h3 eD hr hpr1_n),
    powNHomHab_mk, powNHomHab_mk]
  have hlin : linPart (bracketHabE h3 eD hr) W.b (habMk p r x * habMk p r aH) v =
      linPart (bracketHabE h3 eD hr) W.b (habMk p r x) v := by
    rw [map_mul, MonoidHom.mul_apply]
    have ha1 : linPart (bracketHabE h3 eD hr) W.b (habMk p r aH) v = 1 := by
      change ∏ i : Fin mW, bracketHE h3 eD hr aH (v i) ^ W.b i = 1
      refine Finset.prod_eq_one fun i _ => ?_
      have hd : bracketHE h3 eD hr aH (v i) ∈ DInE p h3 r := by
        obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (commutator G) (v i)
        rw [← hg]
        change pairOf a.1 g ∈ derivedThirdLayer G
        refine Subgroup.mem_subgroupOf.mpr ?_
        rw [coe_pairOf]
        have ha' : a.1 ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ :=
          (commutator_def G) ▸ a.2
        exact Subgroup.commutator_mem_commutator ha' (Subgroup.mem_top g)
      obtain ⟨t, ht⟩ := hdiv i
      rw [ht, zpow_mul, zpow_natCast]
      have hp1 : bracketHE h3 eD hr aH (v i) ^ p = 1 :=
        congrArg Subtype.val (DInE_pow_p h3 eD r ⟨_, hd⟩)
      rw [hp1, one_zpow]
    rw [ha1, mul_one]
  rw [hlin]
  rw [mul_assoc (powNHomH h3 eD hr hpr1_n x), mul_comm (powNHomH h3 eD hr hpr1_n aH),
    ← mul_assoc (powNHomH h3 eD hr hpr1_n x),
    mul_right_comm _ (powNHomH h3 eD hr hpr1_n aH),
    mul_right_comm _ (powNHomH h3 eD hr hpr1_n aH)]

/-- Replace coordinate `0` of a `Fin mW`-tuple by `y`, filling the remaining `i ≠ 0` from `w`. -/
@[expose] def withFirst {α : Type*} {mW : ℕ} (hm : 0 < mW) (y : α)
    (w : {i : Fin mW // i ≠ ⟨0, hm⟩} → α) (i : Fin mW) : α :=
  if h : i = ⟨0, hm⟩ then y else w ⟨i, h⟩

/-- The projection `HSub p G r →* OmegaSub p G r` induced by `G →* G ⧸ commutator G`. -/
@[expose] def hSubToOmega (p : ℕ) (G : Type*) [Group G] (r : ℕ) :
    HSub p G r →* OmegaSub p G r :=
  ((QuotientGroup.mk' (commutator G)).comp (HSub p G r).subtype).codRestrict
    (OmegaSub p G r) fun x => x.2

theorem hSubToOmega_surjective (p : ℕ) (G : Type*) [Group G] (r : ℕ) :
    Function.Surjective (hSubToOmega p G r) := by
  rintro ⟨v, hv⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
  exact ⟨⟨g, hv⟩, rfl⟩

/-- `sliceValueContrF` descends `q_{E→F} ∘ sliceValueHabE` to `Ω × ({i ≠ 0} → V)`
(Lemma 1.2(1)). -/
@[expose] noncomputable def sliceValueContrF {mW q : ℕ} (hq : 2 * q ≤ mW) (hq_pos : 0 < q)
    (W : WordForm mW) (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (f : Fin q → ℤ) (yV : G ⧸ commutator G)
    (ω : OmegaSub p G r) (v : {i : Fin mW // i ≠ ⟨0, by omega⟩} → G ⧸ commutator G) :
    ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV :=
  contrMk h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
    (sliceValueHabE h3 eD hr hq W hpr1_n f
      (habMk p r (Classical.choose (hSubToOmega_surjective p G r ω)))
      (withFirst (by omega) yV v))

theorem sliceValueContrF_mk {mW q : ℕ} (hq : 2 * q ≤ mW) (hq_pos : 0 < q)
    (W : WordForm mW) (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    (f : Fin q → ℤ) (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i) (yV : G ⧸ commutator G)
    (x : HSub p G r) (v : {i : Fin mW // i ≠ ⟨0, by omega⟩} → G ⧸ commutator G) :
    sliceValueContrF h3 eD hr hq hq_pos W hpr1_n f yV (hSubToOmega p G r x) v =
      contrMk h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
        (sliceValueHabE h3 eD hr hq W hpr1_n f (habMk p r x) (withFirst (by omega) yV v)) := by
  let := ESubCommGroup p h3 r
  let x₀ := Classical.choose (hSubToOmega_surjective p G r (hSubToOmega p G r x))
  have hx₀ : hSubToOmega p G r x₀ = hSubToOmega p G r x :=
    Classical.choose_spec (hSubToOmega_surjective p G r (hSubToOmega p G r x))
  have ha_mem : (x : G)⁻¹ * (x₀ : G) ∈ commutator G := by
    refine (QuotientGroup.eq_one_iff _).mp ?_
    change QuotientGroup.mk' (commutator G) ((x : G)⁻¹ * (x₀ : G)) = 1
    rw [map_mul, map_inv]
    have heq : QuotientGroup.mk' (commutator G) (x₀ : G) =
        QuotientGroup.mk' (commutator G) (x : G) := congrArg Subtype.val hx₀
    rw [heq, inv_mul_cancel]
  let a : commutator G := ⟨(x : G)⁻¹ * (x₀ : G), ha_mem⟩
  have hx0_eq : x₀ = x * ⟨a.1, commutator_le_HSub p r a.2⟩ :=
    Subtype.ext (mul_inv_cancel_left (x : G) (x₀ : G)).symm
  unfold sliceValueContrF
  change contrMk h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
    (sliceValueHabE h3 eD hr hq W hpr1_n f (habMk p r x₀) (withFirst (by omega) yV v)) = _
  rw [hx0_eq, sliceValueHabE_shift_A h3 eD hr hq W hpr1_n f hdiv x a (withFirst (by omega) yV v),
    map_mul]
  have h1 : contrMk h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
      (powNHomH h3 eD hr hpr1_n ⟨a.1, commutator_le_HSub p r a.2⟩) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_left ⟨a, rfl⟩)
  rw [h1, mul_one]

/-- **Master denominator-removal reduction (Lemma 1.1(3)):** any density bound for
`sliceValueContrF` on `Ω × ({i ≠ 0} → V)` transfers directly to
`{z : H × G^mW | z.2 0 = y, W = 1}`
with exact factor `p ^ (mI + sI)`! -/
theorem card_HSub_fixedY_of_wF [Finite G] (hP : IsPGroup p G)
    {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ} {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    {f : Fin q → ℤ} (hf : ∀ k, diag k = ((p ^ r : ℕ) : ℤ) * f k)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i) (y : G) (A_num B_den : ℕ) :
    let yV := QuotientGroup.mk' (commutator G) y
    let V := G ⧸ commutator G
    let I := {i : Fin mW // i ≠ ⟨0, by omega⟩}
    let F := ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
    A_num * Nat.card (OmegaSub p G r × (I → V)) ≤
      B_den * Nat.card F *
        Nat.card {z : OmegaSub p G r × (I → V) //
          sliceValueContrF h3 eD hr hq hq_pos W hpr1_n f yV z.1 z.2 = 1} →
    A_num * p ^ (mI p h3 r + sI p G r) * Nat.card G ^ (mW - 1) ≤
      B_den * Nat.card {z : HSub p G r × (Fin mW → G) //
        z.2 ⟨0, by omega⟩ = y ∧ W.eval h3 (z.1 : G) z.2 = 1} := by
  classical
  let := commutatorQuotientCommGroup G
  let := ESubCommGroup p h3 r
  have := Fintype.ofFinite G
  intro yV V I F hbound
  have hm_pos : 0 < mW := by omega
  -- Step 1 inserts `y` at the first endpoint and restricts both sides to solutions.
  let i0 : Fin mW := ⟨0, hm_pos⟩
  have hcard_I : Fintype.card I = mW - 1 := by
    have h1 := Fintype.card_subtype_compl (fun i : Fin mW => i = i0)
    rw [Fintype.card_fin, Fintype.card_subtype_eq] at h1
    exact h1
  have hStep1 :
      Nat.card {z : HSub p G r × (Fin mW → G) // z.2 i0 = y ∧ W.eval h3 (z.1 : G) z.2 = 1} =
      Nat.card {z : HSub p G r × (I → G) //
        W.eval h3 (z.1 : G) (withFirst hm_pos y z.2) = 1} := by
    refine Nat.card_congr
      { toFun := fun ⟨⟨x, g⟩, hg0, hwe⟩ =>
          ⟨⟨x, fun i => g i.1⟩, by
            have heq : withFirst hm_pos y (fun i : I => g i.1) = g := funext fun i => by
              unfold withFirst; split_ifs with hi
              · rw [hi]; exact hg0.symm
              · rfl
            rwa [heq]⟩
        invFun := fun ⟨⟨x, w⟩, hwe⟩ =>
          ⟨⟨x, withFirst hm_pos y w⟩, by simp [withFirst, i0], hwe⟩
        left_inv := fun ⟨⟨x, g⟩, hg0, _⟩ => Subtype.ext (Prod.ext rfl (funext fun i => by
          dsimp only; unfold withFirst; split_ifs with hi
          · rw [hi]; exact hg0.symm
          · rfl))
        right_inv := fun ⟨⟨x, w⟩, _⟩ => Subtype.ext (Prod.ext rfl (funext fun i => by
          dsimp only; unfold withFirst; simp [i.2])) }
  -- Step 2: pullback along `H × (I → G) →* H × (I → V)`.
  let πGV : HSub p G r × (I → G) →* HSub p G r × (I → V) :=
    MonoidHom.prodMap (MonoidHom.id _) ((QuotientGroup.mk' (commutator G)).compLeft I)
  have hπGV_surj : Function.Surjective πGV := by
    rintro ⟨x, v⟩
    choose g hg using fun i : I => QuotientGroup.mk'_surjective (commutator G) (v i)
    exact ⟨(x, g), Prod.ext rfl (funext hg)⟩
  let valH : HSub p G r × (I → V) → ESub p h3 r := fun z =>
    sliceValueHabE h3 eD hr hq W hpr1_n f (habMk p r z.1) (withFirst hm_pos yV z.2)
  have hStep2_eq : ∀ z : HSub p G r × (I → G),
      W.eval h3 (z.1 : G) (withFirst hm_pos y z.2) = 1 ↔ valH (πGV z) = 1 := fun z => by
    rw [eval_HSub_eq_sliceValueHabE h3 eD hr hsmith hpr1_n hf z.1 (withFirst hm_pos y z.2)]
    have hwf : (fun i => QuotientGroup.mk' (commutator G) (withFirst hm_pos y z.2 i)) =
        withFirst hm_pos yV (πGV z).2 := funext fun i => by
      unfold withFirst; split_ifs with hi <;> rfl
    rw [hwf]
    exact ⟨fun h => Subtype.ext (Subtype.ext h),
      fun h => congrArg (fun e : ESub p h3 r => (e : G)) h⟩
  have hStep2 := card_pullback_mul πGV hπGV_surj (fun z => valH z = 1)
  have hStep2' : Nat.card {z : HSub p G r × (I → G) // valH (πGV z) = 1} =
      Nat.card {z : HSub p G r × (I → G) // W.eval h3 (z.1 : G) (withFirst hm_pos y z.2) = 1} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun z => (hStep2_eq z).symm)
  rw [hStep2', ← hStep1] at hStep2
  -- Step 3: shift bijection in `A × V` gives `|KF| * #{valH = 1} = #{contrMk ∘ valH = 1}`.
  let KF := contrKer h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
  let τ : commutator G × V →* ESub p h3 r :=
    ((powNHomH h3 eD hr hpr1_n).comp
      (Subgroup.inclusion (commutator_le_HSub p r))).comp (MonoidHom.fst _ _) *
    ((powMonoidHom p).comp ((zpowGroupHom (f ⟨0, hq_pos⟩)).comp
      (pairPowE p h3 eD hr yV))).comp (MonoidHom.snd _ _)
  have hτ_range : τ.range = KF := by
    ext e; constructor
    · rintro ⟨⟨a, g⟩, rfl⟩
      exact Subgroup.mul_mem_sup ⟨a, rfl⟩ ⟨_, ⟨g, rfl⟩, rfl⟩
    · intro he
      obtain ⟨_, ⟨a, rfl⟩, _, ⟨_, ⟨g, rfl⟩, rfl⟩, rfl⟩ := Subgroup.mem_sup.mp he
      exact ⟨(a, g), rfl⟩
  let shift : (commutator G × V) → (HSub p G r × (I → V)) → (HSub p G r × (I → V)) :=
    fun ag z => (z.1 * ⟨ag.1.1, commutator_le_HSub p r ag.1.2⟩,
      fun i => z.2 i * if i.1.val = 1 then ag.2 ^ p else 1)
  have hshift_bij : ∀ ag, Function.Bijective (shift ag) := fun ag => by
    refine ⟨fun z₁ z₂ h => ?_, fun z => ?_⟩
    · have h1 : z₁.1 = z₂.1 := mul_right_cancel (congrArg Prod.fst h)
      have h2 : z₁.2 = z₂.2 := funext fun i =>
        mul_right_cancel (congrFun (congrArg Prod.snd h) i)
      exact Prod.ext h1 h2
    · refine ⟨(z.1 * (⟨ag.1.1, commutator_le_HSub p r ag.1.2⟩)⁻¹,
        fun i => z.2 i * (if i.1.val = 1 then ag.2 ^ p else 1)⁻¹),
        Prod.ext ?_ (funext fun i => ?_)⟩
      · exact inv_mul_cancel_right _ _
      · exact inv_mul_cancel_right _ _
  have hshift_val : ∀ ag z, valH (shift ag z) = valH z * τ ag := fun ag z => by
    dsimp only [valH, shift]
    have hwf : withFirst hm_pos yV (fun i : I => z.2 i * if i.1.val = 1 then ag.2 ^ p else 1) =
        withFirst hm_pos yV z.2 * fun i : Fin mW => if i.val = 1 then ag.2 ^ p else 1 := by
      funext i
      rw [Pi.mul_apply]
      unfold withFirst
      by_cases h1 : i = ⟨0, hm_pos⟩
      · simp [h1]
      · simp [h1]
    rw [hwf, sliceValueHabE_shift_A h3 eD hr hq W hpr1_n f hdiv,
      sliceValueHabE_shift_second h3 eD hr hsmith hq_pos hpr1_n f]
    have h0 : withFirst hm_pos yV z.2 ⟨0, by omega⟩ = yV := by simp [withFirst]
    rw [h0]
    change sliceValueHabE h3 eD hr hq W hpr1_n f (habMk p r z.1) (withFirst hm_pos yV z.2) *
        (pairPowE p h3 eD hr yV ag.2 ^ f ⟨0, hq_pos⟩) ^ p *
        powNHomH h3 eD hr hpr1_n ⟨ag.1.1, commutator_le_HSub p r ag.1.2⟩ = _
    change _ = sliceValueHabE h3 eD hr hq W hpr1_n f (habMk p r z.1) (withFirst hm_pos yV z.2) *
        (powNHomH h3 eD hr hpr1_n ⟨ag.1.1, commutator_le_HSub p r ag.1.2⟩ *
          (pairPowE p h3 eD hr yV ag.2 ^ f ⟨0, hq_pos⟩) ^ p)
    ac_rfl
  have hStep3 : Nat.card KF * Nat.card {z : HSub p G r × (I → V) // valH z = 1} =
      Nat.card {z : HSub p G r × (I → V) //
        contrMk h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV (valH z) = 1} := by
    have := Fintype.ofFinite (commutator G × V)
    have := Fintype.ofFinite (HSub p G r × (I → V))
    let S := (Finset.univ : Finset ((commutator G × V) × (HSub p G r × (I → V)))).filter
      fun p => valH (shift p.1 p.2) = 1
    have hS1 : S.card = Nat.card (commutator G × V) *
        Nat.card {z : HSub p G r × (I → V) // valH z = 1} := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
      have h1 : S.card = ∑ ag : commutator G × V,
          (Finset.univ.filter fun z : HSub p G r × (I → V) => valH (shift ag z) = 1).card := by
        simp only [S, Finset.card_filter, Fintype.sum_prod_type]
      rw [h1]
      have h2 : ∀ ag, (Finset.univ.filter fun z => valH (shift ag z) = 1).card =
          (Finset.univ.filter fun z => valH z = 1).card := fun ag => by
        have hc := Fintype.card_congr (Equiv.subtypeEquiv
          (Equiv.ofBijective (shift ag) (hshift_bij ag))
          (p := fun z => valH (shift ag z) = 1) (q := fun z => valH z = 1) fun _ => Iff.rfl)
        simpa [Fintype.card_subtype] using hc
      simp_rw [h2, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hS2 : S.card = Nat.card τ.ker *
        Nat.card {z : HSub p G r × (I → V) //
          contrMk h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV (valH z) = 1} := by
      rw [Nat.card_eq_fintype_card (α := {z : HSub p G r × (I → V) // _}), Fintype.card_subtype]
      have h1 : S.card = ∑ z : HSub p G r × (I → V),
          (Finset.univ.filter fun ag : commutator G × V => valH z * τ ag = 1).card := by
        simp only [S, Finset.card_filter, hshift_val]
        exact Fintype.sum_prod_type_right _
      rw [h1]
      have hfib_z : ∀ z : HSub p G r × (I → V),
          (Finset.univ.filter fun ag : commutator G × V => valH z * τ ag = 1).card =
          if contrMk h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV (valH z) = 1
          then Nat.card τ.ker else 0 := by
        intro z
        split_ifs with hz
        · have hmem : (valH z)⁻¹ ∈ τ.range := by
            rw [hτ_range]
            exact KF.inv_mem ((QuotientGroup.eq_one_iff _).mp hz)
          obtain ⟨ag₀, hag₀⟩ := hmem
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          refine Finset.card_bij (fun ag _ => ag * ag₀⁻¹) (fun ag hag => ?_)
            (fun _ _ _ _ h => mul_right_cancel h)
            (fun k hk => ⟨k * ag₀, ?_, mul_inv_cancel_right _ _⟩)
          · rw [Finset.mem_filter] at hag ⊢
            refine ⟨Finset.mem_univ _, MonoidHom.mem_ker.mpr ?_⟩
            rw [map_mul, map_inv, hag₀, inv_inv, mul_comm, hag.2]
          · rw [Finset.mem_filter] at hk ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [map_mul, MonoidHom.mem_ker.mp hk.2, one_mul, hag₀, mul_inv_cancel]
        · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun ag _ hmul => hz ?_)
          have hmem : valH z ∈ KF := by
            rw [← hτ_range]
            exact ⟨ag⁻¹, by rw [map_inv]; exact inv_eq_of_mul_eq_one_left hmul⟩
          exact (QuotientGroup.eq_one_iff _).mpr hmem
      simp_rw [hfib_z]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
    have hτ_card : Nat.card (commutator G × V) = Nat.card KF * Nat.card τ.ker := by
      rw [← hτ_range, ← Nat.card_congr (QuotientGroup.quotientKerEquivRange τ).toEquiv]
      exact Subgroup.card_eq_card_quotient_mul_card_subgroup τ.ker
    rw [hτ_card] at hS1
    have hpos : 0 < Nat.card τ.ker := Nat.card_pos
    refine Nat.eq_of_mul_eq_mul_right hpos ?_
    calc Nat.card KF * Nat.card {z : HSub p G r × (I → V) // valH z = 1} * Nat.card τ.ker
        = Nat.card KF * Nat.card τ.ker * Nat.card {z : HSub p G r × (I → V) // valH z = 1} := by
          ring
      _ = S.card := hS1.symm
      _ = Nat.card τ.ker * Nat.card {z : HSub p G r × (I → V) //
            contrMk h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV (valH z) = 1} := hS2
      _ = _ := mul_comm _ _
  -- Step 4: pullback along `H × (I → V) →* Ω × (I → V)`.
  let πHΩ : HSub p G r × (I → V) →* OmegaSub p G r × (I → V) :=
    MonoidHom.prodMap (hSubToOmega p G r) (MonoidHom.id _)
  have hπHΩ_surj : Function.Surjective πHΩ :=
    Function.Surjective.prodMap (hSubToOmega_surjective p G r) Function.surjective_id
  have hStep4 := card_pullback_mul πHΩ hπHΩ_surj
    (fun z => sliceValueContrF h3 eD hr hq hq_pos W hpr1_n f yV z.1 z.2 = 1)
  have hStep4_eq : Nat.card {z : HSub p G r × (I → V) //
        sliceValueContrF h3 eD hr hq hq_pos W hpr1_n f yV (πHΩ z).1 (πHΩ z).2 = 1} =
      Nat.card {z : HSub p G r × (I → V) //
        contrMk h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV (valH z) = 1} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun z => by
      change sliceValueContrF h3 eD hr hq hq_pos W hpr1_n f yV (hSubToOmega p G r z.1) z.2 = 1 ↔ _
      rw [sliceValueContrF_mk h3 eD hr hq hq_pos W hpr1_n f hdiv yV z.1 z.2])
  rw [hStep4_eq, ← hStep3] at hStep4
  -- Step 5: combine cardinalities! `|H| = p^(m+s) * |F| * |KF|`.
  have hH_eq : Nat.card (HSub p G r) = p ^ (mI p h3 r + sI p G r) * (Nat.card F * Nat.card KF) := by
    have hE_eq : Nat.card (ESub p h3 r) = Nat.card F * Nat.card KF :=
      Subgroup.card_eq_card_quotient_mul_card_subgroup KF
    rw [card_HSub hP h3 eD r, ← hE_eq, card_ESub h3 eD r]
    ring
  have hdom_GV :
      Nat.card (HSub p G r × (I → G)) = Nat.card (HSub p G r) * Nat.card G ^ (mW - 1) := by
    rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := I), hcard_I]
  have hdom_HV :
      Nat.card (HSub p G r × (I → V)) = Nat.card (HSub p G r) * Nat.card V ^ (mW - 1) := by
    rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := I), hcard_I]
  rw [hdom_GV, hdom_HV] at hStep2
  have hpos1 : 0 < Nat.card (OmegaSub p G r × (I → V)) := Nat.card_pos
  have hpos2 : 0 < Nat.card F * Nat.card KF := Nat.mul_pos Nat.card_pos Nat.card_pos
  have hpos3 : 0 < Nat.card (HSub p G r) * Nat.card V ^ (mW - 1) :=
    Nat.mul_pos Nat.card_pos (pow_pos Nat.card_pos _)
  -- First derive the `I → V` inequality by cancelling `|Ω × (I → V)|` and `|F| * |KF|`.
  have hV_bound : A_num * p ^ (mI p h3 r + sI p G r) * Nat.card V ^ (mW - 1) ≤
      B_den * Nat.card {z : HSub p G r × (I → V) // valH z = 1} := by
    refine Nat.le_of_mul_le_mul_right ?_ hpos2
    refine Nat.le_of_mul_le_mul_right ?_ hpos1
    calc A_num * p ^ (mI p h3 r + sI p G r) * Nat.card V ^ (mW - 1) *
            (Nat.card F * Nat.card KF) * Nat.card (OmegaSub p G r × (I → V))
        = (A_num * Nat.card (OmegaSub p G r × (I → V))) *
            (Nat.card (HSub p G r) * Nat.card V ^ (mW - 1)) := by rw [hH_eq]; ring
      _ ≤ (B_den * Nat.card F * Nat.card {z : OmegaSub p G r × (I → V) //
              sliceValueContrF h3 eD hr hq hq_pos W hpr1_n f yV z.1 z.2 = 1}) *
            Nat.card (HSub p G r × (I → V)) := by
          rw [← hdom_HV]; exact Nat.mul_le_mul_right _ hbound
      _ = B_den * Nat.card F * (Nat.card (HSub p G r × (I → V)) *
            Nat.card {z : OmegaSub p G r × (I → V) //
              sliceValueContrF h3 eD hr hq hq_pos W hpr1_n f yV z.1 z.2 = 1}) := by ring
      _ = B_den * Nat.card F * (Nat.card (OmegaSub p G r × (I → V)) *
            (Nat.card KF * Nat.card {z : HSub p G r × (I → V) // valH z = 1})) := by
          rw [← hStep4]
      _ = B_den * Nat.card {z : HSub p G r × (I → V) // valH z = 1} *
            (Nat.card F * Nat.card KF) * Nat.card (OmegaSub p G r × (I → V)) := by ring
  -- Now transfer from `I → V` to `I → G` using `hStep2`.
  refine Nat.le_of_mul_le_mul_right ?_ hpos3
  calc A_num * p ^ (mI p h3 r + sI p G r) * Nat.card G ^ (mW - 1) *
          (Nat.card (HSub p G r) * Nat.card V ^ (mW - 1))
      = (A_num * p ^ (mI p h3 r + sI p G r) * Nat.card V ^ (mW - 1)) *
          (Nat.card (HSub p G r) * Nat.card G ^ (mW - 1)) := by ring
    _ ≤ (B_den * Nat.card {z : HSub p G r × (I → V) // valH z = 1}) *
          (Nat.card (HSub p G r) * Nat.card G ^ (mW - 1)) := Nat.mul_le_mul_right _ hV_bound
    _ = B_den * (Nat.card (HSub p G r) * Nat.card G ^ (mW - 1) *
          Nat.card {z : HSub p G r × (I → V) // valH z = 1}) := by ring
    _ = B_den * (Nat.card (HSub p G r) * Nat.card V ^ (mW - 1) *
          Nat.card {z : HSub p G r × (Fin mW → G) //
            z.2 i0 = y ∧ W.eval h3 (z.1 : G) z.2 = 1}) := by rw [← hStep2]
    _ = _ := by ring

end ContractionQuotient

/-! ### 6. Free cover of `V`, `y`-row boxes, and `GL`-base change (Lemmas 2.1–2.2) -/

section FreeCover

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- Data of a constant-fibre free cover of `V = G ⧸ A` adapted to `(y, S)` (Lemma 2.1,
without using the structure theorem for finite abelian groups!). -/
structure ContractionCover (p : ℕ) [Fact p.Prime] {G : Type*} [Group G] (r : ℕ)
    (y : G) (S : Submodule (ZMod p) (Lspace p G r)) where
  M : ℕ
  hM2 : 2 ≤ M
  hrM : r + 1 ≤ M
  hV_exp : ∀ v : G ⧸ commutator G, v ^ (p ^ M) = 1
  bS : Module.Basis (Fin (sI p G r - 1)) (ZMod p) S
  eS : Fin (sI p G r - 1) → G ⧸ commutator G
  heS : ∀ a, lspaceMk p r (eS a) = (bS a : Lspace p G r)
  s' : ℕ
  σ : Fin s' → torsV p G r
  hσ_span : Submodule.span (ZMod p)
      (Set.range fun b : Fin s' =>
        letI := commutatorQuotientCommGroup G
        ModPVec.mk p (σ b).1) = LinearMap.ker (v1ToLspace p G r)

/-- The free-cover homomorphism `(ZMod (p^M)) × ((ZMod (p^M))^(s-1) × (ZMod (p^M))^s') →* V`. -/
@[expose] noncomputable def ContractionCover.psi {r : ℕ} {y : G}
    {S : Submodule (ZMod p) (Lspace p G r)} (cov : ContractionCover p r y S) :
    Multiplicative (ZMod (p ^ cov.M)) ×
      ((Fin (sI p G r - 1) → Multiplicative (ZMod (p ^ cov.M))) ×
       (Fin cov.s' → Multiplicative (ZMod (p ^ cov.M)))) →* G ⧸ commutator G :=
  letI := commutatorQuotientCommGroup G
  haveI : NeZero (p ^ cov.M) := ⟨pow_ne_zero cov.M (Fact.out : p.Prime).ne_zero⟩
  let yV := QuotientGroup.mk' (commutator G) y
  let f1 : Multiplicative (ZMod (p ^ cov.M)) →* G ⧸ commutator G :=
    zmodPowHom yV (cov.hV_exp yV)
  let fS : (Fin (sI p G r - 1) → Multiplicative (ZMod (p ^ cov.M))) →* G ⧸ commutator G :=
    MonoidHom.mk' (fun g => ∏ a, zmodPowHom (cov.eS a) (cov.hV_exp (cov.eS a)) (g a))
      fun g₁ g₂ => by simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib]
  let fK : (Fin cov.s' → Multiplicative (ZMod (p ^ cov.M))) →* G ⧸ commutator G :=
    MonoidHom.mk' (fun g => ∏ b, zmodPowHom (cov.σ b).1 (cov.hV_exp (cov.σ b).1) (g b))
      fun g₁ g₂ => by simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib]
  f1.comp (MonoidHom.fst _ _) *
    (fS.comp (MonoidHom.fst _ _) * fK.comp (MonoidHom.snd _ _)).comp (MonoidHom.snd _ _)

/-- Surjectivity of `cov.psi` via Burnside's basis theorem for the finite `p`-group `V`
(Lemma 2.1). -/
theorem ContractionCover.psi_surjective [Finite G] (hP : IsPGroup p G) {r : ℕ} {y : G}
    {S : Submodule (ZMod p) (Lspace p G r)} (cov : ContractionCover p r y S)
    (hS : IsCompl (ZMod p ∙ lspaceMk p r (QuotientGroup.mk' (commutator G) y)) S) :
    Function.Surjective cov.psi := by
  let := commutatorQuotientCommGroup G
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ cov.M) := ⟨pow_ne_zero cov.M hp.ne_zero⟩
  let V := G ⧸ commutator G
  let yV : V := QuotientGroup.mk' (commutator G) y
  have hV_pg : IsPGroup p V := hP.to_quotient (commutator G)
  -- First show `ModPVec.mk p` maps `cov.psi.range` onto `V1Space p G`.
  have hmod_surj : ∀ u : V1Space p G, ∃ w ∈ cov.psi.range, ModPVec.mk p w = u := by
    intro u
    have hL : v1ToLspace p G r u ∈ (ZMod p ∙ lspaceMk p r yV) ⊔ S := by
      rw [hS.sup_eq_top]; trivial
    obtain ⟨v1, hv1, v2, hv2, hv12⟩ := Submodule.mem_sup.mp hL
    obtain ⟨c0, hc0⟩ := Submodule.mem_span_singleton.mp hv1
    let cS : Fin (sI p G r - 1) → ZMod p := fun a => cov.bS.repr ⟨v2, hv2⟩ a
    let wL : V := cov.psi (ofAdd (c0.val : ZMod (p ^ cov.M)),
      (fun a => ofAdd ((cS a).val : ZMod (p ^ cov.M)), fun _ => 1))
    have hwL_mem : wL ∈ cov.psi.range := ⟨_, rfl⟩
    have hwL_L : v1ToLspace p G r (ModPVec.mk p wL) = v1ToLspace p G r u := by
      have hpow_val : ∀ c : ZMod p, ((c.val : ZMod (p ^ cov.M)).val) = c.val := fun c =>
        ZMod.val_natCast_of_lt (lt_of_lt_of_le c.val_lt
          (by have hM2 := cov.hM2
              calc p = p ^ 1 := (pow_one p).symm
                _ ≤ p ^ cov.M := Nat.pow_le_pow_right hp.pos (by omega)))
      have hmk_wL : ModPVec.mk p wL =
          c0 • ModPVec.mk p yV + ∑ a, cS a • ModPVec.mk p (cov.eS a) := by
        change ModPVec.mk p (yV ^ (c0.val : ZMod (p ^ cov.M)).val *
          ((∏ a, cov.eS a ^ ((cS a).val : ZMod (p ^ cov.M)).val) *
            ∏ b : Fin cov.s', (cov.σ b).1 ^ (0 : ZMod (p ^ cov.M)).val)) = _
        have htriv : (∏ b : Fin cov.s', (cov.σ b).1 ^ (0 : ZMod (p ^ cov.M)).val) = 1 :=
          Finset.prod_eq_one fun _ _ => by rw [ZMod.val_zero, pow_zero]
        rw [htriv, mul_one, ModPVec.mk_mul, ModPVec.mk_pow, hpow_val,
          ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
        congr 1
        have hprod : ∀ (s : Finset (Fin (sI p G r - 1))) (g : Fin (sI p G r - 1) → V),
            ModPVec.mk p (∏ a ∈ s, g a) = ∑ a ∈ s, ModPVec.mk p (g a) := fun s g => by
          classical
          induction s using Finset.induction_on with
          | empty => simp [ModPVec.mk_one]
          | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ModPVec.mk_mul, ih]
        rw [hprod]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [ModPVec.mk_pow, hpow_val, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
      rw [hmk_wL, map_add, map_smul, map_sum, v1ToLspace_mk, ← hv12, hc0]
      congr 1
      have hv2_sum : (⟨v2, hv2⟩ : S) = ∑ a, cS a • cov.bS a :=
        (cov.bS.sum_repr ⟨v2, hv2⟩).symm
      calc ∑ a, v1ToLspace p G r (cS a • ModPVec.mk p (cov.eS a))
          = ∑ a, cS a • (cov.bS a : Lspace p G r) :=
            Finset.sum_congr rfl fun a _ => by rw [map_smul, v1ToLspace_mk, cov.heS]
        _ = ((∑ a, cS a • cov.bS a : S) : Lspace p G r) := by simp
        _ = v2 := congrArg Subtype.val hv2_sum.symm
    have hdiff : u - ModPVec.mk p wL ∈ LinearMap.ker (v1ToLspace p G r) := by
      rw [LinearMap.mem_ker, map_sub, hwL_L, sub_self]
    rw [← cov.hσ_span] at hdiff
    -- Express `u - ModPVec.mk p wL` as a linear combination of `ModPVec.mk p (cov.σ b).1`.
    have hK_mem : ∀ z ∈ Submodule.span (ZMod p) (Set.range fun b : Fin cov.s' =>
        ModPVec.mk p (cov.σ b).1), ∃ w ∈ cov.psi.range, ModPVec.mk p w = z := fun z hz => by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨b, rfl⟩
        refine ⟨cov.psi (1, (fun _ => 1, fun j => if j = b then ofAdd 1 else 1)),
          ⟨_, rfl⟩, ?_⟩
        change ModPVec.mk p (yV ^ (0 : ZMod (p ^ cov.M)).val *
          ((∏ a, cov.eS a ^ (0 : ZMod (p ^ cov.M)).val) *
            ∏ j : Fin cov.s', (cov.σ j).1 ^ (toAdd (if j = b then ofAdd 1 else 1 :
              Multiplicative (ZMod (p ^ cov.M)))).val)) = _
        have h1 : (∏ a, cov.eS a ^ (0 : ZMod (p ^ cov.M)).val) = 1 :=
          Finset.prod_eq_one fun _ _ => by rw [ZMod.val_zero, pow_zero]
        have h2 : (∏ j : Fin cov.s', (cov.σ j).1 ^ (toAdd (if j = b then ofAdd 1 else 1 :
            Multiplicative (ZMod (p ^ cov.M)))).val) = (cov.σ b).1 := by
          rw [Finset.prod_eq_single b]
          · have h1v : (1 : ZMod (p ^ cov.M)).val = 1 :=
              ZMod.val_one'' (by
                have := hp.two_le; have := cov.hM2
                nlinarith [Nat.pow_le_pow_right hp.pos cov.hM2])
            simp [h1v]
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ b) h
        simp only [ZMod.val_zero, pow_zero, Finset.prod_const_one, one_mul, h2]
      · exact ⟨1, cov.psi.range.one_mem, ModPVec.mk_one p⟩
      · rintro _ _ _ _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, rfl⟩
        exact ⟨w₁ * w₂, cov.psi.range.mul_mem hw₁ hw₂, ModPVec.mk_mul p w₁ w₂⟩
      · rintro c _ _ ⟨w, hw, rfl⟩
        refine ⟨w ^ c.val, cov.psi.range.pow_mem hw c.val, ?_⟩
        rw [ModPVec.mk_pow, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
    obtain ⟨wK, hwK_mem, hwK_eq⟩ := hK_mem _ hdiff
    refine ⟨wL * wK, cov.psi.range.mul_mem hwL_mem hwK_mem, ?_⟩
    rw [ModPVec.mk_mul, hwK_eq, add_sub_cancel]
  -- Burnside's basis theorem: `cov.psi.range = ⊤`.
  have htop : cov.psi.range = ⊤ := by
    by_contra hne
    let Q := V ⧸ cov.psi.range
    have hQ_pg : IsPGroup p Q := hV_pg.to_quotient cov.psi.range
    have hQ_ne1 : Nat.card Q ≠ 1 := by
      intro h1
      apply hne
      have hsub : Subsingleton Q := (Nat.card_eq_one_iff_exists.mp h1).elim fun a ha =>
        ⟨fun x y => (ha x).trans (ha y).symm⟩
      rw [eq_top_iff]; intro v _
      exact (QuotientGroup.eq_one_iff v).mp (Subsingleton.elim _ _)
    have hp_dvd : p ∣ Nat.card Q := by
      rcases hQ_pg.card_eq_or_dvd with h1 | h2
      · exact absurd h1 hQ_ne1
      · exact h2
    obtain ⟨q₀, hq₀⟩ := exists_prime_orderOf_dvd_card' p hp_dvd
    have hcard_mod : 1 < Nat.card (ModPVec p Q) := by
      rw [ModPVec.card_eq_card_ker p Q]
      have hqp : q₀ ^ p = 1 :=
        (congrArg (fun k : ℕ => q₀ ^ k) hq₀.symm).trans (pow_orderOf_eq_one q₀)
      have hmem : q₀ ∈ (powMonoidHom p : Q →* Q).ker :=
        MonoidHom.mem_ker.mpr (by rw [powMonoidHom_apply]; exact hqp)
      have hq₀_ne1 : q₀ ≠ 1 := fun h => hp.ne_one (by rw [← hq₀, h, orderOf_one])
      have : Fintype (powMonoidHom p : Q →* Q).ker := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card_iff.mpr
        ⟨⟨q₀, hmem⟩, 1, fun h => hq₀_ne1 (congrArg Subtype.val h)⟩
    obtain ⟨x, hx⟩ : ∃ x : ModPVec p Q, x ≠ 0 := by
      by_contra hall; push Not at hall
      have h1 : Nat.card (ModPVec p Q) = 1 :=
        Nat.card_eq_one_iff_exists.mpr ⟨0, fun a => hall a⟩
      omega
    obtain ⟨q, rfl⟩ := ModPVec.mk_surjective p (M := Q) x
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective cov.psi.range q
    obtain ⟨w, hw, hvw⟩ := hmod_surj (ModPVec.mk p v)
    have h0 : ModPVec.mk p (v * w⁻¹) = 0 := by
      rw [ModPVec.mk_mul, ModPVec.mk_inv, hvw, add_neg_cancel]
    obtain ⟨z, hz⟩ := (ModPVec.mk_eq_zero_iff p (v * w⁻¹)).mp h0
    apply hx
    refine (ModPVec.mk_eq_zero_iff p _).mpr ⟨QuotientGroup.mk' cov.psi.range z, ?_⟩
    have hw1 : QuotientGroup.mk' cov.psi.range w = 1 := (QuotientGroup.eq_one_iff w).mpr hw
    rw [← map_pow, hz, map_mul, map_inv, hw1, inv_one, mul_one]
  intro v
  have : v ∈ cov.psi.range := by rw [htop]; trivial
  exact this

/-- Construct a `ContractionCover` from ANY basis `bS` of a complement `S` of `ZMod p ∙ ȳ`
(Lemma 2.1). -/
theorem exists_contractionCover_of_basis [Finite G] (hP : IsPGroup p G) {r : ℕ} (hr : 1 ≤ r)
    {y : G} (hy : lspaceMk p r (QuotientGroup.mk' (commutator G) y) ≠ 0)
    (S : Submodule (ZMod p) (Lspace p G r))
    (bS : Module.Basis (Fin (sI p G r - 1)) (ZMod p) S) :
    Nonempty (ContractionCover p r y S) ∧
    ∃ cov : ContractionCover p r y S, cov.bS = bS := by
  let := commutatorQuotientCommGroup G
  have hp : p.Prime := Fact.out
  let V := G ⧸ commutator G
  have hV_pg : IsPGroup p V := hP.to_quotient (commutator G)
  obtain ⟨_, M, _, hM_exp⟩ := exists_orderOf_eq_exponent_pgroup hV_pg
  have hV_exp : ∀ v : V, v ^ (p ^ M) = 1 := fun v => by
    rw [← hM_exp]; exact Monoid.pow_exponent_eq_one v
  have hrM : r + 1 ≤ M := by
    by_contra hlt; push Not at hlt
    have hle : M ≤ r := by omega
    have hy_tors : QuotientGroup.mk' (commutator G) y ∈ torsV p G r := by
      rw [torsV, MonoidHom.mem_ker, powMonoidHom_apply]
      have hdvd : p ^ M ∣ p ^ r := Nat.pow_dvd_pow p hle
      obtain ⟨k, hk⟩ := hdvd
      rw [hk, pow_mul, hV_exp, one_pow]
    apply hy
    have hq1 : QuotientGroup.mk' (torsV p G r) (QuotientGroup.mk' (commutator G) y) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hy_tors
    change ModPVec.mk p (QuotientGroup.mk' (torsV p G r) (QuotientGroup.mk' (commutator G) y)) = 0
    rw [hq1, ModPVec.mk_one]
  have hM2 : 2 ≤ M := by omega
  choose eS heS using fun a => lspaceMk_surjective p (G := G) r (bS a : Lspace p G r)
  let KL := LinearMap.ker (v1ToLspace p G r)
  let bK := Module.finBasis (ZMod p) KL
  have hKL_lift : ∀ u : KL, ∃ t : torsV p G r, ModPVec.mk p t.1 = u.1 := fun u => by
    obtain ⟨v, hv⟩ := ModPVec.mk_surjective p (M := V) u.1
    have h0 : lspaceMk p r v = 0 := by
      rw [← v1ToLspace_mk, hv]; exact LinearMap.mem_ker.mp u.2
    obtain ⟨q, hq⟩ := (ModPVec.mk_eq_zero_iff p (QuotientGroup.mk' (torsV p G r) v)).mp h0
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (torsV p G r) q
    have ht : v * (w ^ p)⁻¹ ∈ torsV p G r := by
      refine (QuotientGroup.eq_one_iff _).mp ?_
      change QuotientGroup.mk' (torsV p G r) (v * (w ^ p)⁻¹) = 1
      rw [map_mul, map_inv, map_pow, hq, mul_inv_cancel]
    refine ⟨⟨v * (w ^ p)⁻¹, ht⟩, ?_⟩
    rw [ModPVec.mk_mul, ModPVec.mk_inv,
      (ModPVec.mk_eq_zero_iff p (w ^ p)).mpr ⟨w, rfl⟩, neg_zero, add_zero, hv]
  choose σ hσ using fun b => hKL_lift (bK b)
  have hσ_span : Submodule.span (ZMod p) (Set.range fun b => ModPVec.mk p (σ b).1) = KL := by
    have hset : Set.range (fun b => ModPVec.mk p (σ b).1) =
        Set.range (fun b => (bK b : V1Space p G)) := by
      ext x; simp [hσ]
    rw [hset]
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨b, rfl⟩; exact (bK b).2
    · intro x hx
      have hsum : (⟨x, hx⟩ : KL) = ∑ b, bK.repr ⟨x, hx⟩ b • bK b :=
        (bK.sum_repr ⟨x, hx⟩).symm
      have hx_eq : x = ∑ b, bK.repr ⟨x, hx⟩ b • (bK b : V1Space p G) := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val hsum
      rw [hx_eq]
      exact Submodule.sum_mem _ fun b _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  let cov : ContractionCover p r y S :=
    { M := M, hM2 := hM2, hrM := hrM, hV_exp := hV_exp,
      bS := bS, eS := eS, heS := heS, s' := Module.finrank (ZMod p) KL,
      σ := σ, hσ_span := hσ_span }
  exact ⟨⟨cov⟩, cov, rfl⟩

/-- The non-`y` box coordinate domain `ℬ` for a `ContractionCover`. -/
abbrev BoxDomain {r : ℕ} {y : G} {S : Submodule (ZMod p) (Lspace p G r)}
    (cov : ContractionCover p r y S) (mW : ℕ) (hm : 0 < mW) : Type _ :=
  OmegaSub p G r ×
    ({i : Fin mW // i ≠ ⟨0, hm⟩} →
      (Fin (sI p G r - 1) → Multiplicative (ZMod (p ^ cov.M))) ×
      (Fin cov.s' → Multiplicative (ZMod (p ^ cov.M))))

/-- The `y`-row tuple type `(λ₁(i))_{i ≠ 0}`. -/
abbrev YRow {r : ℕ} {y : G} {S : Submodule (ZMod p) (Lspace p G r)}
    (cov : ContractionCover p r y S) (mW : ℕ) (hm : 0 < mW) : Type _ :=
  {i : Fin mW // i ≠ ⟨0, hm⟩} → Multiplicative (ZMod (p ^ cov.M))

/-- Evaluate the `V`-tuple at `(λ₁, b)`. -/
@[expose] noncomputable def boxToV {r : ℕ} {y : G} {S : Submodule (ZMod p) (Lspace p G r)}
    (cov : ContractionCover p r y S) {mW : ℕ} (hm : 0 < mW)
    (lam1 : YRow cov mW hm) (b : BoxDomain cov mW hm) :
    {i : Fin mW // i ≠ ⟨0, hm⟩} → G ⧸ commutator G :=
  fun i => cov.psi (lam1 i, b.2 i)

/-- Evaluate `w_F` on a box `ℬ(λ₁)`. -/
@[expose] noncomputable def evalBox (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} (hq : 2 * q ≤ mW) (hq_pos : 0 < q) (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ)
    {y : G} {S : Submodule (ZMod p) (Lspace p G r)} (cov : ContractionCover p r y S)
    (lam1 : YRow cov mW (by omega)) (b : BoxDomain cov mW (by omega)) :
    ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) (QuotientGroup.mk' (commutator G) y) :=
  sliceValueContrF h3 eD hr hq hq_pos W hpr1_n f (QuotientGroup.mk' (commutator G) y)
    b.1 (boxToV cov (by omega) lam1 b)

/-- **Common zero at the origin (Lemma 2.2(3)):** for EVERY `y`-row `λ₁`,
`evalBox λ₁ 1 = 1`! -/
theorem evalBox_one (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} (hq : 2 * q ≤ mW) (hq_pos : 0 < q) (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i)
    {y : G} {S : Submodule (ZMod p) (Lspace p G r)} (cov : ContractionCover p r y S)
    (lam1 : YRow cov mW (by omega)) :
    evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 1 = 1 := by
  let := commutatorQuotientCommGroup G
  let := commutatorQuotientCommGroup (HSub p G r)
  let := ESubCommGroup p h3 r
  let := thirdLayerCommGroup h3
  let yV := QuotientGroup.mk' (commutator G) y
  unfold evalBox
  change sliceValueContrF h3 eD hr hq hq_pos W hpr1_n f yV (hSubToOmega p G r 1) _ = 1
  rw [sliceValueContrF_mk h3 eD hr hq hq_pos W hpr1_n f hdiv yV 1]
  suffices hE1 : sliceValueHabE h3 eD hr hq W hpr1_n f (habMk p r 1)
      (withFirst (by omega) yV (boxToV cov (by omega) lam1 1)) = 1 by
    rw [hE1, map_one]
  have hpow : ∀ i : Fin mW, ∃ k : ℕ,
      withFirst (by omega) yV (boxToV cov (by omega) lam1 1) i = yV ^ k := by
    intro i
    unfold withFirst
    split_ifs with hi
    · exact ⟨1, (pow_one yV).symm⟩
    · refine ⟨(toAdd (lam1 ⟨i, hi⟩)).val, ?_⟩
      change cov.psi (lam1 ⟨i, hi⟩, (1, 1)) = yV ^ (toAdd (lam1 ⟨i, hi⟩)).val
      unfold ContractionCover.psi
      simp [zmodPowHom, toAdd_one, ZMod.val_zero, pow_zero, yV]
  unfold sliceValueHabE slicePoly
  rw [map_one (habMk p r), map_one (powNHomHab h3 eD hr hpr1_n),
    map_one (linPart (bracketHabE h3 eD hr) W.b), MonoidHom.one_apply, mul_one, one_mul]
  have hP1 : pairPart hq (pairPowE p h3 eD hr) f
      (withFirst (by omega) yV (boxToV cov (by omega) lam1 1))
      (withFirst (by omega) yV (boxToV cov (by omega) lam1 1)) = 1 := by
    change ∏ k : Fin q, pairPowE p h3 eD hr _ _ ^ f k = 1
    refine Finset.prod_eq_one fun k _ => ?_
    obtain ⟨k₁, hk₁⟩ := hpow ⟨2 * k.val, by omega⟩
    obtain ⟨k₂, hk₂⟩ := hpow ⟨2 * k.val + 1, by omega⟩
    rw [hk₁, hk₂, map_pow (pairPowE p h3 eD hr), MonoidHom.pow_apply, map_pow,
      pairPowE_self h3 eD hr yV, one_pow, one_pow, one_zpow]
  have hT1 : cubicTailDInE p h3 r (fun a b c => W.c (a.succ, b.succ, c.succ))
      (withFirst (by omega) yV (boxToV cov (by omega) lam1 1))
      (withFirst (by omega) yV (boxToV cov (by omega) lam1 1))
      (withFirst (by omega) yV (boxToV cov (by omega) lam1 1)) = 1 := by
    apply (DInE_equiv_thirdLayer p h3 r).injective
    rw [map_one]
    change ∏ a : Fin mW, ∏ b : Fin mW, ∏ c : Fin mW,
      tripleV h3 _ _ _ ^ W.c (a.succ, b.succ, c.succ) = 1
    refine Finset.prod_eq_one fun a _ =>
      Finset.prod_eq_one fun b _ => Finset.prod_eq_one fun c _ => ?_
    obtain ⟨ka, hka⟩ := hpow a
    obtain ⟨kb, hkb⟩ := hpow b
    obtain ⟨kc, hkc⟩ := hpow c
    rw [hka, hkb, hkc, map_pow (tripleV h3) yV ka, MonoidHom.pow_apply, MonoidHom.pow_apply,
      map_pow (tripleV h3 yV) yV kb, MonoidHom.pow_apply, map_pow (tripleV h3 yV yV) yV kc]
    have hyyy : tripleV h3 yV yV yV = 1 :=
      Subtype.ext (by change (tripleOf y y y : G) = 1; rw [tripleOf_self]; rfl)
    rw [hyyy, one_pow, one_pow, one_pow, one_zpow]
  rw [hP1, hT1, Subgroup.coe_one, mul_one]

/-- **Box averaging (Lemma 2.2(1)):** a uniform bound across all `y`-row boxes `ℬ(λ₁)` yields
the exact fixed-`y` fibre bound on `H × G ^ mW`! -/
theorem card_HSub_fixedY_of_forall_box [Finite G] (hP : IsPGroup p G)
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} {hq : 2 * q ≤ mW} {diag : Fin q → ℤ}
    {W : WordForm mW}
    (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n)
    {f : Fin q → ℤ} (hf : ∀ k, diag k = ((p ^ r : ℕ) : ℤ) * f k)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i)
    {y : G} {S : Submodule (ZMod p) (Lspace p G r)}
    (hS : IsCompl (ZMod p ∙ lspaceMk p r (QuotientGroup.mk' (commutator G) y)) S)
    (cov : ContractionCover p r y S) (A_num B_den : ℕ)
    (hbox : ∀ lam1 : YRow cov mW (by omega),
      A_num * Nat.card (BoxDomain cov mW (by omega)) ≤
        B_den * Nat.card (ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩)
            (QuotientGroup.mk' (commutator G) y)) *
          Nat.card {b : BoxDomain cov mW (by omega) //
            evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1}) :
    A_num * p ^ (mI p h3 r + sI p G r) * Nat.card G ^ (mW - 1) ≤
      B_den * Nat.card {z : HSub p G r × (Fin mW → G) //
        z.2 ⟨0, by omega⟩ = y ∧ W.eval h3 (z.1 : G) z.2 = 1} := by
  classical
  let := commutatorQuotientCommGroup G
  have := Fintype.ofFinite G
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ cov.M) := ⟨pow_ne_zero cov.M hp.ne_zero⟩
  refine card_HSub_fixedY_of_wF h3 eD hr hP hsmith hq_pos hpr1_n hf hdiv y A_num B_den ?_
  let hm : 0 < mW := by omega
  let I := {i : Fin mW // i ≠ ⟨0, hm⟩}
  let V := G ⧸ commutator G
  let F := ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) (QuotientGroup.mk' (commutator G) y)
  let Φ : YRow cov mW hm × BoxDomain cov mW hm →* OmegaSub p G r × (I → V) :=
    MonoidHom.mk' (fun p => (p.2.1, boxToV cov hm p.1 p.2)) fun p₁ p₂ =>
      Prod.ext rfl (funext fun i => by
        change cov.psi ((p₁.1 * p₂.1) i, (p₁.2.2 * p₂.2.2) i) =
          cov.psi (p₁.1 i, p₁.2.2 i) * cov.psi (p₂.1 i, p₂.2.2 i)
        rw [← map_mul]; rfl)
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨ω, v⟩
    choose u hu using fun i : I => cov.psi_surjective hP hS (v i)
    refine ⟨(fun i => (u i).1, (ω, fun i => (u i).2)), Prod.ext rfl (funext fun i => hu i)⟩
  have hsum : A_num * Nat.card (YRow cov mW hm × BoxDomain cov mW hm) ≤
      B_den * Nat.card F * Nat.card {z : YRow cov mW hm × BoxDomain cov mW hm //
        evalBox h3 eD hr hq hq_pos W hpr1_n f cov z.1 z.2 = 1} := by
    have := Fintype.ofFinite (YRow cov mW hm)
    have := Fintype.ofFinite (BoxDomain cov mW hm)
    rw [Nat.card_prod, ← mul_assoc, mul_comm A_num, mul_assoc]
    have hcard_sig : Nat.card {z : YRow cov mW hm × BoxDomain cov mW hm //
        evalBox h3 eD hr hq hq_pos W hpr1_n f cov z.1 z.2 = 1} =
        ∑ lam1 : YRow cov mW hm, Nat.card {b : BoxDomain cov mW hm //
          evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1} := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
        Fintype.sum_prod_type]
    rw [hcard_sig, Finset.mul_sum, Nat.card_eq_fintype_card, ← Finset.card_univ, ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum Finset.univ _ _ fun lam1 _ => hbox lam1
  have hpull := card_pullback_mul Φ hΦ_surj
    (fun z => sliceValueContrF h3 eD hr hq hq_pos W hpr1_n f
      (QuotientGroup.mk' (commutator G) y) z.1 z.2 = 1)
  have hpos : 0 < Nat.card (YRow cov mW hm × BoxDomain cov mW hm) := Nat.card_pos
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc Nat.card (YRow cov mW hm × BoxDomain cov mW hm) *
          (A_num * Nat.card (OmegaSub p G r × (I → V)))
      = (A_num * Nat.card (YRow cov mW hm × BoxDomain cov mW hm)) *
          Nat.card (OmegaSub p G r × (I → V)) := by ring
    _ ≤ (B_den * Nat.card F * Nat.card {z : YRow cov mW hm × BoxDomain cov mW hm //
          evalBox h3 eD hr hq hq_pos W hpr1_n f cov z.1 z.2 = 1}) *
          Nat.card (OmegaSub p G r × (I → V)) := Nat.mul_le_mul_right _ hsum
    _ = B_den * Nat.card F * (Nat.card (OmegaSub p G r × (I → V)) *
          Nat.card {z : YRow cov mW hm × BoxDomain cov mW hm //
            sliceValueContrF h3 eD hr hq hq_pos W hpr1_n f
              (QuotientGroup.mk' (commutator G) y) (Φ z).1 (Φ z).2 = 1}) := by
        have hsub : Nat.card {z : YRow cov mW hm × BoxDomain cov mW hm //
              evalBox h3 eD hr hq hq_pos W hpr1_n f cov z.1 z.2 = 1} =
            Nat.card {z : YRow cov mW hm × BoxDomain cov mW hm //
              sliceValueContrF h3 eD hr hq hq_pos W hpr1_n f
                (QuotientGroup.mk' (commutator G) y) (Φ z).1 (Φ z).2 = 1} :=
          Nat.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)
        rw [hsub]; ring
    _ = B_den * Nat.card F * (Nat.card (YRow cov mW hm × BoxDomain cov mW hm) *
          Nat.card {z : OmegaSub p G r × (I → V) //
            sliceValueContrF h3 eD hr hq hq_pos W hpr1_n f
              (QuotientGroup.mk' (commutator G) y) z.1 z.2 = 1}) := by rw [hpull]
    _ = _ := by ring

/-- The `S`-component in `Lspace` of slot `i ≠ 0` of a box point `b`, basis-independent! -/
@[expose] noncomputable def boxSlotS {r : ℕ} {y : G} {S : Submodule (ZMod p) (Lspace p G r)}
    (cov : ContractionCover p r y S) {mW : ℕ} (hm : 0 < mW)
    (b : BoxDomain cov mW hm) (i : {i : Fin mW // i ≠ ⟨0, hm⟩}) : Lspace p G r :=
  ∑ a : Fin (sI p G r - 1),
    (ZMod.castHom (dvd_pow_self p (by have := cov.hM2; omega)) (ZMod p) (toAdd ((b.2 i).1 a))) •
      (cov.bS a : Lspace p G r)

theorem boxSlotS_mem {r : ℕ} {y : G} {S : Submodule (ZMod p) (Lspace p G r)}
    (cov : ContractionCover p r y S) {mW : ℕ} (hm : 0 < mW)
    (b : BoxDomain cov mW hm) (i : {i : Fin mW // i ≠ ⟨0, hm⟩}) :
    boxSlotS cov hm b i ∈ S :=
  Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (cov.bS a).2

private theorem modPVec_mk_finset_prod {p : ℕ} {M ι : Type*} [CommGroup M] (s : Finset ι)
    (g : ι → M) : ModPVec.mk p (∏ j ∈ s, g j) = ∑ j ∈ s, ModPVec.mk p (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ModPVec.mk_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ModPVec.mk_mul, ih]

private theorem lspaceMk_finset_prod {p : ℕ} {G ι : Type*} [Group G] (r : ℕ) (s : Finset ι)
    (g : ι → G ⧸ commutator G) :
    letI := commutatorQuotientCommGroup G
    lspaceMk p r (∏ j ∈ s, g j) = ∑ j ∈ s, lspaceMk p r (g j) := by
  classical
  let := commutatorQuotientCommGroup G
  induction s using Finset.induction_on with
  | empty =>
    change ModPVec.mk p (QuotientGroup.mk' (torsV p G r) (1 : G ⧸ commutator G)) = 0
    rw [map_one, ModPVec.mk_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ← ih]
    change ModPVec.mk p (QuotientGroup.mk' (torsV p G r) (_ * _)) = _
    rw [map_mul, ModPVec.mk_mul]; rfl

theorem lspaceMk_boxToV {r : ℕ} {y : G} {S : Submodule (ZMod p) (Lspace p G r)}
    (cov : ContractionCover p r y S) {mW : ℕ} (hm : 0 < mW)
    (lam1 : YRow cov mW hm) (b : BoxDomain cov mW hm) (i : {i : Fin mW // i ≠ ⟨0, hm⟩}) :
    lspaceMk p r (boxToV cov hm lam1 b i) =
      (ZMod.castHom (dvd_pow_self p (by have := cov.hM2; omega)) (ZMod p) (toAdd (lam1 i))) •
        lspaceMk p r (QuotientGroup.mk' (commutator G) y) + boxSlotS cov hm b i := by
  let := commutatorQuotientCommGroup G
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ cov.M) := ⟨pow_ne_zero cov.M hp.ne_zero⟩
  have hcast : ∀ z : ZMod (p ^ cov.M), (z.val : ZMod p) =
      ZMod.castHom (dvd_pow_self p (by have := cov.hM2; omega)) (ZMod p) z := fun z => by
    conv_rhs => rw [← ZMod.natCast_zmod_val z, map_natCast]
  have hmk_pow : ∀ (v : G ⧸ commutator G) (n : ℕ),
      lspaceMk p r (v ^ n) = (n : ZMod p) • lspaceMk p r v := by
    intro v n
    change ModPVec.mk p (QuotientGroup.mk' (torsV p G r) (v ^ n)) = _
    rw [map_pow, ModPVec.mk_pow, ← Nat.cast_smul_eq_nsmul (ZMod p)]; rfl
  have hmk_σ : ∀ c : Fin cov.s', lspaceMk p r (cov.σ c).1 = 0 := fun c => by
    have hq1 : QuotientGroup.mk' (torsV p G r) (cov.σ c).1 = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (cov.σ c).2
    change ModPVec.mk p (QuotientGroup.mk' (torsV p G r) (cov.σ c).1) = 0
    rw [hq1, ModPVec.mk_one]
  change lspaceMk p r (QuotientGroup.mk' (commutator G) y ^ (toAdd (lam1 i)).val *
    ((∏ a, cov.eS a ^ (toAdd ((b.2 i).1 a)).val) *
      ∏ c, (cov.σ c).1 ^ (toAdd ((b.2 i).2 c)).val)) = _
  have hmul : ∀ u v : G ⧸ commutator G,
      lspaceMk p r (u * v) = lspaceMk p r u + lspaceMk p r v := by
    intro u v
    change ModPVec.mk p (QuotientGroup.mk' (torsV p G r) (u * v)) = _
    rw [map_mul, ModPVec.mk_mul]; rfl
  rw [hmul, hmul, hmk_pow, hcast,
    lspaceMk_finset_prod r Finset.univ, lspaceMk_finset_prod r Finset.univ]
  have h0 : (∑ c : Fin cov.s', lspaceMk p r ((cov.σ c).1 ^ (toAdd ((b.2 i).2 c)).val)) = 0 :=
    Finset.sum_eq_zero fun c _ => by rw [hmk_pow, hmk_σ, smul_zero]
  rw [h0, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hmk_pow, hcast, cov.heS]

/-- Changing the basis `bS` of `S` in a `ContractionCover` via a lifted matrix in `GL(ZMod (p^M))`
produces a new `ContractionCover` with the same `M, s', σ` and an exact bijection on `BoxDomain`
preserving `boxToV` (hence `evalBox` for EVERY fixed `y`-row `lam1`) and `boxSlotS`! -/
theorem exists_box_base_change {r : ℕ} {y : G} {S : Submodule (ZMod p) (Lspace p G r)}
    (cov : ContractionCover p r y S) (bS' : Module.Basis (Fin (sI p G r - 1)) (ZMod p) S) :
    ∃ (eS' : Fin (sI p G r - 1) → G ⧸ commutator G)
      (heS' : ∀ a, lspaceMk p r (eS' a) = (bS' a : Lspace p G r)),
      let cov' : ContractionCover p r y S :=
        { M := cov.M, hM2 := cov.hM2, hrM := cov.hrM, hV_exp := cov.hV_exp,
          bS := bS', eS := eS', heS := heS', s' := cov.s', σ := cov.σ, hσ_span := cov.hσ_span }
      ∃ e_box : ∀ {mW : ℕ} (hm : 0 < mW), BoxDomain cov mW hm ≃ BoxDomain cov' mW hm,
        (∀ {mW : ℕ} (hm : 0 < mW) (b : BoxDomain cov mW hm), (e_box hm b).1 = b.1) ∧
        (∀ {mW : ℕ} (hm : 0 < mW) (lam1 : YRow cov mW hm) (b : BoxDomain cov mW hm),
          boxToV cov' hm lam1 (e_box hm b) = boxToV cov hm lam1 b) ∧
        (∀ {mW : ℕ} (hm : 0 < mW) (b : BoxDomain cov mW hm)
          (i : {i : Fin mW // i ≠ ⟨0, hm⟩}),
          boxSlotS cov' hm (e_box hm b) i = boxSlotS cov hm b i) := by
  classical
  let := commutatorQuotientCommGroup G
  have hp : p.Prime := Fact.out
  let n := sI p G r - 1
  have : NeZero (p ^ cov.M) := ⟨pow_ne_zero cov.M hp.ne_zero⟩
  let Ap : Matrix (Fin n) (Fin n) (ZMod p) := fun a j => cov.bS.repr (bS' j) a
  let Bp : Matrix (Fin n) (Fin n) (ZMod p) := fun j a => bS'.repr (cov.bS a) j
  have hAB : Ap * Bp = 1 := by
    ext a₁ a₂
    change (∑ j : Fin n, Ap a₁ j * Bp j a₂) = if a₁ = a₂ then 1 else 0
    have h1 : cov.bS a₂ = ∑ j : Fin n, bS'.repr (cov.bS a₂) j • bS' j :=
      (bS'.sum_repr (cov.bS a₂)).symm
    have h2 := congrArg (fun v => cov.bS.repr v a₁) h1
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, cov.bS.repr_self, Finsupp.single_apply] at h2
    have hite : (if a₁ = a₂ then (1 : ZMod p) else 0) = if a₂ = a₁ then 1 else 0 := by
      by_cases h : a₁ = a₂
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hite, h2]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hdet_ne : Ap.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hAB
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  let A : Matrix (Fin n) (Fin n) (ZMod (p ^ cov.M)) := fun a j => ((Ap a j).val : ZMod (p ^ cov.M))
  let proj : ZMod (p ^ cov.M) →+* ZMod p :=
    ZMod.castHom (dvd_pow_self p (by have := cov.hM2; omega)) (ZMod p)
  have hproj_A : proj.mapMatrix A = Ap := by
    ext a j
    change proj ((Ap a j).val : ZMod (p ^ cov.M)) = Ap a j
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hdet_unit : IsUnit A.det := by
    refine isUnit_of_cast_zmod_ne_zero (by have := cov.hM2; omega) A.det ?_
    change proj A.det ≠ 0
    rw [RingHom.map_det proj A, hproj_A]
    exact hdet_ne
  let Ainv : Matrix (Fin n) (Fin n) (ZMod (p ^ cov.M)) := A⁻¹
  have hAAinv : A * Ainv = 1 := Matrix.mul_nonsing_inv A hdet_unit
  have hAinvA : Ainv * A = 1 := Matrix.nonsing_inv_mul A hdet_unit
  let eS' : Fin n → G ⧸ commutator G := fun j => ∏ a : Fin n, cov.eS a ^ (A a j).val
  have heS' : ∀ j : Fin n, lspaceMk p r (eS' j) = (bS' j : Lspace p G r) := by
    intro j
    have hmk_prod : ∀ (s : Finset (Fin n)) (g : Fin n → G ⧸ commutator G),
        lspaceMk p r (∏ a ∈ s, g a) = ∑ a ∈ s, lspaceMk p r (g a) := fun s g => by
      induction s using Finset.induction_on with
      | empty =>
        change ModPVec.mk p (QuotientGroup.mk' (torsV p G r) (1 : G ⧸ commutator G)) = 0
        rw [map_one, ModPVec.mk_one]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ← ih]
        change ModPVec.mk p (QuotientGroup.mk' (torsV p G r) (_ * _)) = _
        rw [map_mul, ModPVec.mk_mul]; rfl
    have hmk_pow : ∀ (v : G ⧸ commutator G) (k : ℕ),
        lspaceMk p r (v ^ k) = (k : ZMod p) • lspaceMk p r v := fun v k => by
      change ModPVec.mk p (QuotientGroup.mk' (torsV p G r) (v ^ k)) = _
      rw [map_pow, ModPVec.mk_pow, ← Nat.cast_smul_eq_nsmul (ZMod p)]; rfl
    have hval_p : ∀ a : Fin n, ((A a j).val : ZMod p) = Ap a j := fun a => by
      have h1 : proj (A a j) = Ap a j := congrFun (congrFun hproj_A a) j
      rw [← h1]
      conv_rhs => rw [← ZMod.natCast_zmod_val (A a j), map_natCast]
    rw [show eS' j = ∏ a : Fin n, cov.eS a ^ (A a j).val from rfl, hmk_prod Finset.univ]
    have hsum : (bS' j : S) = ∑ a : Fin n, Ap a j • cov.bS a := (cov.bS.sum_repr (bS' j)).symm
    calc ∑ a : Fin n, lspaceMk p r (cov.eS a ^ (A a j).val)
        = ∑ a : Fin n, Ap a j • (cov.bS a : Lspace p G r) :=
          Finset.sum_congr rfl fun a _ => by rw [hmk_pow, hval_p, cov.heS]
      _ = ((∑ a : Fin n, Ap a j • cov.bS a : S) : Lspace p G r) := by simp
      _ = (bS' j : Lspace p G r) := congrArg Subtype.val hsum.symm
  let cov' : ContractionCover p r y S :=
    { M := cov.M, hM2 := cov.hM2, hrM := cov.hrM, hV_exp := cov.hV_exp,
      bS := bS', eS := eS', heS := heS', s' := cov.s', σ := cov.σ, hσ_span := cov.hσ_span }
  let eVec : (Fin n → Multiplicative (ZMod (p ^ cov.M))) ≃
      (Fin n → Multiplicative (ZMod (p ^ cov.M))) :=
    { toFun := fun v j => ofAdd ((Ainv.mulVec (fun a => toAdd (v a))) j)
      invFun := fun w a => ofAdd ((A.mulVec (fun j => toAdd (w j))) a)
      left_inv := fun v => funext fun a => by
        apply toAdd.injective
        change (A.mulVec (Ainv.mulVec (fun a' => toAdd (v a')))) a = toAdd (v a)
        rw [Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec]
      right_inv := fun w => funext fun j => by
        apply toAdd.injective
        change (Ainv.mulVec (A.mulVec (fun j' => toAdd (w j')))) j = toAdd (w j)
        rw [Matrix.mulVec_mulVec, hAinvA, Matrix.one_mulVec] }
  have hprod_eq : ∀ v : Fin n → Multiplicative (ZMod (p ^ cov.M)),
      (∏ j : Fin n, eS' j ^ (toAdd (eVec v j)).val) =
        ∏ a : Fin n, cov.eS a ^ (toAdd (v a)).val := by
    intro v
    have hprod_in : ∀ j : Fin n, eS' j ^ (toAdd (eVec v j)).val =
        ∏ a : Fin n, zmodPowHom (cov.eS a) (cov.hV_exp (cov.eS a))
          (ofAdd (A a j * toAdd (eVec v j))) := fun j => by
      change (∏ a : Fin n, cov.eS a ^ (A a j).val) ^ (toAdd (eVec v j)).val = _
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [← pow_mul]
      have h1 : zmodPowHom (cov.eS a) (cov.hV_exp (cov.eS a)) (ofAdd (A a j * toAdd (eVec v j))) =
          cov.eS a ^ (A a j * toAdd (eVec v j)).val := rfl
      rw [h1]
      have hmod := Nat.div_add_mod ((A a j).val * (toAdd (eVec v j)).val) (p ^ cov.M)
      rw [ZMod.val_mul]
      conv_lhs => rw [← hmod, pow_add, pow_mul, cov.hV_exp, one_pow, one_mul]
    simp_rw [hprod_in]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← map_prod, ← ofAdd_sum]
    have hsum : (∑ j : Fin n, A a j * toAdd (eVec v j)) = toAdd (v a) := by
      change (A.mulVec (Ainv.mulVec (fun a' => toAdd (v a')))) a = toAdd (v a)
      rw [Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec]
    rw [hsum]; rfl
  refine ⟨eS', heS', fun {mW} hm =>
    { toFun := fun b => (b.1, fun i => (eVec (b.2 i).1, (b.2 i).2))
      invFun := fun b => (b.1, fun i => (eVec.symm (b.2 i).1, (b.2 i).2))
      left_inv := fun b => Prod.ext rfl (funext fun i => Prod.ext (eVec.symm_apply_apply _) rfl)
      right_inv := fun b => Prod.ext rfl (funext fun i => Prod.ext (eVec.apply_symm_apply _) rfl) },
    fun _ _ => rfl, ?_, ?_⟩
  · intro mW hm lam1 b
    funext i
    change QuotientGroup.mk' (commutator G) y ^ (toAdd (lam1 i)).val *
      ((∏ j, eS' j ^ (toAdd (eVec (b.2 i).1 j)).val) *
        ∏ c, (cov.σ c).1 ^ (toAdd ((b.2 i).2 c)).val) =
      QuotientGroup.mk' (commutator G) y ^ (toAdd (lam1 i)).val *
      ((∏ a, cov.eS a ^ (toAdd ((b.2 i).1 a)).val) *
        ∏ c, (cov.σ c).1 ^ (toAdd ((b.2 i).2 c)).val)
    rw [hprod_eq]
  · intro mW hm b i
    have h1 := lspaceMk_boxToV cov' hm (fun _ => 1)
      (b.1, fun j => (eVec (b.2 j).1, (b.2 j).2)) i
    have h2 := lspaceMk_boxToV cov hm (fun _ => 1) b i
    have hVeq : boxToV cov' hm (fun _ => 1) (b.1, fun j => (eVec (b.2 j).1, (b.2 j).2)) i =
        boxToV cov hm (fun _ => 1) b i := by
      let oneM : Multiplicative (ZMod (p ^ cov.M)) := 1
      change QuotientGroup.mk' (commutator G) y ^ (toAdd oneM).val *
        ((∏ j, eS' j ^ (toAdd (eVec (b.2 i).1 j)).val) *
          ∏ c, (cov.σ c).1 ^ (toAdd ((b.2 i).2 c)).val) = _
      rw [hprod_eq]; rfl
    rw [hVeq, h2] at h1
    simpa using h1.symm

end FreeCover

/-! ### 7. Mod-`p` box coordinates, polynomial degrees, and elementary bound (2.3, 3.1–3.2) -/

section ElementaryBound

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

private theorem projectionOnto_add_symm {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {A B : Submodule K M} (h : IsCompl A B) (x : M) :
    (Submodule.projectionOnto A B h x : M) + (Submodule.projectionOnto B A h.symm x : M) = x := by
  have hx : x ∈ A ⊔ B := by rw [h.sup_eq_top]; trivial
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add, map_add, Submodule.projectionOnto_apply_left h ⟨a, ha⟩,
    Submodule.projectionOnto_apply_right h ⟨b, hb⟩,
    Submodule.projectionOnto_apply_right h.symm ⟨a, ha⟩,
    Submodule.projectionOnto_apply_left h.symm ⟨b, hb⟩]
  simp

/-- `dI p h3 r S ≤ tI p h3 r`. -/
theorem dI_le_tI [Finite G] (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ)
    (S : Submodule (ZMod p) (Lspace p G r)) : dI p h3 r S ≤ tI p h3 r :=
  Submodule.finrank_le _

/-- When `sI p G r = 4` and `S` complements `ZMod p ∙ ȳ` (`ȳ ≠ 0`), `dI p h3 r S ≤ 3`. -/
theorem dI_le_three_of_sI_four [Finite G] (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (r : ℕ) {y : Lspace p G r} (hy : y ≠ 0) (S : Submodule (ZMod p) (Lspace p G r))
    (hS : IsCompl (ZMod p ∙ y) S) (hs4 : sI p G r = 4) : dI p h3 r S ≤ 3 := by
  have hdim_S : Module.finrank (ZMod p) S = 3 := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hS
    rw [finrank_span_singleton hy] at h1
    change 1 + Module.finrank (ZMod p) S = sI p G r at h1
    omega
  let WS := Submodule.span (ZMod p)
    {w : Pspace p h3 r | ∃ u ∈ S, ∃ v ∈ S, betaPlus p h3 r u v = w}
  let B_S : S →ₗ[ZMod p] S →ₗ[ZMod p] WS :=
    LinearMap.mk₂ (ZMod p) (fun u v => ⟨betaPlus p h3 r u.1 v.1,
      Submodule.subset_span ⟨u.1, u.2, v.1, v.2, rfl⟩⟩)
      (fun u₁ u₂ v => Subtype.ext (by simp))
      (fun c u v => Subtype.ext (by simp))
      (fun u v₁ v₂ => Subtype.ext (by simp))
      (fun c u v => Subtype.ext (by simp))
  have hspan : Submodule.span (ZMod p) {w : WS | ∃ u v : S, B_S u v = w} = ⊤ := by
    rw [eq_top_iff]; rintro ⟨w, hw⟩ _
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun a b ha hb hia hib => by
        have : (⟨a + b, WS.add_mem ha hb⟩ : WS) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
        rw [this]; exact Submodule.add_mem _ hia hib)
      (fun c a ha hia => by
        have : (⟨c • a, WS.smul_mem c ha⟩ : WS) = c • ⟨a, ha⟩ := rfl
        rw [this]; exact Submodule.smul_mem _ c hia) hw
    rintro _ ⟨u, hu, v, hv, rfl⟩
    exact Submodule.subset_span ⟨⟨u, hu⟩, ⟨v, hv⟩, rfl⟩
  have hle := finrank_le_choose_of_alt_basis
    ((Module.finBasis (ZMod p) S).reindex (finCongr hdim_S)) B_S
    (fun u => Subtype.ext (betaPlus_self p h3 r u.1)) hspan
  exact hle.trans (by norm_num)

/-- Adapted separating functionals on `E ⧸ pE` for any complement `S` (Lemma 3.1):
`t - d` functionals on `P` killing `β₊(Λ²S)`, `d` more on `P`, and `δ` more on `E ⧸ pE`. -/
theorem exists_adapted_espace_functionals [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    (r : ℕ) (S : Submodule (ZMod p) (Lspace p G r)) :
    ∃ (fLin : Fin (tI p h3 r - dI p h3 r S) → Pspace p h3 r →ₗ[ZMod p] ZMod p)
      (fQuad : Fin (dI p h3 r S) → Pspace p h3 r →ₗ[ZMod p] ZMod p)
      (fCub : Fin (deltaI p h3 r) → Espace p h3 r →ₗ[ZMod p] ZMod p),
      (∀ i, ∀ u ∈ S, ∀ v ∈ S, fLin i (betaPlus p h3 r u v) = 0) ∧
      (∀ x : Espace p h3 r,
        (∀ i, fLin i (EspaceToPspace p h3 r x) = 0) →
        (∀ j, fQuad j (EspaceToPspace p h3 r x) = 0) →
        (∀ k, fCub k x = 0) → x = 0) := by
  let := ESubCommGroup p h3 r
  let WS := Submodule.span (ZMod p)
    {w : Pspace p h3 r | ∃ u ∈ S, ∃ v ∈ S, betaPlus p h3 r u v = w}
  obtain ⟨UP, hUP⟩ := Submodule.exists_isCompl WS
  have hUP_dim : Module.finrank (ZMod p) UP = tI p h3 r - dI p h3 r S := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hUP
    change dI p h3 r S + Module.finrank (ZMod p) UP = tI p h3 r at h1
    omega
  let projUP : Pspace p h3 r →ₗ[ZMod p] UP := Submodule.projectionOnto UP WS hUP.symm
  let projWS : Pspace p h3 r →ₗ[ZMod p] WS := Submodule.projectionOnto WS UP hUP
  let bUP := (Module.finBasis (ZMod p) UP).reindex (finCongr hUP_dim)
  let bWS := Module.finBasis (ZMod p) WS
  let K := LinearMap.ker (EspaceToPspace p h3 r)
  have hK_dim : Module.finrank (ZMod p) K = deltaI p h3 r := by
    have h1 := Submodule.finrank_quotient_add_finrank K
    have h2 : Module.finrank (ZMod p) (Espace p h3 r ⧸ K) = tI p h3 r := by
      have htop : LinearMap.range (EspaceToPspace p h3 r) = ⊤ :=
        LinearMap.range_eq_top.mpr (EspaceToPspace_surjective p h3 r)
      have heq := LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange (EspaceToPspace p h3 r))
      rw [htop, finrank_top] at heq; exact heq
    have h3' := finrank_Espace h3 eD r
    omega
  obtain ⟨UE, hUE⟩ := Submodule.exists_isCompl K
  let projK : Espace p h3 r →ₗ[ZMod p] K := Submodule.projectionOnto K UE hUE
  let bK := (Module.finBasis (ZMod p) K).reindex (finCongr hK_dim)
  refine ⟨fun i => (bUP.coord i).comp projUP, fun j => (bWS.coord j).comp projWS,
    fun k => (bK.coord k).comp projK, ?_, ?_⟩
  · intro i u hu v hv
    have hmem : betaPlus p h3 r u v ∈ WS := Submodule.subset_span ⟨u, hu, v, hv, rfl⟩
    change bUP.coord i (projUP (betaPlus p h3 r u v)) = 0
    have h0 : projUP (betaPlus p h3 r u v) = 0 :=
      Submodule.projectionOnto_apply_right hUP.symm ⟨_, hmem⟩
    rw [h0, map_zero]
  · intro x hL hQ hC
    have hU0 : projUP (EspaceToPspace p h3 r x) = 0 := by
      apply bUP.repr.injective; ext i; simpa using hL i
    have hW0 : projWS (EspaceToPspace p h3 r x) = 0 := by
      apply bWS.repr.injective; ext j; simpa using hQ j
    have hxP0 : EspaceToPspace p h3 r x = 0 := by
      have hsum := projectionOnto_add_symm hUP (EspaceToPspace p h3 r x)
      change (projWS (EspaceToPspace p h3 r x) : Pspace p h3 r) +
        (projUP (EspaceToPspace p h3 r x) : Pspace p h3 r) = EspaceToPspace p h3 r x at hsum
      rw [hW0, hU0, Submodule.coe_zero, Submodule.coe_zero, add_zero] at hsum
      exact hsum.symm
    have hxK : x ∈ K := LinearMap.mem_ker.mpr hxP0
    have hproj : projK x = ⟨x, hxK⟩ := Submodule.projectionOnto_apply_left hUE ⟨x, hxK⟩
    have hKx : (⟨x, hxK⟩ : K) = 0 := by
      apply bK.repr.injective; ext k
      have hk := hC k; rw [LinearMap.comp_apply, hproj] at hk; simpa using hk
    exact congrArg Subtype.val hKx

/-- Adapted separating functionals on `E ⧸ pE` for corank 1 (Lemma 4.3): given
`λ_C : P →ₗ ZMod p` not vanishing on `β₊(Λ²S)`, produces `t - d` linear
(`β₊(Λ²S)`-killing), `d - 1` quadratic on `P`,
and `δ` cubic on `E ⧸ pE` which together with `λ_C ∘ q_P` separate `E ⧸ pE`! -/
theorem exists_adapted_espace_functionals_corank [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    (r : ℕ) (S : Submodule (ZMod p) (Lspace p G r))
    (lamC : Pspace p h3 r →ₗ[ZMod p] ZMod p)
    (hlamC : ∃ u ∈ S, ∃ v ∈ S, lamC (betaPlus p h3 r u v) ≠ 0) :
    1 ≤ dI p h3 r S ∧
    ∃ (fLin : Fin (tI p h3 r - dI p h3 r S) → Pspace p h3 r →ₗ[ZMod p] ZMod p)
      (fQuad : Fin (dI p h3 r S - 1) → Pspace p h3 r →ₗ[ZMod p] ZMod p)
      (fCub : Fin (deltaI p h3 r) → Espace p h3 r →ₗ[ZMod p] ZMod p),
      (∀ i, ∀ u ∈ S, ∀ v ∈ S, fLin i (betaPlus p h3 r u v) = 0) ∧
      (∀ x : Espace p h3 r,
        lamC (EspaceToPspace p h3 r x) = 0 →
        (∀ i, fLin i (EspaceToPspace p h3 r x) = 0) →
        (∀ j, fQuad j (EspaceToPspace p h3 r x) = 0) →
        (∀ k, fCub k x = 0) → x = 0) := by
  let := ESubCommGroup p h3 r
  let WS := Submodule.span (ZMod p)
    {w : Pspace p h3 r | ∃ u ∈ S, ∃ v ∈ S, betaPlus p h3 r u v = w}
  obtain ⟨u₀, hu₀, v₀, hv₀, huv₀⟩ := hlamC
  let lamWS : WS →ₗ[ZMod p] ZMod p := lamC.comp WS.subtype
  have hlamWS_surj : Function.Surjective lamWS := fun c => by
    let w₀ : WS :=
      ⟨betaPlus p h3 r u₀ v₀, Submodule.subset_span ⟨u₀, hu₀, v₀, hv₀, rfl⟩⟩
    refine ⟨(c * (lamC (betaPlus p h3 r u₀ v₀))⁻¹) • w₀, ?_⟩
    simp [lamWS, w₀, mul_assoc, inv_mul_cancel₀ huv₀]
  let WS0 := LinearMap.ker lamWS
  have hWS0_dim : Module.finrank (ZMod p) WS0 + 1 = dI p h3 r S := by
    have h1 := LinearMap.finrank_range_add_finrank_ker lamWS
    rw [LinearMap.range_eq_top.mpr hlamWS_surj, finrank_top, Module.finrank_self] at h1
    change 1 + Module.finrank (ZMod p) WS0 = dI p h3 r S at h1
    omega
  have hd1 : 1 ≤ dI p h3 r S := by omega
  obtain ⟨UP, hUP⟩ := Submodule.exists_isCompl WS
  have hUP_dim : Module.finrank (ZMod p) UP = tI p h3 r - dI p h3 r S := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hUP
    change dI p h3 r S + Module.finrank (ZMod p) UP = tI p h3 r at h1
    omega
  let projUP : Pspace p h3 r →ₗ[ZMod p] UP := Submodule.projectionOnto UP WS hUP.symm
  let projWS : Pspace p h3 r →ₗ[ZMod p] WS := Submodule.projectionOnto WS UP hUP
  obtain ⟨Wline, hWline⟩ := Submodule.exists_isCompl WS0
  let projWS0 : WS →ₗ[ZMod p] WS0 := Submodule.projectionOnto WS0 Wline hWline
  let bUP := (Module.finBasis (ZMod p) UP).reindex (finCongr hUP_dim)
  let bWS0 := (Module.finBasis (ZMod p) WS0).reindex (finCongr (show Module.finrank (ZMod p) WS0 =
    dI p h3 r S - 1 by omega))
  let K := LinearMap.ker (EspaceToPspace p h3 r)
  have hK_dim : Module.finrank (ZMod p) K = deltaI p h3 r := by
    have h1 := Submodule.finrank_quotient_add_finrank K
    have h2 : Module.finrank (ZMod p) (Espace p h3 r ⧸ K) = tI p h3 r := by
      have htop : LinearMap.range (EspaceToPspace p h3 r) = ⊤ :=
        LinearMap.range_eq_top.mpr (EspaceToPspace_surjective p h3 r)
      have heq := LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange (EspaceToPspace p h3 r))
      rw [htop, finrank_top] at heq; exact heq
    have h3' := finrank_Espace h3 eD r
    omega
  obtain ⟨UE, hUE⟩ := Submodule.exists_isCompl K
  let projK : Espace p h3 r →ₗ[ZMod p] K := Submodule.projectionOnto K UE hUE
  let bK := (Module.finBasis (ZMod p) K).reindex (finCongr hK_dim)
  refine ⟨hd1, fun i => (bUP.coord i).comp projUP,
    fun j => (bWS0.coord j).comp (projWS0.comp projWS),
    fun k => (bK.coord k).comp projK, ?_, ?_⟩
  · intro i u hu v hv
    have hmem : betaPlus p h3 r u v ∈ WS := Submodule.subset_span ⟨u, hu, v, hv, rfl⟩
    change bUP.coord i (projUP (betaPlus p h3 r u v)) = 0
    rw [Submodule.projectionOnto_apply_right hUP.symm ⟨_, hmem⟩, map_zero]
  · intro x hlam hL hQ hC
    have hU0 : projUP (EspaceToPspace p h3 r x) = 0 := by
      apply bUP.repr.injective; ext i; simpa using hL i
    have hxWS : EspaceToPspace p h3 r x ∈ WS := by
      have hsum := projectionOnto_add_symm hUP (EspaceToPspace p h3 r x)
      change (projWS (EspaceToPspace p h3 r x) : Pspace p h3 r) +
        (projUP (EspaceToPspace p h3 r x) : Pspace p h3 r) = EspaceToPspace p h3 r x at hsum
      rw [hU0, Submodule.coe_zero, add_zero] at hsum
      rw [← hsum]; exact (projWS (EspaceToPspace p h3 r x)).2
    have hprojW : projWS (EspaceToPspace p h3 r x) = ⟨EspaceToPspace p h3 r x, hxWS⟩ :=
      Submodule.projectionOnto_apply_left hUP ⟨EspaceToPspace p h3 r x, hxWS⟩
    have hxWS0 : (⟨EspaceToPspace p h3 r x, hxWS⟩ : WS) ∈ WS0 := LinearMap.mem_ker.mpr hlam
    have hprojW0 :
        projWS0 ⟨EspaceToPspace p h3 r x, hxWS⟩ =
          ⟨⟨EspaceToPspace p h3 r x, hxWS⟩, hxWS0⟩ :=
      Submodule.projectionOnto_apply_left hWline ⟨_, hxWS0⟩
    have hxP0 : EspaceToPspace p h3 r x = 0 := by
      have h0 : (⟨⟨EspaceToPspace p h3 r x, hxWS⟩, hxWS0⟩ : WS0) = 0 := by
        apply bWS0.repr.injective; ext j
        have hj := hQ j
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hprojW, hprojW0] at hj
        simpa using hj
      exact congrArg (fun z : WS0 => z.1.1) h0
    have hxK : x ∈ K := LinearMap.mem_ker.mpr hxP0
    have hproj : projK x = ⟨x, hxK⟩ := Submodule.projectionOnto_apply_left hUE ⟨x, hxK⟩
    have hKx : (⟨x, hxK⟩ : K) = 0 := by
      apply bK.repr.injective; ext k
      have hk := hC k; rw [LinearMap.comp_apply, hproj] at hk; simpa using hk
    exact congrArg Subtype.val hKx

/-- `Ω = OmegaSub p G r` is an `𝔽_p`-vector space of dimension `sI p G r`. -/
theorem exists_omega_mulEquiv [Finite G] (r : ℕ) :
    Nonempty (OmegaSub p G r ≃* Multiplicative (Fin (sI p G r) → ZMod p)) := by
  let := commutatorQuotientCommGroup G
  let Ω := OmegaSub p G r
  have hΩ_pow : ∀ x : Ω, x ^ p = 1 := fun x =>
    Subtype.ext (MonoidHom.mem_ker.mp x.2.2)
  have hmk_inj : Function.Injective (ModPVec.mkHom p Ω) :=
    (injective_iff_map_eq_one _).mpr fun x hx => by
      have h0 : ModPVec.mk p x = 0 := by
        simpa [ModPVec.mkHom] using congrArg toAdd hx
      obtain ⟨z, hz⟩ := (ModPVec.mk_eq_zero_iff p _).mp h0
      rw [hΩ_pow z] at hz
      exact hz.symm
  have hmk_surj : Function.Surjective (ModPVec.mkHom p Ω) := fun z => by
    obtain ⟨x, hx⟩ := ModPVec.mk_surjective p (M := Ω) (toAdd z)
    exact ⟨x, toAdd.injective (by simpa [ModPVec.mkHom] using hx)⟩
  let e1 : Ω ≃* Multiplicative (ModPVec p Ω) :=
    MulEquiv.ofBijective (ModPVec.mkHom p Ω) ⟨hmk_inj, hmk_surj⟩
  have hdim : Module.finrank (ZMod p) (ModPVec p Ω) = sI p G r := by
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := ModPVec p Ω)
    rw [Nat.card_zmod] at h1
    have h2 : Nat.card (ModPVec p Ω) = p ^ sI p G r := by
      calc Nat.card (ModPVec p Ω)
          = Nat.card (Multiplicative (ModPVec p Ω)) := (Nat.card_congr toAdd).symm
        _ = Nat.card Ω := (Nat.card_congr e1.toEquiv).symm
        _ = p ^ sI p G r := card_Omega p G r
    exact Nat.pow_right_injective (Fact.out : p.Prime).two_le (h1.symm.trans h2)
  let b := (Module.finBasis (ZMod p) (ModPVec p Ω)).reindex (finCongr hdim)
  let e2 : Multiplicative (ModPVec p Ω) ≃* Multiplicative (Fin (sI p G r) → ZMod p) :=
    { toFun := fun z => ofAdd (fun i => b.repr (toAdd z) i)
      invFun := fun z => ofAdd (b.repr.symm (Finsupp.equivFunOnFinite.symm (toAdd z)))
      left_inv := fun z => by
        apply toAdd.injective
        change b.repr.symm (Finsupp.equivFunOnFinite.symm
          (Finsupp.equivFunOnFinite (b.repr (toAdd z)))) = toAdd z
        simp
      right_inv := fun z => by
        apply toAdd.injective; funext i
        change (b.repr (b.repr.symm (Finsupp.equivFunOnFinite.symm (toAdd z)))) i = toAdd z i
        simp
      map_mul' := fun x y => by
        apply toAdd.injective; funext i
        change b.repr (toAdd (x * y)) i = b.repr (toAdd x) i + b.repr (toAdd y) i
        rw [toAdd_mul, map_add, Finsupp.add_apply] }
  exact ⟨e1.trans e2⟩

/-- Total number of `𝔽_p`-coordinates of `BoxDomain`: `s + (mW - 1) * ((s - 1) + s')`. -/
@[expose] noncomputable def boxDim {r : ℕ} {y : G} {S : Submodule (ZMod p) (Lspace p G r)}
    (cov : ContractionCover p r y S) (mW : ℕ) : ℕ :=
  sI p G r + (mW - 1) * ((sI p G r - 1) + cov.s')

/-- Index equivalence between `Fin (boxDim cov mW)` and the structured coordinate index set
`Fin s ⊕ ({i ≠ 0} × (Fin (s - 1) ⊕ Fin s'))`. -/
@[expose] noncomputable def boxIdxEquiv {r : ℕ} {y : G} {S : Submodule (ZMod p) (Lspace p G r)}
    (cov : ContractionCover p r y S) {mW : ℕ} (hm : 0 < mW) :
    Fin (sI p G r) ⊕
      ({i : Fin mW // i ≠ ⟨0, hm⟩} × (Fin (sI p G r - 1) ⊕ Fin cov.s')) ≃
      Fin (boxDim cov mW) := by
  let I := {i : Fin mW // i ≠ ⟨0, hm⟩}
  have hI : Fintype.card I = mW - 1 := by
    have h1 := Fintype.card_subtype_compl (fun i : Fin mW => i = ⟨0, hm⟩)
    rw [Fintype.card_fin, Fintype.card_subtype_eq] at h1
    exact h1
  let eI : I ≃ Fin (mW - 1) := Fintype.equivFinOfCardEq hI
  let eInner : Fin (sI p G r - 1) ⊕ Fin cov.s' ≃ Fin ((sI p G r - 1) + cov.s') := finSumFinEquiv
  let eProd :
      I × (Fin (sI p G r - 1) ⊕ Fin cov.s') ≃ Fin ((mW - 1) * ((sI p G r - 1) + cov.s')) :=
    (Equiv.prodCongr eI eInner).trans finProdFinEquiv
  exact (Equiv.sumCongr (Equiv.refl _) eProd).trans finSumFinEquiv

/-- Canonical mod-`p` reduction homomorphism
`ρ_p : BoxDomain →* Multiplicative (Fin (boxDim) → ZMod p)`. -/
@[expose] noncomputable def boxModP [Finite G] {r : ℕ} {y : G}
    {S : Submodule (ZMod p) (Lspace p G r)} (cov : ContractionCover p r y S)
    {mW : ℕ} (hm : 0 < mW)
    (eΩ : OmegaSub p G r ≃* Multiplicative (Fin (sI p G r) → ZMod p)) :
    BoxDomain cov mW hm →* Multiplicative (Fin (boxDim cov mW) → ZMod p) :=
  let proj : ZMod (p ^ cov.M) →+* ZMod p :=
    ZMod.castHom (dvd_pow_self p (by have := cov.hM2; omega)) (ZMod p)
  let raw : BoxDomain cov mW hm →
      (Fin (sI p G r) ⊕
        ({i : Fin mW // i ≠ ⟨0, hm⟩} × (Fin (sI p G r - 1) ⊕ Fin cov.s')) → ZMod p) :=
    fun b idx => match idx with
      | Sum.inl a => toAdd (eΩ b.1) a
      | Sum.inr (i, Sum.inl a) => proj (toAdd ((b.2 i).1 a))
      | Sum.inr (i, Sum.inr c) => proj (toAdd ((b.2 i).2 c))
  MonoidHom.mk' (fun b => ofAdd fun k => raw b ((boxIdxEquiv cov hm).symm k)) fun b₁ b₂ => by
    apply toAdd.injective; funext k
    rw [toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd, Pi.add_apply]
    cases h : (boxIdxEquiv cov hm).symm k with
    | inl a => simp [raw, map_mul]
    | inr ic =>
      rcases ic with ⟨i, c⟩
      cases c with
      | inl a => simp [raw]
      | inr c => simp [raw]

theorem boxModP_surjective [Finite G] {r : ℕ} {y : G}
    {S : Submodule (ZMod p) (Lspace p G r)} (cov : ContractionCover p r y S)
    {mW : ℕ} (hm : 0 < mW)
    (eΩ : OmegaSub p G r ≃* Multiplicative (Fin (sI p G r) → ZMod p)) :
    Function.Surjective (boxModP cov hm eΩ) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ cov.M) := ⟨pow_ne_zero cov.M hp.ne_zero⟩
  let proj : ZMod (p ^ cov.M) →+* ZMod p :=
    ZMod.castHom (dvd_pow_self p (by have := cov.hM2; omega)) (ZMod p)
  intro z
  let x := toAdd z
  let ω : OmegaSub p G r := eΩ.symm (ofAdd fun a => x (boxIdxEquiv cov hm (Sum.inl a)))
  let vS : {i : Fin mW // i ≠ ⟨0, hm⟩} → Fin (sI p G r - 1) →
      Multiplicative (ZMod (p ^ cov.M)) :=
    fun i a => ofAdd ((x (boxIdxEquiv cov hm (Sum.inr (i, Sum.inl a)))).val : ZMod (p ^ cov.M))
  let vK : {i : Fin mW // i ≠ ⟨0, hm⟩} → Fin cov.s' → Multiplicative (ZMod (p ^ cov.M)) :=
    fun i c => ofAdd ((x (boxIdxEquiv cov hm (Sum.inr (i, Sum.inr c)))).val : ZMod (p ^ cov.M))
  refine ⟨(ω, fun i => (vS i, vK i)), ?_⟩
  apply toAdd.injective; funext k
  change _ = x k
  have hk := (boxIdxEquiv cov hm).apply_symm_apply k
  cases h : (boxIdxEquiv cov hm).symm k with
  | inl a =>
    simp only [boxModP, MonoidHom.mk'_apply, toAdd_ofAdd, h]
    rw [eΩ.apply_symm_apply, toAdd_ofAdd, ← h, hk]
  | inr ic =>
    rcases ic with ⟨i, c⟩
    cases c with
    | inl a =>
      simp only [boxModP, MonoidHom.mk'_apply, toAdd_ofAdd, h, vS]
      rw [map_natCast, ZMod.natCast_zmod_val, ← h, hk]
    | inr c =>
      simp only [boxModP, MonoidHom.mk'_apply, toAdd_ofAdd, h, vK]
      rw [map_natCast, ZMod.natCast_zmod_val, ← h, hk]

/-- Canonical lift `Fin (boxDim) → ZMod p → BoxDomain` casting each `ZMod p` coordinate to
`ZMod (p ^ M)` and applying `eΩ.symm`. -/
@[expose] noncomputable def boxLift [Finite G] {r : ℕ} {y : G}
    {S : Submodule (ZMod p) (Lspace p G r)} (cov : ContractionCover p r y S)
    {mW : ℕ} (hm : 0 < mW)
    (eΩ : OmegaSub p G r ≃* Multiplicative (Fin (sI p G r) → ZMod p))
    (x : Fin (boxDim cov mW) → ZMod p) : BoxDomain cov mW hm :=
  (eΩ.symm (ofAdd fun a => x (boxIdxEquiv cov hm (Sum.inl a))),
   fun i =>
    (fun a => ofAdd ((x (boxIdxEquiv cov hm (Sum.inr (i, Sum.inl a)))).val : ZMod (p ^ cov.M)),
     fun c => ofAdd ((x (boxIdxEquiv cov hm (Sum.inr (i, Sum.inr c)))).val : ZMod (p ^ cov.M))))

theorem boxModP_boxLift [Finite G] {r : ℕ} {y : G}
    {S : Submodule (ZMod p) (Lspace p G r)} (cov : ContractionCover p r y S)
    {mW : ℕ} (hm : 0 < mW)
    (eΩ : OmegaSub p G r ≃* Multiplicative (Fin (sI p G r) → ZMod p))
    (x : Fin (boxDim cov mW) → ZMod p) :
    boxModP cov hm eΩ (boxLift cov hm eΩ x) = ofAdd x := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ cov.M) := ⟨pow_ne_zero cov.M hp.ne_zero⟩
  apply toAdd.injective; funext k
  have hk := (boxIdxEquiv cov hm).apply_symm_apply k
  cases h : (boxIdxEquiv cov hm).symm k with
  | inl a =>
    simp only [boxModP, boxLift, MonoidHom.mk'_apply, toAdd_ofAdd, h]
    rw [eΩ.apply_symm_apply, toAdd_ofAdd, ← h, hk]
  | inr ic =>
    rcases ic with ⟨i, c⟩
    cases c with
    | inl a =>
      simp only [boxModP, boxLift, MonoidHom.mk'_apply, toAdd_ofAdd, h]
      rw [map_natCast, ZMod.natCast_zmod_val, ← h, hk]
    | inr c =>
      simp only [boxModP, boxLift, MonoidHom.mk'_apply, toAdd_ofAdd, h]
      rw [map_natCast, ZMod.natCast_zmod_val, ← h, hk]

theorem boxLift_zero [Finite G] {r : ℕ} {y : G}
    {S : Submodule (ZMod p) (Lspace p G r)} (cov : ContractionCover p r y S)
    {mW : ℕ} (hm : 0 < mW)
    (eΩ : OmegaSub p G r ≃* Multiplicative (Fin (sI p G r) → ZMod p)) :
    boxLift cov hm eΩ 0 = 1 := by
  refine Prod.ext (by change eΩ.symm (ofAdd 0) = 1; rw [ofAdd_zero, map_one])
    (funext fun i => Prod.ext (funext fun a => ?_) (funext fun c => ?_))
  · simp [boxLift, ZMod.val_zero, Nat.cast_zero, ← ofAdd_zero]
  · simp [boxLift, ZMod.val_zero, Nat.cast_zero, ← ofAdd_zero]

/-- `V₁`-class of letter `i : Fin mW` at `(lam1, b)` is affine-linear in `toAdd (boxModP b)`. -/
theorem modPVec_boxToV [Finite G] {r : ℕ} {y : G}
    {S : Submodule (ZMod p) (Lspace p G r)} (cov : ContractionCover p r y S)
    {mW : ℕ} (hm : 0 < mW)
    (eΩ : OmegaSub p G r ≃* Multiplicative (Fin (sI p G r) → ZMod p))
    (lam1 : YRow cov mW hm) (b : BoxDomain cov mW hm) (i : {i : Fin mW // i ≠ ⟨0, hm⟩}) :
    letI := commutatorQuotientCommGroup G
    ModPVec.mk p (boxToV cov hm lam1 b i) =
      (ZMod.castHom (dvd_pow_self p (by have := cov.hM2; omega)) (ZMod p) (toAdd (lam1 i))) •
        ModPVec.mk p (QuotientGroup.mk' (commutator G) y) +
      (∑ a : Fin (sI p G r - 1),
        toAdd (boxModP cov hm eΩ b) (boxIdxEquiv cov hm (Sum.inr (i, Sum.inl a))) •
          ModPVec.mk p (cov.eS a)) +
      (∑ c : Fin cov.s',
        toAdd (boxModP cov hm eΩ b) (boxIdxEquiv cov hm (Sum.inr (i, Sum.inr c))) •
          ModPVec.mk p (cov.σ c).1) := by
  let := commutatorQuotientCommGroup G
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ cov.M) := ⟨pow_ne_zero cov.M hp.ne_zero⟩
  have hcast : ∀ z : ZMod (p ^ cov.M), (z.val : ZMod p) =
      ZMod.castHom (dvd_pow_self p (by have := cov.hM2; omega)) (ZMod p) z := fun z => by
    conv_rhs => rw [← ZMod.natCast_zmod_val z, map_natCast]
  change ModPVec.mk p (QuotientGroup.mk' (commutator G) y ^ (toAdd (lam1 i)).val *
    ((∏ a, cov.eS a ^ (toAdd ((b.2 i).1 a)).val) *
      ∏ c, (cov.σ c).1 ^ (toAdd ((b.2 i).2 c)).val)) = _
  rw [ModPVec.mk_mul, ModPVec.mk_mul, ← add_assoc, ModPVec.mk_pow,
    ← Nat.cast_smul_eq_nsmul (ZMod p), hcast,
    modPVec_mk_finset_prod Finset.univ, modPVec_mk_finset_prod Finset.univ]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ModPVec.mk_pow, ← Nat.cast_smul_eq_nsmul (ZMod p), hcast]
    simp [boxModP, Equiv.symm_apply_apply]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [ModPVec.mk_pow, ← Nat.cast_smul_eq_nsmul (ZMod p), hcast]
    simp [boxModP, Equiv.symm_apply_apply]

/-! #### Clean split of Lemma 2.3 (factoring + degree bounds, fast compiles) -/

private theorem hasPolyDeg_bilin_affine {K : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (B : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (u₀ v₀ : V)
    (Lu Lv : (Fin K → ZMod p) →ₗ[ZMod p] V) :
    HasPolyDeg 2 fun x => B (u₀ + Lu x) (v₀ + Lv x) := by
  have hfun : (fun x => B (u₀ + Lu x) (v₀ + Lv x)) = fun x =>
      (B u₀ v₀ + B u₀ (Lv x)) + (B (Lu x) v₀ + B (Lu x) (Lv x)) := funext fun x => by
    simp [map_add]; ring
  rw [hfun]
  let B' : (Fin K → ZMod p) →ₗ[ZMod p] (Fin K → ZMod p) →ₗ[ZMod p] ZMod p :=
    LinearMap.mk₂ (ZMod p) (fun x₁ x₂ => B (Lu x₁) (Lv x₂))
      (fun a b c => by simp) (fun c a b => by simp)
      (fun a b c => by simp) (fun c a b => by simp)
  exact ((((HasPolyDeg.const (B u₀ v₀)).mono (Nat.zero_le 2)).add
    ((HasPolyDeg.linear ((B u₀).comp Lv)).mono (by norm_num)))).add
    (((HasPolyDeg.linear ((B.flip v₀).comp Lu)).mono (by norm_num)).add (HasPolyDeg.bilin B'))

private theorem hasPolyDeg_trilin_affine {K : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (T : V →ₗ[ZMod p] V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (u₀ v₀ w₀ : V)
    (Lu Lv Lw : (Fin K → ZMod p) →ₗ[ZMod p] V) :
    HasPolyDeg 3 fun x => T (u₀ + Lu x) (v₀ + Lv x) (w₀ + Lw x) := by
  have hfun : (fun x => T (u₀ + Lu x) (v₀ + Lv x) (w₀ + Lw x)) = fun x =>
      T u₀ (v₀ + Lv x) (w₀ + Lw x) +
      (T (Lu x) v₀ (w₀ + Lw x) + (T (Lu x) (Lv x) w₀ + T (Lu x) (Lv x) (Lw x))) :=
    funext fun x => by
    simp [map_add]; ring
  rw [hfun]
  let T3 : (Fin K → ZMod p) →ₗ[ZMod p] (Fin K → ZMod p) →ₗ[ZMod p]
      (Fin K → ZMod p) →ₗ[ZMod p] ZMod p :=
    LinearMap.mk₂ (ZMod p) (fun x₁ x₂ => (T (Lu x₁) (Lv x₂)).comp Lw)
      (fun a b c => by ext z; simp) (fun c a b => by ext z; simp)
      (fun a b c => by ext z; simp) (fun c a b => by ext z; simp)
  let B1 : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p :=
    LinearMap.mk₂ (ZMod p) (fun a c => T a v₀ c)
      (fun a b c => by simp) (fun c a b => by simp)
      (fun a b c => by simp) (fun c a b => by simp)
  let B2 : (Fin K → ZMod p) →ₗ[ZMod p] (Fin K → ZMod p) →ₗ[ZMod p] ZMod p :=
    LinearMap.mk₂ (ZMod p) (fun x₁ x₂ => T (Lu x₁) (Lv x₂) w₀)
      (fun a b c => by simp) (fun c a b => by simp)
      (fun a b c => by simp) (fun c a b => by simp)
  have h1 : HasPolyDeg 3 fun x => T u₀ (v₀ + Lv x) (w₀ + Lw x) :=
    (hasPolyDeg_bilin_affine (T u₀) v₀ w₀ Lv Lw).mono (by norm_num)
  have h2 : HasPolyDeg 3 fun x => T (Lu x) v₀ (w₀ + Lw x) := by
    have := (hasPolyDeg_bilin_affine B1 0 w₀ Lu Lw).mono (by norm_num : 2 ≤ 3)
    simpa [B1] using this
  have h3' : HasPolyDeg 3 fun x => T (Lu x) (Lv x) w₀ :=
    (HasPolyDeg.bilin B2).mono (by norm_num)
  exact h1.add (h2.add (h3'.add (HasPolyDeg.trilin T3)))

/-- `pairPowE` mod `pE` as a `ZMod p`-bilinear map `V₁ × V₁ → Espace`. -/
@[expose] noncomputable def pairV1Espace
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) :
    V1Space p G →ₗ[ZMod p] V1Space p G →ₗ[ZMod p] Espace p h3 r :=
  letI := commutatorQuotientCommGroup G
  letI := ESubCommGroup p h3 r
  ModPVec.liftLinear
    { toFun := fun u => ofAdd (ModPVec.liftLinear
        ((ModPVec.mkHom p (ESub p h3 r)).comp (pairPowE p h3 eD hr u)))
      map_one' := by
        apply toAdd.injective; refine LinearMap.ext fun v => ?_
        obtain ⟨v', rfl⟩ := ModPVec.mk_surjective p (M := G ⧸ commutator G) v
        change ModPVec.mk p (pairPowE p h3 eD hr 1 v') = 0
        rw [map_one (pairPowE p h3 eD hr), MonoidHom.one_apply, ModPVec.mk_one]
      map_mul' := fun u₁ u₂ => by
        apply toAdd.injective; refine LinearMap.ext fun v => ?_
        obtain ⟨v', rfl⟩ := ModPVec.mk_surjective p (M := G ⧸ commutator G) v
        change ModPVec.mk p (pairPowE p h3 eD hr (u₁ * u₂) v') =
          ModPVec.mk p (pairPowE p h3 eD hr u₁ v') + ModPVec.mk p (pairPowE p h3 eD hr u₂ v')
        rw [map_mul (pairPowE p h3 eD hr), MonoidHom.mul_apply, ModPVec.mk_mul] }

theorem EspaceToPspace_pairV1Espace (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) (u v : V1Space p G) :
    EspaceToPspace p h3 r (pairV1Espace h3 eD hr u v) =
      betaPlus p h3 r (v1ToLspace p G r u) (v1ToLspace p G r v) := by
  let := commutatorQuotientCommGroup G
  obtain ⟨u', rfl⟩ := ModPVec.mk_surjective p (M := G ⧸ commutator G) u
  obtain ⟨v', rfl⟩ := ModPVec.mk_surjective p (M := G ⧸ commutator G) v
  exact EspaceToPspace_pairPowE h3 eD hr u' v'

/-- `tripleV` into `E ⧸ pE` as a `ZMod p`-trilinear map `V₁³ → Espace`. -/
@[expose] noncomputable def tripV1Espace
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ) :
    V1Space p G →ₗ[ZMod p] V1Space p G →ₗ[ZMod p]
      V1Space p G →ₗ[ZMod p] Espace p h3 r :=
  letI := commutatorQuotientCommGroup G
  letI := ESubCommGroup p h3 r
  letI := thirdLayerCommGroup h3
  let toE : thirdLayer (⊤ : Subgroup G) →* Multiplicative (Espace p h3 r) :=
    (ModPVec.mkHom p (ESub p h3 r)).comp
      ((DInE p h3 r).subtype.comp (DInE_equiv_thirdLayer p h3 r).symm.toMonoidHom)
  ModPVec.liftLinear
    { toFun := fun u => ofAdd (ModPVec.liftLinear
        { toFun := fun v => ofAdd (ModPVec.liftLinear (toE.comp (tripleV h3 u v)))
          map_one' := by
            apply toAdd.injective; refine LinearMap.ext fun w => ?_
            obtain ⟨w', rfl⟩ := ModPVec.mk_surjective p (M := G ⧸ commutator G) w
            change toAdd (toE (tripleV h3 u 1 w')) = 0
            rw [map_one (tripleV h3 u), MonoidHom.one_apply, map_one, toAdd_one]
          map_mul' := fun v₁ v₂ => by
            apply toAdd.injective; refine LinearMap.ext fun w => ?_
            obtain ⟨w', rfl⟩ := ModPVec.mk_surjective p (M := G ⧸ commutator G) w
            change toAdd (toE (tripleV h3 u (v₁ * v₂) w')) =
              toAdd (toE (tripleV h3 u v₁ w')) + toAdd (toE (tripleV h3 u v₂ w'))
            rw [map_mul (tripleV h3 u), MonoidHom.mul_apply, map_mul, toAdd_mul] })
      map_one' := by
        apply toAdd.injective; refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
        obtain ⟨v', rfl⟩ := ModPVec.mk_surjective p (M := G ⧸ commutator G) v
        obtain ⟨w', rfl⟩ := ModPVec.mk_surjective p (M := G ⧸ commutator G) w
        change toAdd (toE (tripleV h3 1 v' w')) = 0
        rw [map_one (tripleV h3), MonoidHom.one_apply, MonoidHom.one_apply, map_one, toAdd_one]
      map_mul' := fun u₁ u₂ => by
        apply toAdd.injective; refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
        obtain ⟨v', rfl⟩ := ModPVec.mk_surjective p (M := G ⧸ commutator G) v
        obtain ⟨w', rfl⟩ := ModPVec.mk_surjective p (M := G ⧸ commutator G) w
        change toAdd (toE (tripleV h3 (u₁ * u₂) v' w')) =
          toAdd (toE (tripleV h3 u₁ v' w')) + toAdd (toE (tripleV h3 u₂ v' w'))
        rw [map_mul (tripleV h3), MonoidHom.mul_apply, MonoidHom.mul_apply, map_mul, toAdd_mul] }

theorem EspaceToPspace_tripV1Espace (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (r : ℕ) (u v w : V1Space p G) :
    EspaceToPspace p h3 r (tripV1Espace h3 r u v w) = 0 := by
  let := commutatorQuotientCommGroup G
  obtain ⟨u', rfl⟩ := ModPVec.mk_surjective p (M := G ⧸ commutator G) u
  obtain ⟨v', rfl⟩ := ModPVec.mk_surjective p (M := G ⧸ commutator G) v
  obtain ⟨w', rfl⟩ := ModPVec.mk_surjective p (M := G ⧸ commutator G) w
  exact LinearMap.mem_ker.mp ((mem_ker_EspaceToPspace_iff p h3 r _).mpr ⟨_, rfl⟩)

/-- The reduced mod-`p` box map `X → E ⧸ pE` obtained by lifting via `boxLift`. -/
@[expose] noncomputable def evalBoxModP [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} (hq : 2 * q ≤ mW) (hq_pos : 0 < q) (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ)
    {y : G} {S : Submodule (ZMod p) (Lspace p G r)} (cov : ContractionCover p r y S)
    (eΩ : OmegaSub p G r ≃* Multiplicative (Fin (sI p G r) → ZMod p))
    (lam1 : YRow cov mW (by omega)) (x : Fin (boxDim cov mW) → ZMod p) : Espace p h3 r :=
  (espaceEquivContrFModP h3 eD hr hpr1_n (f ⟨0, hq_pos⟩)
    (QuotientGroup.mk' (commutator G) y)).symm
    (ModPVec.mk p (evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1
      (boxLift cov (by omega) eΩ x)))

/-- **Polynomial factoring and degree bounds on `X` in `F ⧸ pF ≅ E ⧸ pE` (Lemma 2.3)**
The mod-`p` projection `ModPVec.mk p ∘ evalBox` factors through `boxModP`, and:
1. `χ ∘ EspaceToPspace` with `χ(β₊(Λ²S)) = 0` has `HasPolyDeg 1`;
2. `χ ∘ EspaceToPspace` for any `χ : P →ₗ ZMod p` has `HasPolyDeg 2`;
3. any `τ : Espace →ₗ ZMod p` has `HasPolyDeg 3`. -/
theorem evalBox_modP_factor_and_deg [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} (hq : 2 * q ≤ mW) (hq_pos : 0 < q) (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i)
    {y : G} {S : Submodule (ZMod p) (Lspace p G r)} (cov : ContractionCover p r y S)
    (eΩ : OmegaSub p G r ≃* Multiplicative (Fin (sI p G r) → ZMod p))
    (lam1 : YRow cov mW (by omega)) :
    (∀ b : BoxDomain cov mW (by omega),
      (espaceEquivContrFModP h3 eD hr hpr1_n (f ⟨0, hq_pos⟩)
        (QuotientGroup.mk' (commutator G) y)).symm
        (ModPVec.mk p (evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b)) =
        evalBoxModP h3 eD hr hq hq_pos W hpr1_n f cov eΩ lam1
          (toAdd (boxModP cov (by omega) eΩ b))) ∧
    evalBoxModP h3 eD hr hq hq_pos W hpr1_n f cov eΩ lam1 0 = 0 ∧
    (∀ χ : Pspace p h3 r →ₗ[ZMod p] ZMod p,
      (∀ u ∈ S, ∀ v ∈ S, χ (betaPlus p h3 r u v) = 0) →
      HasPolyDeg 1 fun x =>
        χ (EspaceToPspace p h3 r (evalBoxModP h3 eD hr hq hq_pos W hpr1_n f cov eΩ lam1 x))) ∧
    (∀ χ : Pspace p h3 r →ₗ[ZMod p] ZMod p,
      HasPolyDeg 2 fun x =>
        χ (EspaceToPspace p h3 r (evalBoxModP h3 eD hr hq hq_pos W hpr1_n f cov eΩ lam1 x))) ∧
    (∀ τ : Espace p h3 r →ₗ[ZMod p] ZMod p,
      HasPolyDeg 3 fun x =>
        τ (evalBoxModP h3 eD hr hq hq_pos W hpr1_n f cov eΩ lam1 x)) := by
  classical
  let := commutatorQuotientCommGroup G
  let := commutatorQuotientCommGroup (HSub p G r)
  let := ESubCommGroup p h3 r
  let := derivedCommGroup h3
  let := thirdLayerCommGroup h3
  have hp : p.Prime := Fact.out
  let hm : 0 < mW := by omega
  let yV := QuotientGroup.mk' (commutator G) y
  let eqv := espaceEquivContrFModP h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
  -- Step 1: power term factors through `Ω →* Multiplicative Espace`.
  have hpow_E : ∃ φ : OmegaSub p G r →* Multiplicative (Espace p h3 r),
      ∀ h : HSub p G r,
        espaceMk p h3 r (powNHomH h3 eD hr hpr1_n h) = toAdd (φ (hSubToOmega p G r h)) := by
    let raw : HSub p G r →* Multiplicative (Espace p h3 r) :=
      (ModPVec.mkHom p (ESub p h3 r)).comp (powNHomH h3 eD hr hpr1_n)
    have hker : (hSubToOmega p G r).ker ≤ raw.ker := fun h hh => by
      have ha : (h : G) ∈ commutator G :=
        (QuotientGroup.eq_one_iff (h : G)).mp (congrArg Subtype.val (MonoidHom.mem_ker.mp hh))
      refine MonoidHom.mem_ker.mpr (toAdd.injective ?_)
      rw [toAdd_one]
      have hmem : powNHomH h3 eD hr hpr1_n h ∈ nASubE h3 eD hr hpr1_n :=
        ⟨⟨h.1, ha⟩, Subtype.ext (Subtype.ext rfl)⟩
      exact (ModPVec.mk_eq_zero_iff p _).mpr
        (contrKer_le_pE h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV (Subgroup.mem_sup_left hmem))
    let qH := QuotientGroup.quotientKerEquivOfSurjective (hSubToOmega p G r)
      (hSubToOmega_surjective p G r)
    refine ⟨(QuotientGroup.lift _ raw hker).comp qH.symm.toMonoidHom, fun h => ?_⟩
    have hqeq : qH.symm (hSubToOmega p G r h) = QuotientGroup.mk' (hSubToOmega p G r).ker h :=
      qH.injective (by rw [qH.apply_symm_apply]; rfl)
    change espaceMk p h3 r (powNHomH h3 eD hr hpr1_n h) =
      toAdd (QuotientGroup.lift _ raw hker (qH.symm (hSubToOmega p G r h)))
    rw [hqeq]; rfl
  obtain ⟨φPow, hφPow⟩ := hpow_E
  -- Step 2: `x`-row vanishes in `Espace`.
  have hxrow_zero : ∀ (x : HSub p G r) (v : Fin mW → G ⧸ commutator G),
      espaceMk p h3 r (linPart (bracketHabE h3 eD hr) W.b (habMk p r x) v) = 0 := fun x v => by
    change ModPVec.mk p (∏ i : Fin mW, bracketHE h3 eD hr x (v i) ^ W.b i) = 0
    rw [modPVec_mk_finset_prod Finset.univ]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨t, ht⟩ := hdiv i
    rw [ht, zpow_mul, zpow_natCast, ModPVec.mk_zpow]
    have h0 : ModPVec.mk p (bracketHE h3 eD hr x (v i) ^ p) = 0 :=
      (ModPVec.mk_eq_zero_iff p _).mpr ⟨bracketHE h3 eD hr x (v i), rfl⟩
    rw [h0, zsmul_zero]
  -- Step 3: affine-linear decomposition of each letter in `V₁`.
  let proj : ZMod (p ^ cov.M) →+* ZMod p :=
    ZMod.castHom (dvd_pow_self p (by have := cov.hM2; omega)) (ZMod p)
  let cV1 : Fin mW → V1Space p G := fun i =>
    if h : i = ⟨0, hm⟩ then ModPVec.mk p yV
    else (proj (toAdd (lam1 ⟨i, h⟩))) • ModPVec.mk p yV
  let linV1 : Fin mW → (Fin (boxDim cov mW) → ZMod p) →ₗ[ZMod p] V1Space p G := fun i =>
    if h : i = ⟨0, hm⟩ then 0
    else
      (∑ a : Fin (sI p G r - 1),
        (LinearMap.proj (boxIdxEquiv cov hm (Sum.inr (⟨i, h⟩, Sum.inl a)))).smulRight
          (ModPVec.mk p (cov.eS a))) +
      (∑ c : Fin cov.s',
        (LinearMap.proj (boxIdxEquiv cov hm (Sum.inr (⟨i, h⟩, Sum.inr c)))).smulRight
          (ModPVec.mk p (cov.σ c).1))
  have hletter_V1 : ∀ (b : BoxDomain cov mW hm) (i : Fin mW),
      ModPVec.mk p (withFirst hm yV (boxToV cov hm lam1 b) i) =
        cV1 i + linV1 i (toAdd (boxModP cov hm eΩ b)) := fun b i => by
    unfold withFirst cV1 linV1
    split_ifs with hi
    · simp
    · rw [modPVec_boxToV cov hm eΩ lam1 b ⟨i, hi⟩, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.sum_apply]
      simp only [LinearMap.smulRight_apply, LinearMap.proj_apply, add_assoc]
      rfl
  let linPow : (Fin (boxDim cov mW) → ZMod p) →ₗ[ZMod p] Espace p h3 r :=
    { toFun := fun x => toAdd (φPow (eΩ.symm (ofAdd fun a => x (boxIdxEquiv cov hm (Sum.inl a)))))
      map_add' := fun x₁ x₂ => by
        have h1 : (ofAdd fun a => (x₁ + x₂) (boxIdxEquiv cov hm (Sum.inl a))) =
            (ofAdd fun a => x₁ (boxIdxEquiv cov hm (Sum.inl a))) *
            (ofAdd fun a => x₂ (boxIdxEquiv cov hm (Sum.inl a))) := by
          rw [← ofAdd_add]; rfl
        rw [h1, map_mul, map_mul, toAdd_mul]
      map_smul' := fun c x => by
        have hc : c • x = c.val • x := by
          rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
        rw [hc]
        have h1 : (ofAdd fun a => (c.val • x) (boxIdxEquiv cov hm (Sum.inl a))) =
            (ofAdd fun a => x (boxIdxEquiv cov hm (Sum.inl a))) ^ c.val := by
          rw [← ofAdd_nsmul]; rfl
        rw [h1, map_pow, map_pow, toAdd_pow, ← Nat.cast_smul_eq_nsmul (ZMod p),
          ZMod.natCast_zmod_val]; rfl }
  let formula : (Fin (boxDim cov mW) → ZMod p) → Espace p h3 r := fun x =>
    linPow x +
    (∑ k : Fin q, (f k : ZMod p) •
      pairV1Espace h3 eD hr (cV1 ⟨2 * k.val, by omega⟩ + linV1 ⟨2 * k.val, by omega⟩ x)
        (cV1 ⟨2 * k.val + 1, by omega⟩ + linV1 ⟨2 * k.val + 1, by omega⟩ x)) +
    (∑ a : Fin mW, ∑ b : Fin mW, ∑ c : Fin mW, (W.c (a.succ, b.succ, c.succ) : ZMod p) •
      tripV1Espace h3 r (cV1 a + linV1 a x) (cV1 b + linV1 b x) (cV1 c + linV1 c x))
  have heval_formula : ∀ b : BoxDomain cov mW hm,
      eqv.symm (ModPVec.mk p (evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b)) =
        formula (toAdd (boxModP cov hm eΩ b)) := by
    intro b
    obtain ⟨xH, hxH⟩ := hSubToOmega_surjective p G r b.1
    have heq1 : evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b =
        contrMk h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
          (sliceValueHabE h3 eD hr hq W hpr1_n f (habMk p r xH)
            (withFirst hm yV (boxToV cov hm lam1 b))) := by
      unfold evalBox
      rw [← hxH, sliceValueContrF_mk h3 eD hr hq hq_pos W hpr1_n f hdiv yV xH]
    rw [heq1, ← espaceEquivContrFModP_mk h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV]
    change eqv.symm (eqv (espaceMk p h3 r _)) = _
    rw [eqv.symm_apply_apply]
    unfold sliceValueHabE slicePoly
    change ModPVec.mk p (_ * _ * _ * _) = _
    rw [ModPVec.mk_mul, ModPVec.mk_mul, ModPVec.mk_mul, powNHomHab_mk]
    have hpow_eq : espaceMk p h3 r (powNHomH h3 eD hr hpr1_n xH) =
        linPow (toAdd (boxModP cov hm eΩ b)) := by
      rw [hφPow xH, hxH]
      have hΩ_eq : (ofAdd fun a => toAdd (boxModP cov hm eΩ b)
          (boxIdxEquiv cov hm (Sum.inl a))) = eΩ b.1 := by
        apply toAdd.injective; funext a
        simp [boxModP, Equiv.symm_apply_apply]
      change toAdd (φPow b.1) = toAdd (φPow (eΩ.symm _))
      rw [hΩ_eq, eΩ.symm_apply_apply]
    have hxrow0 := hxrow_zero xH (withFirst hm yV (boxToV cov hm lam1 b))
    have hpair_eq : espaceMk p h3 r (pairPart hq (pairPowE p h3 eD hr) f
        (withFirst hm yV (boxToV cov hm lam1 b)) (withFirst hm yV (boxToV cov hm lam1 b))) =
        ∑ k : Fin q, (f k : ZMod p) •
          pairV1Espace h3 eD hr
            (cV1 ⟨2 * k.val, by omega⟩ + linV1 ⟨2 * k.val, by omega⟩
              (toAdd (boxModP cov hm eΩ b)))
            (cV1 ⟨2 * k.val + 1, by omega⟩ + linV1 ⟨2 * k.val + 1, by omega⟩
              (toAdd (boxModP cov hm eΩ b))) := by
      change ModPVec.mk p (∏ k : Fin q, pairPowE p h3 eD hr _ _ ^ f k) = _
      rw [modPVec_mk_finset_prod Finset.univ]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ModPVec.mk_zpow, ← Int.cast_smul_eq_zsmul (ZMod p)]
      change (f k : ZMod p) • pairV1Espace h3 eD hr (ModPVec.mk p _) (ModPVec.mk p _) = _
      rw [hletter_V1, hletter_V1]
    have htrip_eq : espaceMk p h3 r
        ((cubicTailDInE p h3 r (fun a b c => W.c (a.succ, b.succ, c.succ))
        (withFirst hm yV (boxToV cov hm lam1 b))
        (withFirst hm yV (boxToV cov hm lam1 b))
        (withFirst hm yV (boxToV cov hm lam1 b)) : DInE p h3 r) : ESub p h3 r) =
        ∑ a : Fin mW, ∑ b' : Fin mW, ∑ c : Fin mW,
          (W.c (a.succ, b'.succ, c.succ) : ZMod p) •
          tripV1Espace h3 r (cV1 a + linV1 a (toAdd (boxModP cov hm eΩ b)))
            (cV1 b' + linV1 b' (toAdd (boxModP cov hm eΩ b)))
            (cV1 c + linV1 c (toAdd (boxModP cov hm eΩ b))) := by
      let emb : thirdLayer (⊤ : Subgroup G) →* ESub p h3 r :=
        (DInE p h3 r).subtype.comp (DInE_equiv_thirdLayer p h3 r).symm.toMonoidHom
      change ModPVec.mk p (emb (∏ a : Fin mW, ∏ b' : Fin mW, ∏ c : Fin mW,
        tripleV h3 _ _ _ ^ W.c (a.succ, b'.succ, c.succ))) = _
      rw [map_prod, modPVec_mk_finset_prod Finset.univ]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_prod, modPVec_mk_finset_prod Finset.univ]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [map_prod, modPVec_mk_finset_prod Finset.univ]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_zpow, ModPVec.mk_zpow, ← Int.cast_smul_eq_zsmul (ZMod p)]
      change (W.c (a.succ, b'.succ, c.succ) : ZMod p) •
        tripV1Espace h3 r (ModPVec.mk p _) (ModPVec.mk p _) (ModPVec.mk p _) = _
      rw [hletter_V1, hletter_V1, hletter_V1]
    change espaceMk p h3 r (powNHomH h3 eD hr hpr1_n xH) +
        espaceMk p h3 r (linPart (bracketHabE h3 eD hr) W.b (habMk p r xH) _) +
        espaceMk p h3 r ((cubicTailDInE p h3 r _ _ _ _ : DInE p h3 r) : ESub p h3 r) +
        espaceMk p h3 r (pairPart hq (pairPowE p h3 eD hr) f _ _) = _
    rw [hpow_eq, hxrow0, add_zero, htrip_eq, hpair_eq]
    dsimp only [formula]
    abel
  have hwbar_eq : ∀ x : Fin (boxDim cov mW) → ZMod p,
      evalBoxModP h3 eD hr hq hq_pos W hpr1_n f cov eΩ lam1 x = formula x := fun x => by
    unfold evalBoxModP
    rw [heval_formula, boxModP_boxLift, toAdd_ofAdd]
  have hfactor : ∀ b : BoxDomain cov mW hm,
      eqv.symm (ModPVec.mk p (evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b)) =
        evalBoxModP h3 eD hr hq hq_pos W hpr1_n f cov eΩ lam1
          (toAdd (boxModP cov hm eΩ b)) := fun b => by
    rw [heval_formula, hwbar_eq]
  have hwbar0 : eqv.symm (ModPVec.mk p (evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1
      (boxLift cov hm eΩ 0))) = 0 := by
    rw [boxLift_zero, evalBox_one h3 eD hr hq hq_pos W hpr1_n f hdiv, ModPVec.mk_one, map_zero]
  have hlinV1_S : ∀ (i : Fin mW) (x : Fin (boxDim cov mW) → ZMod p),
      v1ToLspace p G r (linV1 i x) ∈ S := fun i x => by
    unfold linV1
    split_ifs with hi
    · rw [LinearMap.zero_apply, map_zero]; exact S.zero_mem
    · rw [LinearMap.add_apply, map_add, LinearMap.sum_apply, LinearMap.sum_apply,
        map_sum, map_sum]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun a _ => ?_) ?_
      · simp only [LinearMap.smulRight_apply, map_smul, v1ToLspace_mk, cov.heS]
        exact Submodule.smul_mem _ _ (cov.bS a).2
      · have h0 : (∑ c : Fin cov.s', v1ToLspace p G r
            ((LinearMap.proj (R := ZMod p) (φ := fun _ : Fin (boxDim cov mW) => ZMod p)
              (boxIdxEquiv cov hm (Sum.inr (⟨i, hi⟩, Sum.inr c)))).smulRight
              (ModPVec.mk p (cov.σ c).1) x)) = 0 := Finset.sum_eq_zero fun c _ => by
          simp only [LinearMap.smulRight_apply, map_smul, v1ToLspace_mk]
          have hq1 : QuotientGroup.mk' (torsV p G r) (cov.σ c).1 = 1 :=
            (QuotientGroup.eq_one_iff _).mpr (cov.σ c).2
          have hσ0 : lspaceMk p r (cov.σ c).1 = 0 := by
            change ModPVec.mk p (QuotientGroup.mk' (torsV p G r) (cov.σ c).1) = 0
            rw [hq1, ModPVec.mk_one]
          rw [hσ0, smul_zero]
        rw [h0]; exact S.zero_mem
  refine ⟨hfactor, hwbar0, ?_, ?_, ?_⟩
  · intro χ hχS
    have hfun : (fun x => χ (EspaceToPspace p h3 r
        (evalBoxModP h3 eD hr hq hq_pos W hpr1_n f cov eΩ lam1 x))) =
      fun x => χ (EspaceToPspace p h3 r (linPow x)) +
        ∑ k : Fin q, (f k : ZMod p) *
          (χ (betaPlus p h3 r (v1ToLspace p G r (cV1 ⟨2 * k.val, by omega⟩))
            (v1ToLspace p G r (cV1 ⟨2 * k.val + 1, by omega⟩))) +
          χ (betaPlus p h3 r (v1ToLspace p G r (cV1 ⟨2 * k.val, by omega⟩))
            (v1ToLspace p G r (linV1 ⟨2 * k.val + 1, by omega⟩ x))) +
          χ (betaPlus p h3 r (v1ToLspace p G r (linV1 ⟨2 * k.val, by omega⟩ x))
            (v1ToLspace p G r (cV1 ⟨2 * k.val + 1, by omega⟩)))) := funext fun x => by
      rw [hwbar_eq]
      dsimp only [formula]
      rw [map_add, map_add, map_add, map_add, map_sum, map_sum]
      have htrip0' : χ (EspaceToPspace p h3 r
          (∑ a : Fin mW, ∑ b' : Fin mW, ∑ c : Fin mW,
            (W.c (a.succ, b'.succ, c.succ) : ZMod p) •
              tripV1Espace h3 r (cV1 a + linV1 a x) (cV1 b' + linV1 b' x)
                (cV1 c + linV1 c x))) = 0 := by
        simp only [map_sum, map_smul, EspaceToPspace_tripV1Espace, map_zero, smul_zero,
          Finset.sum_const_zero]
      rw [htrip0', add_zero]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, map_smul, smul_eq_mul, EspaceToPspace_pairV1Espace]
      congr 1
      rw [map_add, map_add, map_add, LinearMap.add_apply, map_add, map_add, map_add,
        map_add, map_add, hχS _ (hlinV1_S _ x) _ (hlinV1_S _ x), add_zero, add_assoc]
    rw [hfun]
    refine (HasPolyDeg.linear ((χ.comp (EspaceToPspace p h3 r)).comp linPow)).add
      (HasPolyDeg.sum Finset.univ fun k _ => HasPolyDeg.smul (f k : ZMod p) ?_)
    let u0 := v1ToLspace p G r (cV1 ⟨2 * k.val, by omega⟩)
    let v0 := v1ToLspace p G r (cV1 ⟨2 * k.val + 1, by omega⟩)
    let L1 : (Fin (boxDim cov mW) → ZMod p) →ₗ[ZMod p] ZMod p :=
      (χ.comp (betaPlus p h3 r u0)).comp
        ((v1ToLspace p G r).comp (linV1 ⟨2 * k.val + 1, by omega⟩))
    let L2 : (Fin (boxDim cov mW) → ZMod p) →ₗ[ZMod p] ZMod p :=
      (χ.comp ((betaPlus p h3 r).flip v0)).comp
        ((v1ToLspace p G r).comp (linV1 ⟨2 * k.val, by omega⟩))
    exact (((HasPolyDeg.const _).mono (Nat.zero_le 1)).add (HasPolyDeg.linear L1)).add
      (HasPolyDeg.linear L2)
  · intro χ
    have hfun : (fun x => χ (EspaceToPspace p h3 r
        (evalBoxModP h3 eD hr hq hq_pos W hpr1_n f cov eΩ lam1 x))) =
      fun x => χ (EspaceToPspace p h3 r (linPow x)) +
        ∑ k : Fin q, (f k : ZMod p) *
          χ (EspaceToPspace p h3 r (pairV1Espace h3 eD hr
            (cV1 ⟨2 * k.val, by omega⟩ + linV1 ⟨2 * k.val, by omega⟩ x)
            (cV1 ⟨2 * k.val + 1, by omega⟩ + linV1 ⟨2 * k.val + 1, by omega⟩ x))) :=
      funext fun x => by
      rw [hwbar_eq]; dsimp only [formula]
      rw [map_add, map_add, map_add, map_add]
      have htrip0' : χ (EspaceToPspace p h3 r
          (∑ a : Fin mW, ∑ b' : Fin mW, ∑ c : Fin mW,
            (W.c (a.succ, b'.succ, c.succ) : ZMod p) •
              tripV1Espace h3 r (cV1 a + linV1 a x)
                (cV1 b' + linV1 b' x) (cV1 c + linV1 c x))) = 0 := by
        simp only [map_sum, map_smul, EspaceToPspace_tripV1Espace, map_zero, smul_zero,
          Finset.sum_const_zero]
      rw [htrip0', add_zero, map_sum, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by rw [map_smul, map_smul, smul_eq_mul]
    rw [hfun]
    let Bχ : V1Space p G →ₗ[ZMod p] V1Space p G →ₗ[ZMod p] ZMod p :=
      LinearMap.mk₂ (ZMod p) (fun u v => χ (EspaceToPspace p h3 r (pairV1Espace h3 eD hr u v)))
        (fun a b c => by simp) (fun c a b => by simp)
        (fun a b c => by simp) (fun c a b => by simp)
    exact ((HasPolyDeg.linear
      ((χ.comp (EspaceToPspace p h3 r)).comp linPow)).mono (by norm_num)).add
      (HasPolyDeg.sum Finset.univ fun k _ =>
        HasPolyDeg.smul (f k : ZMod p) (hasPolyDeg_bilin_affine Bχ _ _ _ _))
  · intro τ
    have hfun : (fun x => τ (evalBoxModP h3 eD hr hq hq_pos W hpr1_n f cov eΩ lam1 x)) =
      fun x => τ (linPow x) +
        (∑ k : Fin q, (f k : ZMod p) *
          τ (pairV1Espace h3 eD hr
            (cV1 ⟨2 * k.val, by omega⟩ + linV1 ⟨2 * k.val, by omega⟩ x)
            (cV1 ⟨2 * k.val + 1, by omega⟩ + linV1 ⟨2 * k.val + 1, by omega⟩ x))) +
        (∑ a : Fin mW, ∑ b' : Fin mW, ∑ c : Fin mW, (W.c (a.succ, b'.succ, c.succ) : ZMod p) *
          τ (tripV1Espace h3 r (cV1 a + linV1 a x) (cV1 b' + linV1 b' x)
            (cV1 c + linV1 c x))) := funext fun x => by
      rw [hwbar_eq]; dsimp only [formula]
      rw [map_add, map_add, map_sum, map_sum]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun c _ => by rw [map_smul, smul_eq_mul]
    rw [hfun]
    let Bτ : V1Space p G →ₗ[ZMod p] V1Space p G →ₗ[ZMod p] ZMod p :=
      LinearMap.mk₂ (ZMod p) (fun u v => τ (pairV1Espace h3 eD hr u v))
        (fun a b c => by simp) (fun c a b => by simp)
        (fun a b c => by simp) (fun c a b => by simp)
    let Tτ :
        V1Space p G →ₗ[ZMod p] V1Space p G →ₗ[ZMod p] V1Space p G →ₗ[ZMod p] ZMod p :=
      LinearMap.mk₂ (ZMod p) (fun u v => τ.comp (tripV1Espace h3 r u v))
        (fun a b c => by ext z; simp) (fun c a b => by ext z; simp)
        (fun a b c => by ext z; simp) (fun c a b => by ext z; simp)
    exact (((HasPolyDeg.linear (τ.comp linPow)).mono (by norm_num)).add
      (HasPolyDeg.sum Finset.univ fun k _ =>
        HasPolyDeg.smul (f k : ZMod p)
          ((hasPolyDeg_bilin_affine Bτ _ _ _ _).mono (by norm_num)))).add
      (HasPolyDeg.sum Finset.univ fun a _ =>
        HasPolyDeg.sum Finset.univ fun b' _ =>
          HasPolyDeg.sum Finset.univ fun c _ =>
            HasPolyDeg.smul (W.c (a.succ, b'.succ, c.succ) : ZMod p)
              (hasPolyDeg_trilin_affine Tτ _ _ _ _ _ _))

/-- **Elementary `F` box bound (Lemma 3.1):** whenever `pF = ⊥` (i.e., `F` has exponent `p`),
inside every `y`-row box `ℬ(λ₁)` we have
`Nat.card (BoxDomain cov mW hm) ≤`
`p ^ (dI p h3 r S + 2 * deltaI p h3 r) * Nat.card F * #{evalBox = 1}`. -/
theorem box_bound_of_pF_bot [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {mW q : ℕ} (hq : 2 * q ≤ mW) (hq_pos : 0 < q) (W : WordForm mW)
    (hpr1_n : ((p ^ (r + 1) : ℕ) : ℤ) ∣ W.n) (f : Fin q → ℤ)
    (hdiv : ∀ i : Fin mW, (p : ℤ) ∣ W.b i)
    {y : G} {S : Submodule (ZMod p) (Lspace p G r)} (cov : ContractionCover p r y S)
    (lam1 : YRow cov mW (by omega))
    (hpF : (powMonoidHom p :
      ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩)
        (QuotientGroup.mk' (commutator G) y) →* _).range = ⊥) :
    Nat.card (BoxDomain cov mW (by omega)) ≤
      p ^ (dI p h3 r S + 2 * deltaI p h3 r) *
        Nat.card (ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) (QuotientGroup.mk' (commutator G) y)) *
        Nat.card {b : BoxDomain cov mW (by omega) //
          evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1} := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ cov.M) := ⟨pow_ne_zero cov.M hp.ne_zero⟩
  let hm : 0 < mW := by omega
  let yV := QuotientGroup.mk' (commutator G) y
  let F := ContrF h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
  -- Since `pF = ⊥`, `ModPVec.mk p : F → ModPVec p F` is injective and `|F| = p ^ (t + δ)`.
  have hmk_inj : ∀ z : F, ModPVec.mk p z = 0 → z = 1 := fun z hz => by
    obtain ⟨w, hw⟩ := (ModPVec.mk_eq_zero_iff p z).mp hz
    have hmem : z ∈ (powMonoidHom p : F →* F).range := ⟨w, hw⟩
    rw [hpF] at hmem; exact Subgroup.mem_bot.mp hmem
  have hcard_F : Nat.card F = p ^ (tI p h3 r + deltaI p h3 r) := by
    have h1 : Nat.card (ModPVec p F) = p ^ (tI p h3 r + deltaI p h3 r) := by
      rw [ModPVec.card_eq_pow_finrank, finrank_contrF_modP h3 eD hr hpr1_n]
    rw [← h1, ModPVec.card_eq_card_quot, hpF]
    exact (Nat.card_congr (QuotientGroup.quotientBot).toEquiv).symm
  obtain ⟨eΩ⟩ := exists_omega_mulEquiv (p := p) (G := G) r
  obtain ⟨fLin, fQuad, fCub, hfLinS, hsep⟩ := exists_adapted_espace_functionals h3 eD r S
  obtain ⟨hfactor, hwbar0, hdeg1, hdeg2, hdeg3⟩ :=
    evalBox_modP_factor_and_deg h3 eD hr hq hq_pos W hpr1_n f hdiv cov eΩ lam1
  let eqv := espaceEquivContrFModP h3 eD hr hpr1_n (f ⟨0, hq_pos⟩) yV
  let wbar := evalBoxModP h3 eD hr hq hq_pos W hpr1_n f cov eΩ lam1
  -- Pack all `t + δ` polynomial equations into one `Fintype` family.
  let ι := (Fin (tI p h3 r - dI p h3 r S) ⊕ Fin (dI p h3 r S)) ⊕ Fin (deltaI p h3 r)
  let degs : ι → ℕ := fun i => match i with
    | Sum.inl (Sum.inl _) => 1
    | Sum.inl (Sum.inr _) => 2
    | Sum.inr _ => 3
  let eqs : ι → (Fin (boxDim cov mW) → ZMod p) → ZMod p := fun i x => match i with
    | Sum.inl (Sum.inl a) => fLin a (EspaceToPspace p h3 r (wbar x))
    | Sum.inl (Sum.inr b) => fQuad b (EspaceToPspace p h3 r (wbar x))
    | Sum.inr c => fCub c (wbar x)
  have heqs_deg : ∀ i, HasPolyDeg (degs i) (eqs i) := fun i => by
    cases i with
    | inl ab => cases ab with
      | inl a => exact hdeg1 (fLin a) (hfLinS a)
      | inr b => exact hdeg2 (fQuad b)
    | inr c => exact hdeg3 (fCub c)
  have heqs_zero : ∀ i, eqs i 0 = 0 := fun i => by
    cases i with
    | inl ab => cases ab with
      | inl a =>
        change fLin a (EspaceToPspace p h3 r (wbar 0)) = 0
        dsimp only [wbar]; rw [hwbar0, map_zero, map_zero]
      | inr b =>
        change fQuad b (EspaceToPspace p h3 r (wbar 0)) = 0
        dsimp only [wbar]; rw [hwbar0, map_zero, map_zero]
    | inr c => change fCub c (wbar 0) = 0; dsimp only [wbar]; rw [hwbar0, map_zero]
  have hsum_deg : (∑ i : ι, degs i) = tI p h3 r + dI p h3 r S + 3 * deltaI p h3 r := by
    have hd_le : dI p h3 r S ≤ tI p h3 r := dI_le_tI h3 r S
    simp only [ι, degs, Fintype.sum_sum_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    omega
  have hzeros := HasPolyDeg.card_zeros_ge heqs_deg heqs_zero
  rw [hsum_deg] at hzeros
  -- Transfer via `card_pullback_mul` on `boxModP`.
  have hpull := card_pullback_mul (boxModP cov hm eΩ) (boxModP_surjective cov hm eΩ)
    (fun z => ∀ i : ι, eqs i (toAdd z) = 0)
  have hcard_X :
      Nat.card (Multiplicative (Fin (boxDim cov mW) → ZMod p)) = p ^ boxDim cov mW := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have hcard_filt : Nat.card {z : Multiplicative (Fin (boxDim cov mW) → ZMod p) //
      ∀ i : ι, eqs i (toAdd z) = 0} =
      (Finset.univ.filter fun x : Fin (boxDim cov mW) → ZMod p =>
        ∀ i : ι, eqs i x = 0).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hc := Fintype.card_congr (Equiv.subtypeEquiv Multiplicative.toAdd
      (p := fun z => ∀ i : ι, eqs i (toAdd z) = 0) (q := fun x => ∀ i : ι, eqs i x = 0)
      fun _ => Iff.rfl)
    simpa [Fintype.card_subtype] using hc
  have himp : ∀ b : BoxDomain cov mW hm,
      (∀ i : ι, eqs i (toAdd (boxModP cov hm eΩ b)) = 0) →
      evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1 := fun b hb => by
    have hwb0 : wbar (toAdd (boxModP cov hm eΩ b)) = 0 :=
      hsep _ (fun a => hb (Sum.inl (Sum.inl a))) (fun j => hb (Sum.inl (Sum.inr j)))
        (fun c => hb (Sum.inr c))
    have hfb : eqv.symm (ModPVec.mk p (evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b)) = 0 :=
      (hfactor b).trans hwb0
    have hmk0 : ModPVec.mk p (evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b) = 0 := by
      have h1 := congrArg eqv hfb
      rw [eqv.apply_symm_apply, map_zero] at h1
      exact h1
    exact hmk_inj _ hmk0
  have hsub_le : Nat.card {b : BoxDomain cov mW hm //
        ∀ i : ι, eqs i (toAdd (boxModP cov hm eΩ b)) = 0} ≤
      Nat.card {b : BoxDomain cov mW hm //
        evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1} :=
    Nat.card_le_card_of_injective (fun b => ⟨b.1, himp b.1 b.2⟩)
      fun a b h => Subtype.ext (congrArg
        (fun z : {b : BoxDomain cov mW hm //
          evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1} => z.1) h)
  have hpos_X : 0 < p ^ boxDim cov mW := pow_pos hp.pos _
  have hpow_split : p ^ (tI p h3 r + dI p h3 r S + 3 * deltaI p h3 r) =
      p ^ (dI p h3 r S + 2 * deltaI p h3 r) * Nat.card F := by
    rw [hcard_F, ← pow_add]; congr 1; ring
  refine Nat.le_of_mul_le_mul_left ?_ hpos_X
  calc p ^ boxDim cov mW * Nat.card (BoxDomain cov mW hm)
      ≤ p ^ (tI p h3 r + dI p h3 r S + 3 * deltaI p h3 r) *
          (Finset.univ.filter fun x : Fin (boxDim cov mW) → ZMod p =>
            ∀ i : ι, eqs i x = 0).card *
          Nat.card (BoxDomain cov mW hm) := Nat.mul_le_mul_right _ hzeros
    _ = p ^ (tI p h3 r + dI p h3 r S + 3 * deltaI p h3 r) *
          (Nat.card (BoxDomain cov mW hm) *
            Nat.card {z : Multiplicative (Fin (boxDim cov mW) → ZMod p) //
              ∀ i : ι, eqs i (toAdd z) = 0}) := by rw [hcard_filt]; ring
    _ = p ^ (tI p h3 r + dI p h3 r S + 3 * deltaI p h3 r) *
          (p ^ boxDim cov mW * Nat.card {b : BoxDomain cov mW hm //
            ∀ i : ι, eqs i (toAdd (boxModP cov hm eΩ b)) = 0}) := by rw [← hpull, hcard_X]
    _ ≤ p ^ (tI p h3 r + dI p h3 r S + 3 * deltaI p h3 r) *
          (p ^ boxDim cov mW * Nat.card {b : BoxDomain cov mW hm //
            evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1}) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsub_le)
    _ = p ^ boxDim cov mW * (p ^ (dI p h3 r S + 2 * deltaI p h3 r) * Nat.card F *
          Nat.card {b : BoxDomain cov mW hm //
            evalBox h3 eD hr hq hq_pos W hpr1_n f cov lam1 b = 1}) := by rw [hpow_split]; ring

/-- **Full contraction `ρ = t` forces `pF = ⊥` (Lemma 3.2):**
uses `IntermSlice.exists_pow_pairPowE_eq_pow`! -/
theorem pF_bot_of_rho_eq_t [Finite G] (hP : IsPGroup p G)
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (eD : thirdLayer (⊤ : Subgroup G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    {r : ℕ} (hr : 1 ≤ r) {n : ℤ} (hn : ((p ^ (r + 1) : ℕ) : ℤ) ∣ n)
    {u : ℤ} (hu : ¬ (p : ℤ) ∣ u) (yV : G ⧸ commutator G)
    (hρ : rhoI p h3 r (lspaceMk p r yV) = tI p h3 r) :
    (powMonoidHom p : ContrF h3 eD hr hn u yV →* ContrF h3 eD hr hn u yV).range = ⊥ := by
  let := ESubCommGroup p h3 r
  have hsurj : Function.Surjective (betaPlus p h3 r (lspaceMk p r yV)) := by
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq hρ
  rw [eq_bot_iff]
  rintro x ⟨z, rfl⟩
  obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective (contrKer h3 eD hr hn u yV) z
  obtain ⟨g, hg⟩ := exists_pow_pairPowE_eq_pow hP h3 eD hr hu yV hsurj e
  refine Subgroup.mem_bot.mpr ?_
  change contrMk h3 eD hr hn u yV e ^ p = 1
  rw [← map_pow, ← hg]
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_right ⟨_, ⟨g, rfl⟩, rfl⟩)

end ElementaryBound

end AmitClass3Rank2
