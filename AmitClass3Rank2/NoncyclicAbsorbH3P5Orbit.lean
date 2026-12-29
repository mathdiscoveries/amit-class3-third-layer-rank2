/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.NoncyclicAbsorbH3Split
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Case `h = 3`, `p ≥ 5` (Part 1): `sl₃` regular elliptic orbits and pure-integer counts

Pure-integer (`ℤ`, zero `ℂ`) foundations for Theorem N14 (`p ≥ 5`, `h = 3`, `β(V, K) = 0`):
- Cayley-Hamilton on `sl₃`, companion conjugation, centralizer size `p³ - 1`, and orbit size;
- Pure-integer centered counts `HInt`, `NInt` and the projective-line identity;
- For regular elliptic `M`, vanishing of `HInt M (blockDiag12 μ A₂)` when `det(μ I₂ - A₂) ≠ 0`,
  the count `countGLZero_N1` and positivity of `HInt M J3Mat`. The module also gives the `sl₃`
  trichotomy for `A² ≠ 0` (`5 ≤ p`).
-/

public section

namespace AmitClass3Rank2

open Matrix

section BasicSl3

variable {R : Type*} [CommRing R]

/-- Companion matrix in `sl₃` with `minor2Sum = q`, `det = d`, `trace = 0`. -/
@[expose] def companionSl3 (q d : R) : Matrix (Fin 3) (Fin 3) R :=
  ![![0, 0, d], ![1, 0, -q], ![0, 1, 0]]

theorem companionSl3_trace (q d : R) : (companionSl3 q d).trace = 0 := by
  rw [Matrix.trace_fin_three]
  simp [companionSl3]

theorem companionSl3_minor2Sum (q d : R) : minor2Sum (companionSl3 q d) = q := by
  simp [minor2Sum, companionSl3]

theorem companionSl3_det (q d : R) : (companionSl3 q d).det = d := by
  rw [Matrix.det_fin_three]
  simp [companionSl3]

/-- Determinant of `M - μ • 1` for any `3 × 3` matrix. -/
theorem det_sub_smul_one (M : Matrix (Fin 3) (Fin 3) R) (μ : R) :
    (M - μ • (1 : Matrix (Fin 3) (Fin 3) R)).det =
      M.det - minor2Sum M * μ + M.trace * μ ^ 2 - μ ^ 3 := by
  rw [Matrix.det_fin_three, Matrix.det_fin_three, Matrix.trace_fin_three]
  simp only [minor2Sum, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Fin.isValue, Fin.reduceEq, ite_true, ite_false, mul_one, mul_zero, sub_zero]
  ring

theorem det_sub_smul_one_sl3 {M : Matrix (Fin 3) (Fin 3) R} (htr : M.trace = 0) (μ : R) :
    (M - μ • (1 : Matrix (Fin 3) (Fin 3) R)).det = M.det - minor2Sum M * μ - μ ^ 3 := by
  rw [det_sub_smul_one, htr]
  ring

/-- Cayley-Hamilton in `sl₃`: `M ^ 3 + minor2Sum M • M - M.det • 1 = 0`. -/
theorem cayley_hamilton_sl3 {M : Matrix (Fin 3) (Fin 3) R} (htr : M.trace = 0) :
    M ^ 3 + minor2Sum M • M - M.det • (1 : Matrix (Fin 3) (Fin 3) R) = 0 := by
  rw [Matrix.trace_fin_three] at htr
  have h22 : M 2 2 = -(M 0 0 + M 1 1) := eq_neg_of_add_eq_zero_right (by linear_combination htr)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, pow_zero, Matrix.mul_apply, Fin.sum_univ_three, Matrix.det_fin_three,
      minor2Sum, h22] <;> ring

theorem minor2Sum_smul (c : R) (M : Matrix (Fin 3) (Fin 3) R) :
    minor2Sum (c • M) = c ^ 2 * minor2Sum M := by
  simp only [minor2Sum, Matrix.smul_apply, smul_eq_mul]
  ring

theorem minor2Sum_transpose (M : Matrix (Fin 3) (Fin 3) R) : minor2Sum Mᵀ = minor2Sum M := by
  simp only [minor2Sum, Matrix.transpose_apply]
  ring

end BasicSl3

section RegElliptic

variable {p : ℕ} [Fact p.Prime]

/-- Regular elliptic matrix in `sl₃(𝔽_p)`: trace-free with no `𝔽_p`-eigenvalue. -/
@[expose] def IsRegElliptic (M : Matrix (Fin 3) (Fin 3) (ZMod p)) : Prop :=
  M.trace = 0 ∧ ∀ v : Fin 3 → ZMod p, v ≠ 0 → ∀ μ : ZMod p, M *ᵥ v ≠ μ • v

theorem isRegElliptic_iff_cubic {M : Matrix (Fin 3) (Fin 3) (ZMod p)} :
    IsRegElliptic M ↔ M.trace = 0 ∧ ∀ μ : ZMod p, μ ^ 3 + minor2Sum M * μ - M.det ≠ 0 := by
  constructor
  · rintro ⟨htr, hno⟩
    refine ⟨htr, fun μ h0 => ?_⟩
    have hdet : (M - μ • (1 : Matrix (Fin 3) (Fin 3) (ZMod p))).det = 0 := by
      rw [det_sub_smul_one_sl3 htr]
      linear_combination -h0
    obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have h1 : M *ᵥ v = μ • v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hMv
      exact hMv
    exact hno v hv μ h1
  · rintro ⟨htr, hcub⟩
    refine ⟨htr, fun v hv μ hMv => ?_⟩
    have h0 : (M - μ • (1 : Matrix (Fin 3) (Fin 3) (ZMod p))) *ᵥ v = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hMv, sub_self]
    have hdet : (M - μ • (1 : Matrix (Fin 3) (Fin 3) (ZMod p))).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, h0⟩
    rw [det_sub_smul_one_sl3 htr] at hdet
    exact hcub μ (by linear_combination -hdet)

theorem isRegElliptic_det_ne_zero {M : Matrix (Fin 3) (Fin 3) (ZMod p)} (hM : IsRegElliptic M) :
    M.det ≠ 0 := by
  have h := (isRegElliptic_iff_cubic.mp hM).2 0
  simpa using h

theorem isRegElliptic_conj {M : Matrix (Fin 3) (Fin 3) (ZMod p)} (hM : IsRegElliptic M)
    (g : GL (Fin 3) (ZMod p)) : IsRegElliptic (g.1 * M * g⁻¹.1) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.trace_mul_cycle, show g⁻¹.1 * g.1 = 1 from g.inv_mul, Matrix.one_mul, hM.1]
  · intro v hv μ hMv
    have hw : g⁻¹.1 *ᵥ v ≠ 0 := by
      intro h0
      apply hv
      have := congrArg (g.1 *ᵥ ·) h0
      rw [Matrix.mulVec_mulVec, show g.1 * g⁻¹.1 = 1 from g.mul_inv, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      exact this
    have h1 : M *ᵥ (g⁻¹.1 *ᵥ v) = μ • (g⁻¹.1 *ᵥ v) := by
      have := congrArg (g⁻¹.1 *ᵥ ·) hMv
      simp only [Matrix.mulVec_mulVec, Matrix.mulVec_smul] at this
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, show g⁻¹.1 * g.1 = 1 from g.inv_mul,
        Matrix.one_mul, ← Matrix.mulVec_mulVec] at this
      exact this
    exact hM.2 _ hw μ h1

theorem isRegElliptic_smul {M : Matrix (Fin 3) (Fin 3) (ZMod p)} (hM : IsRegElliptic M)
    {c : ZMod p} (hc : c ≠ 0) : IsRegElliptic (c • M) := by
  refine ⟨by rw [Matrix.trace_smul, hM.1, smul_zero], fun v hv μ hMv => ?_⟩
  rw [Matrix.smul_mulVec] at hMv
  have h1 : M *ᵥ v = (c⁻¹ * μ) • v := by
    rw [mul_smul, ← hMv, smul_smul, inv_mul_cancel₀ hc, one_smul]
  exact hM.2 v hv (c⁻¹ * μ) h1

theorem isRegElliptic_transpose {M : Matrix (Fin 3) (Fin 3) (ZMod p)} (hM : IsRegElliptic M) :
    IsRegElliptic Mᵀ := by
  rw [isRegElliptic_iff_cubic] at hM ⊢
  rw [Matrix.trace_transpose, minor2Sum_transpose, Matrix.det_transpose]
  exact hM

theorem trace_conj (g : GL (Fin 3) (ZMod p)) (M : Matrix (Fin 3) (Fin 3) (ZMod p)) :
    (g.1 * M * g⁻¹.1).trace = M.trace := by
  rw [Matrix.trace_mul_cycle, show g⁻¹.1 * g.1 = 1 from g.inv_mul, Matrix.one_mul]

theorem det_conj (g : GL (Fin 3) (ZMod p)) (M : Matrix (Fin 3) (Fin 3) (ZMod p)) :
    (g.1 * M * g⁻¹.1).det = M.det := by
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    show g.1 * g⁻¹.1 = 1 from g.mul_inv, Matrix.det_one, one_mul]

theorem minor2Sum_conj (hp : 3 ≤ p) (g : GL (Fin 3) (ZMod p))
    (M : Matrix (Fin 3) (Fin 3) (ZMod p)) : minor2Sum (g.1 * M * g⁻¹.1) = minor2Sum M := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hdet : ∀ μ : ZMod p,
      (g.1 * M * g⁻¹.1 - μ • (1 : Matrix (Fin 3) (Fin 3) (ZMod p))).det =
      (M - μ • (1 : Matrix (Fin 3) (Fin 3) (ZMod p))).det := fun μ => by
    have heq : g.1 * M * g⁻¹.1 - μ • (1 : Matrix (Fin 3) (Fin 3) (ZMod p)) =
        g.1 * (M - μ • 1) * g⁻¹.1 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        show g.1 * g⁻¹.1 = 1 from g.mul_inv]
    rw [heq, det_conj]
  have h1 := hdet 1
  have hm1 := hdet (-1)
  rw [det_sub_smul_one, det_sub_smul_one, det_conj, trace_conj] at h1 hm1
  have hdiff : (2 : ZMod p) * (minor2Sum (g.1 * M * g⁻¹.1) - minor2Sum M) = 0 := by
    linear_combination hm1 - h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left h2)

/-- Cross product in `𝔽_p³`. -/
@[expose] def cross3 (u v : Fin 3 → ZMod p) : Fin 3 → ZMod p :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

theorem dotProduct_cross3_left (u v : Fin 3 → ZMod p) : cross3 u v ⬝ᵥ u = 0 := by
  simp [cross3, dotProduct, Fin.sum_univ_three]
  ring

theorem dotProduct_cross3_right (u v : Fin 3 → ZMod p) : cross3 u v ⬝ᵥ v = 0 := by
  simp [cross3, dotProduct, Fin.sum_univ_three]
  ring

theorem cross3_eq_zero_iff {u v : Fin 3 → ZMod p} (hu : u ≠ 0) :
    cross3 u v = 0 ↔ ∃ μ : ZMod p, v = μ • u := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply] at h0 h1 h2
    by_cases hu0 : u 0 ≠ 0
    · refine ⟨v 0 / u 0, funext fun i => ?_⟩
      fin_cases i
      · simp [div_mul_cancel₀ _ hu0]
      · change v 1 = v 0 / u 0 * u 1
        apply mul_left_cancel₀ hu0
        rw [← mul_assoc, mul_div_cancel₀ _ hu0]
        linear_combination h2
      · change v 2 = v 0 / u 0 * u 2
        apply mul_left_cancel₀ hu0
        rw [← mul_assoc, mul_div_cancel₀ _ hu0]
        linear_combination -h1
    · push Not at hu0
      by_cases hu1 : u 1 ≠ 0
      · refine ⟨v 1 / u 1, funext fun i => ?_⟩
        fin_cases i
        · change v 0 = v 1 / u 1 * u 0
          rw [hu0, mul_zero]
          apply mul_left_cancel₀ hu1
          rw [mul_zero]
          linear_combination -h2 + hu0 * v 1
        · simp [div_mul_cancel₀ _ hu1]
        · change v 2 = v 1 / u 1 * u 2
          apply mul_left_cancel₀ hu1
          rw [← mul_assoc, mul_div_cancel₀ _ hu1]
          linear_combination h0
      · push Not at hu1
        have hu2 : u 2 ≠ 0 := by
          intro hu2; apply hu; funext i; fin_cases i <;> simp [hu0, hu1, hu2]
        refine ⟨v 2 / u 2, funext fun i => ?_⟩
        fin_cases i
        · change v 0 = v 2 / u 2 * u 0
          rw [hu0, mul_zero]
          apply mul_left_cancel₀ hu2
          rw [mul_zero]
          linear_combination h1 + hu0 * v 2
        · change v 1 = v 2 / u 2 * u 1
          rw [hu1, mul_zero]
          apply mul_left_cancel₀ hu2
          rw [mul_zero]
          linear_combination -h0 + hu1 * v 2
        · simp [div_mul_cancel₀ _ hu2]
  · rintro ⟨μ, rfl⟩
    funext i
    fin_cases i <;> simp [cross3] <;> ring

theorem det_ofCols_eq_dot_cross (u v w : Fin 3 → ZMod p) :
    (Matrix.of ![u, v, w])ᵀ.det = cross3 u v ⬝ᵥ w := by
  rw [Matrix.det_transpose, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, cross3, dotProduct, Fin.sum_univ_three]
  ring

/-- For regular elliptic `M` and `v ≠ 0`, `(v, M v, M² v)` is a basis of `𝔽_p³`. -/
theorem regElliptic_cyclic_det_ne_zero {M : Matrix (Fin 3) (Fin 3) (ZMod p)}
    (hM : IsRegElliptic M) {v : Fin 3 → ZMod p} (hv : v ≠ 0) :
    (Matrix.of ![v, M *ᵥ v, (M ^ 2) *ᵥ v])ᵀ.det ≠ 0 := by
  rw [det_ofCols_eq_dot_cross]
  set ℓ := cross3 v (M *ᵥ v) with hℓ_def
  have hℓ : ℓ ≠ 0 := by
    intro h0
    obtain ⟨μ, hμ⟩ := (cross3_eq_zero_iff hv).mp h0
    exact hM.2 v hv μ hμ
  intro hdot
  have h1 : (Mᵀ *ᵥ ℓ) ⬝ᵥ v = 0 := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    exact dotProduct_cross3_right v (M *ᵥ v)
  have h2 : (Mᵀ *ᵥ ℓ) ⬝ᵥ (M *ᵥ v) = 0 := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm,
      Matrix.mulVec_mulVec, ← sq]
    exact hdot
  have h3 : ∀ w : Fin 3 → ZMod p, w ⬝ᵥ v = 0 → w ⬝ᵥ (M *ᵥ v) = 0 →
      ∃ μ : ZMod p, w = μ • ℓ := by
    intro w hw1 hw2
    have hcr : cross3 ℓ w = 0 := by
      -- Since `v` and `M v` are linearly independent and both orthogonal to `ℓ` and `w`,
      -- `w` is a multiple of `ℓ` (from `v × (M v) = ℓ` and vector triple product `(v × M v) × w`).
      have hvtp : ∀ a b c : Fin 3 → ZMod p,
          cross3 (cross3 a b) c = (a ⬝ᵥ c) • b - (b ⬝ᵥ c) • a := by
        intro a b c
        funext i
        fin_cases i <;> simp [cross3, dotProduct, Fin.sum_univ_three] <;> ring
      rw [hℓ_def, hvtp, dotProduct_comm v w, hw1, dotProduct_comm (M *ᵥ v) w, hw2]
      simp
    exact (cross3_eq_zero_iff hℓ).mp hcr
  obtain ⟨μ, hμ⟩ := h3 (Mᵀ *ᵥ ℓ) h1 h2
  exact (isRegElliptic_transpose hM).2 ℓ hℓ μ hμ

/-- Every regular elliptic `M` is `GL₃`-conjugate to `companionSl3 (minor2Sum M) M.det`. -/
theorem regElliptic_conj_companion {M : Matrix (Fin 3) (Fin 3) (ZMod p)} (hM : IsRegElliptic M) :
    ∃ g : GL (Fin 3) (ZMod p), g.1 * companionSl3 (minor2Sum M) M.det * g⁻¹.1 = M := by
  let v : Fin 3 → ZMod p := ![1, 0, 0]
  have hv : v ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  let P : Matrix (Fin 3) (Fin 3) (ZMod p) := (Matrix.of ![v, M *ᵥ v, (M ^ 2) *ᵥ v])ᵀ
  have hP : IsUnit P.det := isUnit_iff_ne_zero.mpr (regElliptic_cyclic_det_ne_zero hM hv)
  let g : GL (Fin 3) (ZMod p) := Matrix.GeneralLinearGroup.mkOfDetNeZero P
    (isUnit_iff_ne_zero.mp hP)
  refine ⟨g, ?_⟩
  have hmul : P * companionSl3 (minor2Sum M) M.det = M * P := by
    have hch := cayley_hamilton_sl3 hM.1
    have hM3v : M *ᵥ ((M ^ 2) *ᵥ v) = M.det • v - minor2Sum M • (M *ᵥ v) := by
      have h0 : (M ^ 3 + minor2Sum M • M - M.det • 1) *ᵥ v = 0 := by rw [hch, Matrix.zero_mulVec]
      rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, pow_succ', ← Matrix.mulVec_mulVec] at h0
      exact eq_sub_of_add_eq (sub_eq_zero.mp h0)
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    fin_cases j
    · simp [P, companionSl3, Fin.sum_univ_three, Matrix.mulVec, dotProduct]
    · simp [P, companionSl3, Fin.sum_univ_three]
      have hsq : ((M ^ 2) *ᵥ v) i = (M *ᵥ (M *ᵥ v)) i := by rw [sq, ← Matrix.mulVec_mulVec]
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hsq
    · have hi := congrFun hM3v i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] at hi
      simp [P, companionSl3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      linear_combination -hi
  calc g.1 * companionSl3 (minor2Sum M) M.det * g⁻¹.1
      = P * companionSl3 (minor2Sum M) M.det * g⁻¹.1 := rfl
    _ = M * P * g⁻¹.1 := by rw [hmul]
    _ = M * (g.1 * g⁻¹.1) := Matrix.mul_assoc _ _ _
    _ = M := by rw [show g.1 * g⁻¹.1 = 1 from g.mul_inv, Matrix.mul_one]

/-- Two regular elliptic matrices are `GL₃`-conjugate iff they have the same `(minor2Sum, det)`. -/
theorem regElliptic_conj_iff (hp : 3 ≤ p) {M₁ M₂ : Matrix (Fin 3) (Fin 3) (ZMod p)}
    (h1 : IsRegElliptic M₁) (h2 : IsRegElliptic M₂) :
    (∃ g : GL (Fin 3) (ZMod p), g.1 * M₁ * g⁻¹.1 = M₂) ↔
      minor2Sum M₁ = minor2Sum M₂ ∧ M₁.det = M₂.det := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨(minor2Sum_conj hp g M₁).symm, (det_conj g M₁).symm⟩
  · rintro ⟨hq, hd⟩
    obtain ⟨g1, hg1⟩ := regElliptic_conj_companion h1
    obtain ⟨g2, hg2⟩ := regElliptic_conj_companion h2
    refine ⟨g2 * g1⁻¹, ?_⟩
    rw [← hg1, ← hg2, hq, hd]
    simp only [Units.val_mul, _root_.mul_inv_rev, Matrix.mul_assoc]
    have hinv : g1⁻¹.1 * g1.1 = 1 := g1.inv_mul
    calc g2.1 * (g1⁻¹.1 * (g1.1 * (companionSl3 (minor2Sum M₂) M₂.det * (g1⁻¹.1 *
          (g1.1 * g2⁻¹.1)))))
        = g2.1 * ((g1⁻¹.1 * g1.1) * (companionSl3 (minor2Sum M₂) M₂.det *
          ((g1⁻¹.1 * g1.1) * g2⁻¹.1))) := by simp only [Matrix.mul_assoc]
      _ = g2.1 * (companionSl3 (minor2Sum M₂) M₂.det * g2⁻¹.1) := by
          rw [hinv, Matrix.one_mul, Matrix.one_mul]

/-- Any nonzero quadratic polynomial in a regular elliptic matrix `M` is invertible. -/
theorem regElliptic_poly_det_ne_zero {M : Matrix (Fin 3) (Fin 3) (ZMod p)} (hM : IsRegElliptic M)
    {a b c : ZMod p} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    (a • (1 : Matrix (Fin 3) (Fin 3) (ZMod p)) + b • M + c • M ^ 2).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
  have hdep : (Matrix.of ![v, M *ᵥ v, (M ^ 2) *ᵥ v])ᵀ *ᵥ ![a, b, c] = 0 := by
    funext i
    have hi := congrFun h0 i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
      Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Pi.zero_apply] at hi ⊢
    linear_combination hi
  have habc : (![a, b, c] : Fin 3 → ZMod p) ≠ 0 := by
    intro hz
    rcases h with ha | hb | hc
    · exact ha (congrFun hz 0)
    · exact hb (congrFun hz 1)
    · exact hc (congrFun hz 2)
  exact regElliptic_cyclic_det_ne_zero hM hv
    (Matrix.exists_mulVec_eq_zero_iff.mp ⟨![a, b, c], habc, hdep⟩)

/-- Centralizer of a regular elliptic matrix in `GL₃(𝔽_p)` has size `p ^ 3 - 1`. -/
theorem card_centralizer_regElliptic {M : Matrix (Fin 3) (Fin 3) (ZMod p)} (hM : IsRegElliptic M) :
    Nat.card {g : GL (Fin 3) (ZMod p) // g.1 * M * g⁻¹.1 = M} = p ^ 3 - 1 := by
  have hcomm : ∀ g : GL (Fin 3) (ZMod p), g.1 * M * g⁻¹.1 = M ↔ g.1 * M = M * g.1 := fun g => by
    constructor
    · intro h
      calc g.1 * M = g.1 * M * (g⁻¹.1 * g.1) := by rw [g.inv_mul, Matrix.mul_one]
        _ = (g.1 * M * g⁻¹.1) * g.1 := by simp only [Matrix.mul_assoc]
        _ = M * g.1 := by rw [h]
    · intro h; rw [h, Matrix.mul_assoc, g.mul_inv, Matrix.mul_one]
  let v : Fin 3 → ZMod p := ![1, 0, 0]
  have hv : v ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  let P : Matrix (Fin 3) (Fin 3) (ZMod p) := (Matrix.of ![v, M *ᵥ v, (M ^ 2) *ᵥ v])ᵀ
  have hP : P.det ≠ 0 := regElliptic_cyclic_det_ne_zero hM hv
  let e : {t : Fin 3 → ZMod p // t ≠ 0} ≃ {g : GL (Fin 3) (ZMod p) // g.1 * M * g⁻¹.1 = M} :=
    { toFun := fun t =>
        let B := t.1 0 • (1 : Matrix (Fin 3) (Fin 3) (ZMod p)) + t.1 1 • M + t.1 2 • M ^ 2
        have ht : t.1 0 ≠ 0 ∨ t.1 1 ≠ 0 ∨ t.1 2 ≠ 0 := by
          by_contra hall; push Not at hall
          apply t.2; funext i; fin_cases i <;> simp [hall]
        let g := Matrix.GeneralLinearGroup.mkOfDetNeZero B (regElliptic_poly_det_ne_zero hM ht)
        ⟨g, (hcomm g).mpr (by
          change B * M = M * B
          simp only [B, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one, sq, Matrix.mul_assoc])⟩
      invFun := fun g =>
        ⟨P⁻¹ *ᵥ (g.1.1 *ᵥ v), fun h0 => by
          have hg0 : g.1.1 *ᵥ v = 0 := by
            have := congrArg (P *ᵥ ·) h0
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP),
              Matrix.one_mulVec, Matrix.mulVec_zero] at this
            exact this
          have := congrArg (g.1⁻¹.1 *ᵥ ·) hg0
          rw [Matrix.mulVec_mulVec, show g.1⁻¹.1 * g.1.1 = 1 from g.1.inv_mul,
            Matrix.one_mulVec, Matrix.mulVec_zero] at this
          exact hv this⟩
      left_inv := fun t => by
        apply Subtype.ext
        have hmul : P *ᵥ t.1 = (t.1 0 • (1 : Matrix (Fin 3) (Fin 3) (ZMod p)) +
            t.1 1 • M + t.1 2 • M ^ 2) *ᵥ v := by
          rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
            Matrix.smul_mulVec, Matrix.one_mulVec]
          funext i
          simp only [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
            Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          ring
        change P⁻¹ *ᵥ ((t.1 0 • (1 : Matrix (Fin 3) (Fin 3) (ZMod p)) +
          t.1 1 • M + t.1 2 • M ^ 2) *ᵥ v) = t.1
        rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP),
          Matrix.one_mulVec]
      right_inv := fun g => by
        apply Subtype.ext; apply Units.ext
        set t := P⁻¹ *ᵥ (g.1.1 *ᵥ v)
        let B := t 0 • (1 : Matrix (Fin 3) (Fin 3) (ZMod p)) + t 1 • M + t 2 • M ^ 2
        change B = g.1.1
        have hgM : g.1.1 * M = M * g.1.1 := (hcomm g.1).mp g.2
        have hBM : B * M = M * B := by
          simp only [B, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one, sq, Matrix.mul_assoc]
        have hBv : B *ᵥ v = g.1.1 *ᵥ v := by
          have h1 : B *ᵥ v = P *ᵥ t := by
            simp only [B, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
            funext i
            simp only [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
              Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
            ring
          rw [h1, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP),
            Matrix.one_mulVec]
        have hBMv : B *ᵥ (M *ᵥ v) = g.1.1 *ᵥ (M *ᵥ v) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hBM, hgM,
            ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hBv]
        have hBM2v : B *ᵥ ((M ^ 2) *ᵥ v) = g.1.1 *ᵥ ((M ^ 2) *ᵥ v) := by
          calc B *ᵥ ((M ^ 2) *ᵥ v)
              = (B * M) *ᵥ (M *ᵥ v) := by rw [sq, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
            _ = M *ᵥ (B *ᵥ (M *ᵥ v)) := by rw [hBM, ← Matrix.mulVec_mulVec]
            _ = M *ᵥ (g.1.1 *ᵥ (M *ᵥ v)) := by rw [hBMv]
            _ = (g.1.1 * M) *ᵥ (M *ᵥ v) := by rw [Matrix.mulVec_mulVec, ← hgM]
            _ = g.1.1 *ᵥ ((M ^ 2) *ᵥ v) := by
              rw [sq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        have hBP : B * P = g.1.1 * P := by
          ext i j
          fin_cases j
          · exact congrFun hBv i
          · exact congrFun hBMv i
          · exact congrFun hBM2v i
        have h := congrArg (· * P⁻¹) hBP
        simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP)] using h }
  rw [← Nat.card_congr e]
  classical
  have h1 : Fintype.card {t : Fin 3 → ZMod p // t = 0} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun ⟨x, hx⟩ => Subtype.ext hx⟩
  have h2 := Fintype.card_subtype_compl (fun t : Fin 3 → ZMod p => t = 0)
  have hcard : Fintype.card (Fin 3 → ZMod p) = p ^ 3 := by simp [ZMod.card]
  rw [Nat.card_eq_fintype_card]
  change Fintype.card {t : Fin 3 → ZMod p // ¬ (t = 0)} = p ^ 3 - 1
  omega

/-- Cardinality of `GL₃(𝔽_p)`. -/
theorem card_GL3 :
    Nat.card (GL (Fin 3) (ZMod p)) = (p ^ 3 - 1) * (p ^ 3 - p) * (p ^ 3 - p ^ 2) := by
  rw [Matrix.card_GL_field, ZMod.card, Fin.prod_univ_three]
  simp [mul_assoc]

/-- The `GL₃`-conjugacy orbit of `M`. -/
@[expose] def matOrbit (M : Matrix (Fin 3) (Fin 3) (ZMod p)) :
    Finset (Matrix (Fin 3) (Fin 3) (ZMod p)) :=
  Finset.univ.image fun g : GL (Fin 3) (ZMod p) => g.1 * M * g⁻¹.1

/-- Orbit-stabilizer count for any regular elliptic `M`: `|orbit M| = p³ (p - 1)(p² - 1)`. -/
theorem card_matOrbit_regElliptic {M : Matrix (Fin 3) (Fin 3) (ZMod p)} (hM : IsRegElliptic M) :
    (matOrbit M).card = p ^ 3 * (p - 1) * (p ^ 2 - 1) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hfib : ∀ X ∈ matOrbit M,
      (Finset.univ.filter fun g : GL (Fin 3) (ZMod p) => g.1 * M * g⁻¹.1 = X).card = p ^ 3 - 1 := by
    intro X hX
    obtain ⟨g₀, -, rfl⟩ := Finset.mem_image.mp hX
    let φ : {g : GL (Fin 3) (ZMod p) // g.1 * M * g⁻¹.1 = M} ≃
        {g : GL (Fin 3) (ZMod p) // g.1 * M * g⁻¹.1 = g₀.1 * M * g₀⁻¹.1} :=
      { toFun := fun g => ⟨g₀ * g.1, by
          simp only [Units.val_mul, _root_.mul_inv_rev, Matrix.mul_assoc]
          have h := congrArg (g₀.1 * · * g₀⁻¹.1) g.2
          simpa [Matrix.mul_assoc] using h⟩
        invFun := fun g => ⟨g₀⁻¹ * g.1, by
          simp only [Units.val_mul, _root_.mul_inv_rev, Matrix.mul_assoc]
          have h := congrArg (g₀⁻¹.1 * · * g₀.1) g.2
          have h1 : g₀⁻¹.1 * g₀.1 = 1 := g₀.inv_mul
          simpa [Matrix.mul_assoc, h1] using h⟩
        left_inv := fun g => Subtype.ext (by simp)
        right_inv := fun g => Subtype.ext (by simp) }
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_congr φ,
      card_centralizer_regElliptic hM]
  have htot : (Finset.univ : Finset (GL (Fin 3) (ZMod p))).card =
      (matOrbit M).card * (p ^ 3 - 1) := by
    have hsum := Finset.card_eq_sum_card_image
      (fun g : GL (Fin 3) (ZMod p) => g.1 * M * g⁻¹.1) Finset.univ
    change _ = ∑ b ∈ matOrbit M, _ at hsum
    rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have hGL : (Finset.univ : Finset (GL (Fin 3) (ZMod p))).card =
      (p ^ 3 - 1) * (p ^ 3 * (p - 1) * (p ^ 2 - 1)) := by
    have hc := card_GL3 (p := p)
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ] at hc
    rw [hc]
    have h1 : p ^ 3 - p = p * (p ^ 2 - 1) := by
      have h1a : 1 ≤ p ^ 2 := by nlinarith
      have h1b : p ≤ p ^ 3 := by nlinarith
      zify [h1a, h1b]; ring
    have h2 : p ^ 3 - p ^ 2 = p ^ 2 * (p - 1) := by
      have h2a : 1 ≤ p := by omega
      have h2b : p ^ 2 ≤ p ^ 3 := by nlinarith
      zify [h2a, h2b]; ring
    rw [h1, h2]
    ring
  have hp3 : 1 < p ^ 3 := by
    calc 1 < 2 ^ 3 := by decide
      _ ≤ p ^ 3 := Nat.pow_le_pow_left hp 3
  have hpos : 0 < p ^ 3 - 1 := Nat.sub_pos_of_lt hp3
  exact Nat.eq_of_mul_eq_mul_right hpos (by linarith)

end RegElliptic

section OrbitalInt

variable {p : ℕ} [Fact p.Prime]

/-- Number of `h ∈ GL₃(𝔽_p)` with `tr(h M h⁻¹ A) = 0`. -/
@[expose] def countGLZero (M A : Matrix (Fin 3) (Fin 3) (ZMod p)) : ℕ :=
  (Finset.univ.filter fun h : GL (Fin 3) (ZMod p) => (h.1 * M * h⁻¹.1 * A).trace = 0).card

/-- Number of `h ∈ GL₃(𝔽_p)` killing both `M₁` and `M₂` against `A`. -/
@[expose] def countGLZeroPair (M₁ M₂ A : Matrix (Fin 3) (Fin 3) (ZMod p)) : ℕ :=
  (Finset.univ.filter fun h : GL (Fin 3) (ZMod p) =>
    (h.1 * M₁ * h⁻¹.1 * A).trace = 0 ∧ (h.1 * M₂ * h⁻¹.1 * A).trace = 0).card

/-- Centered `GL₃` trace-zero count `H(M, A) = p · #{tr(h M h⁻¹ A) = 0} - |GL₃|`. -/
@[expose] def HInt (M A : Matrix (Fin 3) (Fin 3) (ZMod p)) : ℤ :=
  (p : ℤ) * countGLZero M A - (Fintype.card (GL (Fin 3) (ZMod p)) : ℤ)

/-- Centered orbit trace-zero count `N(M, A) = p · #{X ∈ O_M : tr(X A) = 0} - |O_M|`. -/
@[expose] def NInt (M A : Matrix (Fin 3) (Fin 3) (ZMod p)) : ℤ :=
  (p : ℤ) * ((matOrbit M).filter fun X => (X * A).trace = 0).card - (matOrbit M).card

theorem countGLZero_conj_right (g : GL (Fin 3) (ZMod p))
    (M A : Matrix (Fin 3) (Fin 3) (ZMod p)) :
    countGLZero M (g.1 * A * g⁻¹.1) = countGLZero M A := by
  unfold countGLZero
  refine Finset.card_bij (fun h _ => g⁻¹ * h) (fun h hh => ?_) (fun _ _ _ _ h => mul_left_cancel h)
    (fun h hh => ⟨g * h, ?_, by simp⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    have htr : ((g⁻¹ * h).1 * M * (g⁻¹ * h)⁻¹.1 * A).trace =
        (h.1 * M * h⁻¹.1 * (g.1 * A * g⁻¹.1)).trace := by
      simp only [Units.val_mul, _root_.mul_inv_rev, inv_inv]
      calc (g⁻¹.1 * h.1 * M * (h⁻¹.1 * g.1) * A).trace
          = (g⁻¹.1 * (h.1 * M * h⁻¹.1 * (g.1 * A))).trace := by simp only [Matrix.mul_assoc]
        _ = ((h.1 * M * h⁻¹.1 * (g.1 * A)) * g⁻¹.1).trace := Matrix.trace_mul_comm _ _
        _ = (h.1 * M * h⁻¹.1 * (g.1 * A * g⁻¹.1)).trace := by simp only [Matrix.mul_assoc]
    rw [htr, hh]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    have htr : ((g * h).1 * M * (g * h)⁻¹.1 * (g.1 * A * g⁻¹.1)).trace =
        (h.1 * M * h⁻¹.1 * A).trace := by
      simp only [Units.val_mul, _root_.mul_inv_rev]
      have h1 : g⁻¹.1 * g.1 = 1 := g.inv_mul
      have hstep : g.1 * h.1 * M * (h⁻¹.1 * g⁻¹.1) * (g.1 * A * g⁻¹.1) =
          g.1 * (h.1 * M * h⁻¹.1 * A) * g⁻¹.1 := by
        calc g.1 * h.1 * M * (h⁻¹.1 * g⁻¹.1) * (g.1 * A * g⁻¹.1)
            = g.1 * (h.1 * M * h⁻¹.1 * (g⁻¹.1 * g.1) * A) * g⁻¹.1 := by
              simp only [Matrix.mul_assoc]
          _ = g.1 * (h.1 * M * h⁻¹.1 * A) * g⁻¹.1 := by rw [h1, Matrix.mul_one]
      rw [hstep, trace_conj]
    rw [htr, hh]

theorem HInt_conj_right (g : GL (Fin 3) (ZMod p)) (M A : Matrix (Fin 3) (Fin 3) (ZMod p)) :
    HInt M (g.1 * A * g⁻¹.1) = HInt M A := by
  simp only [HInt, countGLZero_conj_right]

theorem countGLZero_conj_left (g : GL (Fin 3) (ZMod p))
    (M A : Matrix (Fin 3) (Fin 3) (ZMod p)) :
    countGLZero (g.1 * M * g⁻¹.1) A = countGLZero M A := by
  unfold countGLZero
  refine Finset.card_bij (fun h _ => h * g) (fun h hh => ?_) (fun _ _ _ _ h => mul_right_cancel h)
    (fun h hh => ⟨h * g⁻¹, ?_, by simp⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    simpa [Units.val_mul, _root_.mul_inv_rev, Matrix.mul_assoc] using hh
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    have h1 : g⁻¹.1 * g.1 = 1 := g.inv_mul
    have h2 : g.1 * g⁻¹.1 = 1 := g.mul_inv
    simpa [Units.val_mul, _root_.mul_inv_rev, Matrix.mul_assoc, h1, h2] using hh

theorem HInt_conj_left (g : GL (Fin 3) (ZMod p)) (M A : Matrix (Fin 3) (Fin 3) (ZMod p)) :
    HInt (g.1 * M * g⁻¹.1) A = HInt M A := by
  simp only [HInt, countGLZero_conj_left]

theorem countGLZero_smul_left {c : ZMod p} (hc : c ≠ 0)
    (M A : Matrix (Fin 3) (Fin 3) (ZMod p)) : countGLZero (c • M) A = countGLZero M A := by
  unfold countGLZero
  congr 1; ext h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, mul_eq_zero, hc, false_or]

theorem HInt_smul_left {c : ZMod p} (hc : c ≠ 0) (M A : Matrix (Fin 3) (Fin 3) (ZMod p)) :
    HInt (c • M) A = HInt M A := by
  simp only [HInt, countGLZero_smul_left hc]

/-- Pure-integer projective-line identity over `P₁ = {M₁ + t M₂} ∪ {M₂}` (zero `ℂ`). -/
theorem proj_line_int_identity (M₁ M₂ A : Matrix (Fin 3) (Fin 3) (ZMod p)) :
    (p : ℤ) ^ 2 * countGLZeroPair M₁ M₂ A =
      (Fintype.card (GL (Fin 3) (ZMod p)) : ℤ) +
        (∑ t : ZMod p, HInt (M₁ + t • M₂) A) + HInt M₂ A := by
  have hp : (Fintype.card (ZMod p) : ℤ) = p := by simp [ZMod.card]
  have hpoint : ∀ h : GL (Fin 3) (ZMod p),
      (if (h.1 * M₁ * h⁻¹.1 * A).trace = 0 ∧ (h.1 * M₂ * h⁻¹.1 * A).trace = 0
        then (p : ℤ) ^ 2 else 0) =
      1 + (∑ t : ZMod p, ((if (h.1 * (M₁ + t • M₂) * h⁻¹.1 * A).trace = 0 then (p : ℤ) else 0)
        - 1)) + ((if (h.1 * M₂ * h⁻¹.1 * A).trace = 0 then (p : ℤ) else 0) - 1) := by
    intro h
    set x := (h.1 * M₁ * h⁻¹.1 * A).trace
    set y := (h.1 * M₂ * h⁻¹.1 * A).trace
    have hlin : ∀ t : ZMod p, (h.1 * (M₁ + t • M₂) * h⁻¹.1 * A).trace = x + t * y := fun t => by
      simp only [x, y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    simp_rw [hlin]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hp]
    by_cases hy : y = 0
    · by_cases hx : x = 0
      · simp [hx, hy, sq]
        ring
      · simp [hx, hy]
        ring
    · have huniq : (∑ t : ZMod p, if x + t * y = 0 then (p : ℤ) else 0) = p := by
        rw [Finset.sum_eq_single (-x / y)]
        · have h0 : x + (-x / y) * y = 0 := by rw [div_mul_cancel₀ _ hy]; ring
          simp [h0]
        · intro t _ ht
          have hne : x + t * y ≠ 0 := by
            intro h0; apply ht
            have h1 : t * y = -x := eq_neg_of_add_eq_zero_right h0
            rw [← h1, mul_div_cancel_right₀ _ hy]
          simp [hne]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      simp [hy, huniq]
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (GL (Fin 3) (ZMod p)))) rfl
    (fun h _ => hpoint h)
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul] at hsum
  change (countGLZeroPair M₁ M₂ A : ℤ) * (p : ℤ) ^ 2 = _ at hsum
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hsum
  rw [Finset.sum_comm] at hsum
  have hterm : ∀ M : Matrix (Fin 3) (Fin 3) (ZMod p),
      (∑ h : GL (Fin 3) (ZMod p), if (h.1 * M * h⁻¹.1 * A).trace = 0 then (p : ℤ) else 0) =
      (p : ℤ) * countGLZero M A := fun M => by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rfl
  simp_rw [hterm] at hsum
  simp only [HInt]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp]
  rw [hp] at hsum
  linear_combination hsum

/-- `HInt M A = (p ^ 3 - 1) * NInt M A` for regular elliptic `M`. -/
theorem HInt_eq_mul_NInt {M : Matrix (Fin 3) (Fin 3) (ZMod p)} (hM : IsRegElliptic M)
    (A : Matrix (Fin 3) (Fin 3) (ZMod p)) :
    HInt M A = ((p ^ 3 - 1 : ℕ) : ℤ) * NInt M A := by
  have hfib : ∀ X ∈ matOrbit M,
      (Finset.univ.filter fun g : GL (Fin 3) (ZMod p) => g.1 * M * g⁻¹.1 = X).card = p ^ 3 - 1 := by
    intro X hX
    obtain ⟨g₀, -, rfl⟩ := Finset.mem_image.mp hX
    let φ : {g : GL (Fin 3) (ZMod p) // g.1 * M * g⁻¹.1 = M} ≃
        {g : GL (Fin 3) (ZMod p) // g.1 * M * g⁻¹.1 = g₀.1 * M * g₀⁻¹.1} :=
      { toFun := fun g => ⟨g₀ * g.1, by
          simp only [Units.val_mul, _root_.mul_inv_rev, Matrix.mul_assoc]
          have h := congrArg (g₀.1 * · * g₀⁻¹.1) g.2
          simpa [Matrix.mul_assoc] using h⟩
        invFun := fun g => ⟨g₀⁻¹ * g.1, by
          simp only [Units.val_mul, _root_.mul_inv_rev, Matrix.mul_assoc]
          have h := congrArg (g₀⁻¹.1 * · * g₀.1) g.2
          have h1 : g₀⁻¹.1 * g₀.1 = 1 := g₀.inv_mul
          simpa [Matrix.mul_assoc, h1] using h⟩
        left_inv := fun g => Subtype.ext (by simp)
        right_inv := fun g => Subtype.ext (by simp) }
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_congr φ,
      card_centralizer_regElliptic hM]
  have hGL : Fintype.card (GL (Fin 3) (ZMod p)) = (p ^ 3 - 1) * (matOrbit M).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_image
      (fun g : GL (Fin 3) (ZMod p) => g.1 * M * g⁻¹.1) Finset.univ,
      show Finset.image (fun g : GL (Fin 3) (ZMod p) => g.1 * M * g⁻¹.1) Finset.univ =
        matOrbit M from rfl,
      Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hc0 : countGLZero M A =
      (p ^ 3 - 1) * ((matOrbit M).filter fun X => (X * A).trace = 0).card := by
    unfold countGLZero
    have hmaps : ∀ g ∈ Finset.univ.filter (fun h : GL (Fin 3) (ZMod p) =>
        (h.1 * M * h⁻¹.1 * A).trace = 0),
        g.1 * M * g⁻¹.1 ∈ (matOrbit M).filter (fun X => (X * A).trace = 0) := by
      intro g hg
      rw [Finset.mem_filter] at hg ⊢
      exact ⟨Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩, hg.2⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib2 : ∀ X ∈ (matOrbit M).filter (fun X => (X * A).trace = 0),
        ({g ∈ Finset.univ.filter (fun h : GL (Fin 3) (ZMod p) => (h.1 * M * h⁻¹.1 * A).trace = 0)
          | g.1 * M * g⁻¹.1 = X}).card = p ^ 3 - 1 := by
      intro X hX
      have hX' := Finset.mem_filter.mp hX
      rw [← hfib X hX'.1]
      congr 1; ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hX'.2, h⟩⟩
    rw [Finset.sum_congr rfl hfib2, Finset.sum_const, smul_eq_mul, mul_comm]
  simp only [HInt, NInt, hc0, hGL, Nat.cast_mul]
  ring

/-- Block-diagonal matrix `diag(μ, A₂)`. -/
@[expose] def blockDiag12 (μ : ZMod p) (A₂ : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    Matrix (Fin 3) (Fin 3) (ZMod p) :=
  ![![μ, 0, 0], ![0, A₂ 0 0, A₂ 0 1], ![0, A₂ 1 0, A₂ 1 1]]

/-- Jordan block `J₃ = E₀₁ + E₁₂`. -/
@[expose] def J3Mat : Matrix (Fin 3) (Fin 3) (ZMod p) :=
  ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]

/-- Rank-1 nilpotent `N₁ = E₀₁`. -/
@[expose] def N1Mat : Matrix (Fin 3) (Fin 3) (ZMod p) :=
  ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]]

/-- Unipotent matrix `u(v) = [[1, v₀, v₁], [0, 1, 0], [0, 0, 1]]` as a raw matrix. -/
@[expose] def unipRow0Mat (v : Fin 2 → ZMod p) : Matrix (Fin 3) (Fin 3) (ZMod p) :=
  ![![1, v 0, v 1], ![0, 1, 0], ![0, 0, 1]]

/-- Unipotent matrix `u(v) = [[1, v₀, v₁], [0, 1, 0], [0, 0, 1]]` in `GL₃(𝔽_p)`. -/
@[expose] def unipRow0 (v : Fin 2 → ZMod p) : GL (Fin 3) (ZMod p) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (unipRow0Mat v)
    (by rw [Matrix.det_fin_three]; simp [unipRow0Mat])

theorem unipRow0_inv (v : Fin 2 → ZMod p) : (unipRow0 v)⁻¹ = unipRow0 (-v) := by
  apply inv_eq_of_mul_eq_one_right
  apply Units.ext
  rw [Units.val_mul]
  change unipRow0Mat v * unipRow0Mat (-v) = 1
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [unipRow0Mat, Fin.sum_univ_three]

/-- **Lemma P5.4.** The determinant condition separates the scalar block from the other block
in the orbit count for regular elliptic `M`. -/
theorem HInt_blockDiag12_eq_zero {M : Matrix (Fin 3) (Fin 3) (ZMod p)} (hM : IsRegElliptic M)
    (μ : ZMod p) (A₂ : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hdet : (μ • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) - A₂).det ≠ 0) :
    HInt M (blockDiag12 μ A₂) = 0 := by
  set A := blockDiag12 μ A₂
  -- Key trace shift identity for any `X`:
  have hshift : ∀ (X : Matrix (Fin 3) (Fin 3) (ZMod p)) (v : Fin 2 → ZMod p),
      ((unipRow0 v).1 * X * (unipRow0 v)⁻¹.1 * A).trace =
        (X * A).trace + v 0 * ((μ - A₂ 0 0) * X 1 0 - A₂ 0 1 * X 2 0) +
          v 1 * (-A₂ 1 0 * X 1 0 + (μ - A₂ 1 1) * X 2 0) := by
    intro X v
    rw [unipRow0_inv]
    change (unipRow0Mat v * X * unipRow0Mat (-v) * blockDiag12 μ A₂).trace = _
    rw [Matrix.trace_fin_three, Matrix.trace_fin_three]
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [A, unipRow0Mat, blockDiag12, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.neg_apply]
    ring
  -- For every `h ∈ GL₃`, the linear functional in `v` is nonzero, so exactly `p` of `p²` hit `0`.
  have hfib_v : ∀ h : GL (Fin 3) (ZMod p),
      (Finset.univ.filter fun v : Fin 2 → ZMod p =>
        ((unipRow0 v).1 * (h.1 * M * h⁻¹.1) * (unipRow0 v)⁻¹.1 * A).trace = 0).card = p := by
    intro h
    set X := h.1 * M * h⁻¹.1
    have hX : IsRegElliptic X := isRegElliptic_conj hM h
    have hx12 : X 1 0 ≠ 0 ∨ X 2 0 ≠ 0 := by
      by_contra hall; push Not at hall
      apply hX.2 ![1, 0, 0] (fun hz => one_ne_zero (congrFun hz 0)) (X 0 0)
      funext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hall.1, hall.2]
    set c0 : ZMod p := (μ - A₂ 0 0) * X 1 0 - A₂ 0 1 * X 2 0
    set c1 : ZMod p := -A₂ 1 0 * X 1 0 + (μ - A₂ 1 1) * X 2 0
    have hc : c0 ≠ 0 ∨ c1 ≠ 0 := by
      by_contra hall; push Not at hall
      have hvec : (μ • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) - A₂) *ᵥ ![X 1 0, X 2 0] = 0 := by
        funext i; fin_cases i
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          linear_combination hall.1
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          linear_combination hall.2
      have hne : (![X 1 0, X 2 0] : Fin 2 → ZMod p) ≠ 0 := by
        intro hz; rcases hx12 with h1 | h2
        · exact h1 (congrFun hz 0)
        · exact h2 (congrFun hz 1)
      exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨![X 1 0, X 2 0], hne, hvec⟩)
    set t0 : ZMod p := (X * A).trace
    have hcond : ∀ v : Fin 2 → ZMod p,
        ((unipRow0 v).1 * X * (unipRow0 v)⁻¹.1 * A).trace = 0 ↔ t0 + v 0 * c0 + v 1 * c1 = 0 :=
      fun v => by rw [hshift X v]
    simp_rw [hcond]
    refine Eq.trans ?_ (by simp [ZMod.card] : (Finset.univ : Finset (ZMod p)).card = p)
    rcases hc with hc0 | hc1
    · refine Finset.card_bij (fun (v : Fin 2 → ZMod p) _ => v 1) (fun _ _ => Finset.mem_univ _)
        ?_ ?_
      · intro v₁ hv₁ v₂ hv₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
        funext i; fin_cases i
        · change v₁ 0 = v₂ 0
          exact mul_right_cancel₀ hc0 (by linear_combination hv₁ - hv₂ - congrArg (· * c1) heq)
        · exact heq
      · intro y _
        refine ⟨![-(t0 + y * c1) / c0, y], ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        rw [div_mul_cancel₀ _ hc0]; ring
    · refine Finset.card_bij (fun (v : Fin 2 → ZMod p) _ => v 0) (fun _ _ => Finset.mem_univ _)
        ?_ ?_
      · intro v₁ hv₁ v₂ hv₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
        funext i; fin_cases i
        · exact heq
        · change v₁ 1 = v₂ 1
          exact mul_right_cancel₀ hc1 (by linear_combination hv₁ - hv₂ - congrArg (· * c0) heq)
      · intro x _
        refine ⟨![x, -(t0 + x * c0) / c1], ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        rw [div_mul_cancel₀ _ hc1]; ring
  -- Double-count `(h, v) ∈ GL₃ × 𝔽_p²`:
  have hleft : ∑ v : Fin 2 → ZMod p,
      (Finset.univ.filter fun h : GL (Fin 3) (ZMod p) =>
        ((unipRow0 v).1 * (h.1 * M * h⁻¹.1) * (unipRow0 v)⁻¹.1 * A).trace = 0).card =
      p ^ 2 * countGLZero M A := by
    have hconst : ∀ v : Fin 2 → ZMod p,
        (Finset.univ.filter fun h : GL (Fin 3) (ZMod p) =>
          ((unipRow0 v).1 * (h.1 * M * h⁻¹.1) * (unipRow0 v)⁻¹.1 * A).trace = 0).card =
        countGLZero M A := fun v => by
      unfold countGLZero
      refine Finset.card_bij (fun h _ => unipRow0 v * h) (fun h hh => ?_)
        (fun _ _ _ _ h => mul_left_cancel h) (fun h hh => ⟨(unipRow0 v)⁻¹ * h, ?_, by simp⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
        simpa [Units.val_mul, _root_.mul_inv_rev, Matrix.mul_assoc] using hh
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
        have h1 : (unipRow0 v).1 * (unipRow0 v)⁻¹.1 = 1 := (unipRow0 v).mul_inv
        have h2 : (unipRow0 v)⁻¹.1 * (unipRow0 v).1 = 1 := (unipRow0 v).inv_mul
        simpa [Units.val_mul, _root_.mul_inv_rev, Matrix.mul_assoc, h1, h2] using hh
    rw [Finset.sum_congr rfl (fun v _ => hconst v), Finset.sum_const, Finset.card_univ,
      Fintype.card_pi, Fin.prod_univ_two, ZMod.card, smul_eq_mul, sq]
  have hright : ∑ h : GL (Fin 3) (ZMod p),
      (Finset.univ.filter fun v : Fin 2 → ZMod p =>
        ((unipRow0 v).1 * (h.1 * M * h⁻¹.1) * (unipRow0 v)⁻¹.1 * A).trace = 0).card =
      Fintype.card (GL (Fin 3) (ZMod p)) * p := by
    rw [Finset.sum_congr rfl (fun h _ => hfib_v h), Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have heq : p ^ 2 * countGLZero M A = Fintype.card (GL (Fin 3) (ZMod p)) * p := by
    rw [← hleft, ← hright]
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hmul_p : p ^ 2 * countGLZero M A = p * countGLZero M A * p := by ring
  have heq' : p * countGLZero M A = Fintype.card (GL (Fin 3) (ZMod p)) :=
    Nat.eq_of_mul_eq_mul_right hp_pos (by linarith)
  unfold HInt
  exact sub_eq_zero.mpr (by exact_mod_cast heq')

/-- Column-built `3 × 3` matrix `[u₀ | u₁ | u₂]`. -/
@[expose] def mkCols (u₀ u₁ u₂ : Fin 3 → ZMod p) : Matrix (Fin 3) (Fin 3) (ZMod p) :=
  (Matrix.of ![u₀, u₁, u₂])ᵀ

theorem card_dotProduct_ne_zero {ℓ : Fin 3 → ZMod p} (hℓ : ℓ ≠ 0) :
    Fintype.card {u₁ : Fin 3 → ZMod p // ℓ ⬝ᵥ u₁ ≠ 0} = p ^ 3 - p ^ 2 := by
  classical
  have hker : Fintype.card {u₁ : Fin 3 → ZMod p // ℓ ⬝ᵥ u₁ = 0} = p ^ 2 := by
    have hne : ℓ 0 ≠ 0 ∨ ℓ 1 ≠ 0 ∨ ℓ 2 ≠ 0 := by
      by_contra hall; push Not at hall
      apply hℓ; funext i; fin_cases i <;> simp [hall]
    rcases hne with h0 | h1 | h2
    · let φ : {u₁ : Fin 3 → ZMod p // ℓ ⬝ᵥ u₁ = 0} ≃ (Fin 2 → ZMod p) :=
        { toFun := fun u => ![u.1 1, u.1 2]
          invFun := fun y => ⟨![-(ℓ 1 * y 0 + ℓ 2 * y 1) / ℓ 0, y 0, y 1], by
            simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
            rw [mul_comm (ℓ 0), div_mul_cancel₀ _ h0]; ring⟩
          left_inv := fun u => Subtype.ext (funext fun i => by
            fin_cases i
            · have hu := u.2
              simp only [dotProduct, Fin.sum_univ_three] at hu
              apply mul_left_cancel₀ h0
              change ℓ 0 * (-(ℓ 1 * u.1 1 + ℓ 2 * u.1 2) / ℓ 0) = ℓ 0 * u.1 0
              rw [mul_comm (ℓ 0), div_mul_cancel₀ _ h0]; linear_combination -hu
            · rfl
            · rfl)
          right_inv := fun y => funext fun i => by fin_cases i <;> rfl }
      rw [Fintype.card_congr φ]; simp [ZMod.card]
    · let φ : {u₁ : Fin 3 → ZMod p // ℓ ⬝ᵥ u₁ = 0} ≃ (Fin 2 → ZMod p) :=
        { toFun := fun u => ![u.1 0, u.1 2]
          invFun := fun y => ⟨![y 0, -(ℓ 0 * y 0 + ℓ 2 * y 1) / ℓ 1, y 1], by
            simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
            rw [mul_comm (ℓ 1), div_mul_cancel₀ _ h1]; ring⟩
          left_inv := fun u => Subtype.ext (funext fun i => by
            fin_cases i
            · rfl
            · have hu := u.2
              simp only [dotProduct, Fin.sum_univ_three] at hu
              apply mul_left_cancel₀ h1
              change ℓ 1 * (-(ℓ 0 * u.1 0 + ℓ 2 * u.1 2) / ℓ 1) = ℓ 1 * u.1 1
              rw [mul_comm (ℓ 1), div_mul_cancel₀ _ h1]; linear_combination -hu
            · rfl)
          right_inv := fun y => funext fun i => by fin_cases i <;> rfl }
      rw [Fintype.card_congr φ]; simp [ZMod.card]
    · let φ : {u₁ : Fin 3 → ZMod p // ℓ ⬝ᵥ u₁ = 0} ≃ (Fin 2 → ZMod p) :=
        { toFun := fun u => ![u.1 0, u.1 1]
          invFun := fun y => ⟨![y 0, y 1, -(ℓ 0 * y 0 + ℓ 1 * y 1) / ℓ 2], by
            simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
            rw [mul_comm (ℓ 2), div_mul_cancel₀ _ h2]; ring⟩
          left_inv := fun u => Subtype.ext (funext fun i => by
            fin_cases i
            · rfl
            · rfl
            · have hu := u.2
              simp only [dotProduct, Fin.sum_univ_three] at hu
              apply mul_left_cancel₀ h2
              change ℓ 2 * (-(ℓ 0 * u.1 0 + ℓ 1 * u.1 1) / ℓ 2) = ℓ 2 * u.1 2
              rw [mul_comm (ℓ 2), div_mul_cancel₀ _ h2]; linear_combination -hu)
          right_inv := fun y => funext fun i => by fin_cases i <;> rfl }
      rw [Fintype.card_congr φ]; simp [ZMod.card]
  have hcompl := Fintype.card_subtype_compl (fun u₁ : Fin 3 → ZMod p => ℓ ⬝ᵥ u₁ = 0)
  have htot : Fintype.card (Fin 3 → ZMod p) = p ^ 3 := by simp [ZMod.card]
  change Fintype.card {u₁ : Fin 3 → ZMod p // ¬ (ℓ ⬝ᵥ u₁ = 0)} = p ^ 3 - p ^ 2
  omega

/-- Explicit count for `N₁ = E₀₁`: `(p + 1) * countGLZero M N1Mat = |GL₃|`. -/
theorem countGLZero_N1 {M : Matrix (Fin 3) (Fin 3) (ZMod p)} (hM : IsRegElliptic M) :
    (p + 1) * countGLZero M N1Mat = Fintype.card (GL (Fin 3) (ZMod p)) := by
  classical
  have hinv : countGLZero M N1Mat =
      (Finset.univ.filter fun g : GL (Fin 3) (ZMod p) => (g⁻¹.1 * M * g.1) 1 0 = 0).card := by
    unfold countGLZero
    refine Finset.card_bij (fun h _ => h⁻¹) (fun h hh => ?_)
      (fun _ _ _ _ h => inv_inj.mp h) (fun g hg => ⟨g⁻¹, ?_, inv_inv g⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, inv_inv] at hh ⊢
      have htr : (h.1 * M * h⁻¹.1 * N1Mat).trace = (h.1 * M * h⁻¹.1) 1 0 := by
        rw [Matrix.trace_fin_three]; simp only [Matrix.mul_apply, Fin.sum_univ_three]
        simp [N1Mat]
      rwa [← htr]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, inv_inv] at hg ⊢
      have htr : (g⁻¹.1 * M * g.1 * N1Mat).trace = (g⁻¹.1 * M * g.1) 1 0 := by
        rw [Matrix.trace_fin_three]; simp only [Matrix.mul_apply, Fin.sum_univ_three]
        simp [N1Mat]
      rwa [htr]
  let Dom := Σ (u₀ : {v : Fin 3 → ZMod p // v ≠ 0}),
    ZMod p × (ZMod p)ˣ × {u₁ : Fin 3 → ZMod p // cross3 u₀.1 (M *ᵥ u₀.1) ⬝ᵥ u₁ ≠ 0}
  have hdet_mk : ∀ u₀ (a : ZMod p) (b : (ZMod p)ˣ) u₁,
      (mkCols u₀ u₁ (a • u₀ + b.1 • (M *ᵥ u₀))).det =
        -b.1 * (cross3 u₀ (M *ᵥ u₀) ⬝ᵥ u₁) := by
    intro u₀ a b u₁
    rw [mkCols, det_ofCols_eq_dot_cross]
    simp only [cross3, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  have hcol_vec : ∀ (u₀ u₁ : Fin 3 → ZMod p) (a : ZMod p) (b : (ZMod p)ˣ)
      (g : GL (Fin 3) (ZMod p)),
      g.1 = mkCols u₀ u₁ (a • u₀ + b.1 • (M *ᵥ u₀)) →
      (g⁻¹.1 * M * g.1) *ᵥ ![1, 0, 0] = ![-b.1⁻¹ * a, 0, b.1⁻¹] := by
    intro u₀ u₁ a b g hg1
    have hcol0 : g.1 *ᵥ ![1, 0, 0] = u₀ := by
      rw [hg1]; funext i; simp [mkCols, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hMu₀ : M *ᵥ u₀ = g.1 *ᵥ ![-b.1⁻¹ * a, 0, b.1⁻¹] := by
      rw [hg1]; set w := M *ᵥ u₀; funext i
      simp only [mkCols, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
        Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, add_zero]
      have hinvb : b.1 * b.1⁻¹ = 1 := mul_inv_cancel₀ b.ne_zero
      linear_combination -w i * hinvb
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcol0, hMu₀,
      Matrix.mulVec_mulVec, show g⁻¹.1 * g.1 = 1 from g.inv_mul, Matrix.one_mulVec]
  have hcol_decomp : ∀ (g : GL (Fin 3) (ZMod p)), (g⁻¹.1 * M * g.1) 1 0 = 0 →
      M *ᵥ (fun i => g.1 i 0) =
        ((g⁻¹.1 * M * g.1) 0 0) • (fun i => g.1 i 0) +
        ((g⁻¹.1 * M * g.1) 2 0) • (fun i => g.1 i 2) := by
    intro g hg
    have h1 : g.1 *ᵥ ((g⁻¹.1 * M * g.1) *ᵥ ![1, 0, 0]) = M *ᵥ (fun i => g.1 i 0) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        show g.1 * g⁻¹.1 = 1 from g.mul_inv, Matrix.one_mul, ← Matrix.mulVec_mulVec]
      congr 1; funext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h2 : (g⁻¹.1 * M * g.1) *ᵥ ![1, 0, 0] =
        ![(g⁻¹.1 * M * g.1) 0 0, 0, (g⁻¹.1 * M * g.1) 2 0] := by
      funext i; fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hg
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [← h1, h2]; funext i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  let e : Dom ≃ {g : GL (Fin 3) (ZMod p) // (g⁻¹.1 * M * g.1) 1 0 = 0} :=
    { toFun := fun ⟨u₀, a, b, u₁⟩ =>
        let P := mkCols u₀.1 u₁.1 (a • u₀.1 + b.1 • (M *ᵥ u₀.1))
        have hP : P.det ≠ 0 := by
          rw [hdet_mk]; exact mul_ne_zero (neg_ne_zero.mpr b.ne_zero) u₁.2
        let g := Matrix.GeneralLinearGroup.mkOfDetNeZero P hP
        ⟨g, by
          have hvec := congrFun (hcol_vec u₀.1 u₁.1 a b g rfl) 1
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
            mul_one, mul_zero, add_zero] at hvec
          exact hvec⟩
      invFun := fun ⟨g, hg⟩ =>
        let u₀ : Fin 3 → ZMod p := fun i => g.1 i 0
        let u₁ : Fin 3 → ZMod p := fun i => g.1 i 1
        let u₂ : Fin 3 → ZMod p := fun i => g.1 i 2
        have hg_eq : g.1 = mkCols u₀ u₁ u₂ := by ext i j; fin_cases j <;> rfl
        have hu₀ : u₀ ≠ 0 := by
          intro h0
          have hd0 : g.1.det = 0 := by
            rw [hg_eq, mkCols, det_ofCols_eq_dot_cross, h0]
            simp [cross3, dotProduct, Fin.sum_univ_three]
          exact (Matrix.isUnit_iff_isUnit_det g.1).mp g.isUnit |>.ne_zero hd0
        let c₀ : ZMod p := (g⁻¹.1 * M * g.1) 0 0
        let c₂ : ZMod p := (g⁻¹.1 * M * g.1) 2 0
        have hMu₀ : M *ᵥ u₀ = c₀ • u₀ + c₂ • u₂ := hcol_decomp g hg
        have hc₂ : c₂ ≠ 0 := by
          intro hc0; rw [hc0, zero_smul, add_zero] at hMu₀; exact hM.2 u₀ hu₀ c₀ hMu₀
        let b : (ZMod p)ˣ := Units.mk0 c₂⁻¹ (inv_ne_zero hc₂)
        let a : ZMod p := -c₀ * c₂⁻¹
        have hu₂ : u₂ = a • u₀ + b.1 • (M *ᵥ u₀) := by
          rw [hMu₀, smul_add, smul_smul, smul_smul]
          change u₂ = (-c₀ * c₂⁻¹) • u₀ + ((c₂⁻¹ * c₀) • u₀ + (c₂⁻¹ * c₂) • u₂)
          rw [inv_mul_cancel₀ hc₂, one_smul, ← add_assoc, ← add_smul]
          have h0 : -c₀ * c₂⁻¹ + c₂⁻¹ * c₀ = 0 := by ring
          rw [h0, zero_smul, zero_add]
        have hu₁ : cross3 u₀ (M *ᵥ u₀) ⬝ᵥ u₁ ≠ 0 := by
          intro h0
          have hd0 : g.1.det = 0 := by rw [hg_eq, hu₂, hdet_mk, h0, mul_zero]
          exact (Matrix.isUnit_iff_isUnit_det g.1).mp g.isUnit |>.ne_zero hd0
        ⟨⟨u₀, hu₀⟩, a, b, ⟨u₁, hu₁⟩⟩
      left_inv := fun ⟨⟨u₀, hu₀⟩, a, b, ⟨u₁, hu₁⟩⟩ => by
        dsimp only
        let P := mkCols u₀ u₁ (a • u₀ + b.1 • (M *ᵥ u₀))
        have hP : P.det ≠ 0 := by
          rw [hdet_mk]; exact mul_ne_zero (neg_ne_zero.mpr b.ne_zero) hu₁
        let g := Matrix.GeneralLinearGroup.mkOfDetNeZero P hP
        have hvec := hcol_vec u₀ u₁ a b g rfl
        have hc0 : (g⁻¹.1 * M * g.1) 0 0 = -b.1⁻¹ * a := by
          have h := congrFun hvec 0
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
            mul_one, mul_zero, add_zero] at h
          exact h
        have hc2 : (g⁻¹.1 * M * g.1) 2 0 = b.1⁻¹ := by
          have h := congrFun hvec 2
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
            mul_one, mul_zero, add_zero] at h
          exact h
        refine Sigma.ext (Subtype.ext rfl) (heq_of_eq ?_)
        refine Prod.ext ?_ (Prod.ext ?_ (Subtype.ext rfl))
        · change -(g⁻¹.1 * M * g.1) 0 0 * ((g⁻¹.1 * M * g.1) 2 0)⁻¹ = a
          rw [hc0, hc2, inv_inv]
          have hb : b.1⁻¹ * b.1 = 1 := inv_mul_cancel₀ b.ne_zero
          linear_combination a * hb
        · apply Units.ext
          change ((g⁻¹.1 * M * g.1) 2 0)⁻¹ = b.1
          rw [hc2, inv_inv]
      right_inv := fun ⟨g, hg⟩ => by
        apply Subtype.ext; apply Units.ext
        let u₀ : Fin 3 → ZMod p := fun i => g.1 i 0
        let u₁ : Fin 3 → ZMod p := fun i => g.1 i 1
        let u₂ : Fin 3 → ZMod p := fun i => g.1 i 2
        let c₀ : ZMod p := (g⁻¹.1 * M * g.1) 0 0
        let c₂ : ZMod p := (g⁻¹.1 * M * g.1) 2 0
        have hMu₀ : M *ᵥ u₀ = c₀ • u₀ + c₂ • u₂ := hcol_decomp g hg
        have hu₀ : u₀ ≠ 0 := by
          intro h0
          have hg_eq : g.1 = mkCols u₀ u₁ u₂ := by ext i j; fin_cases j <;> rfl
          have hd0 : g.1.det = 0 := by
            rw [hg_eq, mkCols, det_ofCols_eq_dot_cross, h0]
            simp [cross3, dotProduct, Fin.sum_univ_three]
          exact (Matrix.isUnit_iff_isUnit_det g.1).mp g.isUnit |>.ne_zero hd0
        have hc₂ : c₂ ≠ 0 := by
          intro hc0; rw [hc0, zero_smul, add_zero] at hMu₀; exact hM.2 u₀ hu₀ c₀ hMu₀
        have hu₂ : (-c₀ * c₂⁻¹) • u₀ + c₂⁻¹ • (M *ᵥ u₀) = u₂ := by
          rw [hMu₀, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hc₂, one_smul, ← add_assoc,
            ← add_smul]
          have h0 : -c₀ * c₂⁻¹ + c₂⁻¹ * c₀ = 0 := by ring
          rw [h0, zero_smul, zero_add]
        ext i j
        change (mkCols u₀ u₁ ((-c₀ * c₂⁻¹) • u₀ + c₂⁻¹ • (M *ᵥ u₀))) i j = g.1 i j
        fin_cases j
        · rfl
        · rfl
        · exact congrFun hu₂ i }
  have hcard_u1 : ∀ u₀ : {v : Fin 3 → ZMod p // v ≠ 0},
      Fintype.card {u₁ : Fin 3 → ZMod p // cross3 u₀.1 (M *ᵥ u₀.1) ⬝ᵥ u₁ ≠ 0} = p ^ 3 - p ^ 2 := by
    intro u₀
    refine card_dotProduct_ne_zero (fun h0 => ?_)
    obtain ⟨μ, hμ⟩ := (cross3_eq_zero_iff u₀.2).mp h0
    exact hM.2 u₀.1 u₀.2 μ hμ
  have hcard_u0 : Fintype.card {v : Fin 3 → ZMod p // v ≠ 0} = p ^ 3 - 1 := by
    have h1 : Fintype.card {t : Fin 3 → ZMod p // t = 0} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun ⟨x, hx⟩ => Subtype.ext hx⟩
    have h2 := Fintype.card_subtype_compl (fun t : Fin 3 → ZMod p => t = 0)
    have htot : Fintype.card (Fin 3 → ZMod p) = p ^ 3 := by simp [ZMod.card]
    change Fintype.card {t : Fin 3 → ZMod p // ¬ (t = 0)} = p ^ 3 - 1
    omega
  have hDom : Fintype.card Dom = (p ^ 3 - 1) * (p * (p - 1) * (p ^ 3 - p ^ 2)) := by
    simp only [Dom, Fintype.card_sigma, Fintype.card_prod, ZMod.card, ZMod.card_units_eq_totient,
      Nat.totient_prime Fact.out, hcard_u1, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      hcard_u0]
    ring
  rw [hinv, ← Fintype.card_subtype, ← Fintype.card_congr e, hDom]
  have hGL := card_GL3 (p := p)
  rw [Nat.card_eq_fintype_card] at hGL
  rw [hGL]
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hfac : (p + 1) * (p * (p - 1)) = p ^ 3 - p := by
    have h1 : 1 ≤ p := by omega
    have h2 : p ≤ p ^ 3 := by
      have hp3 : p ^ 3 = p * p ^ 2 := by ring
      nlinarith
    zify [h1, h2]; ring
  calc (p + 1) * ((p ^ 3 - 1) * (p * (p - 1) * (p ^ 3 - p ^ 2)))
      = (p ^ 3 - 1) * ((p + 1) * (p * (p - 1))) * (p ^ 3 - p ^ 2) := by ring
    _ = (p ^ 3 - 1) * (p ^ 3 - p) * (p ^ 3 - p ^ 2) := by rw [hfac]

/-- Strictly upper-triangular matrix in `sl₃(𝔽_p)`. -/
@[expose] def strictUpper (x y z : ZMod p) : Matrix (Fin 3) (Fin 3) (ZMod p) :=
  ![![0, x, z], ![0, 0, y], ![0, 0, 0]]

/-- **Lemma P5.5 (`HInt_J3_pos`):** `H(M, J₃) > 0` for every regular elliptic `M`. -/
theorem HInt_J3_pos {M : Matrix (Fin 3) (Fin 3) (ZMod p)} (hM : IsRegElliptic M) :
    0 < HInt M J3Mat := by
  classical
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  -- 1. Sum of `HInt M (strictUpper x y z)` over all `(x, y, z)` is `0`.
  have hsum_zero : ∑ t : ZMod p × ZMod p × ZMod p,
      HInt M (strictUpper t.1 t.2.1 t.2.2) = 0 := by
    have hfib : ∀ h : GL (Fin 3) (ZMod p),
        (Finset.univ.filter fun t : ZMod p × ZMod p × ZMod p =>
          (h.1 * M * h⁻¹.1 * strictUpper t.1 t.2.1 t.2.2).trace = 0).card = p ^ 2 := by
      intro h
      set X := h.1 * M * h⁻¹.1
      have hX : IsRegElliptic X := isRegElliptic_conj hM h
      have htr : ∀ t : ZMod p × ZMod p × ZMod p,
          (X * strictUpper t.1 t.2.1 t.2.2).trace =
            t.1 * X 1 0 + t.2.1 * X 2 1 + t.2.2 * X 2 0 := fun t => by
        rw [Matrix.trace_fin_three]; simp only [Matrix.mul_apply, Fin.sum_univ_three]
        simp [strictUpper]; ring
      simp_rw [htr]
      have hx : X 1 0 ≠ 0 ∨ X 2 0 ≠ 0 := by
        by_contra hall; push Not at hall
        apply hX.2 ![1, 0, 0] (fun hz => one_ne_zero (congrFun hz 0)) (X 0 0)
        funext i; fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hall.1, hall.2]
      rw [show p ^ 2 = (Finset.univ : Finset (ZMod p × ZMod p)).card by simp [ZMod.card, sq]]
      rcases hx with h10 | h20
      · refine Finset.card_bij (fun (t : ZMod p × ZMod p × ZMod p) _ => (t.2.1, t.2.2))
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro t₁ ht₁ t₂ ht₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
          have h21 : t₁.2.1 = t₂.2.1 := congrArg Prod.fst heq
          have h22 : t₁.2.2 = t₂.2.2 := congrArg Prod.snd heq
          have h11 : t₁.1 = t₂.1 := mul_right_cancel₀ h10 (by
            rw [h21, h22] at ht₁; linear_combination ht₁ - ht₂)
          exact Prod.ext h11 (Prod.ext h21 h22)
        · rintro ⟨y, z⟩ _
          refine ⟨(-(y * X 2 1 + z * X 2 0) / X 1 0, y, z), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [div_mul_cancel₀ _ h10]; ring
      · refine Finset.card_bij (fun (t : ZMod p × ZMod p × ZMod p) _ => (t.1, t.2.1))
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro t₁ ht₁ t₂ ht₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
          have h11 : t₁.1 = t₂.1 := (Prod.mk.inj heq).1
          have h21 : t₁.2.1 = t₂.2.1 := (Prod.mk.inj heq).2
          have h22 : t₁.2.2 = t₂.2.2 := mul_right_cancel₀ h20 (by
            rw [h11, h21] at ht₁; linear_combination ht₁ - ht₂)
          exact Prod.ext h11 (Prod.ext h21 h22)
        · rintro ⟨x, y⟩ _
          refine ⟨(x, y, -(x * X 1 0 + y * X 2 1) / X 2 0), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [div_mul_cancel₀ _ h20]; ring
    have htot : ∑ t : ZMod p × ZMod p × ZMod p,
        countGLZero M (strictUpper t.1 t.2.1 t.2.2) =
        Fintype.card (GL (Fin 3) (ZMod p)) * p ^ 2 := by
      unfold countGLZero
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      have hinner : ∀ h : GL (Fin 3) (ZMod p),
          (∑ t : ZMod p × ZMod p × ZMod p,
            if (h.1 * M * h⁻¹.1 * strictUpper t.1 t.2.1 t.2.2).trace = 0 then 1 else 0) =
          p ^ 2 := fun h => by rw [← Finset.card_filter]; exact hfib h
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    simp only [HInt]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    have hcast : (∑ t : ZMod p × ZMod p × ZMod p,
        (countGLZero M (strictUpper t.1 t.2.1 t.2.2) : ℤ)) =
        (Fintype.card (GL (Fin 3) (ZMod p)) : ℤ) * (p : ℤ) ^ 2 := by
      exact_mod_cast htot
    rw [hcast]
    push_cast
    ring
  -- 2. Classify each `strictUpper x y z` into `0`, `~ J3Mat`, or `~ N1Mat`.
  have hH_zero : HInt M (strictUpper 0 0 0) =
      ((p : ℤ) - 1) * Fintype.card (GL (Fin 3) (ZMod p)) := by
    have h0 : strictUpper (0 : ZMod p) 0 0 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hc : countGLZero M (0 : Matrix (Fin 3) (Fin 3) (ZMod p)) =
        Fintype.card (GL (Fin 3) (ZMod p)) := by
      unfold countGLZero; simp
    rw [h0, HInt, hc]; ring
  have hH_J3 : ∀ x y z : ZMod p, x ≠ 0 → y ≠ 0 →
      HInt M (strictUpper x y z) = HInt M J3Mat := by
    intro x y z hx hy
    let G : Matrix (Fin 3) (Fin 3) (ZMod p) := ![![x * y, z, 0], ![0, y, 0], ![0, 0, 1]]
    let g := Matrix.GeneralLinearGroup.mkOfDetNeZero G
      (by rw [Matrix.det_fin_three]; simp [G, hx, hy])
    have heq : strictUpper x y z = g.1 * J3Mat * g⁻¹.1 := by
      have hmul : g.1 * J3Mat = strictUpper x y z * g.1 := by
        change G * J3Mat = strictUpper x y z * G
        ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]; fin_cases i <;> fin_cases j <;>
          simp [G, J3Mat, strictUpper, Fin.sum_univ_three]
      rw [hmul, Matrix.mul_assoc, show g.1 * g⁻¹.1 = 1 from g.mul_inv, Matrix.mul_one]
    rw [heq, HInt_conj_right]
  have hH_N1 : ∀ x y z : ZMod p, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → (x = 0 ∨ y = 0) →
      HInt M (strictUpper x y z) = HInt M N1Mat := by
    intro x y z hne hxy
    by_cases hx : x ≠ 0
    · have hy : y = 0 := hxy.resolve_left hx
      subst hy
      let G : Matrix (Fin 3) (Fin 3) (ZMod p) := ![![x, 0, 0], ![0, 1, -z / x], ![0, 0, 1]]
      let g := Matrix.GeneralLinearGroup.mkOfDetNeZero G
        (by rw [Matrix.det_fin_three]; simp [G, hx])
      have heq : strictUpper x 0 z = g.1 * N1Mat * g⁻¹.1 := by
        have hmul : g.1 * N1Mat = strictUpper x 0 z * g.1 := by
          change G * N1Mat = strictUpper x 0 z * G
          ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]; fin_cases i <;> fin_cases j <;>
            simp [G, N1Mat, strictUpper, Fin.sum_univ_three]
          rw [mul_div_cancel₀ _ hx]; ring
        rw [hmul, Matrix.mul_assoc, show g.1 * g⁻¹.1 = 1 from g.mul_inv, Matrix.mul_one]
      rw [heq, HInt_conj_right]
    · push Not at hx; subst hx
      by_cases hy : y ≠ 0
      · let G : Matrix (Fin 3) (Fin 3) (ZMod p) := ![![z, 0, 1], ![y, 0, 0], ![0, 1, 0]]
        let g := Matrix.GeneralLinearGroup.mkOfDetNeZero G
          (by rw [Matrix.det_fin_three]; simp [G, hy])
        have heq : strictUpper 0 y z = g.1 * N1Mat * g⁻¹.1 := by
          have hmul : g.1 * N1Mat = strictUpper 0 y z * g.1 := by
            change G * N1Mat = strictUpper 0 y z * G
            ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]; fin_cases i <;> fin_cases j <;>
              simp [G, N1Mat, strictUpper, Fin.sum_univ_three]
          rw [hmul, Matrix.mul_assoc, show g.1 * g⁻¹.1 = 1 from g.mul_inv, Matrix.mul_one]
        rw [heq, HInt_conj_right]
      · push Not at hy; subst hy
        have hz : z ≠ 0 := by rcases hne with h | h | h <;> simp_all
        let G : Matrix (Fin 3) (Fin 3) (ZMod p) := ![![z, 0, 0], ![0, 0, 1], ![0, 1, 0]]
        let g := Matrix.GeneralLinearGroup.mkOfDetNeZero G
          (by rw [Matrix.det_fin_three]; simp [G, hz])
        have heq : strictUpper 0 0 z = g.1 * N1Mat * g⁻¹.1 := by
          have hmul : g.1 * N1Mat = strictUpper 0 0 z * g.1 := by
            change G * N1Mat = strictUpper 0 0 z * G
            ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]; fin_cases i <;> fin_cases j <;>
              simp [G, N1Mat, strictUpper, Fin.sum_univ_three]
          rw [hmul, Matrix.mul_assoc, show g.1 * g⁻¹.1 = 1 from g.mul_inv, Matrix.mul_one]
        rw [heq, HInt_conj_right]
  -- 3. Evaluate the sum over the 3 pieces and multiply by `(p + 1)`.
  have hHN1 : ((p : ℤ) + 1) * HInt M N1Mat = -(Fintype.card (GL (Fin 3) (ZMod p)) : ℤ) := by
    have hN := countGLZero_N1 hM
    have hcast : ((p : ℤ) + 1) * countGLZero M N1Mat = Fintype.card (GL (Fin 3) (ZMod p)) := by
      exact_mod_cast hN
    unfold HInt
    linear_combination (p : ℤ) * hcast
  let S0 : Finset (ZMod p × ZMod p × ZMod p) := {(0, 0, 0)}
  let SJ : Finset (ZMod p × ZMod p × ZMod p) :=
    Finset.univ.filter fun t => t.1 ≠ 0 ∧ t.2.1 ≠ 0
  let SN : Finset (ZMod p × ZMod p × ZMod p) :=
    Finset.univ.filter fun t => (t.1 ≠ 0 ∨ t.2.1 ≠ 0 ∨ t.2.2 ≠ 0) ∧ (t.1 = 0 ∨ t.2.1 = 0)
  have hdisj1 : Disjoint S0 SJ := by
    rw [Finset.disjoint_left]; intro t ht0 htJ
    simp only [S0, Finset.mem_singleton] at ht0; subst ht0
    simp [SJ] at htJ
  have hdisj2 : Disjoint (S0 ∪ SJ) SN := by
    rw [Finset.disjoint_left]; intro t ht1 htN
    simp only [Finset.mem_union, S0, SJ, SN, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and] at ht1 htN
    rcases ht1 with rfl | ⟨hx, hy⟩
    · simp at htN
    · rcases htN.2 with h | h <;> contradiction
  have hunion : S0 ∪ SJ ∪ SN = Finset.univ := by
    ext ⟨x, y, z⟩
    simp only [Finset.mem_union, S0, SJ, SN, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    by_cases h0 : (x, y, z) = (0, 0, 0)
    · exact Or.inl (Or.inl h0)
    · by_cases hxy : x ≠ 0 ∧ y ≠ 0
      · exact Or.inl (Or.inr hxy)
      · refine Or.inr ⟨?_, ?_⟩
        · by_contra hall; push Not at hall
          exact h0 (Prod.ext hall.1 (Prod.ext hall.2.1 hall.2.2))
        · by_contra hall; push Not at hall; exact hxy hall
  have hcardSJ : SJ.card = p * (p - 1) ^ 2 := by
    have h1 : SJ = (Finset.univ.filter (· ≠ (0 : ZMod p))) ×ˢ
        ((Finset.univ.filter (· ≠ (0 : ZMod p))) ×ˢ Finset.univ) := by
      ext ⟨x, y, z⟩; simp [SJ]
    have hnz : (Finset.univ.filter (· ≠ (0 : ZMod p))).card = p - 1 := by
      have h0 : (Finset.univ.filter (· = (0 : ZMod p))).card = 1 := by
        rw [Finset.filter_eq']; simp
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ :
        Finset (ZMod p))) (p := fun x => x = 0)
      rw [Finset.card_univ, ZMod.card, h0] at htot
      change (Finset.univ.filter (fun x : ZMod p => ¬ x = 0)).card = p - 1
      omega
    rw [h1, Finset.card_product, Finset.card_product, hnz, Finset.card_univ, ZMod.card]; ring
  have hcardSN : SN.card = p ^ 3 - 1 - p * (p - 1) ^ 2 := by
    have htot := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      Finset.card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card, hcardSJ,
      show p * (p * p) = p ^ 3 by ring] at htot
    have hS0 : S0.card = 1 := Finset.card_singleton _
    omega
  rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1] at hsum_zero
  rw [Finset.sum_singleton, hH_zero,
    Finset.sum_congr rfl (fun t ht => hH_J3 t.1 t.2.1 t.2.2
      (Finset.mem_filter.mp ht).2.1 (Finset.mem_filter.mp ht).2.2),
    Finset.sum_const, nsmul_eq_mul, hcardSJ,
    Finset.sum_congr rfl (fun t ht => hH_N1 t.1 t.2.1 t.2.2
      (Finset.mem_filter.mp ht).2.1 (Finset.mem_filter.mp ht).2.2),
    Finset.sum_const, nsmul_eq_mul, hcardSN] at hsum_zero
  have hSN_int : ((p ^ 3 - 1 - p * (p - 1) ^ 2 : ℕ) : ℤ) = ((p : ℤ) - 1) * (2 * p + 1) := by
    have h1 : 1 ≤ p := by omega
    set q := p - 1 with hq_def
    have hsub : q + 1 = p := Nat.sub_add_cancel h1
    have hp3 : p ^ 3 = p * p ^ 2 := by ring
    have hsq : p ^ 2 = q ^ 2 + 2 * q + 1 := by rw [← hsub]; ring
    have h2' : p * q ^ 2 + 1 ≤ p ^ 3 := by nlinarith
    have h2 : p * (p - 1) ^ 2 + 1 ≤ p ^ 3 := by simpa [hq_def] using h2'
    have h3 : 1 ≤ p ^ 3 := by nlinarith
    have h4 : p * (p - 1) ^ 2 ≤ p ^ 3 - 1 := by omega
    rw [Nat.cast_sub h4, Nat.cast_sub h3, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub h1]
    push_cast
    ring
  rw [hSN_int] at hsum_zero
  have hGL_pos : (0 : ℤ) < Fintype.card (GL (Fin 3) (ZMod p)) := by
    exact_mod_cast Fintype.card_pos (α := GL (Fin 3) (ZMod p))
  have hmul_eq : (p : ℤ) * ((p : ℤ) - 1) ^ 2 * ((p : ℤ) + 1) * HInt M J3Mat =
      (p : ℤ) * ((p : ℤ) - 1) * Fintype.card (GL (Fin 3) (ZMod p)) := by
    have hsum' := congrArg (fun x => ((p : ℤ) + 1) * x) hsum_zero
    simp only [mul_zero] at hsum'
    have hSJ_int : ((p * (p - 1) ^ 2 : ℕ) : ℤ) = (p : ℤ) * ((p : ℤ) - 1) ^ 2 := by
      zify [show 1 ≤ p by omega]
    rw [hSJ_int] at hsum'
    linear_combination hsum' - ((p : ℤ) - 1) * (2 * p + 1) * hHN1
  have hcoeff_pos : (0 : ℤ) < (p : ℤ) * ((p : ℤ) - 1) ^ 2 * ((p : ℤ) + 1) := by
    have hpz : (2 : ℤ) ≤ p := by exact_mod_cast hp
    nlinarith
  have hrhs_pos : (0 : ℤ) < (p : ℤ) * ((p : ℤ) - 1) * Fintype.card (GL (Fin 3) (ZMod p)) := by
    have hpz : (2 : ℤ) ≤ p := by exact_mod_cast hp
    nlinarith
  nlinarith

/-- Explicit orthogonal complement basis `(w₁, w₂)` of `ℓ ≠ 0` in `𝔽_p³` with `w₁ × w₂ = c • ℓ`,
plus a vector `v₁` with `ℓ · v₁ = 1`. -/
theorem exists_orth_basis {ℓ : Fin 3 → ZMod p} (hℓ : ℓ ≠ 0) :
    ∃ (w₁ w₂ v₁ : Fin 3 → ZMod p) (c : ZMod p),
      c ≠ 0 ∧ ℓ ⬝ᵥ w₁ = 0 ∧ ℓ ⬝ᵥ w₂ = 0 ∧ ℓ ⬝ᵥ v₁ = 1 ∧ cross3 w₁ w₂ = c • ℓ := by
  have hne : ℓ 0 ≠ 0 ∨ ℓ 1 ≠ 0 ∨ ℓ 2 ≠ 0 := by
    by_contra hall; push Not at hall
    apply hℓ; funext i; fin_cases i <;> simp [hall]
  rcases hne with h0 | h1 | h2
  · refine ⟨![-ℓ 1, ℓ 0, 0], ![-ℓ 2, 0, ℓ 0], ![(ℓ 0)⁻¹, 0, 0], ℓ 0, h0, ?_, ?_, ?_, ?_⟩
    · simp [dotProduct, Fin.sum_univ_three]; ring
    · simp [dotProduct, Fin.sum_univ_three]; ring
    · simp [dotProduct, Fin.sum_univ_three, mul_inv_cancel₀ h0]
    · funext i; fin_cases i <;> simp [cross3]; ring
  · refine ⟨![ℓ 1, -ℓ 0, 0], ![0, -ℓ 2, ℓ 1], ![0, (ℓ 1)⁻¹, 0], -ℓ 1, neg_ne_zero.mpr h1,
      ?_, ?_, ?_, ?_⟩
    · simp [dotProduct, Fin.sum_univ_three]; ring
    · simp [dotProduct, Fin.sum_univ_three]; ring
    · simp [dotProduct, Fin.sum_univ_three, mul_inv_cancel₀ h1]
    · funext i; fin_cases i <;> simp [cross3]; ring
  · refine ⟨![ℓ 2, 0, -ℓ 0], ![0, ℓ 2, -ℓ 1], ![0, 0, (ℓ 2)⁻¹], ℓ 2, h2, ?_, ?_, ?_, ?_⟩
    · simp [dotProduct, Fin.sum_univ_three]; ring
    · simp [dotProduct, Fin.sum_univ_three]; ring
    · simp [dotProduct, Fin.sum_univ_three, mul_inv_cancel₀ h2]
    · funext i; fin_cases i <;> simp [cross3]; ring

/-- **Lemma P5.3 (`sl3_sq_ne_zero_trichotomy`):** every `A ∈ sl₃(𝔽_p)` (`5 ≤ p`) with `A² ≠ 0`
is either regular elliptic, conjugate to `J₃`, or conjugate to `diag(μ, A₂)` with
`det(μ I₂ - A₂) ≠ 0`. -/
theorem sl3_sq_ne_zero_trichotomy (hp5 : 5 ≤ p) {A : Matrix (Fin 3) (Fin 3) (ZMod p)}
    (htr : A.trace = 0) (hsq : A ^ 2 ≠ 0) :
    IsRegElliptic A ∨
      (∃ g : GL (Fin 3) (ZMod p), g.1 * A * g⁻¹.1 = J3Mat) ∨
      (∃ (g : GL (Fin 3) (ZMod p)) (μ : ZMod p) (A₂ : Matrix (Fin 2) (Fin 2) (ZMod p)),
        g.1 * A * g⁻¹.1 = blockDiag12 μ A₂ ∧
          (μ • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) - A₂).det ≠ 0) := by
  have hp3 : 3 ≤ p := by omega
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)
    have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    omega
  by_cases hell : IsRegElliptic A
  · exact Or.inl hell
  rw [isRegElliptic_iff_cubic] at hell
  push Not at hell
  obtain ⟨μ, hμ⟩ := hell htr
  -- Case 1: `minor2Sum A = 0 ∧ A.det = 0`, so `A ^ 3 = 0` and `A ~ J3Mat`.
  by_cases hnil : minor2Sum A = 0 ∧ A.det = 0
  · refine Or.inr (Or.inl ?_)
    have hA3 : A ^ 3 = 0 := by
      have hch := cayley_hamilton_sl3 htr
      rw [hnil.1, hnil.2, zero_smul, zero_smul, add_zero, sub_zero] at hch
      exact hch
    have hv_ex : ∃ v : Fin 3 → ZMod p, (A ^ 2) *ᵥ v ≠ 0 := by
      by_contra hall; push Not at hall
      apply hsq; ext i j
      have h0 := congrFun (hall (Pi.single j 1)) i
      simpa [Matrix.mulVec_single] using h0
    obtain ⟨v, hv⟩ := hv_ex
    let P : Matrix (Fin 3) (Fin 3) (ZMod p) := (Matrix.of ![(A ^ 2) *ᵥ v, A *ᵥ v, v])ᵀ
    have hP : P.det ≠ 0 := by
      intro hdet
      obtain ⟨c, hc, hPc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      have hlin : c 0 • ((A ^ 2) *ᵥ v) + c 1 • (A *ᵥ v) + c 2 • v = 0 := by
        funext i
        have hi := congrFun hPc i
        simp only [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply] at hi
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.mulVec,
          dotProduct, Fin.sum_univ_three]
        linear_combination hi
      have hA4 : A ^ 4 = 0 := by rw [pow_succ, hA3, Matrix.zero_mul]
      have h2_0 : c 2 = 0 := by
        have h := congrArg ((A ^ 2) *ᵥ ·) hlin
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
          Matrix.mulVec_zero, ← pow_add, show (2 : ℕ) + 2 = 4 from rfl, hA4, ← pow_succ, hA3,
          Matrix.zero_mulVec, smul_zero, zero_add] at h
        by_contra hne
        apply hv
        have := congrArg ((c 2)⁻¹ • ·) h
        rwa [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at this
      rw [h2_0, zero_smul, add_zero] at hlin
      have h1_0 : c 1 = 0 := by
        have h := congrArg (A *ᵥ ·) hlin
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
          Matrix.mulVec_zero, ← pow_succ', hA3, Matrix.zero_mulVec, smul_zero, zero_add,
          ← sq] at h
        by_contra hne
        apply hv
        have := congrArg ((c 1)⁻¹ • ·) h
        rwa [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at this
      rw [h1_0, zero_smul, add_zero] at hlin
      have h0_0 : c 0 = 0 := by
        by_contra hne
        apply hv
        have := congrArg ((c 0)⁻¹ • ·) hlin
        rwa [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at this
      apply hc; funext i; fin_cases i <;> simp [h0_0, h1_0, h2_0]
    let g := Matrix.GeneralLinearGroup.mkOfDetNeZero P hP
    refine ⟨g⁻¹, ?_⟩
    have hAP : A * P = P * J3Mat := by
      ext i k
      fin_cases k
      · rw [Matrix.mul_apply, Matrix.mul_apply]
        have h0 : ∑ x : Fin 3, A i x * P x 0 = (A *ᵥ ((A ^ 2) *ᵥ v)) i := by
          simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        change ∑ x : Fin 3, A i x * P x 0 = ∑ x : Fin 3, P i x * J3Mat x 0
        rw [h0, Matrix.mulVec_mulVec, ← pow_succ', hA3, Matrix.zero_mulVec]
        simp [P, J3Mat, Fin.sum_univ_three]
      · rw [Matrix.mul_apply, Matrix.mul_apply]
        have h1 : ∑ x : Fin 3, A i x * P x 1 = (A *ᵥ (A *ᵥ v)) i := by
          simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        change ∑ x : Fin 3, A i x * P x 1 = ∑ x : Fin 3, P i x * J3Mat x 1
        rw [h1, Matrix.mulVec_mulVec, ← sq]
        simp [P, J3Mat, Fin.sum_univ_three]
      · rw [Matrix.mul_apply, Matrix.mul_apply]
        have h2 : ∑ x : Fin 3, A i x * P x 2 = (A *ᵥ v) i := by
          simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        change ∑ x : Fin 3, A i x * P x 2 = ∑ x : Fin 3, P i x * J3Mat x 2
        rw [h2]
        simp [P, J3Mat, Fin.sum_univ_three]
    calc g⁻¹.1 * A * (g⁻¹)⁻¹.1 = g⁻¹.1 * (A * g.1) := by rw [inv_inv, Matrix.mul_assoc]
      _ = g⁻¹.1 * (g.1 * J3Mat) := by rw [show A * g.1 = g.1 * J3Mat from hAP]
      _ = J3Mat := by rw [← Matrix.mul_assoc, show g⁻¹.1 * g.1 = 1 from g.inv_mul, Matrix.one_mul]
  -- Case 2: `¬ (minor2Sum A = 0 ∧ A.det = 0)`: find a simple root `μ₀`.
  · refine Or.inr (Or.inr ?_)
    have hsimple : ∃ μ₀ : ZMod p,
        μ₀ ^ 3 + minor2Sum A * μ₀ - A.det = 0 ∧ 3 * μ₀ ^ 2 + minor2Sum A ≠ 0 := by
      by_cases hs : 3 * μ ^ 2 + minor2Sum A ≠ 0
      · exact ⟨μ, hμ, hs⟩
      · push Not at hs
        have hq : minor2Sum A = -3 * μ ^ 2 := by linear_combination hs
        have hd : A.det = -2 * μ ^ 3 := by linear_combination -hμ + μ * hq
        have hμ0 : μ ≠ 0 := by
          intro hz; apply hnil
          rw [hq, hd, hz]; simp
        refine ⟨-2 * μ, ?_, ?_⟩
        · rw [hq, hd]; ring
        · rw [hq]
          have h9 : (3 : ZMod p) * (-2 * μ) ^ 2 + -3 * μ ^ 2 = (3 * 3) * μ ^ 2 := by ring
          rw [h9]
          exact mul_ne_zero (mul_ne_zero h3ne h3ne) (pow_ne_zero 2 hμ0)
    obtain ⟨μ₀, hμ₀, hder⟩ := hsimple
    have hdetA : (A - μ₀ • (1 : Matrix (Fin 3) (Fin 3) (ZMod p))).det = 0 := by
      rw [det_sub_smul_one_sl3 htr]; linear_combination -hμ₀
    obtain ⟨v₀, hv₀, hv₀_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetA
    have hAv₀ : A *ᵥ v₀ = μ₀ • v₀ := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv₀_eq
      exact hv₀_eq
    have hdetAT : (Aᵀ - μ₀ • (1 : Matrix (Fin 3) (Fin 3) (ZMod p))).det = 0 := by
      rw [det_sub_smul_one_sl3 (by rw [Matrix.trace_transpose, htr]), minor2Sum_transpose,
        Matrix.det_transpose]
      linear_combination -hμ₀
    obtain ⟨ℓ₀, hℓ₀, hℓ₀_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetAT
    have hATℓ₀ : Aᵀ *ᵥ ℓ₀ = μ₀ • ℓ₀ := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hℓ₀_eq
      exact hℓ₀_eq
    have hℓA : ∀ x : Fin 3 → ZMod p, ℓ₀ ⬝ᵥ (A *ᵥ x) = μ₀ * (ℓ₀ ⬝ᵥ x) := fun x => by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hATℓ₀, smul_dotProduct, smul_eq_mul]
    obtain ⟨w₁, w₂, v₁, c, hc, hw₁, hw₂, hv₁, hcr⟩ := exists_orth_basis hℓ₀
    -- Show `ℓ₀ · v₀ ≠ 0`; otherwise `A` is conjugate to an upper-triangular matrix with
    -- diagonal `(μ₀, -2μ₀, μ₀)`, forcing `minor2Sum A = -3 μ₀²`, contradicting `hder`.
    have hdot_ne : ℓ₀ ⬝ᵥ v₀ ≠ 0 := by
      intro hdot0
      have hv2_ex : ∃ v₂ : Fin 3 → ZMod p, ℓ₀ ⬝ᵥ v₂ = 0 ∧ cross3 v₀ v₂ ≠ 0 := by
        by_contra hall; push Not at hall
        have h1 : cross3 v₀ w₁ = 0 := hall w₁ hw₁
        have h2 : cross3 v₀ w₂ = 0 := hall w₂ hw₂
        obtain ⟨a₁, rfl⟩ := (cross3_eq_zero_iff hv₀).mp h1
        obtain ⟨a₂, rfl⟩ := (cross3_eq_zero_iff hv₀).mp h2
        have hcr0 : cross3 (a₁ • v₀) (a₂ • v₀) = 0 := by
          funext i; fin_cases i <;> simp [cross3] <;> ring
        rw [hcr] at hcr0
        exact smul_ne_zero hc hℓ₀ hcr0
      obtain ⟨v₂, hv₂_orth, hcr_ne⟩ := hv2_ex
      -- `cross3 v₀ v₂` is orthogonal to both `v₀` and `v₂`, and `ℓ₀` is orthogonal to both,
      -- so `cross3 v₀ v₂ = t • ℓ₀` for some `t ≠ 0`, whence `det(v₀, v₂, v₁) = t ≠ 0`.
      have hcr_mul : ∃ t : ZMod p, t ≠ 0 ∧ cross3 v₀ v₂ = t • ℓ₀ := by
        have hvtp : cross3 (cross3 v₀ v₂) ℓ₀ = 0 := by
          funext i; fin_cases i <;>
            simp [cross3, dotProduct, Fin.sum_univ_three] at hdot0 hv₂_orth ⊢ <;>
            first | linear_combination v₂ 0 * hdot0 - v₀ 0 * hv₂_orth
                  | linear_combination v₂ 1 * hdot0 - v₀ 1 * hv₂_orth
                  | linear_combination v₂ 2 * hdot0 - v₀ 2 * hv₂_orth
        have hcr_ell : cross3 ℓ₀ (cross3 v₀ v₂) = 0 := by
          funext i; have hi := congrFun hvtp i
          fin_cases i <;> simp [cross3] at hi ⊢ <;> linear_combination -hi
        obtain ⟨t, ht⟩ := (cross3_eq_zero_iff hℓ₀).mp hcr_ell
        have ht0 : t ≠ 0 := by intro hz; rw [hz, zero_smul] at ht; exact hcr_ne ht
        exact ⟨t, ht0, ht⟩
      obtain ⟨t, ht0, ht_eq⟩ := hcr_mul
      let Q : Matrix (Fin 3) (Fin 3) (ZMod p) := (Matrix.of ![v₀, v₂, v₁])ᵀ
      have hQ : Q.det ≠ 0 := by
        rw [det_ofCols_eq_dot_cross, ht_eq, smul_dotProduct, smul_eq_mul, hv₁, mul_one]
        exact ht0
      let gQ := Matrix.GeneralLinearGroup.mkOfDetNeZero Q hQ
      set B := gQ⁻¹.1 * A * gQ.1
      have hB_tr : B.trace = 0 := by
        have := trace_conj gQ⁻¹ A
        simpa [B] using this.trans htr
      have hB_q : minor2Sum B = minor2Sum A := by
        have := minor2Sum_conj hp3 gQ⁻¹ A
        simpa [B] using this
      have hB_col0 : B *ᵥ ![1, 0, 0] = ![μ₀, 0, 0] := by
        have h1 : gQ.1 *ᵥ ![1, 0, 0] = v₀ := by
          funext i; simp [gQ, Q, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        have h2 : gQ.1 *ᵥ ![μ₀, 0, 0] = μ₀ • v₀ := by
          funext i; simp [gQ, Q, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
        change (gQ⁻¹.1 * A * gQ.1) *ᵥ ![1, 0, 0] = ![μ₀, 0, 0]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, hAv₀, ← h2,
          Matrix.mulVec_mulVec, show gQ⁻¹.1 * gQ.1 = 1 from gQ.inv_mul, Matrix.one_mulVec]
      have hB_row2 : ∀ x : Fin 3 → ZMod p, (B *ᵥ x) 2 = μ₀ * x 2 := fun x => by
        have hℓQ : ∀ y : Fin 3 → ZMod p, ℓ₀ ⬝ᵥ (Q *ᵥ y) = y 2 := fun y => by
          simp only [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons] at hdot0 hv₂_orth hv₁ ⊢
          linear_combination y 0 * hdot0 + y 1 * hv₂_orth + y 2 * hv₁
        have hQBx : Q *ᵥ (B *ᵥ x) = A *ᵥ (Q *ᵥ x) := by
          change gQ.1 *ᵥ ((gQ⁻¹.1 * A * gQ.1) *ᵥ x) = A *ᵥ (gQ.1 *ᵥ x)
          rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
            show gQ.1 * gQ⁻¹.1 = 1 from gQ.mul_inv, Matrix.one_mul, ← Matrix.mulVec_mulVec]
        rw [← hℓQ (B *ᵥ x), hQBx, hℓA, hℓQ]
      have hB00 : B 0 0 = μ₀ := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hB_col0 0
      have hB10 : B 1 0 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hB_col0 1
      have hB20 : B 2 0 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hB_col0 2
      have hB21 : B 2 1 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hB_row2 ![0, 1, 0]
      have hB22 : B 2 2 = μ₀ := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hB_row2 ![0, 0, 1]
      rw [Matrix.trace_fin_three, hB00, hB22] at hB_tr
      have hB11 : B 1 1 = -2 * μ₀ := by linear_combination hB_tr
      have hqB : minor2Sum B = -3 * μ₀ ^ 2 := by
        simp only [minor2Sum, hB00, hB10, hB20, hB21, hB22, hB11]; ring
      exact hder (by linear_combination -hB_q + hqB)
    -- Now `P = [v₀ | w₁ | w₂]` is invertible and conjugates `A` to `blockDiag12 μ₀ A₂`.
    let P : Matrix (Fin 3) (Fin 3) (ZMod p) := (Matrix.of ![v₀, w₁, w₂])ᵀ
    have hP : P.det ≠ 0 := by
      have hdetP : P.det = cross3 w₁ w₂ ⬝ᵥ v₀ := by
        rw [det_ofCols_eq_dot_cross]
        simp only [cross3, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        ring
      rw [hdetP, hcr, smul_dotProduct, smul_eq_mul]
      exact mul_ne_zero hc hdot_ne
    let gP := Matrix.GeneralLinearGroup.mkOfDetNeZero P hP
    set B := gP⁻¹.1 * A * gP.1
    have hB_col0 : B *ᵥ ![1, 0, 0] = ![μ₀, 0, 0] := by
      have h1 : gP.1 *ᵥ ![1, 0, 0] = v₀ := by
        funext i; simp [gP, P, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have h2 : gP.1 *ᵥ ![μ₀, 0, 0] = μ₀ • v₀ := by
        funext i; simp [gP, P, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
      change (gP⁻¹.1 * A * gP.1) *ᵥ ![1, 0, 0] = ![μ₀, 0, 0]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, hAv₀, ← h2,
        Matrix.mulVec_mulVec, show gP⁻¹.1 * gP.1 = 1 from gP.inv_mul, Matrix.one_mulVec]
    have hB_row0 : ∀ x : Fin 3 → ZMod p, (B *ᵥ x) 0 = μ₀ * x 0 := fun x => by
      have hℓP : ∀ y : Fin 3 → ZMod p, ℓ₀ ⬝ᵥ (P *ᵥ y) = (ℓ₀ ⬝ᵥ v₀) * y 0 := fun y => by
        simp only [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] at hw₁ hw₂ ⊢
        linear_combination y 1 * hw₁ + y 2 * hw₂
      have hPBx : P *ᵥ (B *ᵥ x) = A *ᵥ (P *ᵥ x) := by
        change gP.1 *ᵥ ((gP⁻¹.1 * A * gP.1) *ᵥ x) = A *ᵥ (gP.1 *ᵥ x)
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          show gP.1 * gP⁻¹.1 = 1 from gP.mul_inv, Matrix.one_mul, ← Matrix.mulVec_mulVec]
      apply mul_left_cancel₀ hdot_ne
      rw [← hℓP (B *ᵥ x), hPBx, hℓA, hℓP]
      ring
    let A₂ : Matrix (Fin 2) (Fin 2) (ZMod p) := ![![B 1 1, B 1 2], ![B 2 1, B 2 2]]
    have hBeq : B = blockDiag12 μ₀ A₂ := by
      have hB00 : B 0 0 = μ₀ := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hB_col0 0
      have hB10 : B 1 0 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hB_col0 1
      have hB20 : B 2 0 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hB_col0 2
      have hB01 : B 0 1 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hB_row0 ![0, 1, 0]
      have hB02 : B 0 2 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hB_row0 ![0, 0, 1]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [blockDiag12, A₂, hB00, hB10, hB20, hB01, hB02]
    refine ⟨gP⁻¹, μ₀, A₂, by simpa [B] using hBeq, ?_⟩
    have hB_tr : B.trace = 0 := by
      have := trace_conj gP⁻¹ A; simpa [B] using this.trans htr
    have hB_q : minor2Sum B = minor2Sum A := by
      have := minor2Sum_conj hp3 gP⁻¹ A; simpa [B] using this
    rw [hBeq, Matrix.trace_fin_three] at hB_tr
    rw [hBeq] at hB_q
    simp only [blockDiag12, minor2Sum, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hB_tr hB_q
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue,
      Fin.reduceEq, ite_true, ite_false, mul_one, mul_zero, zero_sub]
    intro h0
    apply hder
    simp only [minor2Sum]
    linear_combination h0 + 2 * μ₀ * hB_tr - hB_q

end OrbitalInt

end AmitClass3Rank2
