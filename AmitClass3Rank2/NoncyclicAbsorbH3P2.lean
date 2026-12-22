/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.NoncyclicAbsorbH3CoreSetup
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Case `h = 3`, `p = 2`: coordinate-free Reed-Muller Theorem N16

Pure-kernel closure of the `p = 2` hard core (`h = 3`, `β(V, K) = 0`, regular elliptic pencil)
without `𝔽₈`, `MvPolynomial`, or `Λ⁵` exterior algebra:
- Coordinate-free Boolean degree `IsDegLe` and iterated discrete differences `bDiffN`;
- First-gap Reed-Muller theorem (`rm_first_gap`) and `32 × 32` binary matrix bound
  (`matrix32_weight_62`, `rm_deg6_spanning_dvd_seven`);
- Explicit normal form for regular elliptic pairs over `𝔽₂` (`p2_elliptic_pair_normal_form`,
  `C0T_order_seven`) and order-7 free action yielding `cubic_bound_p2`.
-/

public section

namespace AmitClass3Rank2

open Matrix

/-! ### Auxiliary `ZMod 2` helpers -/

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  decide +revert

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  decide +revert

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  decide +revert

private lemma zmod2_ne_zero_iff (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by
  decide +revert

private lemma zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  decide +revert

private lemma zmod2_add_one_ne_zero_iff (a : ZMod 2) : 1 + a ≠ 0 ↔ a = 0 := by
  decide +revert

private lemma add_self_zmod2 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] (v : E) :
    v + v = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have h : (2 : ZMod 2) • v = 0 := by rw [h2, zero_smul]
  simpa [two_smul] using h

private lemma neg_eq_self_zmod2 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] (v : E) :
    -v = v :=
  neg_eq_of_add_eq_zero_right (add_self_zmod2 v)

private lemma sub_eq_add_zmod2 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] (u v : E) :
    u - v = u + v := by
  rw [sub_eq_add_neg, neg_eq_self_zmod2]

private lemma sum_zmod2_eq_card_filter {α : Type*} [Fintype α] (f : α → ZMod 2) :
    ∑ x : α, f x = ((Finset.univ.filter fun x => f x ≠ 0).card : ZMod 2) := by
  have h : ∀ x : α, f x = if f x ≠ 0 then (1 : ZMod 2) else 0 := by
    intro x
    rcases zmod2_cases (f x) with h0 | h1
    · simp [h0]
    · simp [h1]
  calc
    ∑ x : α, f x = ∑ x : α, (if f x ≠ 0 then (1 : ZMod 2) else 0) :=
      Finset.sum_congr rfl fun x _ => h x
    _ = ∑ _x ∈ Finset.univ.filter (fun x => f x ≠ 0), (1 : ZMod 2) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    _ = ((Finset.univ.filter fun x => f x ≠ 0).card : ZMod 2) := by
      simp

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  simpa using Finset.sum_filter_add_sum_filter_not s p (fun _ => (1 : ℕ))

private lemma natCard_eq_two_pow_finrank {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Finite E] : Nat.card E = 2 ^ Module.finrank (ZMod 2) E := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

/-! ### 2. Section 4.1: Coordinate-free Boolean degree `IsDegLe` and `bDiffN` -/

@[expose] def bDiff {E : Type*} [AddCommGroup E] (v : E) (g : E → ZMod 2) :
    E → ZMod 2 :=
  fun x => g (x + v) + g x

@[expose] def IsDegLe {E : Type*} [AddCommGroup E] : ℕ → (E → ZMod 2) → Prop
  | 0, g => ∀ x y, g x = g y
  | d + 1, g => ∀ v, IsDegLe d (bDiff v g)

@[expose] def bDiffN {E : Type*} [AddCommGroup E] :
    ∀ {k : ℕ}, (Fin k → E) → (E → ZMod 2) → (E → ZMod 2)
  | 0, _, g => g
  | _ + 1, v, g => bDiff (v 0) (bDiffN (v ∘ Fin.succ) g)

section BDiffGroup

variable {E : Type*} [AddCommGroup E]

lemma bDiff_zero (g : E → ZMod 2) : bDiff 0 g = 0 := by
  funext x; simp [bDiff, zmod2_add_self]

lemma bDiff_const (v : E) (c : ZMod 2) : bDiff v (fun _ => c) = 0 := by
  funext x; simp [bDiff, zmod2_add_self]

lemma bDiff_add (v : E) (f g : E → ZMod 2) : bDiff v (f + g) = bDiff v f + bDiff v g := by
  funext x; simp only [bDiff, Pi.add_apply]; ring

lemma bDiff_smul (v : E) (c : ZMod 2) (g : E → ZMod 2) :
    bDiff v (fun x => c * g x) = fun x => c * bDiff v g x := by
  funext x; simp only [bDiff]; ring

lemma bDiff_comm (u v : E) (g : E → ZMod 2) : bDiff u (bDiff v g) = bDiff v (bDiff u g) := by
  funext x; simp only [bDiff, add_right_comm x u v]; ring

lemma bDiff_add_vec (u v : E) (g : E → ZMod 2) :
    bDiff (u + v) g = bDiff u g + bDiff v g + bDiff u (bDiff v g) := by
  funext x
  simp only [bDiff, Pi.add_apply, add_assoc]
  have h : ∀ a b c d : ZMod 2, a + d = (b + d) + (c + d) + ((a + b) + (c + d)) := by
    decide
  rw [add_comm u v]
  simpa [add_assoc] using h (g (x + (v + u))) (g (x + u)) (g (x + v)) (g x)

lemma bDiff_mul (v : E) (f g : E → ZMod 2) :
    bDiff v (f * g) = bDiff v f * g + f * bDiff v g + bDiff v f * bDiff v g := by
  funext x
  simp only [bDiff, Pi.mul_apply, Pi.add_apply]
  have h : ∀ a b c d : ZMod 2, a * c + b * d = (a + b) * d + b * (c + d) + (a + b) * (c + d) := by
    decide
  exact h (f (x + v)) (f x) (g (x + v)) (g x)

lemma IsDegLe.const (d : ℕ) (c : ZMod 2) : IsDegLe d (fun _ : E => c) := by
  induction d generalizing c with
  | zero => intro _ _; rfl
  | succ d ih =>
    intro v
    rw [bDiff_const]
    exact ih 0

lemma IsDegLe.zero (d : ℕ) : IsDegLe d (0 : E → ZMod 2) :=
  IsDegLe.const d 0

lemma IsDegLe.mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) {g : E → ZMod 2} (hg : IsDegLe d₁ g) :
    IsDegLe d₂ g := by
  suffices hstep : ∀ d (f : E → ZMod 2), IsDegLe d f → IsDegLe (d + 1) f by
    induction h with
    | refl => exact hg
    | step _ ih => exact hstep _ _ ih
  intro d
  induction d with
  | zero =>
    intro f hf v x y
    simp only [bDiff, hf (x + v) x, hf (y + v) y, zmod2_add_self]
  | succ d ih =>
    intro f hf v
    exact ih (bDiff v f) (hf v)

lemma IsDegLe.add {d : ℕ} {f g : E → ZMod 2} (hf : IsDegLe d f) (hg : IsDegLe d g) :
    IsDegLe d (f + g) := by
  induction d generalizing f g with
  | zero =>
    intro x y
    simp only [Pi.add_apply, hf x y, hg x y]
  | succ d ih =>
    intro v
    rw [bDiff_add]
    exact ih (hf v) (hg v)

lemma IsDegLe.sum {ι : Type*} {d : ℕ} (s : Finset ι) {f : ι → E → ZMod 2}
    (hf : ∀ i ∈ s, IsDegLe d (f i)) : IsDegLe d (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsDegLe.const (E := E) d 0
  | @insert a t ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a t, f i x) = f a + fun x => ∑ i ∈ t, f i x := by
      funext x; simp [Finset.sum_insert ha]
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma IsDegLe.smul_const {d : ℕ} (c : ZMod 2) {g : E → ZMod 2} (hg : IsDegLe d g) :
    IsDegLe d (fun x => c * g x) := by
  induction d generalizing g with
  | zero => intro x y; dsimp; rw [hg x y]
  | succ d ih =>
    intro v
    rw [bDiff_smul]
    exact ih (hg v)

lemma IsDegLe.mul {d₁ d₂ : ℕ} {f g : E → ZMod 2} (hf : IsDegLe d₁ f) (hg : IsDegLe d₂ g) :
    IsDegLe (d₁ + d₂) (f * g) := by
  induction d₁ generalizing d₂ f g with
  | zero =>
    rw [zero_add]
    have hfun : f * g = fun x => f 0 * g x := by
      funext x; simp [Pi.mul_apply, hf x 0]
    rw [hfun]
    exact hg.smul_const (f 0)
  | succ d₁ ih₁ =>
    induction d₂ generalizing g with
    | zero =>
      rw [add_zero]
      have hfun : f * g = fun x => g 0 * f x := by
        funext x; simp [Pi.mul_apply, hg x 0, mul_comm]
      rw [hfun]
      exact hf.smul_const (g 0)
    | succ d₂ ih₂ =>
      have hdeg : d₁ + 1 + (d₂ + 1) = (d₁ + d₂ + 1) + 1 := by omega
      rw [hdeg]
      intro v
      rw [bDiff_mul]
      have h1 : IsDegLe (d₁ + d₂ + 1) (bDiff v f * g) := by
        simpa [Nat.add_assoc] using ih₁ (hf v) hg
      have h2 : IsDegLe (d₁ + d₂ + 1) (f * bDiff v g) := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih₂ (hg v)
      have h3 : IsDegLe (d₁ + d₂ + 1) (bDiff v f * bDiff v g) :=
        (ih₁ (hf v) (hg v)).mono (Nat.le_succ _)
      exact (h1.add h2).add h3

lemma bDiffN_add {k : ℕ} (v : Fin k → E) (f g : E → ZMod 2) :
    bDiffN v (f + g) = bDiffN v f + bDiffN v g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [bDiffN, ih, bDiff_add]

lemma bDiffN_zero_fun {k : ℕ} (v : Fin k → E) : bDiffN v (0 : E → ZMod 2) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [bDiffN, ih]
    exact bDiff_const (v 0) 0

lemma bDiffN_bDiff_comm {k : ℕ} (v : Fin k → E) (u : E) (g : E → ZMod 2) :
    bDiffN v (bDiff u g) = bDiff u (bDiffN v g) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [bDiffN, ih, bDiff_comm]

lemma bDiffN_cons {k : ℕ} (u : E) (v : Fin k → E) (g : E → ZMod 2) :
    bDiffN (Fin.cons u v) g = bDiff u (bDiffN v g) := by
  simp [bDiffN]

theorem bDiffN_eq_sum {k : ℕ} (v : Fin k → E) (g : E → ZMod 2) (x : E) :
    bDiffN v g x = ∑ s : Fin k → Bool, g (x + ∑ i, if s i then v i else 0) := by
  induction k generalizing x with
  | zero =>
    simp [bDiffN]
  | succ k ih =>
    simp only [bDiffN, bDiff, ih]
    let e : (Bool × (Fin k → Bool)) ≃ (Fin (k + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun s => (s 0, s ∘ Fin.succ)
        left_inv := fun ⟨b, s⟩ => by ext <;> simp
        right_inv := fun s => by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp }
    rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    congr 1
    · refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      rw [Fin.sum_univ_succ, add_assoc]
      simp [e]
    · refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      rw [Fin.sum_univ_succ]
      simp [e]

lemma bDiffN_eq_bDiff_succAbove {k : ℕ} (v : Fin (k + 1) → E) (i : Fin (k + 1))
    (g : E → ZMod 2) :
    bDiffN v g = bDiff (v i) (bDiffN (v ∘ i.succAbove) g) := by
  induction k with
  | zero =>
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    rfl
  | succ k ih =>
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      change bDiff (v 0) (bDiffN (v ∘ Fin.succ) g) =
        bDiff (v j.succ) (bDiffN (v ∘ j.succ.succAbove) g)
      rw [ih (v ∘ Fin.succ) j, bDiff_comm]
      congr 1
      have hcomp : (v ∘ j.succ.succAbove) ∘ Fin.succ = (v ∘ Fin.succ) ∘ j.succAbove := by
        funext r
        have hr : j.succ.succAbove r.succ = (j.succAbove r).succ := by
          simp only [Fin.succAbove, Fin.lt_def, Fin.val_succ, Fin.val_castSucc,
            Nat.add_lt_add_iff_right]
          split_ifs <;> rfl
        exact congrArg v hr
      have h0 : j.succ.succAbove 0 = 0 := by
        simp [Fin.succAbove]
      change bDiff (v 0) (bDiffN ((v ∘ Fin.succ) ∘ j.succAbove) g) =
        bDiff ((v ∘ j.succ.succAbove) 0) (bDiffN ((v ∘ j.succ.succAbove) ∘ Fin.succ) g)
      simp only [Function.comp_apply, h0, hcomp]

lemma bDiffN_eq_zero_of_zero {k : ℕ} {v : Fin k → E} {i : Fin k} (hv : v i = 0)
    (g : E → ZMod 2) : bDiffN v g = 0 := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    rw [bDiffN_eq_bDiff_succAbove v i g, hv, bDiff_zero]

end BDiffGroup

section BDiffAPI

variable {E E' : Type*} [AddCommGroup E] [Module (ZMod 2) E]
  [AddCommGroup E'] [Module (ZMod 2) E']

lemma bDiff_self (v : E) (g : E → ZMod 2) : bDiff v (bDiff v g) = 0 := by
  funext x
  simp only [bDiff, Pi.zero_apply, add_assoc, add_self_zmod2, add_zero]
  have h := zmod2_add_self (g (x + v))
  have h' := zmod2_add_self (g x)
  linear_combination h + h'

lemma IsDegLe.comp_affine {d : ℕ} (L : E' →ₗ[ZMod 2] E) (c : E) {g : E → ZMod 2}
    (hg : IsDegLe d g) : IsDegLe d (fun x => g (L x + c)) := by
  induction d generalizing g with
  | zero => intro x y; exact hg _ _
  | succ d ih =>
    intro v
    have hfun : bDiff v (fun x => g (L x + c)) = fun x => bDiff (L v) g (L x + c) := by
      funext x
      simp only [bDiff, map_add, add_right_comm (L x) (L v) c]
    rw [hfun]
    exact ih (hg (L v))

lemma IsDegLe.linear (ℓ : E →ₗ[ZMod 2] ZMod 2) : IsDegLe 1 ℓ := by
  intro v x y
  simp only [bDiff, map_add]
  have hx := zmod2_add_self (ℓ x)
  have hy := zmod2_add_self (ℓ y)
  linear_combination hx - hy

lemma IsDegLe.bilinear (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) :
    IsDegLe 2 (fun x => B x x) := by
  intro v
  have hfun : bDiff v (fun x => B x x) =
      (fun x => B x v) + (fun x => B v x) + (fun _ => B v v) := by
    funext x
    simp only [bDiff, Pi.add_apply, map_add, LinearMap.add_apply]
    have hxx := zmod2_add_self (B x x)
    linear_combination hxx
  rw [hfun]
  exact ((IsDegLe.linear (B.flip v)).add (IsDegLe.linear (B v))).add (IsDegLe.const 1 _)

lemma IsDegLe.trilinear (T : E →ₗ[ZMod 2] E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) :
    IsDegLe 3 (fun x => T x x x) := by
  intro v
  have hfun : bDiff v (fun x => T x x x) =
      ((fun x => T x x v) + (fun x => T x v x) + (fun x => T v x x)) +
      ((fun x => T x v v) + (fun x => T v x v) + (fun x => T v v x) +
        (fun _ => T v v v)) := by
    funext x
    simp only [bDiff, Pi.add_apply, map_add, LinearMap.add_apply]
    have hxxx := zmod2_add_self (T x x x)
    linear_combination hxxx
  rw [hfun]
  let B₁ : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2 :=
    LinearMap.mk₂ (ZMod 2) (fun x y => T x y v)
      (fun x₁ x₂ y => by simp) (fun c x y => by simp)
      (fun x y₁ y₂ => by simp) (fun c x y => by simp)
  let B₂ : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2 :=
    LinearMap.mk₂ (ZMod 2) (fun x y => T x v y)
      (fun x₁ x₂ y => by simp) (fun c x y => by simp)
      (fun x y₁ y₂ => by simp) (fun c x y => by simp)
  let B₃ : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2 := T v
  let L₁ : E →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => T x v v, map_add' := fun _ _ => by simp,
      map_smul' := fun _ _ => by simp }
  let L₂ : E →ₗ[ZMod 2] ZMod 2 := (T v).flip v
  let L₃ : E →ₗ[ZMod 2] ZMod 2 := T v v
  have hQ : IsDegLe 2 ((fun x => T x x v) + (fun x => T x v x) + (fun x => T v x x)) :=
    ((IsDegLe.bilinear B₁).add (IsDegLe.bilinear B₂)).add (IsDegLe.bilinear B₃)
  have hL : IsDegLe 2 ((fun x => T x v v) + (fun x => T v x v) + (fun x => T v v x) +
      (fun _ => T v v v)) :=
    ((((IsDegLe.linear L₁).add (IsDegLe.linear L₂)).add (IsDegLe.linear L₃)).mono
      (by decide : 1 ≤ 2)).add (IsDegLe.const 2 _)
  exact hQ.add hL

lemma bDiffN_comp_affine {k : ℕ} (L : E' →ₗ[ZMod 2] E) (c : E) (v : Fin k → E')
    (g : E → ZMod 2) (x : E') :
    bDiffN v (fun y => g (L y + c)) x = bDiffN (L ∘ v) g (L x + c) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [bDiffN, bDiff, Function.comp_apply]
    rw [ih (v ∘ Fin.succ) (x + v 0), ih (v ∘ Fin.succ) x, map_add, add_right_comm (L x) (L (v 0)) c]
    rfl

theorem isDegLe_iff_bDiffN_eq_zero {d : ℕ} {g : E → ZMod 2} :
    IsDegLe d g ↔ ∀ (v : Fin (d + 1) → E) (x : E), bDiffN v g x = 0 := by
  induction d generalizing g with
  | zero =>
    constructor
    · intro hg v x
      simp only [bDiffN, bDiff, hg (x + v 0) x, zmod2_add_self]
    · intro h x y
      have hv := h (fun _ => y + x) x
      simp only [bDiffN, bDiff] at hv
      have hxy : x + (y + x) = y := by
        rw [add_comm y x, ← add_assoc, add_self_zmod2, zero_add]
      rw [hxy, zmod2_add_eq_zero_iff] at hv
      exact hv.symm
  | succ d ih =>
    constructor
    · intro hg v x
      have h0 := (ih.mp (hg (v 0))) (v ∘ Fin.succ) x
      rw [bDiffN_bDiff_comm] at h0
      exact h0
    · intro h u
      apply ih.mpr
      intro v x
      rw [bDiffN_bDiff_comm, ← bDiffN_cons]
      exact h (Fin.cons u v) x

theorem bDiffN_const_of_isDegLe {k : ℕ} {g : E → ZMod 2} (hg : IsDegLe k g)
    (v : Fin k → E) (x y : E) : bDiffN v g x = bDiffN v g y := by
  have h0 : ∀ w : E, bDiff w (bDiffN v g) = 0 := by
    intro w
    funext z
    rw [← bDiffN_cons]
    exact isDegLe_iff_bDiffN_eq_zero.mp hg (Fin.cons w v) z
  have h := congrFun (h0 (y + x)) x
  simp only [bDiff, Pi.zero_apply] at h
  have hxy : x + (y + x) = y := by
    rw [add_comm y x, ← add_assoc, add_self_zmod2, zero_add]
  rw [hxy, zmod2_add_eq_zero_iff] at h
  exact h.symm

theorem bDiffN_alt {k : ℕ} {v : Fin k → E} {i j : Fin k} (hij : i ≠ j) (hv : v i = v j)
    (g : E → ZMod 2) : bDiffN v g = 0 := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    rw [bDiffN_eq_bDiff_succAbove v i g]
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
    cases k with
    | zero => exact Fin.elim0 j'
    | succ k' =>
      rw [bDiffN_eq_bDiff_succAbove (v ∘ i.succAbove) j' g, Function.comp_apply, ← hv,
        bDiff_self]

theorem bDiffN_add_left_of_isDegLe {k : ℕ} {g : E → ZMod 2} (hg : IsDegLe (k + 1) g)
    (a b : E) (v : Fin k → E) :
    bDiffN (Fin.cons (a + b) v) g =
      bDiffN (Fin.cons a v) g + bDiffN (Fin.cons b v) g := by
  rw [bDiffN_cons, bDiffN_cons, bDiffN_cons, bDiff_add_vec]
  have hzero : bDiff a (bDiff b (bDiffN v g)) = 0 := by
    funext x
    rw [← bDiffN_cons, ← bDiffN_cons]
    exact isDegLe_iff_bDiffN_eq_zero.mp hg (Fin.cons a (Fin.cons b v)) x
  rw [hzero, add_zero]

lemma bDiffN_eq_sum_zmod2 {k : ℕ} (v : Fin k → E) (g : E → ZMod 2) (x : E) :
    bDiffN v g x = ∑ c : Fin k → ZMod 2, g (x + ∑ i, c i • v i) := by
  rw [bDiffN_eq_sum]
  let e : (Fin k → Bool) ≃ (Fin k → ZMod 2) :=
    Equiv.piCongrRight fun _ =>
      { toFun := fun b => if b then 1 else 0
        invFun := fun z => decide (z ≠ 0)
        left_inv := fun b => by cases b <;> decide
        right_inv := fun z => by rcases zmod2_cases z with rfl | rfl <;> decide }
  refine Fintype.sum_equiv e _ _ fun s => ?_
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : s i <;> simp [e, h]

theorem bDiffN_indicator_flat [Finite E] {k : ℕ} (K : Submodule (ZMod 2) E)
    (hK : Module.finrank (ZMod 2) K + k = Module.finrank (ZMod 2) E)
    (a : E) {g : E → ZMod 2} (hg : ∀ x : E, g x ≠ 0 ↔ x - a ∈ K)
    (v : Fin k → E) (x : E) :
    bDiffN v g x = 1 ↔ LinearIndependent (ZMod 2) (K.mkQ ∘ v) := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let φ : (Fin k → ZMod 2) →ₗ[ZMod 2] (E ⧸ K) :=
    { toFun := fun c => K.mkQ (∑ i, c i • v i)
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, map_smul,
          RingHom.id_apply] }
  have hker : LinearIndependent (ZMod 2) (K.mkQ ∘ v) ↔ Function.Injective φ := by
    rw [Fintype.linearIndependent_iff, injective_iff_map_eq_zero]
    constructor
    · intro h c hc
      funext i
      apply h c
      simpa [φ, map_sum, map_smul] using hc
    · intro h c hc i
      have hc' : φ c = 0 := by simpa [φ, map_sum, map_smul] using hc
      exact congrFun (h c hc') i
  have hqdim : Module.finrank (ZMod 2) (E ⧸ K) = k := by
    have hq := K.finrank_quotient_add_finrank
    omega
  have hmem : ∀ c : Fin k → ZMod 2,
      g (x + ∑ i, c i • v i) ≠ 0 ↔ φ c = K.mkQ (a - x) := by
    intro c
    rw [hg, ← Submodule.Quotient.mk_eq_zero]
    have heq : (x + ∑ i, c i • v i) - a = (∑ i, c i • v i) - (a - x) := by abel
    rw [heq]
    change K.mkQ ((∑ i, c i • v i) - (a - x)) = 0 ↔ φ c = K.mkQ (a - x)
    rw [map_sub, sub_eq_zero]
    rfl
  rw [bDiffN_eq_sum_zmod2, sum_zmod2_eq_card_filter]
  have hfilt : (Finset.univ.filter fun c : Fin k → ZMod 2 => g (x + ∑ i, c i • v i) ≠ 0) =
      Finset.univ.filter fun c : Fin k → ZMod 2 => φ c = K.mkQ (a - x) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem]
  rw [hfilt]
  by_cases hli : LinearIndependent (ZMod 2) (K.mkQ ∘ v)
  · simp only [hli, iff_true]
    have hinj : Function.Injective φ := hker.mp hli
    have hcard : Fintype.card (Fin k → ZMod 2) = Nat.card (E ⧸ K) := by
      rw [natCard_eq_two_pow_finrank, hqdim, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hsurj : Function.Surjective φ := by
      let _ : Fintype (E ⧸ K) := Fintype.ofFinite (E ⧸ K)
      rw [Nat.card_eq_fintype_card] at hcard
      exact (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard⟩ |>.2
    obtain ⟨c₀, hc₀⟩ := hsurj (K.mkQ (a - x))
    have hsing : (Finset.univ.filter fun c => φ c = K.mkQ (a - x)) = {c₀} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hc => hinj (hc.trans hc₀.symm), fun hc => hc ▸ hc₀⟩
    rw [hsing, Finset.card_singleton]
    rfl
  · simp only [hli, iff_false]
    have hninj : ¬ Function.Injective φ := mt hker.mpr hli
    rw [injective_iff_map_eq_zero] at hninj
    push Not at hninj
    obtain ⟨c₀, hc₀_ker, hc₀_ne⟩ := hninj
    set S := Finset.univ.filter fun c : Fin k → ZMod 2 => φ c = K.mkQ (a - x)
    have hS_inv : ∀ c ∈ S, c + c₀ ∈ S := by
      intro c hc
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      rw [map_add, hc, hc₀_ker, add_zero]
    have heven : Even S.card := by
      have hcard_inv : ∀ T : Finset (Fin k → ZMod 2),
          (∀ c ∈ T, c + c₀ ∈ T) → Even T.card := by
        intro T
        induction hn : T.card using Nat.strong_induction_on generalizing T with
        | _ n ih =>
          intro hT
          by_cases hne : T.Nonempty
          · obtain ⟨c, hc⟩ := hne
            have hc' : c + c₀ ∈ T := hT c hc
            have hne_cc : c + c₀ ≠ c := by
              intro h; exact hc₀_ne (by simpa using h)
            let T' := (T.erase c).erase (c + c₀)
            have hT' : ∀ d ∈ T', d + c₀ ∈ T' := by
              intro d hd
              simp only [T', Finset.mem_erase] at hd ⊢
              refine ⟨?_, ?_, hT d hd.2.2⟩
              · intro heq
                have := congrArg (· + c₀) heq
                simp only [add_assoc, add_self_zmod2, add_zero] at this
                exact hd.2.1 this
              · intro heq
                have := congrArg (· + c₀) heq
                simp only [add_assoc, add_self_zmod2, add_zero] at this
                exact hd.1 this
            have hcard' : T'.card + 2 = T.card := by
              have h1 : (T.erase c).card + 1 = T.card := Finset.card_erase_add_one hc
              have hmem' : c + c₀ ∈ T.erase c := Finset.mem_erase.mpr ⟨hne_cc, hc'⟩
              have h2 : T'.card + 1 = (T.erase c).card := Finset.card_erase_add_one hmem'
              omega
            have hev' : Even T'.card := ih T'.card (by omega) T' rfl hT'
            rcases hev' with ⟨m, hm⟩
            exact ⟨m + 1, by omega⟩
          · rw [← hn, Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
            exact ⟨0, rfl⟩
      exact hcard_inv S hS_inv
    rcases heven with ⟨m, hm⟩
    rw [hm, Nat.cast_add, zmod2_add_self]
    decide

lemma bDiffN_indicator_flat_of_mem [Finite E] {k : ℕ} (K : Submodule (ZMod 2) E)
    (hK : Module.finrank (ZMod 2) K + k = Module.finrank (ZMod 2) E)
    (a : E) {g : E → ZMod 2} (hg : ∀ x : E, g x ≠ 0 ↔ x - a ∈ K)
    {v : Fin k → E} {i : Fin k} (hv : v i ∈ K) (x : E) :
    bDiffN v g x = 0 := by
  rcases zmod2_cases (bDiffN v g x) with h0 | h1
  · exact h0
  · exfalso
    have hli := (bDiffN_indicator_flat K hK a hg v x).mp h1
    have h0 : (K.mkQ ∘ v) i = 0 := by
      simp [Submodule.Quotient.mk_eq_zero, hv]
    exact hli.ne_zero i h0

end BDiffAPI

/-! ### 3. Lemma P2.1 (`rm_first_gap`, Lemma N16a) -/

private lemma card_support_shift {E : Type*} [AddCommGroup E] (g : E → ZMod 2) (a : E) :
    Nat.card {x : E // g (x + a) ≠ 0} = Nat.card {x : E // g x ≠ 0} := by
  refine Nat.card_congr
    { toFun := fun x => ⟨x.1 + a, x.2⟩
      invFun := fun y => ⟨y.1 - a, by simpa using y.2⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp) }

private lemma card_support_compl_sum {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Finite E] (U W : Submodule (ZMod 2) E) (hUW : IsCompl U W) (g : E → ZMod 2)
    (hW0 : ∀ w ∈ W, g w = 0) [Fintype U] [DecidableEq U] :
    Nat.card {x : E // g x ≠ 0} =
      ∑ u ∈ Finset.univ.filter (fun u : U => u ≠ 0),
        Nat.card {w : W // g (u.1 + w.1) ≠ 0} := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype W := Fintype.ofFinite W
  let e : (U × W) ≃ₗ[ZMod 2] E := Submodule.prodEquivOfIsCompl U W hUW
  have h1 : Nat.card {x : E // g x ≠ 0} = Nat.card {p : U × W // g (p.1.1 + p.2.1) ≠ 0} := by
    refine Nat.card_congr
      { toFun := fun x => ⟨e.symm x.1, by
          have hx : e (e.symm x.1) = x.1 := e.apply_symm_apply x.1
          change g (e (e.symm x.1)) ≠ 0
          rw [hx]; exact x.2⟩
        invFun := fun p => ⟨e p, p.2⟩
        left_inv := fun x => Subtype.ext (e.apply_symm_apply x.1)
        right_inv := fun p => Subtype.ext (e.symm_apply_apply p.1) }
  rw [h1]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hbi : (Finset.univ.filter fun p : U × W => g (p.1.1 + p.2.1) ≠ 0) =
      (Finset.univ.filter fun u : U => u ≠ 0).biUnion
        (fun u => (Finset.univ.filter fun w : W => g (u.1 + w.1) ≠ 0).image (fun w => (u, w))) := by
    ext ⟨u, w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro hne
      have hu : u ≠ 0 := by
        intro hu0; subst hu0; simp [hW0 w.1 w.2] at hne
      exact ⟨u, hu, w, hne, rfl, rfl⟩
    · rintro ⟨u', _, w', hw', rfl, rfl⟩
      exact hw'
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.card_image_of_injective]
    intro w₁ w₂ h; exact (Prod.mk.inj h).2
  · intro u₁ _ u₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    rintro ⟨u, w⟩ h1 h2
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨_, _, rfl, _⟩
    rcases h2 with ⟨_, _, h2u, _⟩
    exact hne h2u.symm

private lemma finrank_span_singleton_sup_of_not_mem {E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [Finite E] (W : Submodule (ZMod 2) E) {u : E} (hu : u ∉ W) :
    Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) {u} ⊔ W) =
      Module.finrank (ZMod 2) W + 1 := by
  have hu0 : u ≠ 0 := fun h => hu (h ▸ W.zero_mem)
  have hdisj : Disjoint (Submodule.span (ZMod 2) {u}) W := by
    rw [Submodule.disjoint_def]
    intro x hx hxW
    rw [Submodule.mem_span_singleton] at hx
    rcases hx with ⟨c, rfl⟩
    rcases zmod2_cases c with rfl | rfl
    · simp
    · simp only [one_smul] at hxW; exact absurd hxW hu
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span (ZMod 2) {u}) W
  rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hu0] at hsup
  omega

theorem rm_first_gap {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Finite E]
    (g : E → ZMod 2) (d : ℕ) (hg : IsDegLe d g) (hne : ∃ x, g x ≠ 0) :
    let wt := Nat.card {x : E // g x ≠ 0}
    Nat.card E ≤ 2 ^ d * wt ∧
    (2 ^ (d + 1) * wt < 3 * Nat.card E →
      ∃ (a : E) (K : Submodule (ZMod 2) E),
        Module.finrank (ZMod 2) K + d = Module.finrank (ZMod 2) E ∧
        ∀ x : E, g x ≠ 0 ↔ x - a ∈ K) := by
  suffices hmain : ∀ n : ℕ, ∀ {F : Type _} [AddCommGroup F] [Module (ZMod 2) F] [Finite F],
      Module.finrank (ZMod 2) F = n →
      ∀ (g : F → ZMod 2) (d : ℕ), IsDegLe d g → (∃ x, g x ≠ 0) →
        let wt := Nat.card {x : F // g x ≠ 0}
        Nat.card F ≤ 2 ^ d * wt ∧
        (2 ^ (d + 1) * wt < 3 * Nat.card F →
          ∃ (a : F) (K : Submodule (ZMod 2) F),
            Module.finrank (ZMod 2) K + d = Module.finrank (ZMod 2) F ∧
            ∀ x : F, g x ≠ 0 ↔ x - a ∈ K) from
    hmain (Module.finrank (ZMod 2) E) rfl g d hg hne
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F _ _ _ hn g d hg hne
    by_cases hall : ∀ x : F, g x ≠ 0
    · have hwt : Nat.card {x : F // g x ≠ 0} = Nat.card F :=
        Nat.card_congr (Equiv.subtypeUnivEquiv hall)
      refine ⟨?_, ?_⟩
      · rw [hwt]
        exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos d)
      · intro hlt
        rw [hwt] at hlt
        have hpos : 0 < Nat.card F := by
          rw [natCard_eq_two_pow_finrank]; exact Nat.two_pow_pos _
        have hd0 : d = 0 := by
          by_contra hd
          have h4 : 4 ≤ 2 ^ (d + 1) := by
            have : 2 ≤ d + 1 := by omega
            calc 4 = 2 ^ 2 := by decide
              _ ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by decide) this
          have : 4 * Nat.card F ≤ 2 ^ (d + 1) * Nat.card F := Nat.mul_le_mul_right _ h4
          omega
        subst hd0
        exact ⟨0, ⊤, by simp, fun x => by simp [hall x]⟩
    · push Not at hall
      obtain ⟨x₀, hx₀⟩ := hall
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := by
        cases d with
        | zero =>
          obtain ⟨x₁, hx₁⟩ := hne
          exact absurd ((hg x₁ x₀).trans hx₀) hx₁
        | succ d' => exact ⟨d', rfl⟩
      classical
      have hex : ∃ j : ℕ, ∃ (a : F) (W : Submodule (ZMod 2) F),
          Module.finrank (ZMod 2) W + j = Module.finrank (ZMod 2) F ∧
          ∀ w ∈ W, g (a + w) = 0 :=
        ⟨Module.finrank (ZMod 2) F, x₀, ⊥, by simp, fun w hw => by
          rw [Submodule.mem_bot (R := ZMod 2)] at hw
          rw [hw, add_zero]; exact hx₀⟩
      set j := Nat.find hex with hj_def
      have hj_spec := Nat.find_spec hex
      rw [← hj_def] at hj_spec
      have hj_min : ∀ j' < j, ¬ ∃ (a : F) (W : Submodule (ZMod 2) F),
          Module.finrank (ZMod 2) W + j' = Module.finrank (ZMod 2) F ∧
          ∀ w ∈ W, g (a + w) = 0 := fun j' hj' => Nat.find_min hex hj'
      obtain ⟨a, W, hWdim, hW0⟩ := hj_spec
      have hj_pos : 1 ≤ j := by
        by_contra h0
        have hj0 : j = 0 := by omega
        rw [hj0, add_zero] at hWdim
        have hWtop : W = ⊤ := Submodule.eq_top_of_finrank_eq hWdim
        obtain ⟨x₁, hx₁⟩ := hne
        have : g x₁ = 0 := by
          have := hW0 (x₁ - a) (hWtop ▸ Submodule.mem_top)
          simpa [add_sub_cancel] using this
        exact hx₁ this
      let g' : F → ZMod 2 := fun x => g (x + a)
      have hg'_deg : IsDegLe (d' + 1) g' := hg.comp_affine LinearMap.id a
      have hg'_W0 : ∀ w ∈ W, g' w = 0 := fun w hw => by
        simpa [g', add_comm] using hW0 w hw
      have hwt_eq : Nat.card {x : F // g' x ≠ 0} = Nat.card {x : F // g x ≠ 0} :=
        card_support_shift g a
      obtain ⟨U, hUW⟩ := Submodule.exists_isCompl W
      have hUW' : IsCompl U W := hUW.symm
      have hUdim : Module.finrank (ZMod 2) U = j := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
        rw [hUW'.codisjoint.eq_top, hUW'.disjoint.eq_bot, finrank_top, finrank_bot,
          add_zero] at hsum
        omega
      let _ : Fintype U := Fintype.ofFinite U
      have hslice_ne : ∀ u : U, u ≠ 0 → ∃ w : W, g' (u.1 + w.1) ≠ 0 := by
        intro u hu
        by_contra hall0
        push Not at hall0
        have huW : u.1 ∉ W := fun hmem =>
          hu (Subtype.ext (Submodule.disjoint_def.mp hUW'.disjoint u.1 u.2 hmem))
        let W' : Submodule (ZMod 2) F := Submodule.span (ZMod 2) {u.1} ⊔ W
        have hW'dim : Module.finrank (ZMod 2) W' + (j - 1) = Module.finrank (ZMod 2) F := by
          rw [finrank_span_singleton_sup_of_not_mem W huW]; omega
        have hW'0 : ∀ x ∈ W', g (a + x) = 0 := by
          intro x hx
          rw [Submodule.mem_sup] at hx
          rcases hx with ⟨y, hy, w, hw, rfl⟩
          rw [Submodule.mem_span_singleton] at hy
          rcases hy with ⟨c, rfl⟩
          rcases zmod2_cases c with rfl | rfl
          · simpa using hW0 w hw
          · simpa [g', add_comm, add_left_comm, add_assoc] using hall0 ⟨w, hw⟩
        exact hj_min (j - 1) (by omega) ⟨a, W', hW'dim, hW'0⟩
      have hslice_deg : ∀ u : U, IsDegLe d' (fun w : W => g' (u.1 + w.1)) := by
        intro u
        have hfun : (fun w : W => g' (u.1 + w.1)) =
            fun w : W => bDiff u.1 g' (W.subtype w + 0) := by
          funext w
          simp only [bDiff, Submodule.coe_subtype, add_zero, hg'_W0 w.1 w.2, add_comm w.1 u.1]
        rw [hfun]
        exact (hg'_deg u.1).comp_affine W.subtype 0
      have hW_lt : Module.finrank (ZMod 2) W < n := by omega
      have hslice_ih : ∀ u : U, u ≠ 0 →
          Nat.card W ≤ 2 ^ d' * Nat.card {w : W // g' (u.1 + w.1) ≠ 0} ∧
          (2 ^ (d' + 1) * Nat.card {w : W // g' (u.1 + w.1) ≠ 0} < 3 * Nat.card W →
            ∃ (a_u : W) (K_u : Submodule (ZMod 2) W),
              Module.finrank (ZMod 2) K_u + d' = Module.finrank (ZMod 2) W ∧
              ∀ w : W, g' (u.1 + w.1) ≠ 0 ↔ w - a_u ∈ K_u) :=
        fun u hu => ih (Module.finrank (ZMod 2) W) hW_lt rfl _ d'
          (hslice_deg u) (hslice_ne u hu)
      have hpart := card_support_compl_sum U W hUW' g' hg'_W0
      rw [hwt_eq] at hpart
      have hnz_card : (Finset.univ.filter fun u : U => u ≠ 0).card = 2 ^ j - 1 := by
        have htot : Fintype.card U = 2 ^ j := by
          rw [← Nat.card_eq_fintype_card, natCard_eq_two_pow_finrank, hUdim]
        have hfilt : (Finset.univ.filter fun u : U => u ≠ 0) = Finset.univ.erase (0 : U) := by
          ext u; simp [Finset.mem_erase]
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, htot]
      have hE_card : Nat.card F = 2 ^ j * Nat.card W := by
        rw [natCard_eq_two_pow_finrank, natCard_eq_two_pow_finrank, ← hWdim, pow_add, mul_comm]
      have hsum_lb : (2 ^ j - 1) * Nat.card W ≤
          2 ^ d' * Nat.card {x : F // g x ≠ 0} := by
        rw [hpart, Finset.mul_sum]
        calc
          (2 ^ j - 1) * Nat.card W
              = ∑ _u ∈ Finset.univ.filter (fun u : U => u ≠ 0), Nat.card W := by
            rw [Finset.sum_const, smul_eq_mul, hnz_card]
          _ ≤ ∑ u ∈ Finset.univ.filter (fun u : U => u ≠ 0),
                2 ^ d' * Nat.card {w : W // g' (u.1 + w.1) ≠ 0} :=
            Finset.sum_le_sum fun u hu => (hslice_ih u (Finset.mem_filter.mp hu).2).1
      have hpow_j : 2 ≤ 2 ^ j := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj_pos
      refine ⟨?_, ?_⟩
      · rw [hE_card, pow_succ', mul_assoc]
        have h2j : 2 ^ j ≤ 2 * (2 ^ j - 1) := by omega
        calc
          2 ^ j * Nat.card W ≤ (2 * (2 ^ j - 1)) * Nat.card W := Nat.mul_le_mul_right _ h2j
          _ = 2 * ((2 ^ j - 1) * Nat.card W) := by ring
          _ ≤ 2 * (2 ^ d' * Nat.card {x : F // g x ≠ 0}) := Nat.mul_le_mul_left 2 hsum_lb
      · intro hlt
        have hWpos : 0 < Nat.card W := by
          rw [natCard_eq_two_pow_finrank]; exact Nat.two_pow_pos _
        have hj1 : j = 1 := by
          by_contra hne1
          have hj2 : 2 ≤ j := by omega
          have h4 : 4 ≤ 2 ^ j := by
            calc 4 = 2 ^ 2 := by decide
              _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj2
          have h1 : 4 * (2 ^ j - 1) * Nat.card W ≤
              2 ^ (d' + 1 + 1) * Nat.card {x : F // g x ≠ 0} := by
            have : 2 ^ (d' + 1 + 1) = 4 * 2 ^ d' := by ring
            rw [this, mul_assoc, mul_assoc]
            exact Nat.mul_le_mul_left 4 hsum_lb
          rw [hE_card] at hlt
          have hlt' : 4 * (2 ^ j - 1) * Nat.card W < 3 * 2 ^ j * Nat.card W := by
            linarith
          have hlt'' : 4 * (2 ^ j - 1) < 3 * 2 ^ j :=
            Nat.lt_of_mul_lt_mul_right hlt'
          omega
        have hnz1 : (Finset.univ.filter fun u : U => u ≠ 0).card = 1 := by
          rw [hnz_card, hj1]; rfl
        obtain ⟨u₁, hu₁_sing⟩ := Finset.card_eq_one.mp hnz1
        have hu₁_ne : u₁ ≠ 0 := by
          have : u₁ ∈ Finset.univ.filter (fun u : U => u ≠ 0) := by
            rw [hu₁_sing]; exact Finset.mem_singleton_self u₁
          exact (Finset.mem_filter.mp this).2
        have hu₁_only : ∀ u : U, u ≠ 0 → u = u₁ := by
          intro u hu
          have : u ∈ ({u₁} : Finset U) := by
            rw [← hu₁_sing]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
          exact Finset.mem_singleton.mp this
        rw [hu₁_sing, Finset.sum_singleton] at hpart
        have hlt_u₁ : 2 ^ (d' + 1) * Nat.card {w : W // g' (u₁.1 + w.1) ≠ 0} < 3 * Nat.card W := by
          rw [hpart, hE_card, hj1, pow_one] at hlt
          have hpow : 2 ^ (d' + 1 + 1) = 2 * 2 ^ (d' + 1) := by ring
          rw [hpow, mul_assoc] at hlt
          omega
        obtain ⟨a₁, K₁, hK₁dim, hK₁supp⟩ := (hslice_ih u₁ hu₁_ne).2 hlt_u₁
        let K : Submodule (ZMod 2) F := K₁.map W.subtype
        have hKdim : Module.finrank (ZMod 2) K + (d' + 1) = Module.finrank (ZMod 2) F := by
          have hmap : Module.finrank (ZMod 2) K = Module.finrank (ZMod 2) K₁ :=
            Submodule.finrank_map_subtype_eq W K₁
          omega
        refine ⟨a + u₁.1 + a₁.1, K, hKdim, fun x => ?_⟩
        let e : (U × W) ≃ₗ[ZMod 2] F := Submodule.prodEquivOfIsCompl U W hUW'
        obtain ⟨⟨u, w⟩, hxw⟩ : ∃ p : U × W, p.1.1 + p.2.1 = x - a :=
          ⟨e.symm (x - a), e.apply_symm_apply (x - a)⟩
        have hgx : g x = g' (u.1 + w.1) := by
          simp only [g', hxw, sub_add_cancel]
        rw [hgx]
        by_cases hu0 : u = 0
        · subst hu0
          simp only [ZeroMemClass.coe_zero, zero_add, hg'_W0 w.1 w.2, ne_eq, not_true_eq_false,
            false_iff]
          intro hmem
          have hsub : x - (a + u₁.1 + a₁.1) = -u₁.1 + (w.1 - a₁.1) := by
            have : x - a = w.1 := by simpa using hxw.symm
            calc x - (a + u₁.1 + a₁.1) = (x - a) - u₁.1 - a₁.1 := by abel
              _ = w.1 - u₁.1 - a₁.1 := by rw [this]
              _ = -u₁.1 + (w.1 - a₁.1) := by abel
          rw [hsub] at hmem
          have hKW : K ≤ W := Submodule.map_subtype_le W K₁
          have hWmem : -u₁.1 + (w.1 - a₁.1) ∈ W := hKW hmem
          have hu1W : -u₁.1 ∈ W := by
            have := W.sub_mem hWmem (W.sub_mem w.2 a₁.2)
            simpa using this
          have hu1W' : u₁.1 ∈ W := by simpa using W.neg_mem hu1W
          exact hu₁_ne (Subtype.ext (Submodule.disjoint_def.mp hUW'.disjoint u₁.1 u₁.2 hu1W'))
        · have hu_eq : u = u₁ := hu₁_only u hu0
          rw [hu_eq]
          rw [hK₁supp w]
          have hsub : x - (a + u₁.1 + a₁.1) = W.subtype (w - a₁) := by
            rw [hu_eq] at hxw
            calc x - (a + u₁.1 + a₁.1) = (x - a) - u₁.1 - a₁.1 := by abel
              _ = (u₁.1 + w.1) - u₁.1 - a₁.1 := by rw [hxw]
              _ = w.1 - a₁.1 := by abel
              _ = W.subtype (w - a₁) := rfl
          rw [hsub]
          constructor
          · intro hm; exact ⟨w - a₁, hm, rfl⟩
          · rintro ⟨y, hy, hyeq⟩
            exact (W.injective_subtype hyeq) ▸ hy

/-! ### 4. Lemma P2.2 (`matrix32_weight_62`) -/

theorem matrix32_weight_62 (g : (Fin 5 → ZMod 2) → (Fin 5 → ZMod 2) → ZMod 2)
    (hrow : ∀ x, ∑ y, g x y = 1) (hcol : ∀ y, ∑ x, g x y = 1)
    (hrow_bit : ∀ x x' i, ∑ y, y i * g x y = ∑ y, y i * g x' y)
    (hcol_bit : ∀ y y' i, ∑ x, x i * g x y = ∑ x, x i * g x y')
    (hlt : Nat.card {p : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2) // g p.1 p.2 ≠ 0} < 64) :
    Nat.card {p : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2) // g p.1 p.2 ≠ 0} = 62 := by
  let X := Fin 5 → ZMod 2
  have hcardX : Fintype.card X = 32 := by
    simp [X, ZMod.card]
  let r : X → ℕ := fun x => (Finset.univ.filter fun y : X => g x y ≠ 0).card
  let c : X → ℕ := fun y => (Finset.univ.filter fun x : X => g x y ≠ 0).card
  let W : ℕ := Nat.card {p : X × X // g p.1 p.2 ≠ 0}
  change W < 64 at hlt
  change W = 62
  have hW_row : W = ∑ x : X, r x := by
    simp only [W, Nat.card_eq_fintype_card, Fintype.card_subtype, r]
    have hbi : (Finset.univ.filter fun p : X × X => g p.1 p.2 ≠ 0) =
        (Finset.univ : Finset X).biUnion
          (fun x => (Finset.univ.filter fun y : X => g x y ≠ 0).image (fun y => (x, y))) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun h => ⟨x, y, h, rfl, rfl⟩, fun ⟨_, _, h, hx, hy⟩ => hx ▸ hy ▸ h⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.card_image_of_injective]
      intro y₁ y₂ h; exact (Prod.mk.inj h).2
    · intro x₁ _ x₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨_, _, rfl, _⟩
      rcases h2 with ⟨_, _, h2x, _⟩
      exact hne h2x.symm
  have hW_col : W = ∑ y : X, c y := by
    simp only [W, Nat.card_eq_fintype_card, Fintype.card_subtype, c]
    have hbi : (Finset.univ.filter fun p : X × X => g p.1 p.2 ≠ 0) =
        (Finset.univ : Finset X).biUnion
          (fun y => (Finset.univ.filter fun x : X => g x y ≠ 0).image (fun x => (x, y))) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun h => ⟨y, x, h, rfl, rfl⟩, fun ⟨_, _, h, hx, hy⟩ => hx ▸ hy ▸ h⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.card_image_of_injective]
      intro x₁ x₂ h; exact (Prod.mk.inj h).1
    · intro y₁ _ y₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨_, _, _, rfl⟩
      rcases h2 with ⟨_, _, _, h2y⟩
      exact hne h2y.symm
  have hr_odd : ∀ x : X, r x % 2 = 1 := by
    intro x
    have h := hrow x
    rw [sum_zmod2_eq_card_filter] at h
    have hmod : ((r x : ℕ) : ZMod 2) = 1 := h
    have h2 := congrArg ZMod.val hmod
    simpa [ZMod.val_natCast, ZMod.val_one] using h2
  have hc_odd : ∀ y : X, c y % 2 = 1 := by
    intro y
    have h := hcol y
    rw [sum_zmod2_eq_card_filter] at h
    have hmod : ((c y : ℕ) : ZMod 2) = 1 := h
    have h2 := congrArg ZMod.val hmod
    simpa [ZMod.val_natCast, ZMod.val_one] using h2
  have hW_even : W % 2 = 0 := by
    have hmod : ((W : ℕ) : ZMod 2) = 0 := by
      rw [hW_row, Nat.cast_sum]
      have h1 : ∀ x : X, ((r x : ℕ) : ZMod 2) = 1 := fun x => by
        rw [← sum_zmod2_eq_card_filter, hrow x]
      simp only [h1, Finset.sum_const, Finset.card_univ, hcardX, nsmul_eq_mul, mul_one]
      decide
    have h2 := congrArg ZMod.val hmod
    simpa [ZMod.val_natCast] using h2
  have hW_le : W ≤ 62 := by omega
  let Hr : Finset X := Finset.univ.filter fun x => 3 ≤ r x
  let Hc : Finset X := Finset.univ.filter fun y => 3 ≤ c y
  let Lr : Finset X := Finset.univ.filter fun x => ¬ 3 ≤ r x
  let Lc : Finset X := Finset.univ.filter fun y => ¬ 3 ≤ c y
  let R := Hr.card
  let C := Hc.card
  have hLr_card : Lr.card = 32 - R := by
    have h := card_filter_add_not (Finset.univ : Finset X) (fun x => 3 ≤ r x)
    rw [Finset.card_univ, hcardX] at h
    change R + Lr.card = 32 at h; omega
  have hLc_card : Lc.card = 32 - C := by
    have h := card_filter_add_not (Finset.univ : Finset X) (fun y => 3 ≤ c y)
    rw [Finset.card_univ, hcardX] at h
    change C + Lc.card = 32 at h; omega
  have hlight_r : ∀ x ∈ Lr, r x = 1 := by
    intro x hx
    simp only [Lr, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx
    have := hr_odd x; omega
  have hlight_c : ∀ y ∈ Lc, c y = 1 := by
    intro y hy
    simp only [Lc, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hy
    have := hc_odd y; omega
  have hW_split_r : W = (∑ x ∈ Hr, r x) + ∑ x ∈ Lr, r x := by
    rw [hW_row, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => 3 ≤ r x)]
  have hW_split_c : W = (∑ y ∈ Hc, c y) + ∑ y ∈ Lc, c y := by
    rw [hW_col, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => 3 ≤ c y)]
  have hLr_sum : ∑ x ∈ Lr, r x = 32 - R := by
    calc ∑ x ∈ Lr, r x = ∑ _x ∈ Lr, 1 := Finset.sum_congr rfl fun x hx => hlight_r x hx
      _ = Lr.card := by simp
      _ = 32 - R := hLr_card
  have hLc_sum : ∑ y ∈ Lc, c y = 32 - C := by
    calc ∑ y ∈ Lc, c y = ∑ _y ∈ Lc, 1 := Finset.sum_congr rfl fun y hy => hlight_c y hy
      _ = Lc.card := by simp
      _ = 32 - C := hLc_card
  have hR_le : R ≤ 15 := by
    have h1 : 3 * R ≤ ∑ x ∈ Hr, r x := by
      calc 3 * R = ∑ _x ∈ Hr, 3 := by simp [R, mul_comm]
        _ ≤ ∑ x ∈ Hr, r x := Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
    have hR32 : R ≤ 32 := by
      calc R ≤ (Finset.univ : Finset X).card := Finset.card_le_univ _
        _ = 32 := hcardX
    omega
  have hC_le : C ≤ 15 := by
    have h1 : 3 * C ≤ ∑ y ∈ Hc, c y := by
      calc 3 * C = ∑ _y ∈ Hc, 3 := by simp [C, mul_comm]
        _ ≤ ∑ y ∈ Hc, c y := Finset.sum_le_sum fun y hy => (Finset.mem_filter.mp hy).2
    have hC32 : C ≤ 32 := by
      calc C ≤ (Finset.univ : Finset X).card := Finset.card_le_univ _
        _ = 32 := hcardX
    omega
  let y₀ : X := fun i => ∑ y : X, y i * g 0 y
  let x₀ : X := fun i => ∑ x : X, x i * g x 0
  have hlight_r_hit : ∀ x ∈ Lr, g x y₀ ≠ 0 := by
    intro x hx
    obtain ⟨y₁, hy₁⟩ := Finset.card_eq_one.mp (hlight_r x hx)
    have hgx1 : g x y₁ = 1 := by
      have hm : y₁ ∈ Finset.univ.filter (fun y : X => g x y ≠ 0) := by
        rw [hy₁]; exact Finset.mem_singleton_self y₁
      exact (zmod2_ne_zero_iff _).mp (Finset.mem_filter.mp hm).2
    have hgx0 : ∀ y : X, y ≠ y₁ → g x y = 0 := by
      intro y hy
      by_contra hne
      have hm : y ∈ ({y₁} : Finset X) := by
        rw [← hy₁]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      exact hy (Finset.mem_singleton.mp hm)
    have hy_eq : y₁ = y₀ := by
      funext i
      calc y₁ i = y₁ i * g x y₁ := by rw [hgx1, mul_one]
        _ = ∑ y : X, y i * g x y := by
          rw [Finset.sum_eq_single y₁]
          · intro y _ hy; rw [hgx0 y hy, mul_zero]
          · intro h; exact absurd (Finset.mem_univ y₁) h
        _ = y₀ i := hrow_bit x 0 i
    rw [← hy_eq, hgx1]
    decide
  have hlight_c_hit : ∀ y ∈ Lc, g x₀ y ≠ 0 := by
    intro y hy
    obtain ⟨x₁, hx₁⟩ := Finset.card_eq_one.mp (hlight_c y hy)
    have hgx1 : g x₁ y = 1 := by
      have hm : x₁ ∈ Finset.univ.filter (fun x : X => g x y ≠ 0) := by
        rw [hx₁]; exact Finset.mem_singleton_self x₁
      exact (zmod2_ne_zero_iff _).mp (Finset.mem_filter.mp hm).2
    have hgx0 : ∀ x : X, x ≠ x₁ → g x y = 0 := by
      intro x hx
      by_contra hne
      have hm : x ∈ ({x₁} : Finset X) := by
        rw [← hx₁]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      exact hx (Finset.mem_singleton.mp hm)
    have hx_eq : x₁ = x₀ := by
      funext i
      calc x₁ i = x₁ i * g x₁ y := by rw [hgx1, mul_one]
        _ = ∑ x : X, x i * g x y := by
          rw [Finset.sum_eq_single x₁]
          · intro x _ hx; rw [hgx0 x hx, mul_zero]
          · intro h; exact absurd (Finset.mem_univ x₁) h
        _ = x₀ i := hcol_bit y 0 i
    rw [← hx_eq, hgx1]
    decide
  have hcy0 : 32 - R ≤ c y₀ := by
    have hsub : Lr ⊆ Finset.univ.filter (fun x : X => g x y₀ ≠ 0) := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlight_r_hit x hx⟩
    rw [← hLr_card]
    exact Finset.card_le_card hsub
  have hrx0 : 32 - C ≤ r x₀ := by
    have hsub : Lc ⊆ Finset.univ.filter (fun y : X => g x₀ y ≠ 0) := fun y hy =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlight_c_hit y hy⟩
    rw [← hLc_card]
    exact Finset.card_le_card hsub
  have hy0_mem : y₀ ∈ Hc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have hx0_mem : x₀ ∈ Hr := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have hR_pos : 1 ≤ R := Finset.card_pos.mpr ⟨x₀, hx0_mem⟩
  have hC_pos : 1 ≤ C := Finset.card_pos.mpr ⟨y₀, hy0_mem⟩
  have hHc_lb : c y₀ + 3 * (C - 1) ≤ ∑ y ∈ Hc, c y := by
    rw [← Finset.add_sum_erase Hc c hy0_mem]
    have h2 : 3 * (C - 1) ≤ ∑ y ∈ Hc.erase y₀, c y := by
      calc 3 * (C - 1) = ∑ _y ∈ Hc.erase y₀, 3 := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hy0_mem, mul_comm]
        _ ≤ ∑ y ∈ Hc.erase y₀, c y :=
          Finset.sum_le_sum fun y hy => (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)).2
    omega
  have hHr_lb : r x₀ + 3 * (R - 1) ≤ ∑ x ∈ Hr, r x := by
    rw [← Finset.add_sum_erase Hr r hx0_mem]
    have h2 : 3 * (R - 1) ≤ ∑ x ∈ Hr.erase x₀, r x := by
      calc 3 * (R - 1) = ∑ _x ∈ Hr.erase x₀, 3 := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hx0_mem, mul_comm]
        _ ≤ ∑ x ∈ Hr.erase x₀, r x :=
          Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2
    omega
  omega

/-! ### 5. Lemma P2.4 (`p2_elliptic_pair_normal_form` & `C0T_order_seven`) -/

@[expose] def C₀ : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  ![![0, 0, 1], ![1, 0, 1], ![0, 1, 0]]

private lemma no_eigen_iff_det_minor2 (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) (htr : M.trace = 0) :
    (∀ v : Fin 3 → ZMod 2, v ≠ 0 → ∀ μ : ZMod 2, M *ᵥ v ≠ μ • v) ↔
      M.det = 1 ∧ minor2Sum M = 1 := by
  have heig : ∀ μ : ZMod 2,
      (∀ v : Fin 3 → ZMod 2, v ≠ 0 → M *ᵥ v ≠ μ • v) ↔
        (M - μ • (1 : Matrix (Fin 3) (Fin 3) (ZMod 2))).det ≠ 0 := by
    intro μ
    rw [← not_iff_not]
    push Not
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    constructor
    · rintro ⟨v, hv, hMv⟩
      refine ⟨v, hv, ?_⟩
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hMv, sub_self]
    · rintro ⟨v, hv, hMv⟩
      refine ⟨v, hv, ?_⟩
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hMv
      exact hMv
  have h01 : (∀ v : Fin 3 → ZMod 2, v ≠ 0 → ∀ μ : ZMod 2, M *ᵥ v ≠ μ • v) ↔
      M.det ≠ 0 ∧ (M - (1 : Matrix (Fin 3) (Fin 3) (ZMod 2))).det ≠ 0 := by
    constructor
    · intro h
      exact ⟨by simpa using (heig 0).mp (fun v hv => h v hv 0),
        by simpa using (heig 1).mp (fun v hv => h v hv 1)⟩
    · rintro ⟨h0, h1⟩ v hv μ
      rcases zmod2_cases μ with rfl | rfl
      · exact (heig 0).mpr (by simpa using h0) v hv
      · exact (heig 1).mpr (by simpa using h1) v hv
  have hdet1 : (M - (1 : Matrix (Fin 3) (Fin 3) (ZMod 2))).det =
      M.det - minor2Sum M + M.trace - 1 := by
    rw [Matrix.det_fin_three, Matrix.det_fin_three, Matrix.trace_fin_three]
    simp only [minor2Sum, Matrix.sub_apply, Matrix.one_apply, Fin.isValue, Fin.reduceEq,
      ite_true, ite_false, sub_zero]
    ring
  rw [h01, hdet1, htr, add_zero]
  have hdet_iff : M.det ≠ 0 ↔ M.det = 1 := zmod2_ne_zero_iff M.det
  constructor
  · rintro ⟨hd, hm⟩
    have hd1 : M.det = 1 := hdet_iff.mp hd
    rw [hd1] at hm
    have hm' : minor2Sum M ≠ 0 := by
      intro h0; rw [h0] at hm; simp at hm
    exact ⟨hd1, (zmod2_ne_zero_iff _).mp hm'⟩
  · rintro ⟨hd1, hm1⟩
    rw [hd1, hm1]
    exact ⟨by decide, by decide⟩

private lemma cayley_hamilton_p2 (M : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (htr : M.trace = 0) (hdet : M.det = 1) (hm : minor2Sum M = 1) :
    M ^ 3 + M + 1 = 0 := by
  have hgen :
      M ^ 3 - M.trace • M ^ 2 + minor2Sum M • M -
        M.det • (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) = 0 := by
    ext i j
    rw [Matrix.trace_fin_three, Matrix.det_fin_three]
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    · simp only [pow_succ, pow_zero, one_mul, minor2Sum, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul,
        Fin.sum_univ_three, Fin.reduceEq, ite_true, ite_false]
      ring
  rw [htr, zero_smul, sub_zero, hm, one_smul, hdet, one_smul] at hgen
  simpa [sub_eq_add_zmod2] using hgen

private def det3Bool (a b c d e f g h : Bool) : Bool :=
  let i := xor a e
  xor (xor (xor (xor (xor (a && e && i) (a && f && h)) (b && d && i)) (b && f && g))
    (c && d && h)) (c && e && g)

private def min2Bool (a b c d e f g h : Bool) : Bool :=
  let i := xor a e
  xor (xor (xor (a && e) (b && d)) (xor (a && i) (c && g))) (xor (e && i) (f && h))

private def checkPartnerBool (a b c d e f g h : Bool) : Bool :=
  !(det3Bool a b c d e f g h && min2Bool a b c d e f g h &&
    det3Bool a b (!c) (!d) e (!f) g (!h) && min2Bool a b (!c) (!d) e (!f) g (!h)) ||
  ((!a && b && !c && !d && e && f && g && !h) ||
   (!a && b && c && d && e && !f && g && h))

private theorem p2_partner_bool :
    ∀ a b c d e f g h : Bool, checkPartnerBool a b c d e f g h = true := by
  decide

private def b2z (b : Bool) : ZMod 2 := if b then 1 else 0

private lemma zmod2_eq_b2z (x : ZMod 2) : x = b2z (decide (x ≠ 0)) := by
  decide +revert

private lemma b2z_xor (a b : Bool) : b2z (xor a b) = b2z a + b2z b := by
  decide +revert

private lemma b2z_and (a b : Bool) : b2z (a && b) = b2z a * b2z b := by
  decide +revert

private lemma b2z_not (a : Bool) : b2z (!a) = b2z a + 1 := by
  decide +revert

private lemma b2z_eq_one_iff (a : Bool) : b2z a = 1 ↔ a = true := by
  decide +revert

private lemma det3_eq_b2z (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) (htr : M.trace = 0) :
    M.det = b2z (det3Bool (decide (M 0 0 ≠ 0)) (decide (M 0 1 ≠ 0)) (decide (M 0 2 ≠ 0))
      (decide (M 1 0 ≠ 0)) (decide (M 1 1 ≠ 0)) (decide (M 1 2 ≠ 0))
      (decide (M 2 0 ≠ 0)) (decide (M 2 1 ≠ 0))) := by
  have h22 : M 2 2 = M 0 0 + M 1 1 := by
    rw [Matrix.trace_fin_three] at htr
    exact (zmod2_add_eq_zero_iff _ _).mp (by simpa [add_comm] using htr)
  rw [Matrix.det_fin_three, h22]
  simp only [det3Bool, b2z_xor, b2z_and, ← zmod2_eq_b2z, sub_eq_add_zmod2]

private lemma min2_eq_b2z (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) (htr : M.trace = 0) :
    minor2Sum M = b2z (min2Bool (decide (M 0 0 ≠ 0)) (decide (M 0 1 ≠ 0)) (decide (M 0 2 ≠ 0))
      (decide (M 1 0 ≠ 0)) (decide (M 1 1 ≠ 0)) (decide (M 1 2 ≠ 0))
      (decide (M 2 0 ≠ 0)) (decide (M 2 1 ≠ 0))) := by
  have h22 : M 2 2 = M 0 0 + M 1 1 := by
    rw [Matrix.trace_fin_three] at htr
    exact (zmod2_add_eq_zero_iff _ _).mp (by simpa [add_comm] using htr)
  rw [minor2Sum, h22]
  simp only [min2Bool, b2z_xor, b2z_and, ← zmod2_eq_b2z, sub_eq_add_zmod2]
  ring

private lemma checkPartner_cases {a b c d e f g h : Bool}
    (h1 : det3Bool a b c d e f g h = true) (h2 : min2Bool a b c d e f g h = true)
    (h3 : det3Bool a b (!c) (!d) e (!f) g (!h) = true)
    (h4 : min2Bool a b (!c) (!d) e (!f) g (!h) = true) :
    (a = false ∧ b = true ∧ c = false ∧ d = false ∧
      e = true ∧ f = true ∧ g = true ∧ h = false) ∨
    (a = false ∧ b = true ∧ c = true ∧ d = true ∧
      e = true ∧ f = false ∧ g = true ∧ h = true) := by
  have hchk := p2_partner_bool a b c d e f g h
  simp only [checkPartnerBool, h1, h2, h3, h4, Bool.and_true, Bool.not_true,
    Bool.false_or] at hchk
  rcases Bool.or_eq_true_iff.mp hchk with hL | hR
  · left
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hL
    exact ⟨hL.1.1.1.1.1.1.1, hL.1.1.1.1.1.1.2, hL.1.1.1.1.1.2, hL.1.1.1.1.2,
      hL.1.1.1.2, hL.1.1.2, hL.1.2, hL.2⟩
  · right
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hR
    exact ⟨hR.1.1.1.1.1.1.1, hR.1.1.1.1.1.1.2, hR.1.1.1.1.1.2, hR.1.1.1.1.2,
      hR.1.1.1.2, hR.1.1.2, hR.1.2, hR.2⟩

private lemma p2_partner_of_trace_zero (N : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (htrN : N.trace = 0) (hdetN : N.det = 1) (hmN : minor2Sum N = 1)
    (hdetCN : (C₀ + N).det = 1) (hmCN : minor2Sum (C₀ + N) = 1) :
    N = C₀ ^ 2 ∨ N = C₀ + C₀ ^ 2 := by
  have htrC0 : C₀.trace = 0 := by decide
  have htrCN : (C₀ + N).trace = 0 := by rw [Matrix.trace_add, htrC0, htrN, add_zero]
  let a := decide (N 0 0 ≠ 0)
  let b := decide (N 0 1 ≠ 0)
  let c := decide (N 0 2 ≠ 0)
  let d := decide (N 1 0 ≠ 0)
  let e := decide (N 1 1 ≠ 0)
  let f := decide (N 1 2 ≠ 0)
  let g' := decide (N 2 0 ≠ 0)
  let h := decide (N 2 1 ≠ 0)
  have hdec1 : ∀ x : ZMod 2, decide (1 + x ≠ 0) = !decide (x ≠ 0) := by decide +revert
  have hdN_b : det3Bool a b c d e f g' h = true := by
    rw [← b2z_eq_one_iff, ← det3_eq_b2z N htrN]; exact hdetN
  have hmN_b : min2Bool a b c d e f g' h = true := by
    rw [← b2z_eq_one_iff, ← min2_eq_b2z N htrN]; exact hmN
  have hCN_add : ∀ i j, (C₀ + N) i j = C₀ i j + N i j := fun _ _ => rfl
  have hC0_vals : C₀ 0 0 = 0 ∧ C₀ 0 1 = 0 ∧ C₀ 0 2 = 1 ∧ C₀ 1 0 = 1 ∧
      C₀ 1 1 = 0 ∧ C₀ 1 2 = 1 ∧ C₀ 2 0 = 0 ∧ C₀ 2 1 = 1 := by decide
  have hCN00 : decide ((C₀ + N) 0 0 ≠ 0) = a := by rw [hCN_add, hC0_vals.1, zero_add]
  have hCN01 : decide ((C₀ + N) 0 1 ≠ 0) = b := by rw [hCN_add, hC0_vals.2.1, zero_add]
  have hCN02 : decide ((C₀ + N) 0 2 ≠ 0) = !c := by rw [hCN_add, hC0_vals.2.2.1, hdec1]
  have hCN10 : decide ((C₀ + N) 1 0 ≠ 0) = !d := by rw [hCN_add, hC0_vals.2.2.2.1, hdec1]
  have hCN11 : decide ((C₀ + N) 1 1 ≠ 0) = e := by rw [hCN_add, hC0_vals.2.2.2.2.1, zero_add]
  have hCN12 : decide ((C₀ + N) 1 2 ≠ 0) = !f := by rw [hCN_add, hC0_vals.2.2.2.2.2.1, hdec1]
  have hCN20 : decide ((C₀ + N) 2 0 ≠ 0) = g' := by rw [hCN_add, hC0_vals.2.2.2.2.2.2.1, zero_add]
  have hCN21 : decide ((C₀ + N) 2 1 ≠ 0) = !h := by rw [hCN_add, hC0_vals.2.2.2.2.2.2.2, hdec1]
  have hdCN_b : det3Bool a b (!c) (!d) e (!f) g' (!h) = true := by
    rw [← b2z_eq_one_iff]
    have := det3_eq_b2z (C₀ + N) htrCN
    rw [hCN00, hCN01, hCN02, hCN10, hCN11, hCN12, hCN20, hCN21] at this
    rw [← this]; exact hdetCN
  have hmCN_b : min2Bool a b (!c) (!d) e (!f) g' (!h) = true := by
    rw [← b2z_eq_one_iff]
    have := min2_eq_b2z (C₀ + N) htrCN
    rw [hCN00, hCN01, hCN02, hCN10, hCN11, hCN12, hCN20, hCN21] at this
    rw [← this]; exact hmCN
  have hchk := checkPartner_cases hdN_b hmN_b hdCN_b hmCN_b
  have hN22 : N 2 2 = N 0 0 + N 1 1 := by
    rw [Matrix.trace_fin_three] at htrN
    exact (zmod2_add_eq_zero_iff _ _).mp (by simpa [add_comm] using htrN)
  have hN_val : ∀ (x : ZMod 2) (v : Bool), decide (x ≠ 0) = v → x = b2z v := fun x v hv => by
    rw [← hv]; exact zmod2_eq_b2z x
  have hC02 : C₀ ^ 2 = (Matrix.of ![![0, 1, 0], ![0, 1, 1], ![1, 0, 1]] :
      Matrix (Fin 3) (Fin 3) (ZMod 2)) := by decide
  have hC012 : C₀ + C₀ ^ 2 = (Matrix.of ![![0, 1, 1], ![1, 1, 0], ![1, 1, 1]] :
      Matrix (Fin 3) (Fin 3) (ZMod 2)) := by decide
  rcases hchk with
    ⟨ha, hb, hc, hd, he, hf, hg', hh⟩ | ⟨ha, hb, hc, hd, he, hf, hg', hh⟩
  · left
    rw [hC02]
    have h00 := hN_val (N 0 0) false ha; have h01 := hN_val (N 0 1) true hb
    have h02 := hN_val (N 0 2) false hc; have h10 := hN_val (N 1 0) false hd
    have h11 := hN_val (N 1 1) true he; have h12 := hN_val (N 1 2) true hf
    have h20 := hN_val (N 2 0) true hg'; have h21 := hN_val (N 2 1) false hh
    ext i j
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    · simp only [hN22, h00, h01, h02, h10, h11, h12, h20, h21, b2z]; decide
  · right
    rw [hC012]
    have h00 := hN_val (N 0 0) false ha; have h01 := hN_val (N 0 1) true hb
    have h02 := hN_val (N 0 2) true hc; have h10 := hN_val (N 1 0) true hd
    have h11 := hN_val (N 1 1) true he; have h12 := hN_val (N 1 2) false hf
    have h20 := hN_val (N 2 0) true hg'; have h21 := hN_val (N 2 1) true hh
    ext i j
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    · simp only [hN22, h00, h01, h02, h10, h11, h12, h20, h21, b2z]; decide

theorem p2_elliptic_pair_normal_form (M₁ M₂ : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (htr1 : M₁.trace = 0) (htr2 : M₂.trace = 0)
    (hno : ∀ s t : ZMod 2, ¬(s = 0 ∧ t = 0) →
      ∀ v : Fin 3 → ZMod 2, v ≠ 0 → ∀ μ : ZMod 2, (s • M₁ + t • M₂) *ᵥ v ≠ μ • v) :
    ∃ g : GL (Fin 3) (ZMod 2), g.1 * M₁ * g⁻¹.1 = C₀ ∧
      (g.1 * M₂ * g⁻¹.1 = C₀ ^ 2 ∨ g.1 * M₂ * g⁻¹.1 = C₀ + C₀ ^ 2) := by
  have hno1 : ∀ v : Fin 3 → ZMod 2, v ≠ 0 → ∀ μ : ZMod 2, M₁ *ᵥ v ≠ μ • v := by
    intro v hv μ
    have := hno 1 0 (by decide) v hv μ
    simpa using this
  obtain ⟨hdet1, hm1⟩ := (no_eigen_iff_det_minor2 M₁ htr1).mp hno1
  have hch : M₁ ^ 3 + M₁ + 1 = 0 := cayley_hamilton_p2 M₁ htr1 hdet1 hm1
  let e₀ : Fin 3 → ZMod 2 := ![1, 0, 0]
  have he₀ : e₀ ≠ 0 := by decide
  let P : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
    Matrix.of fun i j => match j with
      | 0 => e₀ i
      | 1 => (M₁ *ᵥ e₀) i
      | 2 => (M₁ *ᵥ (M₁ *ᵥ e₀)) i
  have hP_mul : ∀ c : Fin 3 → ZMod 2,
      P *ᵥ c = c 0 • e₀ + c 1 • (M₁ *ᵥ e₀) + c 2 • (M₁ *ᵥ (M₁ *ᵥ e₀)) := by
    intro c; funext i
    simp only [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hP_det : P.det ≠ 0 := by
    intro hd
    obtain ⟨c, hc_ne, hPc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    rw [hP_mul] at hPc
    have hM2_ne : ∀ a b : ZMod 2, a • e₀ + b • (M₁ *ᵥ e₀) + M₁ *ᵥ (M₁ *ᵥ e₀) ≠ 0 := by
      intro a b hab
      have hsq : ∀ A : Matrix (Fin 3) (Fin 3) (ZMod 2), (A * A) *ᵥ e₀ = 0 →
          ∃ v ≠ 0, A *ᵥ v = 0 := by
        intro A hA
        by_cases h1 : A *ᵥ e₀ = 0
        · exact ⟨e₀, he₀, h1⟩
        · exact ⟨A *ᵥ e₀, h1, by rwa [← Matrix.mulVec_mulVec] at hA⟩
      have hch_e₀ : (M₁ ^ 3 + M₁ + 1) *ᵥ e₀ = 0 := by rw [hch, Matrix.zero_mulVec]
      have hM1_add1_sq : (M₁ + 1) * (M₁ + 1) = M₁ * M₁ + 1 := by
        ext i j
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
          Matrix.add_apply]
        have hz := zmod2_add_self (M₁ i j)
        linear_combination hz
      rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
      · simp only [zero_smul, zero_add] at hab
        have hA : (M₁ * M₁) *ᵥ e₀ = 0 := by rwa [← Matrix.mulVec_mulVec]
        obtain ⟨v, hv, hMv⟩ := hsq M₁ hA
        exact hno1 v hv 0 (by simpa using hMv)
      · simp only [zero_smul, one_smul, zero_add] at hab
        have hA : M₁ *ᵥ ((M₁ + 1) *ᵥ e₀) = 0 := by
          rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, add_comm]; exact hab
        by_cases h1 : (M₁ + 1) *ᵥ e₀ = 0
        · rw [Matrix.add_mulVec, Matrix.one_mulVec] at h1
          exact hno1 e₀ he₀ 1 (by
            funext i
            simpa using (zmod2_add_eq_zero_iff _ _).mp (congrFun h1 i))
        · exact hno1 ((M₁ + 1) *ᵥ e₀) h1 0 (by simpa using hA)
      · simp only [one_smul, zero_smul, add_zero] at hab
        have hA : ((M₁ + 1) * (M₁ + 1)) *ᵥ e₀ = 0 := by
          rw [hM1_add1_sq, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.one_mulVec, add_comm]
          exact hab
        obtain ⟨v, hv, hMv⟩ := hsq (M₁ + 1) hA
        rw [Matrix.add_mulVec, Matrix.one_mulVec] at hMv
        exact hno1 v hv 1 (by
          funext i
          simpa using (zmod2_add_eq_zero_iff _ _).mp (congrFun hMv i))
      · simp only [one_smul] at hab
        have hm1' : M₁ *ᵥ (e₀ + M₁ *ᵥ e₀ + M₁ *ᵥ (M₁ *ᵥ e₀)) = 0 := by
          rw [hab, Matrix.mulVec_zero]
        have hdiff : e₀ + M₁ *ᵥ (M₁ *ᵥ e₀) = 0 := by
          have h1 : M₁ *ᵥ (M₁ *ᵥ (M₁ *ᵥ e₀)) = M₁ *ᵥ e₀ + e₀ := by
            have h3 : (M₁ ^ 3) *ᵥ e₀ = M₁ *ᵥ (M₁ *ᵥ (M₁ *ᵥ e₀)) := by
              rw [pow_succ', pow_succ', pow_one, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
            rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, h3] at hch_e₀
            funext i
            have := congrFun hch_e₀ i
            simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
            exact (zmod2_add_eq_zero_iff _ _).mp (by simpa [add_assoc] using this)
          simp only [Matrix.mulVec_add, h1] at hm1'
          funext i
          have := congrFun hm1' i
          simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
          have hz := zmod2_add_self ((M₁ *ᵥ e₀) i)
          linear_combination this - hz
        have hA : ((M₁ + 1) * (M₁ + 1)) *ᵥ e₀ = 0 := by
          rw [hM1_add1_sq, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.one_mulVec, add_comm]
          exact hdiff
        obtain ⟨v, hv, hMv⟩ := hsq (M₁ + 1) hA
        rw [Matrix.add_mulVec, Matrix.one_mulVec] at hMv
        exact hno1 v hv 1 (by
          funext i
          simpa using (zmod2_add_eq_zero_iff _ _).mp (congrFun hMv i))
    have hc2 : c 2 = 0 := by
      by_contra h2
      have h21 : c 2 = 1 := (zmod2_ne_zero_iff _).mp h2
      rw [h21, one_smul] at hPc
      exact hM2_ne (c 0) (c 1) hPc
    rw [hc2, zero_smul, add_zero] at hPc
    have hc1 : c 1 = 0 := by
      by_contra h1
      have h11 : c 1 = 1 := (zmod2_ne_zero_iff _).mp h1
      rw [h11, one_smul] at hPc
      exact hno1 e₀ he₀ (c 0) (by
        funext i
        have := congrFun hPc i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
        exact ((zmod2_add_eq_zero_iff _ _).mp this).symm)
    rw [hc1, zero_smul, add_zero] at hPc
    have hc0 : c 0 = 0 := by
      by_contra h0
      have h01 : c 0 = 1 := (zmod2_ne_zero_iff _).mp h0
      rw [h01, one_smul] at hPc
      exact he₀ hPc
    apply hc_ne; funext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp [hc0, hc1, hc2]
  have hM1P : M₁ * P = P * C₀ := by
    have h3 : (M₁ ^ 3) *ᵥ e₀ = M₁ *ᵥ e₀ + e₀ := by
      have hch_e₀ : (M₁ ^ 3 + M₁ + 1) *ᵥ e₀ = 0 := by rw [hch, Matrix.zero_mulVec]
      rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec] at hch_e₀
      funext r
      have := congrFun hch_e₀ r
      simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
      exact (zmod2_add_eq_zero_iff _ _).mp (by simpa [add_assoc] using this)
    have h3' : M₁ *ᵥ (M₁ *ᵥ (M₁ *ᵥ e₀)) = e₀ + M₁ *ᵥ e₀ := by
      have hpow : (M₁ ^ 3) *ᵥ e₀ = M₁ *ᵥ (M₁ *ᵥ (M₁ *ᵥ e₀)) := by
        rw [pow_succ', pow_succ', pow_one, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [← hpow, h3, add_comm]
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    rcases fin3_cases j with rfl | rfl | rfl
    · simp only [P, C₀, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one,
        zero_add, add_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · simp only [P, C₀, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one,
        zero_add, add_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · have hi := congrFun h3' i
      simpa only [P, C₀, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one,
        zero_add, add_zero, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hi
  let gP : GL (Fin 3) (ZMod 2) := Matrix.GeneralLinearGroup.mkOfDetNeZero P hP_det
  let g : GL (Fin 3) (ZMod 2) := gP⁻¹
  have hg1 : g.1 * M₁ * g⁻¹.1 = C₀ := by
    change gP⁻¹.1 * M₁ * gP.1 = C₀
    have hP_val : gP.1 = P := rfl
    rw [hP_val, mul_assoc, hM1P, ← mul_assoc, ← hP_val]
    have hinv : gP⁻¹.1 * gP.1 = 1 := by simp
    rw [hinv, one_mul]
  let N := g.1 * M₂ * g⁻¹.1
  have htrN : N.trace = 0 := by
    change (g.1 * M₂ * g⁻¹.1).trace = 0
    rw [Matrix.trace_mul_cycle, mul_assoc]
    have hinv : g⁻¹.1 * g.1 = 1 := by simp
    rw [← mul_assoc, hinv, one_mul, htr2]
  have hno_conj : ∀ s t : ZMod 2, ¬(s = 0 ∧ t = 0) →
      ∀ v : Fin 3 → ZMod 2, v ≠ 0 → ∀ μ : ZMod 2, (s • C₀ + t • N) *ᵥ v ≠ μ • v := by
    intro s t hst v hv μ hMv
    have hv' : g⁻¹.1 *ᵥ v ≠ 0 := by
      intro h0
      apply hv
      have := congrArg (g.1 *ᵥ ·) h0
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at this
      have hinv : g.1 * g⁻¹.1 = 1 := by simp
      rw [hinv, Matrix.one_mulVec] at this
      exact this
    apply hno s t hst (g⁻¹.1 *ᵥ v) hv' μ
    have hcomb : s • C₀ + t • N = g.1 * (s • M₁ + t • M₂) * g⁻¹.1 := by
      rw [← hg1]
      simp only [N, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hcomb, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hMv
    have := congrArg (g⁻¹.1 *ᵥ ·) hMv
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_smul] at this
    have hinv : g⁻¹.1 * g.1 = 1 := by simp
    rw [hinv, Matrix.one_mulVec] at this
    exact this
  have htrC0 : C₀.trace = 0 := by decide
  have htrCN : (C₀ + N).trace = 0 := by rw [Matrix.trace_add, htrC0, htrN, add_zero]
  obtain ⟨hdetN, hmN⟩ := (no_eigen_iff_det_minor2 N htrN).mp fun v hv μ => by
    simpa using hno_conj 0 1 (by decide) v hv μ
  obtain ⟨hdetCN, hmCN⟩ := (no_eigen_iff_det_minor2 (C₀ + N) htrCN).mp fun v hv μ => by
    simpa using hno_conj 1 1 (by decide) v hv μ
  exact ⟨g, hg1, p2_partner_of_trace_zero N htrN hdetN hmN hdetCN hmCN⟩

theorem C0T_order_seven :
    C₀.transpose ^ 7 = 1 ∧
      ∀ k ∈ Finset.Ico 1 7, ∀ v : Fin 3 → ZMod 2, v ≠ 0 → (C₀.transpose ^ k) *ᵥ v ≠ v := by
  decide

/-! ### 6. Lemma P2.3 (`rm_deg6_spanning_dvd_seven`, Lemma N16b) -/

private lemma exists_linearMap_ne_zero_of_ne_top {W : Type*} [AddCommGroup W]
    [Module (ZMod 2) W] [Finite W] {M : Submodule (ZMod 2) W} (hM : M ≠ ⊤) :
    ∃ ℓ : W →ₗ[ZMod 2] ZMod 2, ℓ ≠ 0 ∧ M ≤ LinearMap.ker ℓ := by
  have hpos : 0 < Module.finrank (ZMod 2) (W ⧸ M) := by
    by_contra h0
    have hq0 : Module.finrank (ZMod 2) (W ⧸ M) = 0 := by omega
    have hsum := M.finrank_quotient_add_finrank
    rw [hq0, zero_add] at hsum
    exact hM (Submodule.eq_top_of_finrank_eq hsum)
  let b := Module.finBasis (ZMod 2) (W ⧸ M)
  let ℓ : W →ₗ[ZMod 2] ZMod 2 := (b.coord ⟨0, hpos⟩).comp M.mkQ
  refine ⟨ℓ, ?_, ?_⟩
  · intro h0
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective M (b ⟨0, hpos⟩)
    have h1 : ℓ x = 1 := by
      simp [ℓ, hx]
    rw [h0, LinearMap.zero_apply] at h1
    exact zero_ne_one h1
  · intro m hm
    have h0 : M.mkQ m = 0 := (Submodule.Quotient.mk_eq_zero M).mpr hm
    simp [ℓ, h0]

private lemma finrank_ker_of_linearMap_ne_zero {W : Type*} [AddCommGroup W]
    [Module (ZMod 2) W] [Finite W] {ℓ : W →ₗ[ZMod 2] ZMod 2} (hℓ : ℓ ≠ 0) :
    (∃ w₁ : W, ℓ w₁ = 1) ∧
      Module.finrank (ZMod 2) (LinearMap.ker ℓ) + 1 = Module.finrank (ZMod 2) W := by
  have hex : ∃ w₁ : W, ℓ w₁ = 1 := by
    by_contra h0
    push Not at h0
    apply hℓ
    ext w
    rcases zmod2_cases (ℓ w) with hw | hw
    · exact hw
    · exact absurd hw (h0 w)
  obtain ⟨w₁, hw₁⟩ := hex
  have hrange : LinearMap.range ℓ = ⊤ := by
    rw [eq_top_iff]
    intro c _
    exact ⟨c • w₁, by simp [hw₁]⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker ℓ
  rw [hrange, finrank_top, Module.finrank_self] at hrk
  exact ⟨⟨w₁, hw₁⟩, by omega⟩

private lemma card_support_split_hyperplane {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [Finite W] (ℓ : W →ₗ[ZMod 2] ZMod 2) {w₁ : W} (hw₁ : ℓ w₁ = 1) (h : W → ZMod 2) :
    Nat.card {w : W // h w ≠ 0} =
      Nat.card {x : LinearMap.ker ℓ // h x.1 ≠ 0} +
        Nat.card {x : LinearMap.ker ℓ // h (w₁ + x.1) ≠ 0} := by
  have hker_mem : ∀ w : W, w + ℓ w • w₁ ∈ LinearMap.ker ℓ := by
    intro w
    simp [LinearMap.mem_ker, hw₁, zmod2_add_self]
  let e : {w : W // h w ≠ 0} ≃
      {x : LinearMap.ker ℓ // h x.1 ≠ 0} ⊕ {x : LinearMap.ker ℓ // h (w₁ + x.1) ≠ 0} :=
    { toFun := fun w =>
        if h0 : ℓ w.1 = 0 then
          Sum.inl ⟨⟨w.1, h0⟩, w.2⟩
        else
          have h1 : ℓ w.1 = 1 := (zmod2_ne_zero_iff _).mp h0
          Sum.inr ⟨⟨w.1 + w₁, by simpa [h1] using hker_mem w.1⟩, by
            have heq : w₁ + (w.1 + w₁) = w.1 := by
              rw [add_comm w.1 w₁, ← add_assoc, add_self_zmod2, zero_add]
            rw [heq]; exact w.2⟩
      invFun := fun s => match s with
        | Sum.inl x => ⟨x.1.1, x.2⟩
        | Sum.inr x => ⟨w₁ + x.1.1, x.2⟩
      left_inv := fun w => by
        dsimp
        split_ifs with h0
        · rfl
        · apply Subtype.ext
          dsimp
          rw [add_comm w.1 w₁, ← add_assoc, add_self_zmod2, zero_add]
      right_inv := fun s => by
        rcases s with x | x
        · simp [LinearMap.mem_ker.mp x.1.2]
        · have hx1 : ℓ (w₁ + x.1.1) = 1 := by
            rw [map_add, hw₁, LinearMap.mem_ker.mp x.1.2, add_zero]
          have hne : ℓ (w₁ + x.1.1) ≠ 0 := by rw [hx1]; decide
          simp only [hne, ↓reduceDIte, Sum.inr.injEq]
          apply Subtype.ext; apply Subtype.ext
          dsimp
          rw [add_comm w₁ x.1.1, add_assoc, add_self_zmod2, add_zero] }
  rw [Nat.card_congr e, Nat.card_sum]

private lemma exists_compl_basis_in_sup {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [Finite W] {K_u K_v : Submodule (ZMod 2) W}
    (hKu : Module.finrank (ZMod 2) K_u + 5 = Module.finrank (ZMod 2) W)
    (hsup : K_u ⊔ K_v = ⊤) :
    ∃ a : Fin 5 → W, (∀ i, a i ∈ K_v) ∧ LinearIndependent (ZMod 2) (K_u.mkQ ∘ a) := by
  have hq5 : Module.finrank (ZMod 2) (W ⧸ K_u) = 5 := by
    have := K_u.finrank_quotient_add_finrank; omega
  let b := Module.finBasisOfFinrankEq (ZMod 2) (W ⧸ K_u) hq5
  have hsurj : ∀ q : W ⧸ K_u, ∃ y ∈ K_v, K_u.mkQ y = q := by
    intro q
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective K_u q
    have hw : w ∈ K_u ⊔ K_v := hsup ▸ Submodule.mem_top
    rw [Submodule.mem_sup] at hw
    rcases hw with ⟨x, hx, y, hy, rfl⟩
    refine ⟨y, hy, ?_⟩
    have hmx : K_u.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero K_u).mpr hx
    rw [map_add, hmx, zero_add]
  choose a ha_mem ha_eq using fun i : Fin 5 => hsurj (b i)
  refine ⟨a, ha_mem, ?_⟩
  have hcomp : K_u.mkQ ∘ a = b := funext ha_eq
  rw [hcomp]
  exact b.linearIndependent

private lemma sum_coord_mul_eq_bDiffN {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (b : Fin 5 → W) (g : W → ZMod 2) (x₀ : W) (i : Fin 5) :
    (∑ y : Fin 5 → ZMod 2, y i * g (x₀ + ∑ j, y j • b j)) =
      bDiffN (b ∘ i.succAbove) g (x₀ + b i) := by
  let e : (ZMod 2 × (Fin 4 → ZMod 2)) ≃ (Fin 5 → ZMod 2) :=
    { toFun := fun p => i.insertNth p.1 p.2
      invFun := fun y => (y i, y ∘ i.succAbove)
      left_inv := fun ⟨c, y'⟩ => by
        ext
        · simp
        · simp
      right_inv := fun y => by
        funext j
        refine Fin.succAboveCases i ?_ ?_ j
        · simp
        · intro r; simp }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  have hsum2 : ∀ F : ZMod 2 → ZMod 2, ∑ c : ZMod 2, F c = F 0 + F 1 := by
    intro F; exact Fin.sum_univ_two F
  rw [hsum2]
  have h0 : (∑ y' : Fin 4 → ZMod 2,
      e (0, y') i * g (x₀ + ∑ j, e (0, y') j • b j)) = 0 := by
    refine Finset.sum_eq_zero fun y' _ => ?_
    simp [e]
  rw [h0, zero_add, bDiffN_eq_sum_zmod2]
  refine Finset.sum_congr rfl fun y' _ => ?_
  have hei : e (1, y') i = 1 := by simp [e]
  rw [hei, one_mul]
  congr 1
  rw [Fin.sum_univ_succAbove (fun j => e (1, y') j • b j) i, hei, one_smul, ← add_assoc]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [e]

private lemma card_support_bDiff_le_two_mul {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [Finite W] (e : W) (g : W → ZMod 2) :
    Nat.card {w : W // bDiff e g w ≠ 0} ≤ 2 * Nat.card {w : W // g w ≠ 0} := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsub : (Finset.univ.filter fun w : W => bDiff e g w ≠ 0) ⊆
      (Finset.univ.filter fun w : W => g (w + e) ≠ 0) ∪
      (Finset.univ.filter fun w : W => g w ≠ 0) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hw ⊢
    change g (w + e) + g w ≠ 0 at hw
    by_contra h
    push Not at h
    rw [h.1, h.2, add_zero] at hw
    exact hw rfl
  have hshift : (Finset.univ.filter fun w : W => g (w + e) ≠ 0).card =
      (Finset.univ.filter fun w : W => g w ≠ 0).card := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using card_support_shift g e
  calc
    (Finset.univ.filter fun w : W => bDiff e g w ≠ 0).card
        ≤ ((Finset.univ.filter fun w : W => g (w + e) ≠ 0) ∪
            (Finset.univ.filter fun w : W => g w ≠ 0)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter fun w : W => g (w + e) ≠ 0).card +
          (Finset.univ.filter fun w : W => g w ≠ 0).card := Finset.card_union_le _ _
    _ = 2 * (Finset.univ.filter fun w : W => g w ≠ 0).card := by omega

private lemma min_slice_sub_of_linear_sum {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [Finite W] {K_u K_v K_uv : Submodule (ZMod 2) W}
    (hKu : Module.finrank (ZMod 2) K_u + 5 = Module.finrank (ZMod 2) W)
    (hKv : Module.finrank (ZMod 2) K_v + 5 = Module.finrank (ZMod 2) W)
    (hKuv : Module.finrank (ZMod 2) K_uv + 5 = Module.finrank (ZMod 2) W)
    (hsup : K_u ⊔ K_v = ⊤)
    {a_u a_v a_uv : W} {f_u f_v f_uv : W → ZMod 2}
    (hfu : ∀ w : W, f_u w ≠ 0 ↔ w - a_u ∈ K_u)
    (hfv : ∀ w : W, f_v w ≠ 0 ↔ w - a_v ∈ K_v)
    (hfuv : ∀ w : W, f_uv w ≠ 0 ↔ w - a_uv ∈ K_uv)
    (hlin : ∀ v : Fin 5 → W, bDiffN v f_uv 0 = bDiffN v f_u 0 + bDiffN v f_v 0) :
    K_uv ≤ K_u := by
  obtain ⟨a, ha_mem, ha_li⟩ := exists_compl_basis_in_sup hKu hsup
  have hq5 : Module.finrank (ZMod 2) (W ⧸ K_u) = 5 := by
    have := K_u.finrank_quotient_add_finrank; omega
  let ba : Module.Basis (Fin 5) (ZMod 2) (W ⧸ K_u) :=
    basisOfLinearIndependentOfCardEqFinrank ha_li (by simp [hq5])
  intro w hw
  rw [← Submodule.Quotient.mk_eq_zero]
  change K_u.mkQ w = 0
  have hrepr : K_u.mkQ w = ∑ r : Fin 5, ba.repr (K_u.mkQ w) r • ba r :=
    (ba.sum_repr (K_u.mkQ w)).symm
  suffices hzero : ∀ i : Fin 5, ba.repr (K_u.mkQ w) i = 0 by
    rw [hrepr]
    exact Finset.sum_eq_zero fun r _ => by rw [hzero r, zero_smul]
  intro i
  by_contra hne
  have hi1 : ba.repr (K_u.mkQ w) i = 1 := (zmod2_ne_zero_iff _).mp hne
  let vec : Fin 5 → W := Function.update a i w
  have huv0 : bDiffN vec f_uv 0 = 0 :=
    bDiffN_indicator_flat_of_mem K_uv hKuv a_uv hfuv (i := i) (by simp [vec, hw]) 0
  let j : Fin 5 := i + 1
  have hji : j ≠ i := by
    fin_cases i <;> decide
  have hv0 : bDiffN vec f_v 0 = 0 :=
    bDiffN_indicator_flat_of_mem K_v hKv a_v hfv (i := j)
      (by simp [vec, Function.update_of_ne hji, ha_mem j]) 0
  have hu0 : bDiffN vec f_u 0 = 0 := by
    have := hlin vec
    rw [huv0, hv0, add_zero] at this
    exact this.symm
  have hli_vec : LinearIndependent (ZMod 2) (K_u.mkQ ∘ vec) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : ∑ r : Fin 5, c r • (K_u.mkQ ∘ vec) r =
        ∑ s : Fin 5, ((if s = i then 0 else c s) + c i * ba.repr (K_u.mkQ w) s) • ba s := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hvec_i : (K_u.mkQ ∘ vec) i = ∑ s : Fin 5, ba.repr (K_u.mkQ w) s • ba s := by
        simp only [Function.comp_apply, vec, Function.update_self]; exact hrepr
      rw [hvec_i, Finset.smul_sum]
      have hother : ∑ r ∈ Finset.univ.erase i, c r • (K_u.mkQ ∘ vec) r =
          ∑ s : Fin 5, (if s = i then 0 else c s) • ba s := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [ite_true, zero_smul, zero_add]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hri : r ≠ i := Finset.ne_of_mem_erase hr
        simp [vec, hri, ba]
      rw [hother, add_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [add_smul, smul_smul]
    rw [hsum] at hc
    have hcoeff := Fintype.linearIndependent_iff.mp ba.linearIndependent _ hc
    have hci : c i = 0 := by
      have h1 : (if i = i then 0 else c i) + c i * ba.repr (K_u.mkQ w) i = 0 := hcoeff i
      simp only [ite_true, zero_add, hi1, mul_one] at h1
      exact h1
    intro r
    by_cases hri : r = i
    · rw [hri]; exact hci
    · have := hcoeff r
      simpa [hri, hci] using this
  have hu1 : bDiffN vec f_u 0 = 1 :=
    (bDiffN_indicator_flat K_u hKu a_u hfu vec 0).mpr hli_vec
  rw [hu0] at hu1
  exact zero_ne_one hu1

private lemma rm_deg6_step_c {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Finite W]
    {h : W → ZMod 2} (hdeg : IsDegLe 5 h) (hn5 : 5 ≤ Module.finrank (ZMod 2) W)
    (hlt2 : Nat.card {w : W // h w ≠ 0} < 2 * 2 ^ (Module.finrank (ZMod 2) W - 5))
    (ℓ : W →ₗ[ZMod 2] ZMod 2) (hℓ : ℓ ≠ 0)
    (hkill : ∀ z : Fin 5 → LinearMap.ker ℓ, bDiffN (Subtype.val ∘ z) h 0 = 0) :
    ∃ c : ZMod 2, ∀ w : W, h w ≠ 0 → ℓ w = c := by
  let n := Module.finrank (ZMod 2) W
  let t := 2 ^ (n - 5)
  obtain ⟨⟨w₁, hw₁⟩, hkerdim⟩ := finrank_ker_of_linearMap_ne_zero hℓ
  let h₀ : LinearMap.ker ℓ → ZMod 2 := fun x => h x.1
  let h₁ : LinearMap.ker ℓ → ZMod 2 := fun x => h (w₁ + x.1)
  have hh₀_deg : IsDegLe 4 h₀ := by
    rw [isDegLe_iff_bDiffN_eq_zero]
    intro z x
    have hfun : h₀ = fun y : LinearMap.ker ℓ => h ((LinearMap.ker ℓ).subtype y + 0) := by
      funext y; simp [h₀]
    rw [hfun, bDiffN_comp_affine, bDiffN_const_of_isDegLe hdeg _ _ 0]
    exact hkill z
  have hh₁_deg : IsDegLe 4 h₁ := by
    rw [isDegLe_iff_bDiffN_eq_zero]
    intro z x
    have hfun : h₁ = fun y : LinearMap.ker ℓ => h ((LinearMap.ker ℓ).subtype y + w₁) := by
      funext y; simp [h₁, add_comm]
    rw [hfun, bDiffN_comp_affine, bDiffN_const_of_isDegLe hdeg _ _ 0]
    exact hkill z
  have hker_card : Nat.card (LinearMap.ker ℓ) = 16 * t := by
    rw [natCard_eq_two_pow_finrank]
    have hdim : Module.finrank (ZMod 2) (LinearMap.ker ℓ) = 4 + (n - 5) := by omega
    rw [hdim, pow_add]; rfl
  have hsplit := card_support_split_hyperplane ℓ hw₁ h
  by_cases h0ne : ∃ x : LinearMap.ker ℓ, h₀ x ≠ 0
  · by_cases h1ne : ∃ x : LinearMap.ker ℓ, h₁ x ≠ 0
    · have hb0 := (rm_first_gap h₀ 4 hh₀_deg h0ne).1
      have hb1 := (rm_first_gap h₁ 4 hh₁_deg h1ne).1
      rw [hker_card] at hb0 hb1
      have hge0 : t ≤ Nat.card {x : LinearMap.ker ℓ // h₀ x ≠ 0} := by omega
      have hge1 : t ≤ Nat.card {x : LinearMap.ker ℓ // h₁ x ≠ 0} := by omega
      change Nat.card {w : W // h w ≠ 0} =
        Nat.card {x : LinearMap.ker ℓ // h₀ x ≠ 0} +
        Nat.card {x : LinearMap.ker ℓ // h₁ x ≠ 0} at hsplit
      change Nat.card {w : W // h w ≠ 0} < 2 * t at hlt2
      omega
    · push Not at h1ne
      refine ⟨0, fun w hw => ?_⟩
      by_contra hℓw
      have hℓw1 : ℓ w = 1 := (zmod2_ne_zero_iff _).mp hℓw
      have hmem : w + w₁ ∈ LinearMap.ker ℓ := by
        simp [LinearMap.mem_ker, hℓw1, hw₁, zmod2_add_self]
      have h0 := h1ne ⟨w + w₁, hmem⟩
      have heq : w₁ + (w + w₁) = w := by
        rw [add_comm w w₁, ← add_assoc, add_self_zmod2, zero_add]
      simp only [h₁, heq] at h0
      exact hw h0
  · push Not at h0ne
    refine ⟨1, fun w hw => ?_⟩
    by_contra hℓw
    have hℓw0 : ℓ w = 0 := by
      rcases zmod2_cases (ℓ w) with h0 | h1
      · exact h0
      · exact absurd h1 hℓw
    exact hw (h0ne ⟨w, hℓw0⟩)

private lemma rm_deg6_step_d_disjoint_flat {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Finite E] {U W : Submodule (ZMod 2) E} (hUW : IsCompl U W)
    {s : ℕ} (hs2 : 2 ≤ s) (hWdim : Module.finrank (ZMod 2) W + s = Module.finrank (ZMod 2) E)
    (hn1 : 1 ≤ Module.finrank (ZMod 2) W)
    {f' : E → ZMod 2} (hf'_W0 : ∀ w ∈ W, f' w = 0)
    {u v : U} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v)
    (ℓ : W →ₗ[ZMod 2] ZMod 2) (hℓ : ℓ ≠ 0) (cu cv cuv : ZMod 2)
    (hcu : ∀ w : W, f' (u.1 + w.1) ≠ 0 → ℓ w = cu)
    (hcv : ∀ w : W, f' (v.1 + w.1) ≠ 0 → ℓ w = cv)
    (hcuv : ∀ w : W, f' ((u + v).1 + w.1) ≠ 0 → ℓ w = cuv) :
    ∃ (b : E) (W' : Submodule (ZMod 2) E),
      Module.finrank (ZMod 2) W' + (s - 1) = Module.finrank (ZMod 2) E ∧
      ∀ y ∈ W', f' (b + y) = 0 := by
  have huv_ne : u + v ≠ 0 := by
    intro h0
    exact huv ((add_eq_zero_iff_eq_neg.mp h0).trans (neg_eq_self_zmod2 v))
  obtain ⟨⟨w₁, hw₁⟩, hkerdim⟩ := finrank_ker_of_linearMap_ne_zero hℓ
  let c₀ : ZMod 2 := cu + cv + cuv + 1
  let d₁ : ZMod 2 := cv + cuv
  let d₂ : ZMod 2 := cu + cuv
  let M : Submodule (ZMod 2) E := (LinearMap.ker ℓ).map W.subtype
  let x₁ : E := u.1 + d₁ • w₁.1
  let x₂ : E := v.1 + d₂ • w₁.1
  let P : Submodule (ZMod 2) E := Submodule.span (ZMod 2) {x₁, x₂}
  let W' : Submodule (ZMod 2) E := P ⊔ M
  have hMdim : Module.finrank (ZMod 2) M = Module.finrank (ZMod 2) W - 1 := by
    rw [Submodule.finrank_map_subtype_eq]; omega
  have hx_ind : ∀ α β : ZMod 2, α • x₁ + β • x₂ ∈ W → α = 0 ∧ β = 0 := by
    intro α β hmem
    have hUmem : α • u.1 + β • v.1 ∈ U := U.add_mem (U.smul_mem α u.2) (U.smul_mem β v.2)
    have hWrem : (α * d₁ + β * d₂) • w₁.1 ∈ W := W.smul_mem _ w₁.2
    have hUinW : α • u.1 + β • v.1 ∈ W := by
      have hdecomp : α • u.1 + β • v.1 = (α • x₁ + β • x₂) - (α * d₁ + β * d₂) • w₁.1 := by
        simp only [x₁, x₂, smul_add, smul_smul, add_smul]; abel
      rw [hdecomp]
      exact W.sub_mem hmem hWrem
    have h0 : α • u.1 + β • v.1 = 0 := Submodule.disjoint_def.mp hUW.disjoint _ hUmem hUinW
    rcases zmod2_cases α with rfl | rfl <;> rcases zmod2_cases β with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · simp only [zero_smul, one_smul, zero_add] at h0
      exact absurd (Subtype.ext h0) hv
    · simp only [one_smul, zero_smul, add_zero] at h0
      exact absurd (Subtype.ext h0) hu
    · simp only [one_smul] at h0
      exact absurd (Subtype.ext h0) huv_ne
  have hdisjPM : Disjoint P M := by
    rw [Submodule.disjoint_def]
    intro y hyP hyM
    rw [Submodule.mem_span_pair] at hyP
    rcases hyP with ⟨α, β, rfl⟩
    have hMW : M ≤ W := Submodule.map_subtype_le W (LinearMap.ker ℓ)
    obtain ⟨rfl, rfl⟩ := hx_ind α β (hMW hyM)
    simp
  have hPdim : Module.finrank (ZMod 2) P = 2 := by
    have hli : LinearIndependent (ZMod 2) ![x₁, x₂] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      obtain ⟨h0, h1⟩ := hx_ind (c 0) (c 1) (hc ▸ W.zero_mem)
      intro i; fin_cases i
      · exact h0
      · exact h1
    have hrange : Set.range ![x₁, x₂] = {x₁, x₂} := by
      ext y; simp; tauto
    rw [show P = Submodule.span (ZMod 2) (Set.range ![x₁, x₂]) by rw [hrange],
      finrank_span_eq_card hli, Fintype.card_fin]
  have hW'dim : Module.finrank (ZMod 2) W' + (s - 1) = Module.finrank (ZMod 2) E := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq P M
    rw [hdisjPM.eq_bot, finrank_bot, add_zero, hPdim, hMdim] at hsup
    change Module.finrank (ZMod 2) ↥(P ⊔ M) + (s - 1) = Module.finrank (ZMod 2) E
    omega
  have hne_z : ∀ a b c : ZMod 2,
      a + b + c + 1 + (a + c) ≠ b ∧
      a + b + c + 1 + (b + c) ≠ a ∧
      a + b + c + 1 + (b + c) + (a + c) ≠ c := by decide
  refine ⟨c₀ • w₁.1, W', hW'dim, fun y hy => ?_⟩
  rw [Submodule.mem_sup] at hy
  rcases hy with ⟨p, hp, m, hm, rfl⟩
  rw [Submodule.mem_span_pair] at hp
  rcases hp with ⟨α, β, rfl⟩
  rcases hm with ⟨k, hk_ker, rfl⟩
  let w : W := (c₀ + α * d₁ + β * d₂) • w₁ + k
  have hℓw : ℓ w = c₀ + α * d₁ + β * d₂ := by
    simp [w, hw₁, LinearMap.mem_ker.mp hk_ker]
  have heq : c₀ • w₁.1 + (α • x₁ + β • x₂ + W.subtype k) = α • u.1 + β • v.1 + w.1 := by
    simp only [x₁, x₂, w, Submodule.coe_add, Submodule.coe_smul_of_tower,
      Submodule.coe_subtype, smul_add, add_smul, smul_smul]
    abel
  rw [heq]
  rcases zmod2_cases α with rfl | rfl <;> rcases zmod2_cases β with rfl | rfl
  · simpa using hf'_W0 w.1 w.2
  · have hne_cv : ℓ w ≠ cv := by
      rw [hℓw]; simp only [zero_mul, one_mul, add_zero, c₀, d₂]
      exact (hne_z cu cv cuv).1
    by_contra hnz
    exact hne_cv (hcv w (by simpa using hnz))
  · have hne_cu : ℓ w ≠ cu := by
      rw [hℓw]; simp only [zero_mul, one_mul, add_zero, c₀, d₁]
      exact (hne_z cu cv cuv).2.1
    by_contra hnz
    exact hne_cu (hcu w (by simpa using hnz))
  · have hne_cuv : ℓ w ≠ cuv := by
      rw [hℓw]; simp only [one_mul, c₀, d₁, d₂]
      exact (hne_z cu cv cuv).2.2
    by_contra hnz
    exact hne_cuv (hcuv w (by simpa [Submodule.coe_add] using hnz))

private lemma rm_deg6_step_f {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Finite W]
    {f_u f_v g : W → ZMod 2} (hg_deg : IsDegLe 5 g)
    {a_u a_v : W} {K_u K_v : Submodule (ZMod 2) W}
    (hKu : Module.finrank (ZMod 2) K_u + 5 = Module.finrank (ZMod 2) W)
    (hKv : Module.finrank (ZMod 2) K_v + 5 = Module.finrank (ZMod 2) W)
    (hsu : ∀ w : W, f_u w ≠ 0 ↔ w - a_u ∈ K_u)
    (hsv : ∀ w : W, f_v w ≠ 0 ↔ w - a_v ∈ K_v)
    (hsup : K_u ⊔ K_v = ⊤)
    (hlin : ∀ z : Fin 5 → W, bDiffN z g 0 = bDiffN z f_u 0 + bDiffN z f_v 0)
    (hlt_g : Nat.card {w : W // g w ≠ 0} < 2 * 2 ^ (Module.finrank (ZMod 2) W - 5)) :
    Nat.card {w : W // g w ≠ 0} = 62 * 2 ^ (Module.finrank (ZMod 2) W - 10) := by
  let n := Module.finrank (ZMod 2) W
  let t := 2 ^ (n - 5)
  have hW_card : Nat.card W = 2 ^ n := natCard_eq_two_pow_finrank
  have hinf_dim : Module.finrank (ZMod 2) ↥(K_u ⊓ K_v) + 10 = n := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq K_u K_v
    rw [hsup, finrank_top] at h; omega
  have hn_ge10 : 10 ≤ n := by omega
  have hW_32t : Nat.card W = 32 * t := by
    rw [hW_card]
    have hadd : n = 5 + (n - 5) := by omega
    conv_lhs => rw [hadd]
    rw [pow_add]; rfl
  obtain ⟨a_vec, ha_mem, ha_li⟩ := exists_compl_basis_in_sup hKu hsup
  obtain ⟨b_vec, hb_mem, hb_li⟩ := exists_compl_basis_in_sup hKv (sup_comm K_u K_v ▸ hsup)
  have hg_inv : ∀ e ∈ K_u ⊓ K_v, ∀ w : W, g (w + e) = g w := by
    intro e he
    have hdeg3 : IsDegLe 3 (bDiff e g) := by
      rw [isDegLe_iff_bDiffN_eq_zero]
      intro z w
      rw [bDiffN_bDiff_comm, ← bDiffN_cons, bDiffN_const_of_isDegLe hg_deg _ w 0, hlin]
      have hu0' : bDiffN (Fin.cons e z) f_u 0 = 0 :=
        bDiffN_indicator_flat_of_mem K_u hKu a_u hsu (i := 0) (by simpa using he.1) 0
      have hv0' : bDiffN (Fin.cons e z) f_v 0 = 0 :=
        bDiffN_indicator_flat_of_mem K_v hKv a_v hsv (i := 0) (by simpa using he.2) 0
      rw [hu0', hv0', add_zero]
    have hzero : ∀ w : W, bDiff e g w = 0 := by
      by_contra hne_e
      push Not at hne_e
      have hlb := (rm_first_gap (bDiff e g) 3 hdeg3 hne_e).1
      have hub := card_support_bDiff_le_two_mul e g
      rw [hW_32t] at hlb
      change Nat.card {w : W // g w ≠ 0} < 2 * t at hlt_g
      omega
    intro w
    exact (zmod2_add_eq_zero_iff _ _).mp (hzero w)
  let Ψ : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) →ₗ[ZMod 2] W :=
    { toFun := fun p => (∑ i, p.1 i • a_vec i) + (∑ i, p.2 i • b_vec i)
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun r p => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_smul,
          ← Finset.smul_sum, smul_add, RingHom.id_apply] }
  let K := K_u ⊓ K_v
  let Φ : (((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) × K) →ₗ[ZMod 2] W :=
    { toFun := fun q => Ψ q.1 + q.2.1
      map_add' := fun q₁ q₂ => by
        simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add]; abel
      map_smul' := fun r q => by simp [smul_add] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨x, y⟩, ⟨e, he⟩⟩ h0
    have hΨK : Ψ (x, y) ∈ K := by
      have : Ψ (x, y) = -e := eq_neg_of_add_eq_zero_left h0
      rw [this]; exact K.neg_mem he
    have hx0 : x = 0 := by
      have hmk : K_u.mkQ (Ψ (x, y)) = 0 := (Submodule.Quotient.mk_eq_zero K_u).mpr hΨK.1
      have hb0 : K_u.mkQ (∑ i, y i • b_vec i) = 0 :=
        (Submodule.Quotient.mk_eq_zero K_u).mpr (K_u.sum_mem fun i _ => K_u.smul_mem _ (hb_mem i))
      simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, map_add, hb0, add_zero, map_sum,
        map_smul] at hmk
      funext i
      exact Fintype.linearIndependent_iff.mp ha_li x hmk i
    have hy0 : y = 0 := by
      have hmk : K_v.mkQ (Ψ (x, y)) = 0 := (Submodule.Quotient.mk_eq_zero K_v).mpr hΨK.2
      have ha0 : K_v.mkQ (∑ i, x i • a_vec i) = 0 :=
        (Submodule.Quotient.mk_eq_zero K_v).mpr (K_v.sum_mem fun i _ => K_v.smul_mem _ (ha_mem i))
      simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, map_add, ha0, zero_add, map_sum,
        map_smul] at hmk
      funext i
      exact Fintype.linearIndependent_iff.mp hb_li y hmk i
    subst hx0; subst hy0
    have he0 : e = 0 := by simpa [Φ, Ψ] using h0
    subst he0; rfl
  have hK_card : Nat.card K = 2 ^ (n - 10) := by
    change Nat.card ↥(K_u ⊓ K_v) = 2 ^ (n - 10)
    rw [natCard_eq_two_pow_finrank]; congr 1; omega
  have hΦ_bij : Function.Bijective Φ := by
    let _ : Fintype W := Fintype.ofFinite W
    let _ : Fintype K := Fintype.ofFinite K
    have hcard : Fintype.card (((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) × K) = Fintype.card W := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_prod,
        hW_card, hK_card]
      have hX : Nat.card (Fin 5 → ZMod 2) = 2 ^ 5 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      rw [hX, ← pow_add, ← pow_add]
      congr 1; omega
    exact (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, hcard⟩
  let eΦ : (((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) × K) ≃ W := Equiv.ofBijective Φ hΦ_bij
  let G : (Fin 5 → ZMod 2) → (Fin 5 → ZMod 2) → ZMod 2 := fun x y => g (Ψ (x, y))
  have hg_card : Nat.card {w : W // g w ≠ 0} =
      Nat.card {p : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2) // G p.1 p.2 ≠ 0} * Nat.card K := by
    rw [← Nat.card_prod]
    refine Nat.card_congr
      { toFun := fun w =>
          let q := eΦ.symm w.1
          ⟨⟨q.1, by
            have h1 : g (Φ q) = g w.1 := congrArg g (eΦ.apply_symm_apply w.1)
            have h2 : g (Φ q) = G q.1.1 q.1.2 := hg_inv q.2.1 q.2.2 (Ψ q.1)
            rw [← h2, h1]; exact w.2⟩, q.2⟩
        invFun := fun r => ⟨eΦ (r.1.1, r.2), by
          have h2 : g (eΦ (r.1.1, r.2)) = G r.1.1.1 r.1.1.2 :=
            hg_inv r.2.1 r.2.2 (Ψ r.1.1)
          rw [h2]; exact r.1.2⟩
        left_inv := fun w => Subtype.ext (eΦ.apply_symm_apply w.1)
        right_inv := fun ⟨⟨p, hp⟩, e⟩ => by
          dsimp only
          simp only [eΦ.symm_apply_apply] }
  have ht_32K : t = 32 * 2 ^ (n - 10) := by
    have hadd : n - 5 = 5 + (n - 10) := by omega
    change 2 ^ (n - 5) = 32 * 2 ^ (n - 10)
    rw [hadd, pow_add]; rfl
  have hG_lt : Nat.card {p : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2) // G p.1 p.2 ≠ 0} < 64 := by
    change Nat.card {w : W // g w ≠ 0} < 2 * t at hlt_g
    rw [hg_card, hK_card, ht_32K] at hlt_g
    have hpos : 0 < 2 ^ (n - 10) := Nat.two_pow_pos _
    nlinarith
  have hG_row : ∀ x : Fin 5 → ZMod 2, ∑ y : Fin 5 → ZMod 2, G x y = 1 := by
    intro x
    have hsum : ∑ y : Fin 5 → ZMod 2, G x y = bDiffN b_vec g (Ψ (x, 0)) := by
      rw [bDiffN_eq_sum_zmod2]
      exact Finset.sum_congr rfl fun y _ => by simp [G, Ψ]
    rw [hsum, bDiffN_const_of_isDegLe hg_deg b_vec _ 0, hlin]
    have hu0' : bDiffN b_vec f_u 0 = 0 :=
      bDiffN_indicator_flat_of_mem K_u hKu a_u hsu (i := 0) (hb_mem 0) 0
    have hv1' : bDiffN b_vec f_v 0 = 1 :=
      (bDiffN_indicator_flat K_v hKv a_v hsv b_vec 0).mpr hb_li
    rw [hu0', hv1', zero_add]
  have hG_col : ∀ y : Fin 5 → ZMod 2, ∑ x : Fin 5 → ZMod 2, G x y = 1 := by
    intro y
    have hsum : ∑ x : Fin 5 → ZMod 2, G x y = bDiffN a_vec g (Ψ (0, y)) := by
      rw [bDiffN_eq_sum_zmod2]
      exact Finset.sum_congr rfl fun x _ => by simp [G, Ψ, add_comm]
    rw [hsum, bDiffN_const_of_isDegLe hg_deg a_vec _ 0, hlin]
    have hu1' : bDiffN a_vec f_u 0 = 1 :=
      (bDiffN_indicator_flat K_u hKu a_u hsu a_vec 0).mpr ha_li
    have hv0' : bDiffN a_vec f_v 0 = 0 :=
      bDiffN_indicator_flat_of_mem K_v hKv a_v hsv (i := 0) (ha_mem 0) 0
    rw [hu1', hv0', add_zero]
  have hG_row_bit : ∀ x x' : Fin 5 → ZMod 2, ∀ i : Fin 5,
      ∑ y : Fin 5 → ZMod 2, y i * G x y = ∑ y : Fin 5 → ZMod 2, y i * G x' y := by
    intro x x' i
    rw [← zmod2_add_eq_zero_iff]
    have hx : (∑ y : Fin 5 → ZMod 2, y i * G x y) =
        bDiffN (b_vec ∘ i.succAbove) g (Ψ (x, 0) + b_vec i) := by
      have : (∑ y : Fin 5 → ZMod 2, y i * G x y) =
          ∑ y : Fin 5 → ZMod 2, y i * g (Ψ (x, 0) + ∑ j, y j • b_vec j) :=
        Finset.sum_congr rfl fun y _ => by simp [G, Ψ]
      rw [this, sum_coord_mul_eq_bDiffN]
    have hx' : (∑ y : Fin 5 → ZMod 2, y i * G x' y) =
        bDiffN (b_vec ∘ i.succAbove) g (Ψ (x', 0) + b_vec i) := by
      have : (∑ y : Fin 5 → ZMod 2, y i * G x' y) =
          ∑ y : Fin 5 → ZMod 2, y i * g (Ψ (x', 0) + ∑ j, y j • b_vec j) :=
        Finset.sum_congr rfl fun y _ => by simp [G, Ψ]
      rw [this, sum_coord_mul_eq_bDiffN]
    rw [hx, hx']
    have hdiff : Ψ (x, 0) + b_vec i = (Ψ (x', 0) + b_vec i) + Ψ (x + x', 0) := by
      have h1 : Ψ (x + x', 0) = Ψ (x, 0) + Ψ (x', 0) := by
        simpa using (map_add Ψ (x, (0 : Fin 5 → ZMod 2)) (x', (0 : Fin 5 → ZMod 2)))
      rw [h1]
      calc Ψ (x, 0) + b_vec i = Ψ (x, 0) + b_vec i + (Ψ (x', 0) + Ψ (x', 0)) := by
            rw [add_self_zmod2, add_zero]
        _ = (Ψ (x', 0) + b_vec i) + (Ψ (x, 0) + Ψ (x', 0)) := by abel
    rw [hdiff]
    change bDiff (Ψ (x + x', 0)) (bDiffN (b_vec ∘ i.succAbove) g) (Ψ (x', 0) + b_vec i) = 0
    rw [← bDiffN_cons, bDiffN_const_of_isDegLe hg_deg _ _ 0, hlin]
    have hu0' : bDiffN (Fin.cons (Ψ (x + x', 0)) (b_vec ∘ i.succAbove)) f_u 0 = 0 :=
      bDiffN_indicator_flat_of_mem K_u hKu a_u hsu (i := 1)
        (by simpa using hb_mem (i.succAbove 0)) 0
    have hv0' : bDiffN (Fin.cons (Ψ (x + x', 0)) (b_vec ∘ i.succAbove)) f_v 0 = 0 :=
      bDiffN_indicator_flat_of_mem K_v hKv a_v hsv (i := 0)
        (by
          simp only [Fin.cons_zero, Ψ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
            zero_smul, Finset.sum_const_zero, add_zero]
          exact K_v.sum_mem fun j _ => K_v.smul_mem _ (ha_mem j)) 0
    rw [hu0', hv0', add_zero]
  have hG_col_bit : ∀ y y' : Fin 5 → ZMod 2, ∀ i : Fin 5,
      ∑ x : Fin 5 → ZMod 2, x i * G x y = ∑ x : Fin 5 → ZMod 2, x i * G x y' := by
    intro y y' i
    rw [← zmod2_add_eq_zero_iff]
    have hy : (∑ x : Fin 5 → ZMod 2, x i * G x y) =
        bDiffN (a_vec ∘ i.succAbove) g (Ψ (0, y) + a_vec i) := by
      have : (∑ x : Fin 5 → ZMod 2, x i * G x y) =
          ∑ x : Fin 5 → ZMod 2, x i * g (Ψ (0, y) + ∑ j, x j • a_vec j) :=
        Finset.sum_congr rfl fun x _ => by simp [G, Ψ, add_comm]
      rw [this, sum_coord_mul_eq_bDiffN]
    have hy' : (∑ x : Fin 5 → ZMod 2, x i * G x y') =
        bDiffN (a_vec ∘ i.succAbove) g (Ψ (0, y') + a_vec i) := by
      have : (∑ x : Fin 5 → ZMod 2, x i * G x y') =
          ∑ x : Fin 5 → ZMod 2, x i * g (Ψ (0, y') + ∑ j, x j • a_vec j) :=
        Finset.sum_congr rfl fun x _ => by simp [G, Ψ, add_comm]
      rw [this, sum_coord_mul_eq_bDiffN]
    rw [hy, hy']
    have hdiff : Ψ (0, y) + a_vec i = (Ψ (0, y') + a_vec i) + Ψ (0, y + y') := by
      have h1 : Ψ (0, y + y') = Ψ (0, y) + Ψ (0, y') := by
        simpa using (map_add Ψ ((0 : Fin 5 → ZMod 2), y) ((0 : Fin 5 → ZMod 2), y'))
      rw [h1]
      calc Ψ (0, y) + a_vec i = Ψ (0, y) + a_vec i + (Ψ (0, y') + Ψ (0, y')) := by
            rw [add_self_zmod2, add_zero]
        _ = (Ψ (0, y') + a_vec i) + (Ψ (0, y) + Ψ (0, y')) := by abel
    rw [hdiff]
    change bDiff (Ψ (0, y + y')) (bDiffN (a_vec ∘ i.succAbove) g) (Ψ (0, y') + a_vec i) = 0
    rw [← bDiffN_cons, bDiffN_const_of_isDegLe hg_deg _ _ 0, hlin]
    have hu0' : bDiffN (Fin.cons (Ψ (0, y + y')) (a_vec ∘ i.succAbove)) f_u 0 = 0 :=
      bDiffN_indicator_flat_of_mem K_u hKu a_u hsu (i := 0)
        (by
          simp only [Fin.cons_zero, Ψ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
            zero_smul, Finset.sum_const_zero, zero_add]
          exact K_u.sum_mem fun j _ => K_u.smul_mem _ (hb_mem j)) 0
    have hv0' : bDiffN (Fin.cons (Ψ (0, y + y')) (a_vec ∘ i.succAbove)) f_v 0 = 0 :=
      bDiffN_indicator_flat_of_mem K_v hKv a_v hsv (i := 1)
        (by simpa using ha_mem (i.succAbove 0)) 0
    rw [hu0', hv0', add_zero]
  have hW62 : Nat.card {p : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2) // G p.1 p.2 ≠ 0} = 62 :=
    matrix32_weight_62 G hG_row hG_col hG_row_bit hG_col_bit hG_lt
  rw [hg_card, hW62, hK_card]

private lemma rm_deg6_kill_of_le_ker {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Finite W]
    {h : W → ZMod 2} {a' : W} {K' : Submodule (ZMod 2) W}
    (hK' : Module.finrank (ZMod 2) K' + 5 = Module.finrank (ZMod 2) W)
    (hs' : ∀ w : W, h w ≠ 0 ↔ w - a' ∈ K')
    {ℓ : W →ₗ[ZMod 2] ZMod 2} (hℓ_ne : ℓ ≠ 0) (hK'le : K' ≤ LinearMap.ker ℓ)
    (z : Fin 5 → LinearMap.ker ℓ) : bDiffN (Subtype.val ∘ z) h 0 = 0 := by
  rcases zmod2_cases (bDiffN (Subtype.val ∘ z) h 0) with h0 | h1
  · exact h0
  · exfalso
    have hli := (bDiffN_indicator_flat K' hK' a' hs' (Subtype.val ∘ z) 0).mp h1
    have hrange : Submodule.span (ZMod 2) (Set.range (K'.mkQ ∘ Subtype.val ∘ z)) ≤
        (LinearMap.ker ℓ).map K'.mkQ := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨(z i).1, (z i).2, rfl⟩
    have h5 : Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (Set.range (K'.mkQ ∘ Subtype.val ∘ z))) = 5 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hle4 : Module.finrank (ZMod 2) ((LinearMap.ker ℓ).map K'.mkQ) ≤ 4 := by
      have hker_dim := (finrank_ker_of_linearMap_ne_zero hℓ_ne).2
      have hf_rk := LinearMap.finrank_range_add_finrank_ker
        (K'.mkQ.comp (LinearMap.ker ℓ).subtype)
      have hker_sub : Module.finrank (ZMod 2)
          (LinearMap.ker (K'.mkQ.comp (LinearMap.ker ℓ).subtype)) =
          Module.finrank (ZMod 2) K' := by
        let eK : K' ≃ₗ[ZMod 2] LinearMap.ker (K'.mkQ.comp (LinearMap.ker ℓ).subtype) :=
          { toFun := fun k => ⟨⟨k.1, hK'le k.2⟩,
              (Submodule.Quotient.mk_eq_zero K').mpr k.2⟩
            invFun := fun k => ⟨k.1.1, (Submodule.Quotient.mk_eq_zero K').mp k.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact eK.finrank_eq.symm
      have hrange_eq : LinearMap.range (K'.mkQ.comp (LinearMap.ker ℓ).subtype) =
          (LinearMap.ker ℓ).map K'.mkQ := by
        ext q; simp [Submodule.mem_map]
      rw [hrange_eq, hker_sub] at hf_rk
      omega
    have h5le4 := Submodule.finrank_mono hrange
    omega

private lemma rm_deg6_pick_three_avoiding_bad {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    [Fintype U] [DecidableEq U] (bad : Finset U) (hU8 : 8 ≤ Fintype.card U)
    (hbad_le1 : bad.card ≤ 1) :
    ∃ u v : U, u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧ u + v ≠ 0 ∧
      u ∉ bad ∧ v ∉ bad ∧ u + v ∉ bad := by
  have hu_ex : (Finset.univ \ (insert (0 : U) bad)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    have hle2 : (insert (0 : U) bad).card ≤ 2 := by
      calc (insert (0 : U) bad).card ≤ bad.card + 1 := Finset.card_insert_le _ _
        _ ≤ 2 := by omega
    rw [Finset.card_univ] at hcard; omega
  obtain ⟨u, hu_mem⟩ := hu_ex
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or] at hu_mem
  obtain ⟨hu0, hu_nb⟩ := hu_mem
  let forbid : Finset U := ({0, u} : Finset U) ∪ bad ∪ bad.image (· + u)
  have hforbid_le : forbid.card ≤ 4 := by
    have h1 : ({0, u} : Finset U).card ≤ 2 := Finset.card_le_two
    have h2 : (bad.image (· + u)).card ≤ 1 := (Finset.card_image_le).trans hbad_le1
    calc forbid.card ≤ (({0, u} : Finset U) ∪ bad).card + (bad.image (· + u)).card :=
          Finset.card_union_le _ _
      _ ≤ ({0, u} : Finset U).card + bad.card + (bad.image (· + u)).card := by
          have := Finset.card_union_le ({0, u} : Finset U) bad; omega
      _ ≤ 4 := by omega
  have hv_ex : (Finset.univ \ forbid).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    rw [Finset.card_univ] at hcard; omega
  obtain ⟨v, hv_mem⟩ := hv_ex
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, forbid, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, not_or, not_exists,
    not_and] at hv_mem
  obtain ⟨⟨⟨hv0, hvu⟩, hv_nb⟩, h_img⟩ := hv_mem
  have huv0 : u + v ≠ 0 := by
    intro h0
    exact hvu (((add_eq_zero_iff_eq_neg.mp h0).trans (neg_eq_self_zmod2 v)).symm)
  have huv_nb : u + v ∉ bad := by
    intro hmem
    apply h_img (u + v) hmem
    rw [add_comm u v, add_assoc, add_self_zmod2, add_zero]
  exact ⟨u, v, hu0, hv0, Ne.symm hvu, huv0, hu_nb, hv_nb, huv_nb⟩

private lemma rm_deg6_step_a {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Finite E]
    (f' : E → ZMod 2) (hf'_deg : IsDegLe 6 f')
    (U W : Submodule (ZMod 2) E) (hUW' : IsCompl U W)
    {s : ℕ} (hs_ge2 : 2 ≤ s) (hWdim : Module.finrank (ZMod 2) W + s = Module.finrank (ZMod 2) E)
    (hf'_W0 : ∀ w ∈ W, f' w = 0)
    (hslice_ne : ∀ u : U, u ≠ 0 → ∃ w : W, f' (u.1 + w.1) ≠ 0)
    (hlt : 2 ^ 5 * Nat.card {x : E // f' x ≠ 0} < Nat.card E) :
    let n := Module.finrank (ZMod 2) W
    let t := 2 ^ (n - 5)
    5 ≤ n ∧
    (∀ u : U, IsDegLe 5 (fun w : W => f' (u.1 + w.1))) ∧
    (∀ u : U, u ≠ 0 →
      (∃ (a_u : W) (K_u : Submodule (ZMod 2) W),
          Module.finrank (ZMod 2) K_u + 5 = n ∧
          ∀ w : W, f' (u.1 + w.1) ≠ 0 ↔ w - a_u ∈ K_u) ∨
      3 * t ≤ 2 * Nat.card {w : W // f' (u.1 + w.1) ≠ 0}) ∧
    (∀ u : U, u ≠ 0 → Nat.card {w : W // f' (u.1 + w.1) ≠ 0} < 2 * t) ∧
    (∀ u₁ u₂ : U, u₁ ≠ 0 → u₂ ≠ 0 → u₁ ≠ u₂ →
      ¬ (3 * t ≤ 2 * Nat.card {w : W // f' (u₁.1 + w.1) ≠ 0} ∧
         3 * t ≤ 2 * Nat.card {w : W // f' (u₂.1 + w.1) ≠ 0})) := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  let n := Module.finrank (ZMod 2) W
  have hUdim : Module.finrank (ZMod 2) U = s := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
    rw [hUW'.codisjoint.eq_top, hUW'.disjoint.eq_bot, finrank_top, finrank_bot, add_zero] at hsum
    omega
  have hslice_deg : ∀ u : U, IsDegLe 5 (fun w : W => f' (u.1 + w.1)) := by
    intro u
    have hfun : (fun w : W => f' (u.1 + w.1)) = fun w : W => bDiff u.1 f' (W.subtype w + 0) := by
      funext w
      simp only [bDiff, Submodule.coe_subtype, add_zero, hf'_W0 w.1 w.2, add_comm w.1 u.1]
    rw [hfun]
    exact (hf'_deg u.1).comp_affine W.subtype 0
  let Unz : Finset U := Finset.univ.filter fun u : U => u ≠ 0
  let sw : U → ℕ := fun u => Nat.card {w : W // f' (u.1 + w.1) ≠ 0}
  have hpart : Nat.card {x : E // f' x ≠ 0} = ∑ u ∈ Unz, sw u :=
    card_support_compl_sum U W hUW' f' hf'_W0
  have hUnz_card : Unz.card = 2 ^ s - 1 := by
    have htot : Fintype.card U = 2 ^ s := by
      rw [← Nat.card_eq_fintype_card, natCard_eq_two_pow_finrank, hUdim]
    have hfilt : Unz = Finset.univ.erase (0 : U) := by ext u; simp [Unz, Finset.mem_erase]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, htot]
  have hE_card : Nat.card E = 2 ^ s * 2 ^ n := by
    rw [natCard_eq_two_pow_finrank, ← hWdim, pow_add, mul_comm]
  have hW_card : Nat.card W = 2 ^ n := natCard_eq_two_pow_finrank
  have h2s_ge4 : 4 ≤ 2 ^ s := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs_ge2
  have hn_ge5 : 5 ≤ n := by
    by_contra hn_lt
    have hn_le4 : n ≤ 4 := by omega
    have h2n_le16 : 2 ^ n ≤ 16 := by
      calc 2 ^ n ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hn_le4
        _ = 16 := by decide
    have hwt_lb : 2 ^ s - 1 ≤ Nat.card {x : E // f' x ≠ 0} := by
      rw [hpart]
      calc 2 ^ s - 1 = ∑ _u ∈ Unz, 1 := by simp [hUnz_card]
        _ ≤ ∑ u ∈ Unz, sw u := by
          refine Finset.sum_le_sum fun u hu => ?_
          obtain ⟨w, hw⟩ := hslice_ne u (Finset.mem_filter.mp hu).2
          have : Nonempty {w : W // f' (u.1 + w.1) ≠ 0} := ⟨⟨w, hw⟩⟩
          exact Nat.card_pos
    rw [hE_card] at hlt
    have : 2 ^ s * 2 ^ n ≤ 16 * 2 ^ s := by nlinarith
    omega
  set t := 2 ^ (n - 5) with ht_def
  have hW_32t : Nat.card W = 32 * t := by
    rw [hW_card, ht_def]
    have hadd : n = 5 + (n - 5) := by omega
    conv_lhs => rw [hadd]
    rw [pow_add]; rfl
  have hwt_lt : Nat.card {x : E // f' x ≠ 0} < 2 ^ s * t := by
    rw [hE_card] at hlt
    have h32 : 2 ^ n = 32 * t := hW_card ▸ hW_32t
    have hmul : 2 ^ s * (32 * t) = 32 * (2 ^ s * t) := by ring
    rw [h32, hmul] at hlt
    omega
  have hslice_lb : ∀ u : U, u ≠ 0 → t ≤ sw u := by
    intro u hu
    have h1 := (rm_first_gap (fun w : W => f' (u.1 + w.1)) 5 (hslice_deg u) (hslice_ne u hu)).1
    rw [hW_32t] at h1
    change 32 * t ≤ 32 * sw u at h1
    omega
  have hslice_gap : ∀ u : U, u ≠ 0 →
      (∃ (a_u : W) (K_u : Submodule (ZMod 2) W),
          Module.finrank (ZMod 2) K_u + 5 = n ∧
          ∀ w : W, f' (u.1 + w.1) ≠ 0 ↔ w - a_u ∈ K_u) ∨
      3 * t ≤ 2 * sw u := by
    intro u hu
    by_cases hsmall : 2 * sw u < 3 * t
    · left
      have hsmall' : 2 ^ (5 + 1) * sw u < 3 * Nat.card W := by rw [hW_32t]; omega
      exact (rm_first_gap (fun w : W => f' (u.1 + w.1)) 5 (hslice_deg u) (hslice_ne u hu)).2 hsmall'
    · right; omega
  have hslice_lt_2t : ∀ u : U, u ≠ 0 → sw u < 2 * t := by
    intro u hu
    have hu_mem : u ∈ Unz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
    have hrest : (2 ^ s - 2) * t ≤ ∑ v ∈ Unz.erase u, sw v := by
      have hcard_er : (Unz.erase u).card = 2 ^ s - 2 := by
        rw [Finset.card_erase_of_mem hu_mem, hUnz_card]; omega
      calc (2 ^ s - 2) * t = ∑ _v ∈ Unz.erase u, t := by
            rw [Finset.sum_const, smul_eq_mul, hcard_er]
        _ ≤ ∑ v ∈ Unz.erase u, sw v :=
          Finset.sum_le_sum fun v hv => hslice_lb v (Finset.mem_filter.mp
            (Finset.mem_of_mem_erase hv)).2
    have hadd_sum : sw u + ∑ v ∈ Unz.erase u, sw v = Nat.card {x : E // f' x ≠ 0} := by
      rw [hpart, Finset.add_sum_erase Unz sw hu_mem]
    have hsub2 : (2 ^ s - 2) * t + 2 * t = 2 ^ s * t := by
      have h2 : 2 ≤ 2 ^ s := by omega
      zify [h2]; ring
    omega
  have hat_most_one_nonmin : ∀ u₁ u₂ : U, u₁ ≠ 0 → u₂ ≠ 0 → u₁ ≠ u₂ →
      ¬ (3 * t ≤ 2 * sw u₁ ∧ 3 * t ≤ 2 * sw u₂) := by
    intro u₁ u₂ hu₁ hu₂ hne12 ⟨h1, h2⟩
    have hmem1 : u₁ ∈ Unz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₁⟩
    have hmem2 : u₂ ∈ Unz.erase u₁ := Finset.mem_erase.mpr ⟨hne12.symm,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₂⟩⟩
    have hsum : Nat.card {x : E // f' x ≠ 0} =
        sw u₁ + sw u₂ + ∑ v ∈ (Unz.erase u₁).erase u₂, sw v := by
      rw [hpart, ← Finset.add_sum_erase Unz sw hmem1,
        ← Finset.add_sum_erase (Unz.erase u₁) sw hmem2, add_assoc]
    have hcard_er : ((Unz.erase u₁).erase u₂).card = 2 ^ s - 3 := by
      rw [Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem hmem1, hUnz_card]; omega
    have hrest : (2 ^ s - 3) * t ≤ ∑ v ∈ (Unz.erase u₁).erase u₂, sw v := by
      calc (2 ^ s - 3) * t = ∑ _v ∈ (Unz.erase u₁).erase u₂, t := by
            rw [Finset.sum_const, smul_eq_mul, hcard_er]
        _ ≤ ∑ v ∈ (Unz.erase u₁).erase u₂, sw v :=
          Finset.sum_le_sum fun v hv => hslice_lb v (Finset.mem_filter.mp
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv))).2
    have hsub3 : 3 * t + 3 * t + 2 * ((2 ^ s - 3) * t) = 2 * (2 ^ s * t) := by
      have h3 : 3 ≤ 2 ^ s := by omega
      zify [h3]; ring
    omega
  exact ⟨hn_ge5, hslice_deg, hslice_gap, hslice_lt_2t, hat_most_one_nonmin⟩

private lemma rm_deg6_of_min_flat {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Finite E]
    (f' : E → ZMod 2) (hf'_deg : IsDegLe 6 f')
    (U W : Submodule (ZMod 2) E) (hUW' : IsCompl U W)
    (s : ℕ) (hs_ge2 : 2 ≤ s) (hWdim : Module.finrank (ZMod 2) W + s = Module.finrank (ZMod 2) E)
    (hf'_W0 : ∀ w ∈ W, f' w = 0)
    (hs_min : ∀ s' < s, ¬ ∃ (b : E) (W' : Submodule (ZMod 2) E),
      Module.finrank (ZMod 2) W' + s' = Module.finrank (ZMod 2) E ∧
      ∀ y ∈ W', f' (b + y) = 0)
    (hlt : 2 ^ 5 * Nat.card {x : E // f' x ≠ 0} < Nat.card E) :
    7 ∣ Nat.card {x : E // f' x ≠ 0} := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  let n := Module.finrank (ZMod 2) W
  let t := 2 ^ (n - 5)
  have hUdim : Module.finrank (ZMod 2) U = s := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
    rw [hUW'.codisjoint.eq_top, hUW'.disjoint.eq_bot, finrank_top, finrank_bot, add_zero] at hsum
    omega
  have hslice_ne : ∀ u : U, u ≠ 0 → ∃ w : W, f' (u.1 + w.1) ≠ 0 := by
    intro u hu
    by_contra hall0
    push Not at hall0
    have huW : u.1 ∉ W := fun hmem =>
      hu (Subtype.ext (Submodule.disjoint_def.mp hUW'.disjoint u.1 u.2 hmem))
    let W' : Submodule (ZMod 2) E := Submodule.span (ZMod 2) {u.1} ⊔ W
    have hW'dim : Module.finrank (ZMod 2) W' + (s - 1) = Module.finrank (ZMod 2) E := by
      rw [finrank_span_singleton_sup_of_not_mem W huW]; omega
    have hW'0 : ∀ x ∈ W', f' (0 + x) = 0 := by
      intro x hx
      rw [zero_add]
      rw [Submodule.mem_sup] at hx
      rcases hx with ⟨y, hy, w, hw, rfl⟩
      rw [Submodule.mem_span_singleton] at hy
      rcases hy with ⟨c, rfl⟩
      rcases zmod2_cases c with rfl | rfl
      · simpa using hf'_W0 w hw
      · simpa using hall0 ⟨w, hw⟩
    exact hs_min (s - 1) (by omega) ⟨0, W', hW'dim, hW'0⟩
  obtain ⟨hn_ge5, hslice_deg, hslice_gap, hslice_lt_2t, hat_most_one_nonmin⟩ :=
    rm_deg6_step_a f' hf'_deg U W hUW' hs_ge2 hWdim hf'_W0 hslice_ne hlt
  have hA_add : ∀ (u₁ u₂ : U) (v : Fin 5 → W),
      bDiffN v (fun w : W => f' ((u₁ + u₂).1 + w.1)) 0 =
        bDiffN v (fun w : W => f' (u₁.1 + w.1)) 0 +
          bDiffN v (fun w : W => f' (u₂.1 + w.1)) 0 := by
    intro u₁ u₂ v
    let g12 : W → ZMod 2 :=
      (fun w : W => f' ((u₁ + u₂).1 + w.1)) +
      (fun w : W => f' (u₁.1 + w.1)) +
      (fun w : W => f' (u₂.1 + w.1))
    have hdiff_deg : IsDegLe 4 g12 := by
      have hfun : g12 = fun w : W => bDiff u₁.1 (bDiff u₂.1 f') (W.subtype w + 0) := by
        funext w
        simp only [g12, bDiff, Pi.add_apply, Submodule.coe_add, Submodule.coe_subtype,
          add_zero, hf'_W0 w.1 w.2]
        rw [add_comm u₁.1 u₂.1, add_comm (u₂.1 + u₁.1) w.1, ← add_assoc,
          add_comm u₁.1 w.1, add_comm u₂.1 w.1, add_right_comm w.1 u₂.1 u₁.1]
      rw [hfun]
      exact (hf'_deg u₂.1 u₁.1).comp_affine W.subtype 0
    have hzero : bDiffN v g12 0 = 0 := isDegLe_iff_bDiffN_eq_zero.mp hdiff_deg v 0
    simp only [g12, bDiffN_add, Pi.add_apply] at hzero
    exact (zmod2_add_eq_zero_iff _ _).mp (by simpa [add_assoc] using hzero)
  have hsup_min : ∀ (u v : U), u ≠ 0 → v ≠ 0 → u ≠ v →
      ∀ (a_u a_v : W) (K_u K_v : Submodule (ZMod 2) W),
        Module.finrank (ZMod 2) K_u + 5 = n → Module.finrank (ZMod 2) K_v + 5 = n →
        (∀ w : W, f' (u.1 + w.1) ≠ 0 ↔ w - a_u ∈ K_u) →
        (∀ w : W, f' (v.1 + w.1) ≠ 0 ↔ w - a_v ∈ K_v) →
        K_u ⊔ K_v = ⊤ := by
    intro u v hu hv huv a_u a_v K_u K_v hKu hKv hsu hsv
    by_contra hne_top
    obtain ⟨ℓ, hℓ_ne, hle_ker⟩ := exists_linearMap_ne_zero_of_ne_top hne_top
    have huv_ne : u + v ≠ 0 := by
      intro h0
      exact huv ((add_eq_zero_iff_eq_neg.mp h0).trans (neg_eq_self_zmod2 v))
    have hku := rm_deg6_kill_of_le_ker hKu hsu hℓ_ne (le_sup_left.trans hle_ker)
    have hkv := rm_deg6_kill_of_le_ker hKv hsv hℓ_ne (le_sup_right.trans hle_ker)
    have hkuv : ∀ z : Fin 5 → LinearMap.ker ℓ,
        bDiffN (Subtype.val ∘ z) (fun w : W => f' ((u + v).1 + w.1)) 0 = 0 := by
      intro z; rw [hA_add, hku z, hkv z, add_zero]
    obtain ⟨cu, hcu⟩ := rm_deg6_step_c (hslice_deg u) hn_ge5 (hslice_lt_2t u hu) ℓ hℓ_ne hku
    obtain ⟨cv, hcv⟩ := rm_deg6_step_c (hslice_deg v) hn_ge5 (hslice_lt_2t v hv) ℓ hℓ_ne hkv
    obtain ⟨cuv, hcuv⟩ := rm_deg6_step_c (hslice_deg (u + v)) hn_ge5
      (hslice_lt_2t (u + v) huv_ne) ℓ hℓ_ne hkuv
    exact hs_min (s - 1) (by omega)
      (rm_deg6_step_d_disjoint_flat hUW' hs_ge2 hWdim (by omega) hf'_W0
        hu hv huv ℓ hℓ_ne cu cv cuv hcu hcv hcuv)
  let bad := Finset.univ.filter fun u : U =>
    u ≠ 0 ∧ 3 * t ≤ 2 * Nat.card {w : W // f' (u.1 + w.1) ≠ 0}
  have hbad_le1 : bad.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro u₁ hu₁ u₂ hu₂
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    by_contra hne12
    exact hat_most_one_nonmin u₁ u₂ hu₁.1 hu₂.1 hne12 ⟨hu₁.2, hu₂.2⟩
  have hmin_of_not_bad : ∀ u : U, u ≠ 0 → u ∉ bad →
      ∃ (a_u : W) (K_u : Submodule (ZMod 2) W), Module.finrank (ZMod 2) K_u + 5 = n ∧
        ∀ w : W, f' (u.1 + w.1) ≠ 0 ↔ w - a_u ∈ K_u := by
    intro u hu hnb
    rcases hslice_gap u hu with hmin | hbig
    · exact hmin
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hbig⟩) hnb
  have hs_eq2 : s = 2 := by
    by_contra hs_ne2
    have hs_ge3 : 3 ≤ s := by omega
    have hU8 : 8 ≤ Fintype.card U := by
      have htot : Fintype.card U = 2 ^ s := by
        rw [← Nat.card_eq_fintype_card, natCard_eq_two_pow_finrank, hUdim]
      rw [htot]
      calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs_ge3
    obtain ⟨u, v, hu0, hv0, huv, huv0, hu_nb, hv_nb, huv_nb⟩ :=
      rm_deg6_pick_three_avoiding_bad bad hU8 hbad_le1
    obtain ⟨a_u, K_u, hKu, hsu⟩ := hmin_of_not_bad u hu0 hu_nb
    obtain ⟨a_v, K_v, hKv, hsv⟩ := hmin_of_not_bad v hv0 hv_nb
    obtain ⟨a_uv, K_uv, hKuv, hsuv⟩ := hmin_of_not_bad (u + v) huv0 huv_nb
    have hsup : K_u ⊔ K_v = ⊤ := hsup_min u v hu0 hv0 huv a_u a_v K_u K_v hKu hKv hsu hsv
    have hle_u : K_uv ≤ K_u :=
      min_slice_sub_of_linear_sum hKu hKv hKuv hsup hsu hsv hsuv (hA_add u v)
    have hle_v : K_uv ≤ K_v :=
      min_slice_sub_of_linear_sum hKv hKu hKuv (sup_comm K_u K_v ▸ hsup) hsv hsu hsuv
        (fun z => by rw [hA_add u v z, add_comm])
    have hinf_dim := Submodule.finrank_sup_add_finrank_inf_eq K_u K_v
    rw [hsup, finrank_top] at hinf_dim
    have hmono := Submodule.finrank_mono (le_inf hle_u hle_v)
    omega
  let Unz : Finset U := Finset.univ.filter fun u : U => u ≠ 0
  have hUnz3 : Unz.card = 3 := by
    have htot : Fintype.card U = 4 := by
      rw [← Nat.card_eq_fintype_card, natCard_eq_two_pow_finrank, hUdim, hs_eq2]; rfl
    have hfilt : Unz = Finset.univ.erase (0 : U) := by ext u; simp [Unz, Finset.mem_erase]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, htot]
  have hgood_ge2 : 2 ≤ (Unz \ bad).card := by
    have hsub : bad ⊆ Unz := fun u hu =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    omega
  obtain ⟨u, hu_g, v, hv_g, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (Unz \ bad).card)
  simp only [Finset.mem_sdiff, Unz, Finset.mem_filter, Finset.mem_univ, true_and] at hu_g hv_g
  obtain ⟨hu0, hu_nb⟩ := hu_g
  obtain ⟨hv0, hv_nb⟩ := hv_g
  obtain ⟨a_u, K_u, hKu, hsu⟩ := hmin_of_not_bad u hu0 hu_nb
  obtain ⟨a_v, K_v, hKv, hsv⟩ := hmin_of_not_bad v hv0 hv_nb
  have hsup : K_u ⊔ K_v = ⊤ := hsup_min u v hu0 hv0 huv a_u a_v K_u K_v hKu hKv hsu hsv
  have hinf_dim : Module.finrank (ZMod 2) ↥(K_u ⊓ K_v) + 10 = n := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq K_u K_v
    rw [hsup, finrank_top] at h; omega
  have huv0 : u + v ≠ 0 := by
    intro h0
    exact huv ((add_eq_zero_iff_eq_neg.mp h0).trans (neg_eq_self_zmod2 v))
  have hne1 : u ≠ u + v := by intro h; exact hv0 (by simpa using h.symm)
  have hne2 : v ≠ u + v := by intro h; exact hu0 (by simpa [add_comm] using h.symm)
  have hUnz_eq : Unz = {u, v, u + v} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv0⟩
    · rw [Finset.card_insert_of_notMem (by simp [huv, hne1]),
        Finset.card_insert_of_notMem (by simp [hne2]), Finset.card_singleton, hUnz3]
  have hflat_card : ∀ (u' : U) (a' : W) (K' : Submodule (ZMod 2) W),
      Module.finrank (ZMod 2) K' + 5 = n →
      (∀ w : W, f' (u'.1 + w.1) ≠ 0 ↔ w - a' ∈ K') →
      Nat.card {w : W // f' (u'.1 + w.1) ≠ 0} = 32 * 2 ^ (n - 10) := by
    intro u' a' K' hK' hsupp
    have heq : Nat.card {w : W // f' (u'.1 + w.1) ≠ 0} = Nat.card K' :=
      Nat.card_congr
        { toFun := fun w => ⟨w.1 - a', (hsupp w.1).mp w.2⟩
          invFun := fun k => ⟨k.1 + a', (hsupp _).mpr (by simp [k.2])⟩
          left_inv := fun w => Subtype.ext (by simp)
          right_inv := fun k => Subtype.ext (by simp) }
    rw [heq, natCard_eq_two_pow_finrank]
    have hadd : Module.finrank (ZMod 2) K' = 5 + (n - 10) := by omega
    rw [hadd, pow_add]; rfl
  have hwt_u := hflat_card u a_u K_u hKu hsu
  have hwt_v := hflat_card v a_v K_v hKv hsv
  have hwt_uv : Nat.card {w : W // f' ((u + v).1 + w.1) ≠ 0} = 62 * 2 ^ (n - 10) :=
    rm_deg6_step_f (hslice_deg (u + v)) hKu hKv hsu hsv hsup (hA_add u v)
      (hslice_lt_2t (u + v) huv0)
  have hpart := card_support_compl_sum U W hUW' f' hf'_W0
  have htot_wt : Nat.card {x : E // f' x ≠ 0} = 7 * (18 * 2 ^ (n - 10)) := by
    rw [hpart]
    change ∑ x ∈ Unz, Nat.card {w : W // f' (x.1 + w.1) ≠ 0} = 7 * (18 * 2 ^ (n - 10))
    rw [hUnz_eq, Finset.sum_insert (by simp [huv, hne1]),
      Finset.sum_insert (by simp [hne2]), Finset.sum_singleton, hwt_u, hwt_v, hwt_uv]
    ring
  exact ⟨18 * 2 ^ (n - 10), htot_wt⟩

theorem rm_deg6_spanning_dvd_seven {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Finite E]
    (f : E → ZMod 2) (hf : IsDegLe 6 f) (hne : ∃ x, f x ≠ 0)
    (hspan : ∀ (ℓ : E →ₗ[ZMod 2] ZMod 2) (c : ZMod 2), ℓ ≠ 0 → ∃ x, f x ≠ 0 ∧ ℓ x ≠ c)
    (hlt : 2 ^ 5 * Nat.card {x : E // f x ≠ 0} < Nat.card E) :
    7 ∣ Nat.card {x : E // f x ≠ 0} := by
  classical
  have hx₀_ex : ∃ x₀ : E, f x₀ = 0 := by
    by_contra hall
    push Not at hall
    have hwt : Nat.card {x : E // f x ≠ 0} = Nat.card E :=
      Nat.card_congr (Equiv.subtypeUnivEquiv hall)
    rw [hwt] at hlt
    have hpos : 0 < Nat.card E := by
      rw [natCard_eq_two_pow_finrank]; exact Nat.two_pow_pos _
    omega
  obtain ⟨x₀, hx₀⟩ := hx₀_ex
  have hex : ∃ s : ℕ, ∃ (a : E) (W : Submodule (ZMod 2) E),
      Module.finrank (ZMod 2) W + s = Module.finrank (ZMod 2) E ∧
      ∀ w ∈ W, f (a + w) = 0 :=
    ⟨Module.finrank (ZMod 2) E, x₀, ⊥, by simp, fun w hw => by
      rw [Submodule.mem_bot (R := ZMod 2)] at hw
      rw [hw, add_zero]; exact hx₀⟩
  set s := Nat.find hex with hs_def
  have hs_spec := Nat.find_spec hex
  rw [← hs_def] at hs_spec
  have hs_min : ∀ s' < s, ¬ ∃ (a : E) (W : Submodule (ZMod 2) E),
      Module.finrank (ZMod 2) W + s' = Module.finrank (ZMod 2) E ∧
      ∀ w ∈ W, f (a + w) = 0 := fun s' hs' => Nat.find_min hex hs'
  obtain ⟨a, W, hWdim, hW0⟩ := hs_spec
  have hs_ge2 : 2 ≤ s := by
    by_contra hs_lt
    have hcases : s = 0 ∨ s = 1 := by omega
    rcases hcases with hs0 | hs1
    · rw [hs0, add_zero] at hWdim
      have hWtop : W = ⊤ := Submodule.eq_top_of_finrank_eq hWdim
      obtain ⟨x₁, hx₁⟩ := hne
      have : f x₁ = 0 := by
        have := hW0 (x₁ - a) (hWtop ▸ Submodule.mem_top)
        simpa [add_sub_cancel] using this
      exact hx₁ this
    · have hWne : W ≠ ⊤ := by
        intro htop; rw [htop, finrank_top] at hWdim; omega
      obtain ⟨ℓ, hℓ_ne, hWker⟩ := exists_linearMap_ne_zero_of_ne_top hWne
      have hW_eq_ker : W = LinearMap.ker ℓ := by
        have hker := (finrank_ker_of_linearMap_ne_zero hℓ_ne).2
        exact Submodule.eq_of_le_of_finrank_eq hWker (by omega)
      obtain ⟨x, hfx, hℓx⟩ := hspan ℓ (1 + ℓ a) hℓ_ne
      have hx_ker : x - a ∈ LinearMap.ker ℓ := by
        rw [LinearMap.mem_ker, map_sub, sub_eq_add_zmod2]
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        rcases zmod2_cases (ℓ x) with hx0 | hx1 <;> rcases zmod2_cases (ℓ a) with ha0 | ha1
        all_goals simp_all
      have hxW : x - a ∈ W := hW_eq_ker.symm ▸ hx_ker
      have : f x = 0 := by
        have := hW0 (x - a) hxW
        simpa [add_sub_cancel] using this
      exact hfx this
  obtain ⟨U, hUW⟩ := Submodule.exists_isCompl W
  let f' : E → ZMod 2 := fun x => f (x + a)
  have hwt_eq : Nat.card {x : E // f' x ≠ 0} = Nat.card {x : E // f x ≠ 0} :=
    card_support_shift f a
  rw [← hwt_eq] at hlt ⊢
  exact rm_deg6_of_min_flat f' (hf.comp_affine LinearMap.id a) U W hUW.symm s hs_ge2 hWdim
    (fun w hw => by simpa [f', add_comm] using hW0 w hw)
    (fun s' hs' ⟨b, W', hdim', h0'⟩ => hs_min s' hs' ⟨a + b, W', hdim', fun y hy => by
      have : a + b + y = (b + y) + a := by abel
      rw [this]; exact h0' y hy⟩)
    hlt

/-! ### 7. Lemma P2.5 (`cubic_bound_p2`, Theorem N16) -/

private lemma card_dvd_seven_of_free_order_seven {α : Type*} [Finite α]
    (T : α → α) (h7 : T^[7] = id)
    (hfree : ∀ k ∈ Finset.Ico 1 7, ∀ x : α, T^[k] x ≠ x) :
    7 ∣ Nat.card α := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hiter7 : ∀ (n : ℕ) (x : α), T^[n] x = T^[n % 7] x := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x
      by_cases hlt : n < 7
      · rw [Nat.mod_eq_of_lt hlt]
      · have hge : 7 ≤ n := by omega
        have h1 : T^[n] x = T^[n - 7] (T^[7] x) := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hge]
        rw [h1, h7, id_eq, ih (n - 7) (by omega) x]
        congr 1
        omega
  let orb : α → Finset α := fun x => Finset.univ.image fun k : Fin 7 => T^[k.val] x
  have hmem_self : ∀ x : α, x ∈ orb x := fun x =>
    Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  have hcard7 : ∀ x : α, (orb x).card = 7 := by
    intro x
    rw [Finset.card_image_of_injective]
    · simp
    · have hlt_abs : ∀ a b : Fin 7, a.val < b.val → T^[a.val] x = T^[b.val] x → False := by
        intro a b hab heq
        have hfix : T^[b.val - a.val] x = x := by
          have h1 := congrArg (T^[7 - a.val]) heq
          rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at h1
          have hL : 7 - a.val + a.val = 7 := by omega
          have hR : (7 - a.val + b.val) % 7 = b.val - a.val := by omega
          rw [hL, h7, id_eq, hiter7, hR] at h1
          exact h1.symm
        exact hfree (b.val - a.val) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) x hfix
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hlt_abs i j hlt hij
      · exact hlt_abs j i hgt hij.symm
  have horb_eq : ∀ x y : α, ∀ z ∈ orb x, z ∈ orb y → orb x = orb y := by
    intro x y z hzx hzy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzx
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hzy
    have hx_eq : x = T^[(7 - i.val + j.val) % 7] y := by
      have h1 := congrArg (T^[7 - i.val]) hj
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at h1
      have hL : 7 - i.val + i.val = 7 := by omega
      rw [hL, h7, id_eq, hiter7] at h1
      exact h1.symm
    have hsub : ∀ a b : α, (∃ k : Fin 7, a = T^[k.val] b) → orb a ⊆ orb b := by
      rintro a b ⟨k, rfl⟩ w hw
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hw
      refine Finset.mem_image.mpr ⟨⟨(r.val + k.val) % 7, Nat.mod_lt _ (by decide)⟩,
        Finset.mem_univ _, ?_⟩
      rw [← Function.iterate_add_apply, hiter7 (r.val + k.val) b]
    have hy_eq : y = T^[(7 - j.val + i.val) % 7] x := by
      have h1 := congrArg (T^[7 - j.val]) hj.symm
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at h1
      have hL : 7 - j.val + j.val = 7 := by omega
      rw [hL, h7, id_eq, hiter7] at h1
      exact h1.symm
    exact Finset.Subset.antisymm
      (hsub x y ⟨⟨(7 - i.val + j.val) % 7, Nat.mod_lt _ (by decide)⟩, hx_eq⟩)
      (hsub y x ⟨⟨(7 - j.val + i.val) % 7, Nat.mod_lt _ (by decide)⟩, hy_eq⟩)
  let O : Finset (Finset α) := Finset.univ.image orb
  have huniv : (Finset.univ : Finset α) = O.biUnion id := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_biUnion, id_eq, true_iff]
    exact ⟨orb x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, hmem_self x⟩
  have hdisj : Set.PairwiseDisjoint (O : Set (Finset α)) id := by
    intro s hs t ht hst
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ht
    change Disjoint (orb x) (orb y)
    rw [Finset.disjoint_left]
    intro z hzx hzy
    exact hst (horb_eq x y z hzx hzy)
  have hcard : Nat.card α = O.card * 7 := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, huniv, Finset.card_biUnion hdisj]
    calc
      ∑ s ∈ O, s.card = ∑ _s ∈ O, 7 := by
        refine Finset.sum_congr rfl fun s hs => ?_
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hs
        exact hcard7 x
      _ = O.card * 7 := by simp
  exact ⟨O.card, by omega⟩

private lemma h3CubicP_trace_isDegLe_three {m : ℕ}
    (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) (d : Fin m → Fin m → Fin m → ZMod 2) :
    IsDegLe 3 (fun Z : Fin 3 → Fin m → ZMod 2 => (M * h3CubicP d Z).trace) := by
  let coord : Fin 3 → Fin m → ((Fin 3 → Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2) :=
    fun α i =>
      { toFun := fun Z => Z α i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hexpand : (fun Z : Fin 3 → Fin m → ZMod 2 => (M * h3CubicP d Z).trace) =
      fun Z => ∑ α : Fin 3, ∑ γ : Fin 3, ∑ r : Fin m, ∑ l : Fin m, ∑ s : Fin m,
        (M α γ * d r l s) * (coord (γ + 1) r Z * coord (γ + 2) l Z * coord α s Z) := by
    funext Z
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, h3CubicP, Matrix.of_apply,
      h3Phi, Finset.mul_sum, coord, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun γ _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun s _ => by ring
  rw [hexpand]
  refine IsDegLe.sum Finset.univ fun α _ => IsDegLe.sum Finset.univ fun γ _ =>
    IsDegLe.sum Finset.univ fun r _ => IsDegLe.sum Finset.univ fun l _ =>
      IsDegLe.sum Finset.univ fun s _ => ?_
  have h1 : IsDegLe 1 (fun Z => coord (γ + 1) r Z) := IsDegLe.linear (coord (γ + 1) r)
  have h2 : IsDegLe 1 (fun Z => coord (γ + 2) l Z) := IsDegLe.linear (coord (γ + 2) l)
  have h3 : IsDegLe 1 (fun Z => coord α s Z) := IsDegLe.linear (coord α s)
  exact ((h1.mul h2).mul h3).smul_const (M α γ * d r l s)

theorem cubic_bound_p2 {m : ℕ} (M₁ M₂ : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (htr1 : M₁.trace = 0) (htr2 : M₂.trace = 0)
    (hno : ∀ s t : ZMod 2, ¬(s = 0 ∧ t = 0) →
      ∀ v : Fin 3 → ZMod 2, v ≠ 0 → ∀ μ : ZMod 2, (s • M₁ + t • M₂) *ᵥ v ≠ μ • v)
    (d : Fin m → Fin m → Fin m → ZMod 2)
    (halt : ∀ r l s, d l r s = -d r l s) (hdiag : ∀ r s, d r r s = 0) :
    Nat.card (Fin 3 → Fin m → ZMod 2) ≤ 2 ^ 5 *
      Nat.card {Z : Fin 3 → Fin m → ZMod 2 //
        (M₁ * h3CubicP d Z).trace = 0 ∧ (M₂ * h3CubicP d Z).trace = 0} := by
  let E := Fin 3 → Fin m → ZMod 2
  obtain ⟨g, hg1, hg2⟩ := p2_elliptic_pair_normal_form M₁ M₂ htr1 htr2 hno
  -- Step 1: Conjugate (M₁, M₂) to (C₀, C₀²) via h3CubicP_mul_left
  have hdet_gt : g.1.transpose.det = 1 := by
    rw [Matrix.det_transpose]
    exact (zmod2_ne_zero_iff _).mp (Matrix.GeneralLinearGroup.det_ne_zero g)
  have hadj_eq : g.1.transpose.adjugate.transpose = g⁻¹.1 := by
    have h1 : g.1.transpose.adjugate * g.1.transpose = 1 := by
      rw [Matrix.adjugate_mul, hdet_gt, one_smul]
    have h2 : g.1 * g.1.transpose.adjugate.transpose = 1 := by
      simpa [Matrix.transpose_mul] using congrArg Matrix.transpose h1
    have h3 : g⁻¹.1 * (g.1 * g.1.transpose.adjugate.transpose) = g⁻¹.1 * 1 :=
      congrArg (g⁻¹.1 * ·) h2
    have hinv : g⁻¹.1 * g.1 = 1 := by simp
    rw [← mul_assoc, hinv, one_mul, mul_one] at h3
    exact h3
  have hact_P : ∀ Z : E,
      h3CubicP d (fun α i => ∑ β, g.1.transpose α β * Z β i) =
        g⁻¹.1 * h3CubicP d Z * g.1 := by
    intro Z
    rw [h3CubicP_mul_left d halt hdiag g.1.transpose Z, hadj_eq, Matrix.transpose_transpose]
  have htrace_conj : ∀ (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) (Z : E),
      (M * h3CubicP d (fun α i => ∑ β, g.1.transpose α β * Z β i)).trace =
        (g.1 * M * g⁻¹.1 * h3CubicP d Z).trace := by
    intro M Z
    rw [hact_P Z]
    calc
      (M * (g⁻¹.1 * h3CubicP d Z * g.1)).trace
          = (g.1 * (M * (g⁻¹.1 * h3CubicP d Z))).trace := by
        rw [← mul_assoc, Matrix.trace_mul_comm]
      _ = (g.1 * M * g⁻¹.1 * h3CubicP d Z).trace := by simp [mul_assoc]
  let mulG : E ≃ E :=
    { toFun := fun Z α i => ∑ β, g.1.transpose α β * Z β i
      invFun := fun Z α i => ∑ β, g⁻¹.1.transpose α β * Z β i
      left_inv := fun Z => by
        funext α i
        have hinv : g⁻¹.1.transpose * g.1.transpose = 1 := by
          rw [← Matrix.transpose_mul]; simp
        simp_rw [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        have h1 : ∀ β : Fin 3,
            (∑ γ : Fin 3, g⁻¹.1.transpose α γ * g.1.transpose γ β * Z β i) =
              (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) α β * Z β i := fun β => by
          rw [← Finset.sum_mul]
          congr 1
          exact congrFun (congrFun hinv α) β
        simp_rw [h1, Matrix.one_apply]
        simp
      right_inv := fun Z => by
        funext α i
        have hinv : g.1.transpose * g⁻¹.1.transpose = 1 := by
          rw [← Matrix.transpose_mul]; simp
        simp_rw [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        have h1 : ∀ β : Fin 3,
            (∑ γ : Fin 3, g.1.transpose α γ * g⁻¹.1.transpose γ β * Z β i) =
              (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) α β * Z β i := fun β => by
          rw [← Finset.sum_mul]
          congr 1
          exact congrFun (congrFun hinv α) β
        simp_rw [h1, Matrix.one_apply]
        simp }
  have hcond_iff : ∀ Z : E,
      ((M₁ * h3CubicP d (mulG Z)).trace = 0 ∧ (M₂ * h3CubicP d (mulG Z)).trace = 0) ↔
        ((C₀ * h3CubicP d Z).trace = 0 ∧ (C₀ ^ 2 * h3CubicP d Z).trace = 0) := by
    intro Z
    change (M₁ * h3CubicP d (fun α i => ∑ β, g.1.transpose α β * Z β i)).trace = 0 ∧
      (M₂ * h3CubicP d (fun α i => ∑ β, g.1.transpose α β * Z β i)).trace = 0 ↔ _
    rw [htrace_conj M₁ Z, htrace_conj M₂ Z, hg1]
    rcases hg2 with h2 | h2
    · rw [h2]
    · rw [h2, Matrix.add_mul, Matrix.trace_add]
      constructor
      · rintro ⟨h1, h12⟩; rw [h1, zero_add] at h12; exact ⟨h1, h12⟩
      · rintro ⟨h1, h2'⟩; rw [h1, h2', add_zero]; exact ⟨rfl, rfl⟩
  let f : (Fin 3 → Fin m → ZMod 2) → ZMod 2 := fun Z =>
    (1 + (C₀ * h3CubicP d Z).trace) * (1 + (C₀ ^ 2 * h3CubicP d Z).trace)
  have hf_iff : ∀ Z : Fin 3 → Fin m → ZMod 2,
      f Z ≠ 0 ↔ (C₀ * h3CubicP d Z).trace = 0 ∧ (C₀ ^ 2 * h3CubicP d Z).trace = 0 := by
    intro Z
    simp only [f, mul_ne_zero_iff, zmod2_add_one_ne_zero_iff]
  have hcard_S : Nat.card {Z : Fin 3 → Fin m → ZMod 2 //
      (M₁ * h3CubicP d Z).trace = 0 ∧ (M₂ * h3CubicP d Z).trace = 0} =
      Nat.card {Z : Fin 3 → Fin m → ZMod 2 // f Z ≠ 0} := by
    refine Nat.card_congr
      { toFun := fun Z => ⟨mulG.symm Z.1, (hf_iff _).mpr ((hcond_iff _).mp (by
          simpa [mulG.apply_symm_apply] using Z.2))⟩
        invFun := fun Z => ⟨mulG Z.1, (hcond_iff Z.1).mpr ((hf_iff Z.1).mp Z.2)⟩
        left_inv := fun Z => Subtype.ext (mulG.apply_symm_apply Z.1)
        right_inv := fun Z => Subtype.ext (mulG.symm_apply_apply Z.1) }
  rw [hcard_S]
  -- Step 2: Properties of f (degree ≤ 6, 0 ∈ S, spanning support)
  have hf_deg : IsDegLe 6 f :=
    ((IsDegLe.const 3 1).add (h3CubicP_trace_isDegLe_three C₀ d)).mul
      ((IsDegLe.const 3 1).add (h3CubicP_trace_isDegLe_three (C₀ ^ 2) d))
  have hP0 : h3CubicP d (0 : Fin 3 → Fin m → ZMod 2) = 0 := by
    ext α γ
    simp [h3CubicP, h3Phi]
  have hf0 : f 0 ≠ 0 := by
    rw [hf_iff, hP0, mul_zero, mul_zero, Matrix.trace_zero]; exact ⟨rfl, rfl⟩
  have hP_basis : ∀ (α₀ : Fin 3) (j₀ : Fin m),
      h3CubicP d (fun α j => if α = α₀ ∧ j = j₀ then (1 : ZMod 2) else 0) = 0 := by
    intro α₀ j₀
    ext α γ
    simp only [h3CubicP, Matrix.of_apply, Matrix.zero_apply, h3Phi]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun l _ =>
      Finset.sum_eq_zero fun s _ => ?_
    have hne : ¬ (α + 1 = α₀ ∧ α + 2 = α₀) := by
      rintro ⟨h1, h2⟩
      have : (1 : Fin 3) = 2 := by
        have := h1.trans h2.symm
        exact add_left_cancel this
      exact absurd this (by decide)
    by_cases h1 : α + 1 = α₀
    · have h2 : α + 2 ≠ α₀ := fun h => hne ⟨h1, h⟩
      simp [h2]
    · simp [h1]
  have hf_span : ∀ (ℓ : (Fin 3 → Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2) (c : ZMod 2), ℓ ≠ 0 →
      ∃ Z : Fin 3 → Fin m → ZMod 2, f Z ≠ 0 ∧ ℓ Z ≠ c := by
    intro ℓ c hℓ
    rcases zmod2_cases c with rfl | rfl
    · by_contra hno_e
      push Not at hno_e
      apply hℓ
      apply LinearMap.ext
      intro Z
      have hdecomp : Z = ∑ α : Fin 3, ∑ j : Fin m,
          Z α j • (fun β k => if β = α ∧ k = j then (1 : ZMod 2) else 0) := by
        funext β k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single β]
        · rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; simp [hjk.symm]
          · intro h; exact absurd (Finset.mem_univ k) h
        · intro α _ hαβ
          exact Finset.sum_eq_zero fun j _ => by simp [hαβ.symm]
        · intro h; exact absurd (Finset.mem_univ β) h
      rw [hdecomp, map_sum]
      refine Finset.sum_eq_zero fun α _ => ?_
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul]
      have hf_e : f (fun β k => if β = α ∧ k = j then (1 : ZMod 2) else 0) ≠ 0 := by
        rw [hf_iff, hP_basis α j, mul_zero, mul_zero, Matrix.trace_zero]; exact ⟨rfl, rfl⟩
      rw [hno_e _ hf_e, smul_zero]
    · exact ⟨0, hf0, by simp⟩
  -- Step 3: Free order-7 action of C₀ᵀ on S \ {0} forces ¬(7 ∣ |S|)
  let T : (Fin 3 → Fin m → ZMod 2) → (Fin 3 → Fin m → ZMod 2) :=
    fun Z α i => ∑ β, C₀.transpose α β * Z β i
  have hT_iter : ∀ (k : ℕ) (Z : Fin 3 → Fin m → ZMod 2) (α : Fin 3) (i : Fin m),
      T^[k] Z α i = ∑ β, (C₀.transpose ^ k) α β * Z β i := by
    intro k
    induction k with
    | zero =>
      intro Z α i
      simp [Matrix.one_apply]
    | succ k ih =>
      intro Z α i
      rw [Function.iterate_succ_apply', pow_succ']
      simp only [T, ih, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => by ring
  have hC0T_adj : C₀ * C₀.transpose.adjugate.transpose = 1 := by decide
  have hT_pres : ∀ Z : Fin 3 → Fin m → ZMod 2, f (T Z) = f Z := by
    intro Z
    have hP : h3CubicP d (T Z) = C₀.transpose.adjugate.transpose * h3CubicP d Z * C₀ := by
      simpa [T] using h3CubicP_mul_left d halt hdiag C₀.transpose Z
    have htrC1 : (C₀ * h3CubicP d (T Z)).trace = (C₀ * h3CubicP d Z).trace := by
      rw [hP, ← mul_assoc, ← mul_assoc, hC0T_adj, one_mul, Matrix.trace_mul_comm]
    have htrC2 : (C₀ ^ 2 * h3CubicP d (T Z)).trace = (C₀ ^ 2 * h3CubicP d Z).trace := by
      rw [hP, sq, mul_assoc C₀ C₀, ← mul_assoc C₀ (C₀.transpose.adjugate.transpose * h3CubicP d Z),
        ← mul_assoc C₀ C₀.transpose.adjugate.transpose, hC0T_adj, one_mul, ← mul_assoc,
        Matrix.trace_mul_comm (C₀ * h3CubicP d Z) C₀, ← mul_assoc]
    simp only [f, htrC1, htrC2]
  have hT7 : T^[7] = id := by
    funext Z α i
    rw [hT_iter 7 Z α i, C0T_order_seven.1]
    simp [Matrix.one_apply]
  have hT_ne0 : ∀ Z : Fin 3 → Fin m → ZMod 2, Z ≠ 0 → T Z ≠ 0 := by
    intro Z hZ hTZ
    apply hZ
    have h1 : T^[7] Z = Z := congrFun hT7 Z
    have h2 : T^[7] Z = 0 := by
      have : T^[7] Z = T^[6] (T Z) := rfl
      rw [this, hTZ]
      funext α i
      rw [hT_iter 6 0 α i]
      exact Finset.sum_eq_zero fun β _ => by simp only [Pi.zero_apply, mul_zero]
    exact h1.symm.trans h2
  let Snz := {Z : Fin 3 → Fin m → ZMod 2 // f Z ≠ 0 ∧ Z ≠ 0}
  let Tnz : Snz → Snz := fun Z => ⟨T Z.1, (hT_pres Z.1).symm ▸ Z.2.1, hT_ne0 Z.1 Z.2.2⟩
  have hTnz_iter : ∀ (k : ℕ) (Z : Snz), (Tnz^[k] Z).1 = T^[k] Z.1 := by
    intro k
    induction k with
    | zero => intro Z; rfl
    | succ k ih =>
      intro Z
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg T (ih Z)
  have hTnz7 : Tnz^[7] = id := by
    funext Z
    apply Subtype.ext
    rw [hTnz_iter 7 Z, hT7, id_eq]; rfl
  have hTnz_free : ∀ k ∈ Finset.Ico 1 7, ∀ Z : Snz, Tnz^[k] Z ≠ Z := by
    intro k hk Z hfix
    have hfix1 : T^[k] Z.1 = Z.1 := by
      rw [← hTnz_iter k Z]; exact congrArg Subtype.val hfix
    apply Z.2.2
    funext α i
    have hcol : (C₀.transpose ^ k) *ᵥ (fun β => Z.1 β i) = fun β => Z.1 β i := by
      funext β
      have := congrFun (congrFun hfix1 β) i
      rw [hT_iter k Z.1 β i] at this
      exact this
    by_contra hnz
    have hcol_ne : (fun β => Z.1 β i) ≠ 0 := fun h0 => hnz (congrFun h0 α)
    exact C0T_order_seven.2 k hk (fun β => Z.1 β i) hcol_ne hcol
  have hdvd7 : 7 ∣ Nat.card Snz := card_dvd_seven_of_free_order_seven Tnz hTnz7 hTnz_free
  have hS_succ : Nat.card {Z : E // f Z ≠ 0} = Nat.card Snz + 1 := by
    classical
    let eS : {Z : E // f Z ≠ 0} ≃ Snz ⊕ Unit :=
      { toFun := fun Z => if h0 : Z.1 = 0 then Sum.inr () else Sum.inl ⟨Z.1, Z.2, h0⟩
        invFun := fun s => match s with
          | Sum.inl Z => ⟨Z.1, Z.2.1⟩
          | Sum.inr () => ⟨0, hf0⟩
        left_inv := fun Z => by
          dsimp
          split_ifs with h0
          · exact Subtype.ext h0.symm
          · rfl
        right_inv := fun s => by
          rcases s with Z | ⟨⟩
          · simp [Z.2.2]
          · simp }
    have hunit : Nat.card Unit = 1 := Nat.card_unique
    rw [Nat.card_congr eS, Nat.card_sum, hunit]
  have hnot_dvd7 : ¬ (7 ∣ Nat.card {Z : E // f Z ≠ 0}) := by
    rw [hS_succ]
    rcases hdvd7 with ⟨q, hq⟩
    rw [hq]; omega
  -- Step 4: Conclude by contrapositive of rm_deg6_spanning_dvd_seven
  by_contra hlt
  push Not at hlt
  exact hnot_dvd7 (rm_deg6_spanning_dvd_seven f hf_deg ⟨0, hf0⟩ hf_span hlt)

end AmitClass3Rank2
