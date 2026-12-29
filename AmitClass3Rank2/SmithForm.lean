/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.Multilinear
public import AmitClass3Rank2.WordReduction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Finsupp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Jacobi identity, commutator power laws, and alternating Smith form

This module finishes the group-theoretic normal form for class-at-most-three words:
1. `tripleOf_jacobi`: the Hall-Witt / Jacobi identity `[[x, y], z] * [[y, z], x] * [[z, x], y] = 1`
   when the third lower central layer is central.
2. `pairOf_zpow_left` and `pairOf_zpow_right`: exact power expansions `[x ^ k, y]` and `[x, y ^ k]`
   with binomial triple commutator corrections `choose2 k = k * (k - 1) / 2`.
3. `WordForm`: a collected class-three word `x ^ n * ∏ [x, y_i] ^ b_i * ∏_{i < j} [y_i, y_j] ^ e_ij * T`.
4. `exists_smith_wordForm`: elementary tuple bijections (permutations, inversions, transvections)
   bring any `WordForm` into alternating Smith normal form with `0 < e_0 ∣ e_1 ∣ ... ∣ e_{q-1}`
   and zero `x`-row coefficient on the second letter of every pair, preserving `n` and the
   identity-fibre cardinality.
-/

public section

namespace AmitClass3Rank2

open scoped commutatorElement

/-! ### Exact Hall-Witt identity and class-three Jacobi -/

/-- Exact Hall-Witt identity in any group for `⁅a, b⁆ = a * b * a⁻¹ * b⁻¹`. -/
theorem hall_witt_eq_one {G : Type*} [Group G] (x y z : G) :
    (y * ⁅⁅y⁻¹, z⁆, x⁆ * y⁻¹) * (x * ⁅⁅x⁻¹, y⁆, z⁆ * x⁻¹) * (z * ⁅⁅z⁻¹, x⁆, y⁆ * z⁻¹) = 1 := by
  simp only [commutatorElement_def]
  group

/-- The class-three Jacobi identity for triple commutators. -/
theorem tripleOf_jacobi {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (x y z : G) :
    tripleOf x y z * tripleOf y z x * tripleOf z x y = 1 := by
  let := derivedCommGroup h3
  have hcen : ∀ a b c : G, a * ⁅⁅a⁻¹, b⁆, c⁆ * a⁻¹ = ⁅⁅a⁻¹, b⁆, c⁆ := fun a b c => by
    have hc := Subgroup.mem_center_iff.mp (bracket_mem_center h3 (bracket_mem a⁻¹ b) c) a
    rw [hc, mul_inv_cancel_right]
  have hw := hall_witt_eq_one x y z
  rw [hcen y z x, hcen x y z, hcen z x y] at hw
  have hinv : (tripleOf y z x)⁻¹ * (tripleOf x y z)⁻¹ * (tripleOf z x y)⁻¹ = 1 := by
    refine Subtype.ext ?_
    rw [← tripleOf_inv_left h3 y z x, ← tripleOf_inv_left h3 x y z, ← tripleOf_inv_left h3 z x y]
    simpa [Subgroup.coe_mul, coe_tripleOf] using hw
  have h1 := congrArg (·⁻¹) hinv
  simp only [mul_inv_rev, inv_inv, inv_one] at h1
  rw [← h1]
  ac_rfl

/-! ### Binomial commutator power laws -/

/-- `k * (k - 1) / 2` on `ℤ`. -/
@[expose] def choose2 (k : ℤ) : ℤ := k * (k - 1) / 2

theorem choose2_zero : choose2 0 = 0 := rfl

theorem choose2_add_one (k : ℤ) : choose2 (k + 1) = choose2 k + k := by
  unfold choose2
  have h : (k + 1) * (k + 1 - 1) = k * (k - 1) + 2 * k := by ring
  rw [h, Int.add_mul_ediv_left _ _ (by norm_num)]

theorem choose2_sub_one (k : ℤ) : choose2 (k - 1) = choose2 k - (k - 1) := by
  have h := choose2_add_one (k - 1)
  rw [sub_add_cancel] at h
  omega

theorem pairOf_self {G : Type*} [Group G] (x : G) : pairOf x x = 1 :=
  Subtype.ext (by rw [coe_pairOf, Subgroup.coe_one, commutatorElement_self])

theorem pairOf_zpow_self {G : Type*} [Group G] (x : G) (k : ℤ) : pairOf x (x ^ k) = 1 :=
  Subtype.ext (by
    rw [coe_pairOf, Subgroup.coe_one, commutatorElement_eq_one_iff_mul_comm]
    exact (Commute.refl x).zpow_right k)

theorem tripleOf_self {G : Type*} [Group G] (x z : G) : tripleOf x x z = 1 :=
  Subtype.ext (by
    rw [coe_tripleOf, Subgroup.coe_one, commutatorElement_self, commutatorElement_one_left])

theorem tripleOf_zpow_self_mid {G : Type*} [Group G] (x z : G) (k : ℤ) :
    tripleOf x (x ^ k) z = 1 :=
  Subtype.ext (by
    have h1 : ⁅x, x ^ k⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.mpr ((Commute.refl x).zpow_right k)
    rw [coe_tripleOf, Subgroup.coe_one, h1, commutatorElement_one_left])

private theorem comm_succ_aux {A : Type*} [CommGroup A] (P T : A) (k c : ℤ) :
    P ^ k * T⁻¹ ^ c * P * (T ^ k)⁻¹ = P ^ (k + 1) * T⁻¹ ^ (c + k) := by
  rw [zpow_add_one, zpow_add, inv_zpow T k]
  simp only [mul_assoc, mul_comm]

private theorem comm_pred_aux {A : Type*} [CommGroup A] (Q P T : A) (k c : ℤ)
    (h : P ^ k * T⁻¹ ^ c = Q * P * (T ^ (k - 1))⁻¹) :
    Q = P ^ (k - 1) * T⁻¹ ^ (c - (k - 1)) := by
  have h2 : Q = Q * P * (T ^ (k - 1))⁻¹ * P⁻¹ * T ^ (k - 1) := by
    rw [mul_right_comm (Q * P), mul_inv_cancel_right, inv_mul_cancel_right]
  rw [h2, ← h, zpow_sub_one P, zpow_sub T⁻¹, inv_zpow T (k - 1), inv_inv]
  simp only [mul_assoc, mul_left_comm, mul_comm]

/-- Collect the correction factors of two products after the main factors. -/
private theorem comm_collect_aux {A : Type*} [CommGroup A] (a b c d e : A) :
    a * b * (c * d) * e = a * c * (b * d * e) := by
  ac_rfl

/-- The power of a transvected bracket splits into base, shear and correction. -/
private theorem comm_transvect_aux {A : Type*} [CommGroup A] (P Q T U : A) (s c w : ℤ) :
    (P * Q ^ s * T ^ s * U ^ c) ^ w = P ^ w * Q ^ (s * w) * (T ^ s * U ^ c) ^ w := by
  rw [mul_assoc (P * Q ^ s), mul_zpow, mul_zpow P, zpow_mul]

/-- `comm_transvect_aux` with the untouched factors `R` of the product alongside. -/
private theorem comm_transvect_aux' {A : Type*} [CommGroup A] (P Q T U R : A) (s c w : ℤ) :
    (P * Q ^ s * T ^ s * U ^ c) ^ w * R = Q ^ (s * w) * (P ^ w * R) * (T ^ s * U ^ c) ^ w := by
  rw [comm_transvect_aux]
  ac_rfl

/-- Move the middle factor to the front. -/
private theorem comm_front_aux {A : Type*} [CommGroup A] (a b c : A) :
    a * b * c = b * (a * c) := by
  ac_rfl

theorem pairOf_zpow_left {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (x y : G) (k : ℤ) :
    pairOf (x ^ k) y = pairOf x y ^ k * (tripleOf x y x)⁻¹ ^ choose2 k := by
  let := derivedCommGroup h3
  induction k using Int.induction_on with
  | zero =>
    refine Subtype.ext ?_
    simp [coe_pairOf, choose2_zero, commutatorElement_one_left]
  | succ n ih =>
    rw [zpow_add_one, pairOf_mul_left h3, ih, tripleOf_zpow_right h3, choose2_add_one]
    exact comm_succ_aux _ _ _ _
  | pred n ih =>
    have hstep := pairOf_mul_left h3 (x ^ (-(n : ℤ) - 1)) x y
    rw [show x ^ (-(n : ℤ) - 1) * x = x ^ (-(n : ℤ)) by
        rw [← zpow_add_one]; congr 1; ring,
      ih, tripleOf_zpow_right h3] at hstep
    rw [choose2_sub_one]
    exact comm_pred_aux _ _ _ _ _ hstep

theorem pairOf_zpow_right {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (x y : G) (k : ℤ) :
    pairOf x (y ^ k) = pairOf x y ^ k * (tripleOf x y y)⁻¹ ^ choose2 k := by
  let := derivedCommGroup h3
  have h1 := congrArg (·⁻¹) (pairOf_zpow_left h3 y x k)
  rw [← pairOf_swap, mul_inv_rev, ← inv_zpow, ← inv_zpow, ← pairOf_swap,
    tripleOf_swap h3 x y y, inv_inv] at h1
  rw [h1]
  exact mul_comm _ _

theorem pairOf_inv_left {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (x y : G) :
    pairOf x⁻¹ y = (pairOf x y)⁻¹ * (tripleOf x y x)⁻¹ := by
  have h := pairOf_zpow_left h3 x y (-1)
  simpa [choose2] using h

theorem pairOf_inv_right {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (x y : G) :
    pairOf x y⁻¹ = (pairOf x y)⁻¹ * (tripleOf x y y)⁻¹ := by
  have h := pairOf_zpow_right h3 x y (-1)
  simpa [choose2] using h

theorem pairOf_mul_zpow_right {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (x y u : G) (s : ℤ) :
    pairOf x (y * u ^ s) =
      pairOf x y * pairOf x u ^ s * (tripleOf x u y)⁻¹ ^ s * (tripleOf x u u)⁻¹ ^ choose2 s := by
  let := derivedCommGroup h3
  rw [pairOf_mul_right h3, pairOf_zpow_right h3, tripleOf_zpow_mid h3, ← inv_zpow]
  ac_rfl

theorem pairOf_mul_zpow_left {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (x u y : G) (s : ℤ) :
    pairOf (x * u ^ s) y =
      pairOf x y * pairOf u y ^ s * (tripleOf u y x)⁻¹ ^ s * (tripleOf u y u)⁻¹ ^ choose2 s := by
  let := derivedCommGroup h3
  rw [pairOf_mul_left h3, pairOf_zpow_left h3, tripleOf_zpow_left h3, ← inv_zpow]
  ac_rfl

/-! ### Collected class-three words -/

/-- A class-three word in `1 + m` letters `(x, y_0, ..., y_{m-1})` with power `x ^ n`,
`x`-commutator row `b`, skew-symmetric residual pair matrix `e`, and triple coefficients `c`. -/
structure WordForm (m : ℕ) where
  n : ℤ
  b : Fin m → ℤ
  e : Fin m → Fin m → ℤ
  e_diag : ∀ i, e i i = 0
  e_skew : ∀ i j, e j i = -e i j
  c : Fin (m + 1) × Fin (m + 1) × Fin (m + 1) → ℤ

/-- Evaluate a `WordForm` on `(x, y)` in a class-at-most-three group. -/
@[expose] def WordForm.eval {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) {m : ℕ} (W : WordForm m)
    (x : G) (y : Fin m → G) : G :=
  letI := derivedCommGroup h3
  let tup : Fin (m + 1) → G := Fin.cons x y
  x ^ W.n *
    (((∏ i : Fin m, pairOf x (y i) ^ W.b i) *
      (∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
        pairOf (y i) (y j) ^ W.e i j) *
      (∏ q : Fin (m + 1) × Fin (m + 1) × Fin (m + 1),
        tripleOf (tup q.1) (tup q.2.1) (tup q.2.2) ^ W.c q) :
      commutator G) : G)

/-- The identity-fibre bound for a `WordForm`. -/
@[expose] def FibreBoundWF (G : Type*) [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) {m : ℕ} (W : WordForm m) : Prop :=
  Nat.card G ^ m ≤ Nat.card {p : G × (Fin m → G) // W.eval h3 p.1 p.2 = 1}

/-- Two `WordForm`s have the same power `n` and the same identity-fibre cardinality on `G`. -/
@[expose] def SameFibre {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) {m : ℕ}
    (W₁ W₂ : WordForm m) : Prop :=
  W₁.n = W₂.n ∧
    Nat.card {p : G × (Fin m → G) // W₁.eval h3 p.1 p.2 = 1} =
      Nat.card {p : G × (Fin m → G) // W₂.eval h3 p.1 p.2 = 1}

theorem SameFibre.refl {G : Type*} [Group G]
    {h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G} {m : ℕ} (W : WordForm m) :
    SameFibre h3 W W := ⟨rfl, rfl⟩

theorem SameFibre.trans {G : Type*} [Group G]
    {h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G} {m : ℕ} {W₁ W₂ W₃ : WordForm m}
    (h12 : SameFibre h3 W₁ W₂) (h23 : SameFibre h3 W₂ W₃) : SameFibre h3 W₁ W₃ :=
  ⟨h12.1.trans h23.1, h12.2.trans h23.2⟩

/-- Convert any word `x ^ n * v` (`v ∈ commutator`) into a `WordForm`. -/
theorem exists_wordForm_of_commutator {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) {m : ℕ}
    (n : ℤ) {v : FreeGroup (Fin (m + 1))} (hv : v ∈ commutator (FreeGroup (Fin (m + 1)))) :
    ∃ W : WordForm m, W.n = n ∧
      (FibreBound G (FreeGroup.of 0 ^ n * v) ↔ FibreBoundWF G h3 W) := by
  classical
  let := derivedCommGroup h3
  obtain ⟨e₀, c₀, hval⟩ := exists_pairs_triples h3 hv
  let b : Fin m → ℤ := fun i => e₀ (0, i.succ) - e₀ (i.succ, 0)
  let e : Fin m → Fin m → ℤ := fun i j =>
    if i = j then 0 else e₀ (i.succ, j.succ) - e₀ (j.succ, i.succ)
  have he_diag : ∀ i, e i i = 0 := fun i => by simp [e]
  have he_skew : ∀ i j, e j i = -e i j := fun i j => by
    dsimp only [e]
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h
      simp [h, h']
  let W : WordForm m := ⟨n, b, e, he_diag, he_skew, c₀⟩
  have heq : ∀ (x : G) (y : Fin m → G),
      FreeGroup.lift (Fin.cons x y) (FreeGroup.of 0 ^ n * v) = W.eval h3 x y := by
    intro x y
    rw [map_mul, map_zpow, FreeGroup.lift_apply_of, Fin.cons_zero, hval (Fin.cons x y)]
    unfold WordForm.eval
    congr 1
    refine congrArg Subtype.val ?_
    dsimp only [W]
    congr 1
    -- Split the pair product over Fin (m+1) × Fin (m+1) into (0,0), (0,i+1)/(i+1,0), and (i+1,j+1)
    rw [Fintype.prod_prod_type]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, pairOf_self, one_zpow, one_mul]
    have hsplit : (∏ i : Fin m, ∏ j : Fin (m + 1),
        pairOf (y i) ((Fin.cons x y : Fin (m + 1) → G) j) ^ e₀ (i.succ, j)) =
      (∏ i : Fin m, pairOf (y i) x ^ e₀ (i.succ, 0)) *
        (∏ i : Fin m, ∏ j : Fin m, pairOf (y i) (y j) ^ e₀ (i.succ, j.succ)) := by
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.prod_mul_distrib]
    rw [hsplit, ← mul_assoc]
    congr 1
    · rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [pairOf_swap, inv_zpow', inv_zpow', ← zpow_add]
      congr 1
      dsimp only [b]
      ring
    · -- Combine (i, j) and (j, i) into i < j
      have htri : (∏ i : Fin m, ∏ j : Fin m, pairOf (y i) (y j) ^ e₀ (i.succ, j.succ)) =
          ∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
            pairOf (y i) (y j) ^ e i j := by
        have hpart : ∀ i : Fin m,
            (∏ j : Fin m, pairOf (y i) (y j) ^ e₀ (i.succ, j.succ)) =
              (∏ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
                pairOf (y i) (y j) ^ e₀ (i.succ, j.succ)) *
              (∏ j ∈ Finset.univ.filter (fun j : Fin m => j < i),
                pairOf (y i) (y j) ^ e₀ (i.succ, j.succ)) := by
          intro i
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin m => i < j)]
          congr 1
          have hrest : (Finset.univ.filter fun j : Fin m => ¬ i < j) =
              insert i (Finset.univ.filter fun j : Fin m => j < i) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · intro h; rcases lt_or_eq_of_le (not_lt.mp h) with hlt | rfl
              · exact Or.inr hlt
              · exact Or.inl rfl
            · rintro (rfl | hlt) <;> [exact lt_irrefl _; exact not_lt.mpr hlt.le]
          rw [hrest, Finset.prod_insert (by simp), pairOf_self, one_zpow, one_mul]
        simp_rw [hpart, Finset.prod_mul_distrib]
        have hswap : (∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j : Fin m => j < i),
              pairOf (y i) (y j) ^ e₀ (i.succ, j.succ)) =
            (∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
              pairOf (y i) (y j) ^ (-e₀ (j.succ, i.succ))) := by
          rw [Finset.prod_sigma', Finset.prod_sigma']
          refine Finset.prod_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
          · rintro ⟨i, j⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
            exact hp
          · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
            cases h; rfl
          · rintro ⟨i, j⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
            exact ⟨⟨j, i⟩, by simp [hp], rfl⟩
          · rintro ⟨i, j⟩ _
            dsimp only
            rw [pairOf_swap, inv_zpow, zpow_neg]
        rw [hswap, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
        rw [← zpow_add]
        simp [e, hne, sub_eq_add_neg]
      exact htri
  refine ⟨W, rfl, ?_⟩
  unfold FibreBound FibreBoundWF
  simp only [Nat.add_sub_cancel]
  have hcard : Nat.card (identityFibre G (FreeGroup.of 0 ^ n * v)) =
      Nat.card {p : G × (Fin m → G) // W.eval h3 p.1 p.2 = 1} := by
    let eTuple : (Fin (m + 1) → G) ≃ G × (Fin m → G) :=
      { toFun := fun g => (g 0, Fin.tail g)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun g => Fin.cons_self_tail g
        right_inv := fun ⟨x, y⟩ => by ext <;> simp }
    refine Nat.card_congr (eTuple.subtypeEquiv fun g => ?_)
    change FreeGroup.lift g (FreeGroup.of 0 ^ n * v) = 1 ↔ W.eval h3 (g 0) (Fin.tail g) = 1
    rw [← heq (g 0) (Fin.tail g), Fin.cons_self_tail]
  rw [hcard]

/-! ### In class at most three every function in `tripleClosure G k` has a `c`-representation. -/

private def tripleClosure (G : Type*) [Group G] (k : ℕ) :
    Subgroup ((Fin k → G) → commutator G) :=
  Subgroup.closure (Set.range fun (q : Fin k × Fin k × Fin k) (g : Fin k → G) =>
    tripleOf (g q.1) (g q.2.1) (g q.2.2))

private theorem tripleOf_mem_tripleClosure {G : Type*} [Group G] {k : ℕ} (a b d : Fin k) :
    (fun g : Fin k → G => tripleOf (g a) (g b) (g d)) ∈ tripleClosure G k :=
  Subgroup.subset_closure ⟨(a, b, d), rfl⟩

private theorem tc_inv {G : Type*} [Group G] {k : ℕ} {f : (Fin k → G) → commutator G}
    (hf : f ∈ tripleClosure G k) : (fun g => (f g)⁻¹) ∈ tripleClosure G k :=
  inv_mem hf

private theorem tc_zpow {G : Type*} [Group G] {k : ℕ} {f : (Fin k → G) → commutator G}
    (hf : f ∈ tripleClosure G k) (n : ℤ) : (fun g => f g ^ n) ∈ tripleClosure G k :=
  zpow_mem hf n

private theorem tc_mul {G : Type*} [Group G] {k : ℕ} {f f' : (Fin k → G) → commutator G}
    (hf : f ∈ tripleClosure G k) (hf' : f' ∈ tripleClosure G k) :
    (fun g => f g * f' g) ∈ tripleClosure G k :=
  mul_mem hf hf'

private theorem tc_prod {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) {k : ℕ} {ι : Type*}
    (s : Finset ι) {f : ι → (Fin k → G) → commutator G}
    (hf : ∀ i ∈ s, f i ∈ tripleClosure G k) :
    letI := derivedCommGroup h3
    (fun g => ∏ i ∈ s, f i g) ∈ tripleClosure G k := by
  classical
  let := derivedCommGroup h3
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact one_mem _
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact tc_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem exists_triple_coeffs {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) {k : ℕ}
    {φ : (Fin k → G) → commutator G} (hφ : φ ∈ tripleClosure G k) :
    letI := derivedCommGroup h3
    ∃ c : Fin k × Fin k × Fin k → ℤ, ∀ g : Fin k → G,
      φ g = ∏ q : Fin k × Fin k × Fin k, tripleOf (g q.1) (g q.2.1) (g q.2.2) ^ c q := by
  let := derivedCommGroup h3
  let : CommGroup ((Fin k → G) → commutator G) := Pi.commGroup
  obtain ⟨a, rfl⟩ := Subgroup.exists_of_mem_closure_range _ φ hφ
  exact ⟨a, fun g => by rw [Finset.prod_apply]; rfl⟩

/-! ### Elementary tuple bijections on `WordForm` -/

/-- Permute the `y`-variables by `σ : Equiv.Perm (Fin m)`. -/
theorem exists_wordForm_perm {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) {m : ℕ}
    (W : WordForm m) (σ : Equiv.Perm (Fin m)) :
    ∃ W' : WordForm m, SameFibre h3 W W' ∧
      (∀ i, W'.b i = W.b (σ i)) ∧
      (∀ i j, W'.e i j = W.e (σ i) (σ j)) := by
  classical
  let := derivedCommGroup h3
  let σ' : Equiv.Perm (Fin (m + 1)) :=
    { toFun := Fin.cases 0 (fun i => (σ i).succ)
      invFun := Fin.cases 0 (fun i => (σ.symm i).succ)
      left_inv := fun q => by cases q using Fin.cases <;> simp
      right_inv := fun q => by cases q using Fin.cases <;> simp }
  let W' : WordForm m :=
    { n := W.n
      b := fun i => W.b (σ i)
      e := fun i j => W.e (σ i) (σ j)
      e_diag := fun i => W.e_diag (σ i)
      e_skew := fun i j => W.e_skew (σ i) (σ j)
      c := fun q => W.c (σ' q.1, σ' q.2.1, σ' q.2.2) }
  have heq : ∀ (x : G) (y : Fin m → G), W.eval h3 x (fun i => y (σ.symm i)) = W'.eval h3 x y := by
    intro x y
    unfold WordForm.eval
    dsimp only
    congr 1
    refine congrArg Subtype.val ?_
    dsimp only [W']
    congr 1
    · congr 1
      · refine Fintype.prod_equiv σ.symm _ _ fun i => by simp
      · -- Pair product: match unordered pairs {i, j} via σ
        have hpair : ∀ (e : Fin m → Fin m → ℤ) (hdiag : ∀ i, e i i = 0)
            (hskew : ∀ i j, e j i = -e i j) (v : Fin m → G),
            (∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
              pairOf (v i) (v j) ^ e i j) ^ (2 : ℤ) =
            ∏ i : Fin m, ∏ j : Fin m, pairOf (v i) (v j) ^ e i j := by
          intro e hdiag hskew v
          have hpart : ∀ i : Fin m,
              (∏ j : Fin m, pairOf (v i) (v j) ^ e i j) =
                (∏ j ∈ Finset.univ.filter (fun j : Fin m => i < j), pairOf (v i) (v j) ^ e i j) *
                (∏ j ∈ Finset.univ.filter (fun j : Fin m => j < i), pairOf (v i) (v j) ^ e i j) := by
            intro i
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin m => i < j)]
            congr 1
            have hrest : (Finset.univ.filter fun j : Fin m => ¬ i < j) =
                insert i (Finset.univ.filter fun j : Fin m => j < i) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              constructor
              · intro h; rcases lt_or_eq_of_le (not_lt.mp h) with hlt | rfl
                · exact Or.inr hlt
                · exact Or.inl rfl
              · rintro (rfl | hlt) <;> [exact lt_irrefl _; exact not_lt.mpr hlt.le]
            rw [hrest, Finset.prod_insert (by simp), hdiag i, zpow_zero, one_mul]
          simp_rw [hpart, Finset.prod_mul_distrib]
          have hswap : (∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j : Fin m => j < i),
                pairOf (v i) (v j) ^ e i j) =
              (∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
                pairOf (v i) (v j) ^ e i j) := by
            rw [Finset.prod_sigma', Finset.prod_sigma']
            refine Finset.prod_bij (fun p _ => ⟨p.2, p.1⟩)
              (fun p hp => by simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢; exact hp)
              (fun p₁ _ p₂ _ h => by cases p₁; cases p₂; cases h; rfl)
              (fun p hp => ⟨⟨p.2, p.1⟩, by simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢; exact hp, rfl⟩)
              (fun p _ => by dsimp only; rw [pairOf_swap, inv_zpow, ← zpow_neg, hskew p.1 p.2])
          rw [hswap, show (2 : ℤ) = 1 + 1 by norm_num, zpow_add, zpow_one]
        -- Direct bijection on {i < j} using σ with sign flip when σ reverses order
        rw [Finset.prod_sigma', Finset.prod_sigma']
        refine Finset.prod_bij
          (fun p _ => if σ.symm p.1 < σ.symm p.2 then ⟨σ.symm p.1, σ.symm p.2⟩ else ⟨σ.symm p.2, σ.symm p.1⟩)
          ?_ ?_ ?_ ?_
        · rintro ⟨i, j⟩ hp
          have hij : i < j := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
          have hne : σ.symm i ≠ σ.symm j := fun h => ne_of_lt hij (σ.symm.injective h)
          split_ifs with h
          · simp [h]
          · simp [lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)]
        · rintro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq
          have hij₁ : i₁ < j₁ := (Finset.mem_filter.mp (Finset.mem_sigma.mp h1).2).2
          have hij₂ : i₂ < j₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp h2).2).2
          split_ifs at heq with ha hb
          · have e1 : i₁ = i₂ := σ.symm.injective
              (congrArg (fun p : (_ : Fin m) × Fin m => p.1) heq)
            have e2 : j₁ = j₂ := σ.symm.injective
              (congrArg (fun p : (_ : Fin m) × Fin m => p.2) heq)
            rw [e1, e2]
          · have h1' : i₁ = j₂ := σ.symm.injective
              (congrArg (fun p : (_ : Fin m) × Fin m => p.1) heq)
            have h2' : j₁ = i₂ := σ.symm.injective
              (congrArg (fun p : (_ : Fin m) × Fin m => p.2) heq)
            subst h1' h2'; exact absurd (lt_trans hij₁ hij₂) (lt_irrefl _)
          · have h1' : j₁ = i₂ := σ.symm.injective
              (congrArg (fun p : (_ : Fin m) × Fin m => p.1) heq)
            have h2' : i₁ = j₂ := σ.symm.injective
              (congrArg (fun p : (_ : Fin m) × Fin m => p.2) heq)
            subst h1' h2'; exact absurd (lt_trans hij₁ hij₂) (lt_irrefl _)
          · have e1 : j₁ = j₂ := σ.symm.injective
              (congrArg (fun p : (_ : Fin m) × Fin m => p.1) heq)
            have e2 : i₁ = i₂ := σ.symm.injective
              (congrArg (fun p : (_ : Fin m) × Fin m => p.2) heq)
            rw [e1, e2]
        · rintro ⟨a, b⟩ hp
          have hab : a < b := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
          by_cases h : σ a < σ b
          · refine ⟨⟨σ a, σ b⟩, by simp [h], ?_⟩
            simp [hab]
          · have hne : σ a ≠ σ b := fun he => ne_of_lt hab (σ.injective he)
            have hba : σ b < σ a := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)
            refine ⟨⟨σ b, σ a⟩, by simp [hba], ?_⟩
            simp [not_lt.mpr hab.le]
        · rintro ⟨i, j⟩ _
          split_ifs with h
          · simp
          · dsimp only
            rw [pairOf_swap, inv_zpow, ← zpow_neg, W.e_skew]
            simp
    · -- Triple product: reindex by σ'
      let e3 : (Fin (m + 1) × Fin (m + 1) × Fin (m + 1)) ≃
          (Fin (m + 1) × Fin (m + 1) × Fin (m + 1)) :=
        σ'.symm.prodCongr (σ'.symm.prodCongr σ'.symm)
      refine Fintype.prod_equiv e3 _ _ fun q => ?_
      have hcons : ∀ r : Fin (m + 1),
          (Fin.cons x (fun i => y (σ.symm i)) : Fin (m + 1) → G) r =
            (Fin.cons x y : Fin (m + 1) → G) (σ'.symm r) := fun r => by
        cases r using Fin.cases <;> simp [σ']
      change tripleOf ((Fin.cons x (fun i => y (σ.symm i)) : Fin (m + 1) → G) q.1)
          ((Fin.cons x (fun i => y (σ.symm i)) : Fin (m + 1) → G) q.2.1)
          ((Fin.cons x (fun i => y (σ.symm i)) : Fin (m + 1) → G) q.2.2) ^ W.c q =
        tripleOf ((Fin.cons x y : Fin (m + 1) → G) (σ'.symm q.1))
          ((Fin.cons x y : Fin (m + 1) → G) (σ'.symm q.2.1))
          ((Fin.cons x y : Fin (m + 1) → G) (σ'.symm q.2.2)) ^
            W.c (σ' (σ'.symm q.1), σ' (σ'.symm q.2.1), σ' (σ'.symm q.2.2))
      rw [hcons, hcons, hcons, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
  refine ⟨W', ⟨rfl, ?_⟩, fun _ => rfl, fun _ _ => rfl⟩
  let eG : G × (Fin m → G) ≃ G × (Fin m → G) :=
    { toFun := fun p => (p.1, fun i => p.2 (σ i))
      invFun := fun p => (p.1, fun i => p.2 (σ.symm i))
      left_inv := fun ⟨x, y⟩ => by ext <;> simp
      right_inv := fun ⟨x, y⟩ => by ext <;> simp }
  refine Nat.card_congr (eG.subtypeEquiv fun ⟨x, y⟩ => ?_)
  change W.eval h3 x y = 1 ↔ W'.eval h3 x (fun i => y (σ i)) = 1
  have h1 := heq x (fun i => y (σ i))
  simp only [Equiv.apply_symm_apply] at h1
  rw [h1]

/-- Invert coordinate `i₀` (`y i₀ ↦ (y i₀)⁻¹`). -/
theorem exists_wordForm_negCoord {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) {m : ℕ}
    (W : WordForm m) (i₀ : Fin m) :
    ∃ W' : WordForm m, SameFibre h3 W W' ∧
      (∀ i, W'.b i = if i = i₀ then -W.b i else W.b i) ∧
      (∀ i j, W'.e i j = (if i = i₀ then -1 else 1) * (if j = i₀ then -1 else 1) * W.e i j) := by
  classical
  let := derivedCommGroup h3
  let sgn : Fin m → ℤ := fun i => if i = i₀ then -1 else 1
  let b' : Fin m → ℤ := fun i => sgn i * W.b i
  let e' : Fin m → Fin m → ℤ := fun i j => sgn i * sgn j * W.e i j
  have he'_diag : ∀ i, e' i i = 0 := fun i => by simp [e', W.e_diag]
  have he'_skew : ∀ i j, e' j i = -e' i j := fun i j => by
    dsimp only [e']; rw [W.e_skew]; ring
  let flipY : (Fin m → G) → (Fin m → G) := fun y i => if i = i₀ then (y i)⁻¹ else y i
  have hflip_inv : ∀ y, flipY (flipY y) = y := fun y => by
    funext i; dsimp only [flipY]; split_ifs <;> simp
  let flipG : (Fin (m + 1) → G) → (Fin (m + 1) → G) := fun g q =>
    if q = i₀.succ then (g q)⁻¹ else g q
  -- Express the ratio of W.eval (x, flipY y) and the new pair/b part as an element of tripleClosure
  let corr : (Fin (m + 1) → G) → commutator G := fun g =>
    (∏ i : Fin m, (if i = i₀ then (tripleOf (g 0) (g i.succ) (g i.succ))⁻¹ ^ W.b i else 1)) *
    (∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
      (if i = i₀ then (tripleOf (g i.succ) (g j.succ) (g i.succ))⁻¹ ^ W.e i j
        else if j = i₀ then (tripleOf (g i.succ) (g j.succ) (g j.succ))⁻¹ ^ W.e i j
        else 1)) *
    (∏ q : Fin (m + 1) × Fin (m + 1) × Fin (m + 1),
      tripleOf (flipG g q.1) (flipG g q.2.1) (flipG g q.2.2) ^ W.c q)
  have hcorr_mem : corr ∈ tripleClosure G (m + 1) := by
    refine mul_mem (mul_mem ?_ ?_) ?_
    · refine tc_prod h3 _ fun i _ => ?_
      split_ifs
      · exact tc_zpow (tc_inv (tripleOf_mem_tripleClosure 0 i.succ i.succ)) _
      · exact one_mem _
    · refine tc_prod h3 _ fun i _ => tc_prod h3 _ fun j _ => ?_
      split_ifs
      · exact tc_zpow (tc_inv (tripleOf_mem_tripleClosure i.succ j.succ i.succ)) _
      · exact tc_zpow (tc_inv (tripleOf_mem_tripleClosure i.succ j.succ j.succ)) _
      · exact one_mem _
    · refine tc_prod h3 _ fun q _ => tc_zpow ?_ _
      have htri : (fun g : Fin (m + 1) → G =>
            tripleOf (flipG g q.1) (flipG g q.2.1) (flipG g q.2.2)) =
          (fun g : Fin (m + 1) → G =>
            tripleOf (g q.1) (g q.2.1) (g q.2.2) ^
              ((if q.1 = i₀.succ then (-1 : ℤ) else 1) *
               (if q.2.1 = i₀.succ then (-1 : ℤ) else 1) *
               (if q.2.2 = i₀.succ then (-1 : ℤ) else 1))) := by
        funext g
        dsimp only [flipG]
        split_ifs <;> simp [tripleOf_inv_left h3, tripleOf_inv_mid h3, tripleOf_inv_right h3]
      rw [htri]
      exact tc_zpow (tripleOf_mem_tripleClosure q.1 q.2.1 q.2.2) _
  obtain ⟨c', hc'⟩ := exists_triple_coeffs h3 hcorr_mem
  let W' : WordForm m := ⟨W.n, b', e', he'_diag, he'_skew, c'⟩
  have heq : ∀ (x : G) (y : Fin m → G), W.eval h3 x (flipY y) = W'.eval h3 x y := by
    intro x y
    unfold WordForm.eval
    dsimp only
    congr 1
    refine congrArg Subtype.val ?_
    dsimp only [W']
    rw [← hc' (Fin.cons x y)]
    dsimp only [corr]
    have hcons : ∀ q : Fin (m + 1), (Fin.cons x (flipY y) : Fin (m + 1) → G) q =
        flipG (Fin.cons x y) q := fun q => by
      cases q using Fin.cases with
      | zero => simp [flipG, (Fin.succ_ne_zero i₀).symm]
      | succ i => simp [flipG, flipY]
    simp_rw [hcons]
    have hb_eq : (∏ i : Fin m, pairOf x (flipY y i) ^ W.b i) =
        (∏ i : Fin m, pairOf x (y i) ^ b' i) *
        (∏ i : Fin m, if i = i₀ then (tripleOf ((Fin.cons x y : Fin (m + 1) → G) 0) ((Fin.cons x y : Fin (m + 1) → G) i.succ) ((Fin.cons x y : Fin (m + 1) → G) i.succ))⁻¹ ^ W.b i else 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [flipY, b', sgn]
      by_cases hi : i = i₀
      · subst hi
        simp only [↓reduceIte, Fin.cons_zero, Fin.cons_succ, pairOf_inv_right h3, mul_zpow,
          inv_zpow, neg_one_mul, zpow_neg]
      · simp [hi]
    have he_eq : (∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
          pairOf (flipY y i) (flipY y j) ^ W.e i j) =
        (∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
          pairOf (y i) (y j) ^ e' i j) *
        (∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
          if i = i₀ then (tripleOf ((Fin.cons x y : Fin (m + 1) → G) i.succ) ((Fin.cons x y : Fin (m + 1) → G) j.succ) ((Fin.cons x y : Fin (m + 1) → G) i.succ))⁻¹ ^ W.e i j
          else if j = i₀ then (tripleOf ((Fin.cons x y : Fin (m + 1) → G) i.succ) ((Fin.cons x y : Fin (m + 1) → G) j.succ) ((Fin.cons x y : Fin (m + 1) → G) j.succ))⁻¹ ^ W.e i j
          else 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
      dsimp only [flipY, e', sgn]
      by_cases hi : i = i₀
      · subst hi
        have hji : j ≠ i := Ne.symm hij
        simp only [↓reduceIte, hji, Fin.cons_succ, pairOf_inv_left h3, mul_zpow, inv_zpow,
          neg_one_mul, mul_one, zpow_neg]
      · by_cases hj' : j = i₀
        · subst hj'
          simp only [hi, ↓reduceIte, Fin.cons_succ, pairOf_inv_right h3, mul_zpow, inv_zpow,
            one_mul, neg_one_mul, zpow_neg]
        · simp [hi, hj']
    rw [hb_eq, he_eq]
    exact comm_collect_aux _ _ _ _ _
  refine ⟨W', ⟨rfl, ?_⟩, fun i => by dsimp only [W', b', sgn]; split_ifs <;> ring, fun _ _ => rfl⟩
  let eG : G × (Fin m → G) ≃ G × (Fin m → G) :=
    (Equiv.refl G).prodCongr ⟨flipY, flipY, hflip_inv, hflip_inv⟩
  refine Nat.card_congr (eG.subtypeEquiv fun ⟨x, y⟩ => ?_)
  change W.eval h3 x y = 1 ↔ W'.eval h3 x (flipY y) = 1
  have h1 := heq x (flipY y)
  rw [hflip_inv] at h1
  rw [h1]

/-- Elementary transvection `y j₀ ↦ y j₀ * y i₀ ^ s` (`i₀ ≠ j₀`): adds `s` times row/col `j₀`
to row/col `i₀` in `e` and adds `s * b j₀` to `b i₀`, preserving `n` and the fibre size. -/
theorem exists_wordForm_transvect {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) {m : ℕ}
    (W : WordForm m) {i₀ j₀ : Fin m} (hij : i₀ ≠ j₀) (s : ℤ) :
    ∃ W' : WordForm m, SameFibre h3 W W' ∧
      (∀ i, W'.b i = if i = i₀ then W.b i₀ + s * W.b j₀ else W.b i) ∧
      (∀ r l, W'.e r l =
        if r = i₀ ∧ l = i₀ then 0
        else if r = i₀ then W.e i₀ l + s * W.e j₀ l
        else if l = i₀ then W.e r i₀ + s * W.e r j₀
        else W.e r l) := by
  classical
  let := derivedCommGroup h3
  let b' : Fin m → ℤ := fun i => if i = i₀ then W.b i₀ + s * W.b j₀ else W.b i
  let e' : Fin m → Fin m → ℤ := fun r l =>
    if r = i₀ ∧ l = i₀ then 0
    else if r = i₀ then W.e i₀ l + s * W.e j₀ l
    else if l = i₀ then W.e r i₀ + s * W.e r j₀
    else W.e r l
  have he'_diag : ∀ r, e' r r = 0 := fun r => by
    dsimp only [e']
    by_cases h : r = i₀
    · simp [h]
    · simp [h, W.e_diag]
  have he'_skew : ∀ r l, e' l r = -e' r l := fun r l => by
    dsimp only [e']
    by_cases hr : r = i₀ <;> by_cases hl : l = i₀
    · simp [hr, hl]
    · subst hr
      simp only [hl, and_false, false_and, ↓reduceIte]
      rw [W.e_skew l r, W.e_skew l j₀]; ring
    · subst hl
      simp only [hr, and_false, false_and, ↓reduceIte]
      rw [W.e_skew r l, W.e_skew r j₀]; ring
    · simp only [hr, hl, and_false, ↓reduceIte]
      exact W.e_skew r l
  let trY : ℤ → (Fin m → G) → (Fin m → G) := fun t y i =>
    if i = j₀ then y j₀ * y i₀ ^ t else y i
  have htr_comp : ∀ t₁ t₂ y, trY t₁ (trY t₂ y) = trY (t₁ + t₂) y := fun t₁ t₂ y => by
    funext i
    dsimp only [trY]
    by_cases hi : i = j₀
    · subst hi
      simp only [↓reduceIte, hij, mul_assoc, ← zpow_add, add_comm t₂ t₁]
    · simp [hi]
  have htr_zero : ∀ y, trY 0 y = y := fun y => by
    funext i; dsimp only [trY]; split_ifs with h <;> simp [h]
  let trG : (Fin (m + 1) → G) → (Fin (m + 1) → G) := fun g q =>
    if q = j₀.succ then g j₀.succ * g i₀.succ ^ s else g q
  -- Express triple corrections and transformed triples inside tripleClosure
  let corr : (Fin (m + 1) → G) → commutator G := fun g =>
    ((tripleOf (g 0) (g i₀.succ) (g j₀.succ))⁻¹ ^ s *
      (tripleOf (g 0) (g i₀.succ) (g i₀.succ))⁻¹ ^ choose2 s) ^ W.b j₀ *
    (∏ r : Fin m, ∏ l ∈ Finset.univ.filter (fun l : Fin m => r < l),
      if r = j₀ then
        ((tripleOf (g i₀.succ) (g l.succ) (g j₀.succ))⁻¹ ^ s *
          (tripleOf (g i₀.succ) (g l.succ) (g i₀.succ))⁻¹ ^ choose2 s) ^ W.e j₀ l
      else if l = j₀ then
        ((tripleOf (g r.succ) (g i₀.succ) (g j₀.succ))⁻¹ ^ s *
          (tripleOf (g r.succ) (g i₀.succ) (g i₀.succ))⁻¹ ^ choose2 s) ^ W.e r j₀
      else 1) *
    (∏ q : Fin (m + 1) × Fin (m + 1) × Fin (m + 1),
      tripleOf (trG g q.1) (trG g q.2.1) (trG g q.2.2) ^ W.c q)
  have hcorr_mem : corr ∈ tripleClosure G (m + 1) := by
    refine mul_mem (mul_mem ?_ ?_) ?_
    · exact zpow_mem (mul_mem
        (zpow_mem (inv_mem (tripleOf_mem_tripleClosure 0 i₀.succ j₀.succ)) s)
        (zpow_mem (inv_mem (tripleOf_mem_tripleClosure 0 i₀.succ i₀.succ)) (choose2 s))) _
    · refine tc_prod h3 _ fun r _ => tc_prod h3 _ fun l _ => ?_
      split_ifs
      · exact tc_zpow (tc_mul
          (tc_zpow (tc_inv (tripleOf_mem_tripleClosure i₀.succ l.succ j₀.succ)) s)
          (tc_zpow (tc_inv (tripleOf_mem_tripleClosure i₀.succ l.succ i₀.succ)) (choose2 s))) _
      · exact tc_zpow (tc_mul
          (tc_zpow (tc_inv (tripleOf_mem_tripleClosure r.succ i₀.succ j₀.succ)) s)
          (tc_zpow (tc_inv (tripleOf_mem_tripleClosure r.succ i₀.succ i₀.succ)) (choose2 s))) _
      · exact one_mem _
    · refine tc_prod h3 _ fun q _ => tc_zpow ?_ _
      -- Expand tripleOf (trG g a) (trG g b) (trG g d) by trilinearity in three slots
      have h1 : ∀ (a b d : Fin (m + 1)),
          (fun g : Fin (m + 1) → G => tripleOf (trG g a) (g b) (g d)) ∈ tripleClosure G (m + 1) := by
        intro a b d
        by_cases ha : a = j₀.succ
        · subst ha
          have hf : (fun g : Fin (m + 1) → G => tripleOf (trG g j₀.succ) (g b) (g d)) =
              (fun g => tripleOf (g j₀.succ) (g b) (g d)) *
              (fun g => tripleOf (g i₀.succ) (g b) (g d)) ^ s := by
            funext g
            simp only [Pi.mul_apply, Pi.pow_apply, trG, ↓reduceIte,
              tripleOf_mul_left h3, tripleOf_zpow_left h3]
          rw [hf]
          exact mul_mem (tripleOf_mem_tripleClosure j₀.succ b d)
            (zpow_mem (tripleOf_mem_tripleClosure i₀.succ b d) s)
        · have hf : (fun g : Fin (m + 1) → G => tripleOf (trG g a) (g b) (g d)) =
              fun g => tripleOf (g a) (g b) (g d) := by funext g; simp [trG, ha]
          rw [hf]
          exact tripleOf_mem_tripleClosure a b d
      have h2 : ∀ (a b d : Fin (m + 1)),
          (fun g : Fin (m + 1) → G => tripleOf (trG g a) (trG g b) (g d)) ∈
            tripleClosure G (m + 1) := by
        intro a b d
        by_cases hb : b = j₀.succ
        · subst hb
          have hf : (fun g : Fin (m + 1) → G => tripleOf (trG g a) (trG g j₀.succ) (g d)) =
              (fun g => tripleOf (trG g a) (g j₀.succ) (g d)) *
              (fun g => tripleOf (trG g a) (g i₀.succ) (g d)) ^ s := by
            funext g
            simp only [Pi.mul_apply, Pi.pow_apply, trG, ↓reduceIte,
              tripleOf_mul_mid h3, tripleOf_zpow_mid h3]
          rw [hf]
          exact mul_mem (h1 a j₀.succ d) (zpow_mem (h1 a i₀.succ d) s)
        · have hf : (fun g : Fin (m + 1) → G => tripleOf (trG g a) (trG g b) (g d)) =
              fun g => tripleOf (trG g a) (g b) (g d) := by funext g; simp [trG, hb]
          rw [hf]
          exact h1 a b d
      by_cases hd : q.2.2 = j₀.succ
      · have hf : (fun g : Fin (m + 1) → G => tripleOf (trG g q.1) (trG g q.2.1) (trG g q.2.2)) =
            (fun g => tripleOf (trG g q.1) (trG g q.2.1) (g j₀.succ)) *
            (fun g => tripleOf (trG g q.1) (trG g q.2.1) (g i₀.succ)) ^ s := by
          funext g
          simp only [hd, Pi.mul_apply, Pi.pow_apply, trG, ↓reduceIte,
            tripleOf_mul_right h3, tripleOf_zpow_right h3]
        rw [hf]
        exact mul_mem (h2 q.1 q.2.1 j₀.succ) (zpow_mem (h2 q.1 q.2.1 i₀.succ) s)
      · have hf : (fun g : Fin (m + 1) → G => tripleOf (trG g q.1) (trG g q.2.1) (trG g q.2.2)) =
            fun g => tripleOf (trG g q.1) (trG g q.2.1) (g q.2.2) := by
          funext g; simp [trG, hd]
        rw [hf]
        exact h2 q.1 q.2.1 q.2.2
  obtain ⟨c', hc'⟩ := exists_triple_coeffs h3 hcorr_mem
  let W' : WordForm m := ⟨W.n, b', e', he'_diag, he'_skew, c'⟩
  have heq : ∀ (x : G) (y : Fin m → G), W.eval h3 x (trY s y) = W'.eval h3 x y := by
    intro x y
    unfold WordForm.eval
    dsimp only
    congr 1
    refine congrArg Subtype.val ?_
    dsimp only [W']
    rw [← hc' (Fin.cons x y)]
    dsimp only [corr]
    have hcons : ∀ q : Fin (m + 1), (Fin.cons x (trY s y) : Fin (m + 1) → G) q =
        trG (Fin.cons x y) q := fun q => by
      cases q using Fin.cases with
      | zero => simp [trG, (Fin.succ_ne_zero j₀).symm]
      | succ i => simp [trG, trY]
    simp_rw [hcons]
    -- Part 1: x-row expansion
    have hb_eq : (∏ i : Fin m, pairOf x (trY s y i) ^ W.b i) =
        (∏ i : Fin m, pairOf x (y i) ^ b' i) *
        ((tripleOf ((Fin.cons x y : Fin (m + 1) → G) 0) ((Fin.cons x y : Fin (m + 1) → G) i₀.succ) ((Fin.cons x y : Fin (m + 1) → G) j₀.succ))⁻¹ ^ s *
          (tripleOf ((Fin.cons x y : Fin (m + 1) → G) 0) ((Fin.cons x y : Fin (m + 1) → G) i₀.succ) ((Fin.cons x y : Fin (m + 1) → G) i₀.succ))⁻¹ ^ choose2 s) ^ W.b j₀ := by
      have h1 : (∏ i : Fin m, pairOf x (trY s y i) ^ W.b i) =
          pairOf x (y j₀ * y i₀ ^ s) ^ W.b j₀ *
            ∏ i ∈ Finset.univ.erase j₀, pairOf x (y i) ^ W.b i := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
        congr 1
        · simp [trY]
        · refine Finset.prod_congr rfl fun i hi => ?_
          simp [trY, (Finset.mem_erase.mp hi).1]
      have h2 : (∏ i : Fin m, pairOf x (y i) ^ b' i) =
          pairOf x (y i₀) ^ (s * W.b j₀) * ∏ i : Fin m, pairOf x (y i) ^ W.b i := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
          ← Finset.mul_prod_erase Finset.univ (fun i => pairOf x (y i) ^ W.b i) (Finset.mem_univ i₀)]
        have hrest : ∏ i ∈ Finset.univ.erase i₀, pairOf x (y i) ^ b' i =
            ∏ i ∈ Finset.univ.erase i₀, pairOf x (y i) ^ W.b i :=
          Finset.prod_congr rfl fun i hi => by simp [b', (Finset.mem_erase.mp hi).1]
        rw [hrest]
        simp only [b', ↓reduceIte, zpow_add]
        exact comm_front_aux _ _ _
      rw [h1, h2, ← Finset.mul_prod_erase Finset.univ (fun i => pairOf x (y i) ^ W.b i)
        (Finset.mem_univ j₀), pairOf_mul_zpow_right h3]
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact comm_transvect_aux' _ _ _ _ _ _ _ _
    -- Part 2: residual pair expansion
    have he_eq : (∏ r : Fin m, ∏ l ∈ Finset.univ.filter (fun l : Fin m => r < l),
          pairOf (trY s y r) (trY s y l) ^ W.e r l) =
        (∏ r : Fin m, ∏ l ∈ Finset.univ.filter (fun l : Fin m => r < l),
          pairOf (y r) (y l) ^ e' r l) *
        (∏ r : Fin m, ∏ l ∈ Finset.univ.filter (fun l : Fin m => r < l),
          if r = j₀ then
            ((tripleOf ((Fin.cons x y : Fin (m + 1) → G) i₀.succ) ((Fin.cons x y : Fin (m + 1) → G) l.succ) ((Fin.cons x y : Fin (m + 1) → G) j₀.succ))⁻¹ ^ s *
              (tripleOf ((Fin.cons x y : Fin (m + 1) → G) i₀.succ) ((Fin.cons x y : Fin (m + 1) → G) l.succ) ((Fin.cons x y : Fin (m + 1) → G) i₀.succ))⁻¹ ^ choose2 s) ^ W.e j₀ l
          else if l = j₀ then
            ((tripleOf ((Fin.cons x y : Fin (m + 1) → G) r.succ) ((Fin.cons x y : Fin (m + 1) → G) i₀.succ) ((Fin.cons x y : Fin (m + 1) → G) j₀.succ))⁻¹ ^ s *
              (tripleOf ((Fin.cons x y : Fin (m + 1) → G) r.succ) ((Fin.cons x y : Fin (m + 1) → G) i₀.succ) ((Fin.cons x y : Fin (m + 1) → G) i₀.succ))⁻¹ ^ choose2 s) ^ W.e r j₀
          else 1) := by
      -- Split each term on LHS into base pair * extra pair * triple correction
      have hterm : ∀ r : Fin m, ∀ l ∈ Finset.univ.filter (fun l : Fin m => r < l),
          pairOf (trY s y r) (trY s y l) ^ W.e r l =
            pairOf (y r) (y l) ^ W.e r l *
            (if r = j₀ then pairOf (y i₀) (y l) ^ (s * W.e j₀ l)
              else if l = j₀ then pairOf (y i₀) (y r) ^ (s * W.e j₀ r) else 1) *
            (if r = j₀ then
              ((tripleOf ((Fin.cons x y : Fin (m + 1) → G) i₀.succ) ((Fin.cons x y : Fin (m + 1) → G) l.succ) ((Fin.cons x y : Fin (m + 1) → G) j₀.succ))⁻¹ ^ s *
                (tripleOf ((Fin.cons x y : Fin (m + 1) → G) i₀.succ) ((Fin.cons x y : Fin (m + 1) → G) l.succ) ((Fin.cons x y : Fin (m + 1) → G) i₀.succ))⁻¹ ^ choose2 s) ^ W.e j₀ l
            else if l = j₀ then
              ((tripleOf ((Fin.cons x y : Fin (m + 1) → G) r.succ) ((Fin.cons x y : Fin (m + 1) → G) i₀.succ) ((Fin.cons x y : Fin (m + 1) → G) j₀.succ))⁻¹ ^ s *
                (tripleOf ((Fin.cons x y : Fin (m + 1) → G) r.succ) ((Fin.cons x y : Fin (m + 1) → G) i₀.succ) ((Fin.cons x y : Fin (m + 1) → G) i₀.succ))⁻¹ ^ choose2 s) ^ W.e r j₀
            else 1) := by
        intro r l hl
        have hrl : r ≠ l := ne_of_lt (Finset.mem_filter.mp hl).2
        dsimp only [trY]
        by_cases hr : r = j₀
        · rw [hr] at hrl ⊢
          have hlj : l ≠ j₀ := Ne.symm hrl
          simp only [↓reduceIte, hlj, Fin.cons_succ, pairOf_mul_zpow_left h3]
          exact comm_transvect_aux _ _ _ _ _ _ _
        · by_cases hl' : l = j₀
          · rw [hl']
            simp only [hr, ↓reduceIte, Fin.cons_succ, pairOf_mul_zpow_right h3]
            have hsw : pairOf (y r) (y i₀) ^ (s * W.e r j₀) = pairOf (y i₀) (y r) ^ (s * W.e j₀ r) := by
              rw [pairOf_swap, inv_zpow, ← zpow_neg, W.e_skew r j₀, mul_neg]
            rw [← hsw]
            exact comm_transvect_aux _ _ _ _ _ _ _
          · simp [hr, hl']
      have hLHS : (∏ r : Fin m, ∏ l ∈ Finset.univ.filter (fun l : Fin m => r < l),
            pairOf (trY s y r) (trY s y l) ^ W.e r l) =
          (∏ r : Fin m, ∏ l ∈ Finset.univ.filter (fun l : Fin m => r < l),
            pairOf (y r) (y l) ^ W.e r l) *
          (∏ r : Fin m, ∏ l ∈ Finset.univ.filter (fun l : Fin m => r < l),
            if r = j₀ then pairOf (y i₀) (y l) ^ (s * W.e j₀ l)
            else if l = j₀ then pairOf (y i₀) (y r) ^ (s * W.e j₀ r) else 1) *
          (∏ r : Fin m, ∏ l ∈ Finset.univ.filter (fun l : Fin m => r < l),
            if r = j₀ then
              ((tripleOf ((Fin.cons x y : Fin (m + 1) → G) i₀.succ) ((Fin.cons x y : Fin (m + 1) → G) l.succ) ((Fin.cons x y : Fin (m + 1) → G) j₀.succ))⁻¹ ^ s *
                (tripleOf ((Fin.cons x y : Fin (m + 1) → G) i₀.succ) ((Fin.cons x y : Fin (m + 1) → G) l.succ) ((Fin.cons x y : Fin (m + 1) → G) i₀.succ))⁻¹ ^ choose2 s) ^ W.e j₀ l
            else if l = j₀ then
              ((tripleOf ((Fin.cons x y : Fin (m + 1) → G) r.succ) ((Fin.cons x y : Fin (m + 1) → G) i₀.succ) ((Fin.cons x y : Fin (m + 1) → G) j₀.succ))⁻¹ ^ s *
                (tripleOf ((Fin.cons x y : Fin (m + 1) → G) r.succ) ((Fin.cons x y : Fin (m + 1) → G) i₀.succ) ((Fin.cons x y : Fin (m + 1) → G) i₀.succ))⁻¹ ^ choose2 s) ^ W.e r j₀
            else 1) := by
        simp_rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun l hl => hterm r l hl
      -- Helper: for any index a and function f with f a = 1, the double product over r < l of
      -- (if r = a then f l else if l = a then f r else 1) equals ∏ q, f q
      have hline : ∀ (a : Fin m) (f : Fin m → commutator G), f a = 1 →
          (∏ r : Fin m, ∏ l ∈ Finset.univ.filter (fun l : Fin m => r < l),
            if r = a then f l else if l = a then f r else 1) = ∏ q : Fin m, f q := by
        intro a f hfa
        have hsplit_r : ∀ r : Fin m,
            (∏ l ∈ Finset.univ.filter (fun l : Fin m => r < l),
              if r = a then f l else if l = a then f r else 1) =
            if r = a then ∏ l ∈ Finset.univ.filter (fun l : Fin m => a < l), f l
            else if r < a then f r else 1 := by
          intro r
          by_cases hra : r = a
          · subst hra; simp
          · simp only [hra, ↓reduceIte]
            by_cases hlt : r < a
            · rw [ite_eq_left_iff.mpr (fun h => absurd hlt h)]
              rw [Finset.prod_eq_single a]
              · simp
              · intro l _ hla; simp [hla]
              · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hlt⟩) h
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hlt)]
              refine Finset.prod_eq_one fun l hl => ?_
              have hne : l ≠ a := fun h => hlt (h ▸ (Finset.mem_filter.mp hl).2)
              simp [hne]
        simp_rw [hsplit_r]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
        simp only [↓reduceIte]
        have herase : (∏ r ∈ Finset.univ.erase a, if r = a then
              ∏ l ∈ Finset.univ.filter (fun l : Fin m => a < l), f l
            else if r < a then f r else 1) =
            ∏ r ∈ Finset.univ.filter (fun r : Fin m => r < a), f r := by
          have hsub : (Finset.univ.filter fun r : Fin m => r < a) ⊆ Finset.univ.erase a := by
            intro r hr; exact Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_filter.mp hr).2, Finset.mem_univ _⟩
          rw [← Finset.prod_subset hsub]
          · refine Finset.prod_congr rfl fun r hr => ?_
            have hlt : r < a := (Finset.mem_filter.mp hr).2
            simp [ne_of_lt hlt, hlt]
          · intro r hr hnot
            have hne : r ≠ a := (Finset.mem_erase.mp hr).1
            have hnlt : ¬ r < a := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            simp [hne, hnlt]
        rw [herase, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun q : Fin m => a < q)]
        congr 1
        have hpart : (Finset.univ.filter fun q : Fin m => ¬ a < q) =
            insert a (Finset.univ.filter fun q : Fin m => q < a) := by
          ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro h; rcases lt_or_eq_of_le (not_lt.mp h) with hlt | rfl
            · exact Or.inr hlt
            · exact Or.inl rfl
          · rintro (rfl | hlt) <;> [exact lt_irrefl _; exact not_lt.mpr hlt.le]
        rw [hpart, Finset.prod_insert (by simp), hfa, one_mul]
      have hRHS_pair : (∏ r : Fin m, ∏ l ∈ Finset.univ.filter (fun l : Fin m => r < l),
            pairOf (y r) (y l) ^ e' r l) =
          (∏ r : Fin m, ∏ l ∈ Finset.univ.filter (fun l : Fin m => r < l),
            pairOf (y r) (y l) ^ W.e r l) *
          (∏ q : Fin m, pairOf (y i₀) (y q) ^ (s * W.e j₀ q)) := by
        rw [← hline i₀ (fun q => pairOf (y i₀) (y q) ^ (s * W.e j₀ q))
          (by rw [pairOf_self, one_zpow])]
        simp_rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun l hl => ?_
        have hrl : r ≠ l := ne_of_lt (Finset.mem_filter.mp hl).2
        dsimp only [e']
        by_cases hr : r = i₀
        · rw [hr] at hrl ⊢
          have hli : l ≠ i₀ := Ne.symm hrl
          simp only [hli, and_false, ↓reduceIte, zpow_add]
        · by_cases hl' : l = i₀
          · rw [hl']
            have hsw : pairOf (y r) (y i₀) ^ (s * W.e r j₀) = pairOf (y i₀) (y r) ^ (s * W.e j₀ r) := by
              rw [pairOf_swap, inv_zpow, ← zpow_neg, W.e_skew r j₀, mul_neg]
            simp only [hr, false_and, ↓reduceIte, zpow_add, hsw]
          · simp [hr, hl']
      rw [hLHS, hRHS_pair, hline j₀ (fun q => pairOf (y i₀) (y q) ^ (s * W.e j₀ q))
        (by rw [W.e_diag, mul_zero, zpow_zero])]
    rw [hb_eq, he_eq]
    exact comm_collect_aux _ _ _ _ _
  refine ⟨W', ⟨rfl, ?_⟩, fun _ => rfl, fun _ _ => rfl⟩
  let eG : G × (Fin m → G) ≃ G × (Fin m → G) :=
    (Equiv.refl G).prodCongr
      ⟨trY (-s), trY s,
        fun y => by rw [htr_comp, add_neg_cancel, htr_zero],
        fun y => by rw [htr_comp, neg_add_cancel, htr_zero]⟩
  refine Nat.card_congr (eG.subtypeEquiv fun ⟨x, y⟩ => ?_)
  change W.eval h3 x y = 1 ↔ W'.eval h3 x (trY (-s) y) = 1
  have h1 := heq x (trY (-s) y)
  rw [htr_comp, add_neg_cancel, htr_zero] at h1
  rw [h1]

/-! ### Alternating Smith normal form and `x`-row pair reduction -/

/-- A `WordForm` is in alternating Smith normal form with `q` pairs (`2 * q ≤ m`) and diagonal
entries `diag : Fin q → ℤ` (positive, dividing each other in order, and zero `x`-row on the
second letter of every pair). -/
@[expose] def IsSmithForm {m : ℕ} (W : WordForm m) (q : ℕ) (hq : 2 * q ≤ m)
    (diag : Fin q → ℤ) : Prop :=
  (∀ k : Fin q, 0 < diag k) ∧
  (∀ k₁ k₂ : Fin q, k₁ ≤ k₂ → diag k₁ ∣ diag k₂) ∧
  (∀ r l : Fin m, r < l →
    W.e r l = if h : r.val % 2 = 0 ∧ l.val = r.val + 1 ∧ r.val / 2 < q
      then diag ⟨r.val / 2, h.2.2⟩ else 0) ∧
  (∀ k : Fin q, W.b ⟨2 * k.val + 1, by omega⟩ = 0)

/-- Prefix invariant during alternating Smith elimination: the first `k` blocks are in Smith form
and divide every entry in the remaining submatrix `≥ 2 * k`. -/
private def SmithPrefix {m : ℕ} (k : ℕ) (hk : 2 * k ≤ m) (W : WordForm m) : Prop :=
  (∀ r : Fin k, 0 < W.e ⟨2 * r.val, by omega⟩ ⟨2 * r.val + 1, by omega⟩) ∧
  (∀ r₁ r₂ : Fin k, r₁ ≤ r₂ →
    W.e ⟨2 * r₁.val, by omega⟩ ⟨2 * r₁.val + 1, by omega⟩ ∣
      W.e ⟨2 * r₂.val, by omega⟩ ⟨2 * r₂.val + 1, by omega⟩) ∧
  (∀ r : Fin k, ∀ i j : Fin m, 2 * k ≤ i.val → 2 * k ≤ j.val →
    W.e ⟨2 * r.val, by omega⟩ ⟨2 * r.val + 1, by omega⟩ ∣ W.e i j) ∧
  (∀ i j : Fin m, i.val < 2 * k → i < j →
    W.e i j = if h : i.val % 2 = 0 ∧ j.val = i.val + 1
      then W.e ⟨2 * (i.val / 2), by omega⟩ ⟨2 * (i.val / 2) + 1, by omega⟩ else 0)

private theorem smithPrefix_zero {m : ℕ} (W : WordForm m) :
    SmithPrefix 0 (Nat.zero_le m) W :=
  ⟨fun r => Fin.elim0 r, fun r => Fin.elim0 r, fun r => Fin.elim0 r,
   fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩

private theorem smithPrefix_perm {m k : ℕ} {hk : 2 * k ≤ m} {W W' : WordForm m}
    (hpre : SmithPrefix k hk W) {σ : Equiv.Perm (Fin m)}
    (hfix : ∀ x : Fin m, x.val < 2 * k → σ x = x)
    (he : ∀ i j, W'.e i j = W.e (σ i) (σ j)) : SmithPrefix k hk W' := by
  have hge : ∀ x : Fin m, 2 * k ≤ x.val → 2 * k ≤ (σ x).val := by
    intro x hx
    by_contra hlt
    push Not at hlt
    have h1 := σ.injective (hfix (σ x) hlt)
    omega
  refine ⟨fun r => ?_, fun r₁ r₂ hle => ?_, fun r i j hi hj => ?_, fun i j hi hij => ?_⟩
  · rw [he, hfix _ (by dsimp; omega), hfix _ (by dsimp; omega)]
    exact hpre.1 r
  · rw [he, he, hfix _ (by dsimp; omega), hfix _ (by dsimp; omega),
      hfix _ (by dsimp; omega), hfix _ (by dsimp; omega)]
    exact hpre.2.1 r₁ r₂ hle
  · rw [he, he, hfix _ (by dsimp; omega), hfix _ (by dsimp; omega)]
    exact hpre.2.2.1 r (σ i) (σ j) (hge i hi) (hge j hj)
  · rw [he, hfix i hi]
    by_cases hj : j.val < 2 * k
    · rw [hfix j hj, hpre.2.2.2 i j hi hij]
      split_ifs with h
      · rw [he, hfix _ (by dsimp; omega), hfix _ (by dsimp; omega)]
      · rfl
    · have hjge : 2 * k ≤ (σ j).val := hge j (by omega)
      have hlt : i < σ j := by change i.val < (σ j).val; omega
      rw [hpre.2.2.2 i (σ j) hi hlt]
      have h1 : ¬ (i.val % 2 = 0 ∧ (σ j).val = i.val + 1) := by omega
      have h2 : ¬ (i.val % 2 = 0 ∧ j.val = i.val + 1) := by omega
      simp [h1, h2]

private theorem smithPrefix_negCoord {m k : ℕ} {hk : 2 * k ≤ m} {W W' : WordForm m}
    (hpre : SmithPrefix k hk W) {i₀ : Fin m} (hi₀ : 2 * k ≤ i₀.val)
    (he : ∀ i j, W'.e i j = (if i = i₀ then -1 else 1) * (if j = i₀ then -1 else 1) * W.e i j) :
    SmithPrefix k hk W' := by
  have hne : ∀ x : Fin m, x.val < 2 * k → x ≠ i₀ := fun x hx h => by subst h; omega
  refine ⟨fun r => ?_, fun r₁ r₂ hle => ?_, fun r i j hi hj => ?_, fun i j hi hij => ?_⟩
  · rw [he, ite_eq_right_iff.mpr (fun h => absurd h (hne _ (by dsimp; omega))),
      ite_eq_right_iff.mpr (fun h => absurd h (hne _ (by dsimp; omega))), one_mul, one_mul]
    exact hpre.1 r
  · rw [he, he,
      ite_eq_right_iff.mpr (fun h => absurd h (hne _ (by dsimp; omega))),
      ite_eq_right_iff.mpr (fun h => absurd h (hne _ (by dsimp; omega))),
      ite_eq_right_iff.mpr (fun h => absurd h (hne _ (by dsimp; omega))),
      ite_eq_right_iff.mpr (fun h => absurd h (hne _ (by dsimp; omega)))]
    simpa using hpre.2.1 r₁ r₂ hle
  · rw [he, he,
      ite_eq_right_iff.mpr (fun h => absurd h (hne _ (by dsimp; omega))),
      ite_eq_right_iff.mpr (fun h => absurd h (hne _ (by dsimp; omega))), one_mul, one_mul]
    exact dvd_mul_of_dvd_right (hpre.2.2.1 r i j hi hj) _
  · rw [he, ite_eq_right_iff.mpr (fun h => absurd h (hne i hi)), one_mul, hpre.2.2.2 i j hi hij]
    split_ifs with h1 h2
    · subst h1; omega
    · ring
    · rw [one_mul, he,
        ite_eq_right_iff.mpr (fun h => absurd h (hne _ (by dsimp; omega))),
        ite_eq_right_iff.mpr (fun h => absurd h (hne _ (by dsimp; omega))), one_mul, one_mul]
    · ring

private theorem smithPrefix_transvect {m k : ℕ} {hk : 2 * k ≤ m} {W W' : WordForm m}
    (hpre : SmithPrefix k hk W) {i₀ j₀ : Fin m} (hi₀ : 2 * k ≤ i₀.val) (hj₀ : 2 * k ≤ j₀.val)
    (s : ℤ)
    (he : ∀ r l, W'.e r l =
      if r = i₀ ∧ l = i₀ then 0
      else if r = i₀ then W.e i₀ l + s * W.e j₀ l
      else if l = i₀ then W.e r i₀ + s * W.e r j₀
      else W.e r l) : SmithPrefix k hk W' := by
  have hne : ∀ x : Fin m, x.val < 2 * k → x ≠ i₀ := fun x hx h => by subst h; omega
  have hzero_cross : ∀ x y : Fin m, x.val < 2 * k → 2 * k ≤ y.val → W.e x y = 0 := by
    intro x y hx hy
    have hlt : x < y := by change x.val < y.val; omega
    rw [hpre.2.2.2 x y hx hlt]
    have hnot : ¬ (x.val % 2 = 0 ∧ y.val = x.val + 1) := by omega
    simp [hnot]
  refine ⟨fun r => ?_, fun r₁ r₂ hle => ?_, fun r i j hi hj => ?_, fun i j hi hij => ?_⟩
  · rw [he]
    have h1 := hne ⟨2 * r.val, by omega⟩ (by dsimp; omega)
    have h2 := hne ⟨2 * r.val + 1, by omega⟩ (by dsimp; omega)
    simp only [h1, h2, false_and, ↓reduceIte]
    exact hpre.1 r
  · rw [he, he]
    have h1 := hne ⟨2 * r₁.val, by omega⟩ (by dsimp; omega)
    have h2 := hne ⟨2 * r₁.val + 1, by omega⟩ (by dsimp; omega)
    have h3' := hne ⟨2 * r₂.val, by omega⟩ (by dsimp; omega)
    have h4 := hne ⟨2 * r₂.val + 1, by omega⟩ (by dsimp; omega)
    simp only [h1, h2, h3', h4, false_and, ↓reduceIte]
    exact hpre.2.1 r₁ r₂ hle
  · rw [he, he]
    have h1 := hne ⟨2 * r.val, by omega⟩ (by dsimp; omega)
    have h2 := hne ⟨2 * r.val + 1, by omega⟩ (by dsimp; omega)
    simp only [h1, h2, false_and, ↓reduceIte]
    split_ifs
    · exact dvd_zero _
    · exact dvd_add (hpre.2.2.1 r i₀ j hi₀ hj) (dvd_mul_of_dvd_right (hpre.2.2.1 r j₀ j hj₀ hj) s)
    · exact dvd_add (hpre.2.2.1 r i i₀ hi hi₀) (dvd_mul_of_dvd_right (hpre.2.2.1 r i j₀ hi hj₀) s)
    · exact hpre.2.2.1 r i j hi hj
  · rw [he]
    have h1 := hne i hi
    simp only [h1, false_and, ↓reduceIte]
    by_cases hj : j = i₀
    · rw [hj, ite_eq_left_iff.mpr (fun h => absurd rfl h), hzero_cross i i₀ hi hi₀,
        hzero_cross i j₀ hi hj₀, mul_zero, add_zero]
      have hnot : ¬ (i.val % 2 = 0 ∧ i₀.val = i.val + 1) := by omega
      simp [hnot]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hj), hpre.2.2.2 i j hi hij]
      split_ifs with h
      · rw [he]
        have ha := hne ⟨2 * (i.val / 2), by omega⟩ (by dsimp; omega)
        have hb := hne ⟨2 * (i.val / 2) + 1, by omega⟩ (by dsimp; omega)
        simp only [ha, hb, false_and, ↓reduceIte]
      · rfl

private theorem clearRow_p0 {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) {m k : ℕ} (hk' : 2 * (k + 1) ≤ m) :
    ∀ (L : ℕ) (hL : L ≤ m) (W : WordForm m),
      SmithPrefix k (by omega) W →
      0 < W.e ⟨2 * k, by omega⟩ ⟨2 * k + 1, by omega⟩ →
      (∀ l : Fin m, 2 * k + 2 ≤ l.val →
        W.e ⟨2 * k, by omega⟩ ⟨2 * k + 1, by omega⟩ ∣ W.e ⟨2 * k, by omega⟩ l ∧
        W.e ⟨2 * k, by omega⟩ ⟨2 * k + 1, by omega⟩ ∣ W.e ⟨2 * k + 1, by omega⟩ l) →
      ∃ W' : WordForm m, SameFibre h3 W W' ∧ SmithPrefix k (by omega) W' ∧
        W'.e ⟨2 * k, by omega⟩ ⟨2 * k + 1, by omega⟩ =
          W.e ⟨2 * k, by omega⟩ ⟨2 * k + 1, by omega⟩ ∧
        (∀ l : Fin m, 2 * k + 2 ≤ l.val → l.val < L → W'.e ⟨2 * k, by omega⟩ l = 0) ∧
        (∀ l : Fin m, 2 * k + 2 ≤ l.val →
          W'.e ⟨2 * k, by omega⟩ ⟨2 * k + 1, by omega⟩ ∣ W'.e ⟨2 * k, by omega⟩ l ∧
          W'.e ⟨2 * k, by omega⟩ ⟨2 * k + 1, by omega⟩ ∣ W'.e ⟨2 * k + 1, by omega⟩ l) := by
  intro L
  induction L with
  | zero =>
    intro _ W hpre _ hdiv
    exact ⟨W, SameFibre.refl W, hpre, rfl, fun l _ hlt => by omega, hdiv⟩
  | succ L ih =>
    intro hL W hpre hpos hdiv
    obtain ⟨W₁, hsf₁, hpre₁, hd₁, hclr₁, hdiv₁⟩ := ih (by omega) W hpre hpos hdiv
    by_cases hge : 2 * k + 2 ≤ L
    · let l₀ : Fin m := ⟨L, by omega⟩
      let p0 : Fin m := ⟨2 * k, by omega⟩
      let p1 : Fin m := ⟨2 * k + 1, by omega⟩
      have hne1 : l₀ ≠ p1 := fun h => by have := congrArg Fin.val h; simp [l₀, p1] at this; omega
      have hne0 : l₀ ≠ p0 := fun h => by have := congrArg Fin.val h; simp [l₀, p0] at this; omega
      set d := W₁.e p0 p1
      have hdvd0 : d ∣ W₁.e p0 l₀ := (hdiv₁ l₀ hge).1
      let s : ℤ := -(W₁.e p0 l₀ / d)
      obtain ⟨W₂, hsf₂, _, he₂⟩ := exists_wordForm_transvect h3 W₁ hne1 s
      have hpre₂ : SmithPrefix k (by omega) W₂ :=
        smithPrefix_transvect hpre₁ (by simp [l₀]; omega) (by simp [p1]) s he₂
      have hd₂ : W₂.e p0 p1 = d := by rw [he₂]; simp [hne0.symm, hne1.symm, d]
      refine ⟨W₂, hsf₁.trans hsf₂, hpre₂, hd₂.trans hd₁, ?_, ?_⟩
      · intro l hl hlt
        change W₂.e p0 l = 0
        rw [he₂]
        by_cases hll : l = l₀
        · subst hll
          simp only [hne0.symm, false_and, ↓reduceIte, s]
          have hmul : d * (W₁.e p0 l₀ / d) = W₁.e p0 l₀ := Int.mul_ediv_cancel' hdvd0
          linear_combination -hmul
        · simp only [hne0.symm, hll, false_and, ↓reduceIte]
          exact hclr₁ l hl (by have : l.val ≠ L := fun h => hll (Fin.ext h); omega)
      · intro l hl
        change W₂.e p0 p1 ∣ W₂.e p0 l ∧ W₂.e p0 p1 ∣ W₂.e p1 l
        rw [hd₂, he₂, he₂]
        have hp0_ne : p0 ≠ l₀ := hne0.symm
        have hp1_ne : p1 ≠ l₀ := hne1.symm
        by_cases hll : l = l₀
        · subst hll
          simp only [hp0_ne, hp1_ne, false_and, ↓reduceIte, W₁.e_diag, mul_zero, add_zero]
          refine ⟨?_, (hdiv₁ l₀ hl).2⟩
          have hmul : d * (W₁.e p0 l₀ / d) = W₁.e p0 l₀ := Int.mul_ediv_cancel' hdvd0
          have hz : W₁.e p0 l₀ + s * d = 0 := by dsimp only [s]; linear_combination -hmul
          rw [hz]; exact dvd_zero _
        · simp only [hp0_ne, hp1_ne, hll, false_and, ↓reduceIte]
          exact hdiv₁ l hl
    · exact ⟨W₁, hsf₁, hpre₁, hd₁, fun l hl hlt => hclr₁ l hl (by omega), hdiv₁⟩

private theorem clearRow_p1 {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) {m k : ℕ} (hk' : 2 * (k + 1) ≤ m) :
    ∀ (L : ℕ) (hL : L ≤ m) (W : WordForm m),
      SmithPrefix k (by omega) W →
      0 < W.e ⟨2 * k, by omega⟩ ⟨2 * k + 1, by omega⟩ →
      (∀ l : Fin m, 2 * k + 2 ≤ l.val → W.e ⟨2 * k, by omega⟩ l = 0) →
      (∀ l : Fin m, 2 * k + 2 ≤ l.val →
        W.e ⟨2 * k, by omega⟩ ⟨2 * k + 1, by omega⟩ ∣ W.e ⟨2 * k + 1, by omega⟩ l) →
      ∃ W' : WordForm m, SameFibre h3 W W' ∧ SmithPrefix k (by omega) W' ∧
        W'.e ⟨2 * k, by omega⟩ ⟨2 * k + 1, by omega⟩ =
          W.e ⟨2 * k, by omega⟩ ⟨2 * k + 1, by omega⟩ ∧
        (∀ l : Fin m, 2 * k + 2 ≤ l.val → W'.e ⟨2 * k, by omega⟩ l = 0) ∧
        (∀ l : Fin m, 2 * k + 2 ≤ l.val → l.val < L → W'.e ⟨2 * k + 1, by omega⟩ l = 0) ∧
        (∀ l : Fin m, 2 * k + 2 ≤ l.val →
          W'.e ⟨2 * k, by omega⟩ ⟨2 * k + 1, by omega⟩ ∣ W'.e ⟨2 * k + 1, by omega⟩ l) := by
  intro L
  induction L with
  | zero =>
    intro _ W hpre _ h0 hdiv
    exact ⟨W, SameFibre.refl W, hpre, rfl, h0, fun _ _ hlt => by omega, hdiv⟩
  | succ L ih =>
    intro hL W hpre hpos h0 hdiv
    obtain ⟨W₁, hsf₁, hpre₁, hd₁, h0₁, hclr₁, hdiv₁⟩ := ih (by omega) W hpre hpos h0 hdiv
    by_cases hge : 2 * k + 2 ≤ L
    · let l₀ : Fin m := ⟨L, by omega⟩
      let p0 : Fin m := ⟨2 * k, by omega⟩
      let p1 : Fin m := ⟨2 * k + 1, by omega⟩
      have hne0 : l₀ ≠ p0 := fun h => by have := congrArg Fin.val h; simp [l₀, p0] at this; omega
      have hne1 : l₀ ≠ p1 := fun h => by have := congrArg Fin.val h; simp [l₀, p1] at this; omega
      set d := W₁.e p0 p1
      have hdvd1 : d ∣ W₁.e p1 l₀ := hdiv₁ l₀ hge
      let s : ℤ := W₁.e p1 l₀ / d
      obtain ⟨W₂, hsf₂, _, he₂⟩ := exists_wordForm_transvect h3 W₁ hne0 s
      have hpre₂ : SmithPrefix k (by omega) W₂ :=
        smithPrefix_transvect hpre₁ (by simp [l₀]; omega) (by simp [p0]) s he₂
      have hd₂ : W₂.e p0 p1 = d := by rw [he₂]; simp [hne0.symm, hne1.symm, d]
      refine ⟨W₂, hsf₁.trans hsf₂, hpre₂, hd₂.trans hd₁, ?_, ?_, ?_⟩
      · intro l hl
        change W₂.e p0 l = 0
        rw [he₂]
        by_cases hll : l = l₀
        · subst hll; simp [hne0.symm, W₁.e_diag]; exact h0₁ l₀ hl
        · simp [hne0.symm, hll]; exact h0₁ l hl
      · intro l hl hlt
        change W₂.e p1 l = 0
        rw [he₂]
        by_cases hll : l = l₀
        · subst hll
          simp only [hne1.symm, false_and, ↓reduceIte, W₁.e_skew p0 p1, s]
          have hmul : d * (W₁.e p1 l₀ / d) = W₁.e p1 l₀ := Int.mul_ediv_cancel' hdvd1
          linear_combination -hmul
        · simp only [hne1.symm, hll, false_and, ↓reduceIte]
          exact hclr₁ l hl (by have : l.val ≠ L := fun h => hll (Fin.ext h); omega)
      · intro l hl
        change W₂.e p0 p1 ∣ W₂.e p1 l
        rw [hd₂, he₂]
        by_cases hll : l = l₀
        · subst hll
          simp only [hne1.symm, false_and, ↓reduceIte, W₁.e_skew p0 p1, s]
          have hmul : d * (W₁.e p1 l₀ / d) = W₁.e p1 l₀ := Int.mul_ediv_cancel' hdvd1
          refine ⟨0, ?_⟩
          linear_combination -hmul
        · simp only [hne1.symm, hll, false_and, ↓reduceIte]
          exact hdiv₁ l hl
    · exact ⟨W₁, hsf₁, hpre₁, hd₁, h0₁, fun l hl hlt => hclr₁ l hl (by omega), hdiv₁⟩

private theorem smithPrefix_step {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) {m k : ℕ} (hk : 2 * k ≤ m) :
    ∀ (M : ℕ) (W : WordForm m), SmithPrefix k hk W →
      (∃ i j : Fin m, 2 * k ≤ i.val ∧ 2 * k ≤ j.val ∧ W.e i j ≠ 0 ∧ (W.e i j).natAbs ≤ M) →
      ∃ (hk' : 2 * (k + 1) ≤ m) (W' : WordForm m), SameFibre h3 W W' ∧ SmithPrefix (k + 1) hk' W' := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro W hpre ⟨i₀, j₀, hi₀, hj₀, hne, hle⟩
    have hij₀ : i₀ ≠ j₀ := fun h => hne (by subst h; exact W.e_diag _)
    have hk' : 2 * (k + 1) ≤ m := by
      have h1 : i₀.val < m := i₀.isLt
      have h2 : j₀.val < m := j₀.isLt
      have h3' : i₀.val ≠ j₀.val := fun h => hij₀ (Fin.ext h)
      omega
    let p0 : Fin m := ⟨2 * k, by omega⟩
    let p1 : Fin m := ⟨2 * k + 1, by omega⟩
    have hp01 : p0 ≠ p1 := fun h => by have := congrArg Fin.val h; simp [p0, p1] at this
    let σ₁ : Equiv.Perm (Fin m) := Equiv.swap p0 i₀
    let j₁ : Fin m := σ₁.symm j₀
    have hj₁_ne : j₁ ≠ p0 := by
      intro h
      have h1 := congrArg σ₁ h
      simp only [j₁, Equiv.apply_symm_apply, σ₁, Equiv.swap_apply_left] at h1
      exact hij₀ h1.symm
    have hj₁_ge : 2 * k ≤ j₁.val := by
      dsimp only [j₁, σ₁]
      by_cases h1 : j₀ = p0
      · rw [h1]; simp [hi₀]
      · by_cases h2 : j₀ = i₀
        · exact absurd h2.symm hij₀
        · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, hj₀]
    let σ : Equiv.Perm (Fin m) := (Equiv.swap p1 j₁).trans σ₁
    have hσ_fix : ∀ x : Fin m, x.val < 2 * k → σ x = x := by
      intro x hx
      have hx_p0 : x ≠ p0 := fun h => by subst h; simp [p0] at hx
      have hx_i0 : x ≠ i₀ := fun h => by subst h; omega
      have hx_p1 : x ≠ p1 := fun h => by subst h; simp [p1] at hx
      have hx_j1 : x ≠ j₁ := fun h => by subst h; omega
      simp [σ, σ₁, Equiv.swap_apply_of_ne_of_ne hx_p1 hx_j1,
        Equiv.swap_apply_of_ne_of_ne hx_p0 hx_i0]
    have hσ_p0 : σ p0 = i₀ := by
      simp [σ, σ₁, Equiv.swap_apply_of_ne_of_ne hp01 hj₁_ne.symm]
    have hσ_p1 : σ p1 = j₀ := by simp [σ, j₁]
    obtain ⟨W₁, hsf₁, _, he₁⟩ := exists_wordForm_perm h3 W σ
    have hpre₁ : SmithPrefix k hk W₁ := smithPrefix_perm hpre hσ_fix he₁
    have hW₁_val : W₁.e p0 p1 = W.e i₀ j₀ := by rw [he₁, hσ_p0, hσ_p1]
    have hex_pos : ∃ W₂ : WordForm m, SameFibre h3 W₁ W₂ ∧ SmithPrefix k hk W₂ ∧
        0 < W₂.e p0 p1 ∧ (W₂.e p0 p1).natAbs ≤ M := by
      by_cases hgt : 0 < W₁.e p0 p1
      · exact ⟨W₁, SameFibre.refl W₁, hpre₁, hgt, by rw [hW₁_val]; exact hle⟩
      · obtain ⟨W₂, hsf₂, _, he₂⟩ := exists_wordForm_negCoord h3 W₁ p0
        have hpre₂ := smithPrefix_negCoord hpre₁ (by simp [p0]) he₂
        have hv₂ : W₂.e p0 p1 = -W₁.e p0 p1 := by rw [he₂]; simp [hp01.symm]
        refine ⟨W₂, hsf₂, hpre₂, ?_, ?_⟩
        · rw [hv₂]; rw [hW₁_val] at hgt ⊢; omega
        · rw [hv₂, Int.natAbs_neg, hW₁_val]; exact hle
    obtain ⟨W₂, hsf₂, hpre₂, hd_pos, hd_le⟩ := hex_pos
    set d := W₂.e p0 p1
    by_cases hdiv_row : ∀ l : Fin m, 2 * k + 2 ≤ l.val → d ∣ W₂.e p0 l ∧ d ∣ W₂.e p1 l
    · obtain ⟨W₃, hsf₃, hpre₃, hd₃, hclr0, hdiv₃⟩ :=
        clearRow_p0 h3 hk' m le_rfl W₂ hpre₂ hd_pos hdiv_row
      have hd₃_pos : 0 < W₃.e p0 p1 := by rw [hd₃]; exact hd_pos
      obtain ⟨W₄, hsf₄, hpre₄, hd₄, h0₄, h1₄, _⟩ :=
        clearRow_p1 h3 hk' m le_rfl W₃ hpre₃ hd₃_pos (fun l hl => hclr0 l hl l.isLt)
          (fun l hl => (hdiv₃ l hl).2)
      have hd₄_eq : W₄.e p0 p1 = d := hd₄.trans hd₃
      by_cases hdiv_sub : ∀ r l : Fin m, 2 * k + 2 ≤ r.val → 2 * k + 2 ≤ l.val → d ∣ W₄.e r l
      · refine ⟨hk', W₄, (hsf₁.trans hsf₂).trans (hsf₃.trans hsf₄), ?_, ?_, ?_, ?_⟩
        · intro r
          by_cases hr : r.val < k
          · exact hpre₄.1 ⟨r.val, hr⟩
          · have hrk : r.val = k := by omega
            have ha : (⟨2 * r.val, by omega⟩ : Fin m) = p0 := Fin.ext (by simp [p0, hrk])
            have hb : (⟨2 * r.val + 1, by omega⟩ : Fin m) = p1 := Fin.ext (by simp [p1, hrk])
            rw [ha, hb, hd₄_eq]; exact hd_pos
        · intro r₁ r₂ hle'
          by_cases h2 : r₂.val < k
          · exact hpre₄.2.1 ⟨r₁.val, by omega⟩ ⟨r₂.val, h2⟩ hle'
          · have hr2 : r₂.val = k := by omega
            have ha₂ : (⟨2 * r₂.val, by omega⟩ : Fin m) = p0 := Fin.ext (by simp [p0, hr2])
            have hb₂ : (⟨2 * r₂.val + 1, by omega⟩ : Fin m) = p1 := Fin.ext (by simp [p1, hr2])
            rw [ha₂, hb₂]
            by_cases h1 : r₁.val < k
            · exact hpre₄.2.2.1 ⟨r₁.val, h1⟩ p0 p1 (by simp [p0]) (by simp [p1])
            · have hr1 : r₁.val = k := by omega
              have ha₁ : (⟨2 * r₁.val, by omega⟩ : Fin m) = p0 := Fin.ext (by simp [p0, hr1])
              have hb₁ : (⟨2 * r₁.val + 1, by omega⟩ : Fin m) = p1 := Fin.ext (by simp [p1, hr1])
              rw [ha₁, hb₁]
        · intro r i j hi hj
          by_cases hr : r.val < k
          · exact hpre₄.2.2.1 ⟨r.val, hr⟩ i j (by omega) (by omega)
          · have hrk : r.val = k := by omega
            have ha : (⟨2 * r.val, by omega⟩ : Fin m) = p0 := Fin.ext (by simp [p0, hrk])
            have hb : (⟨2 * r.val + 1, by omega⟩ : Fin m) = p1 := Fin.ext (by simp [p1, hrk])
            rw [ha, hb, hd₄_eq]
            exact hdiv_sub i j (by omega) (by omega)
        · intro i j hi hij
          by_cases hi' : i.val < 2 * k
          · exact hpre₄.2.2.2 i j hi' hij
          · by_cases hi0 : i = p0
            · subst hi0
              by_cases hj1 : j = p1
              · subst hj1
                have hcond : p0.val % 2 = 0 ∧ p1.val = p0.val + 1 := by simp [p0, p1]
                simp only [hcond, and_self, ↓reduceDIte]
                congr 1 <;> ext <;> simp [p0, p1]
              · have hjge : 2 * k + 2 ≤ j.val := by
                  have hlt : 2 * k < j.val := Fin.lt_def.mp hij
                  have hne' : j.val ≠ 2 * k + 1 := fun h => hj1 (Fin.ext h)
                  omega
                have hnot : ¬ (p0.val % 2 = 0 ∧ j.val = p0.val + 1) := by simp [p0]; omega
                simp only [hnot, ↓reduceDIte]
                exact h0₄ j hjge
            · have hi1 : i = p1 := Fin.ext (by
                have : i.val ≠ 2 * k := fun h => hi0 (Fin.ext h)
                change i.val = 2 * k + 1
                omega)
              subst hi1
              have hjge : 2 * k + 2 ≤ j.val := by
                have hlt : 2 * k + 1 < j.val := Fin.lt_def.mp hij
                omega
              have hnot : ¬ (p1.val % 2 = 0 ∧ j.val = p1.val + 1) := by simp [p1]
              simp only [hnot, ↓reduceDIte]
              exact h1₄ j hjge j.isLt
      · push Not at hdiv_sub
        obtain ⟨r, l, hr, hl, hndvd⟩ := hdiv_sub
        have hr_ne : p0 ≠ r := fun h => by subst h; simp [p0] at hr
        obtain ⟨W₅, hsf₅, _, he₅⟩ := exists_wordForm_transvect h3 W₄ hr_ne 1
        have hpre₅ : SmithPrefix k hk W₅ := smithPrefix_transvect hpre₄ (by simp [p0]) (by omega) 1 he₅
        have hp0_l : W₅.e p0 l = W₄.e r l := by
          have hl_ne : l ≠ p0 := fun h => by subst h; simp [p0] at hl
          have h40 : W₄.e p0 l = 0 := h0₄ l hl
          rw [he₅]; simp [hl_ne, h40]
        have hp0_p1 : W₅.e p0 p1 = d := by
          have hr_p1 : W₄.e r p1 = 0 := by rw [W₄.e_skew, h1₄ r hr r.isLt, neg_zero]
          rw [he₅]; simp [hp01.symm, hr_p1, hd₄_eq]
        have hl_ne1 : l ≠ p1 := fun h => by subst h; simp [p1] at hl
        let s : ℤ := -(W₅.e p0 l / d)
        obtain ⟨W₆, hsf₆, _, he₆⟩ := exists_wordForm_transvect h3 W₅ hl_ne1 s
        have hpre₆ : SmithPrefix k hk W₆ := smithPrefix_transvect hpre₅ (by omega) (by simp [p1]) s he₆
        have hrem : W₆.e p0 l = W₄.e r l % d := by
          have hl_ne0 : p0 ≠ l := fun h => by subst h; simp [p0] at hl
          rw [he₆]; simp only [hl_ne0, false_and, ↓reduceIte, hp0_l, hp0_p1, s]
          have := Int.emod_def (W₄.e r l) d
          linear_combination -this
        have hrem_ne : W₆.e p0 l ≠ 0 := by rw [hrem]; exact fun h => hndvd (Int.dvd_of_emod_eq_zero h)
        have hrem_lt : (W₆.e p0 l).natAbs < M := by
          rw [hrem]
          have h0 := Int.emod_nonneg (W₄.e r l) (ne_of_gt hd_pos)
          have h1 := Int.emod_lt_of_pos (W₄.e r l) hd_pos
          omega
        obtain ⟨hk'', W₇, hsf₇, hpre₇⟩ := ih (W₆.e p0 l).natAbs hrem_lt W₆ hpre₆
          ⟨p0, l, by simp [p0], by omega, hrem_ne, le_rfl⟩
        exact ⟨hk'', W₇, (((hsf₁.trans hsf₂).trans (hsf₃.trans hsf₄)).trans (hsf₅.trans hsf₆)).trans hsf₇,
          hpre₇⟩
    · push Not at hdiv_row
      obtain ⟨l, hl, hfail⟩ := hdiv_row
      have hl_ne0 : l ≠ p0 := fun h => by subst h; simp [p0] at hl
      have hl_ne1 : l ≠ p1 := fun h => by subst h; simp [p1] at hl
      by_cases h0 : d ∣ W₂.e p0 l
      · have h1 : ¬ d ∣ W₂.e p1 l := fun h => hfail h0 h
        let s : ℤ := W₂.e p1 l / d
        obtain ⟨W₃, hsf₃, _, he₃⟩ := exists_wordForm_transvect h3 W₂ hl_ne0 s
        have hpre₃ := smithPrefix_transvect hpre₂ (by omega) (by simp [p0]) s he₃
        have hrem : W₃.e p1 l = W₂.e p1 l % d := by
          rw [he₃]; simp only [hl_ne1.symm, false_and, ↓reduceIte, W₂.e_skew p0 p1, s]
          have := Int.emod_def (W₂.e p1 l) d
          linear_combination -this
        have hrem_ne : W₃.e p1 l ≠ 0 := by rw [hrem]; exact fun h => h1 (Int.dvd_of_emod_eq_zero h)
        have hrem_lt : (W₃.e p1 l).natAbs < M := by
          rw [hrem]
          have ha := Int.emod_nonneg (W₂.e p1 l) (ne_of_gt hd_pos)
          have hb := Int.emod_lt_of_pos (W₂.e p1 l) hd_pos
          omega
        obtain ⟨hk'', W₄, hsf₄, hpre₄⟩ := ih (W₃.e p1 l).natAbs hrem_lt W₃ hpre₃
          ⟨p1, l, by simp [p1], by omega, hrem_ne, le_rfl⟩
        exact ⟨hk'', W₄, ((hsf₁.trans hsf₂).trans hsf₃).trans hsf₄, hpre₄⟩
      · let s : ℤ := -(W₂.e p0 l / d)
        obtain ⟨W₃, hsf₃, _, he₃⟩ := exists_wordForm_transvect h3 W₂ hl_ne1 s
        have hpre₃ := smithPrefix_transvect hpre₂ (by omega) (by simp [p1]) s he₃
        have hrem : W₃.e p0 l = W₂.e p0 l % d := by
          rw [he₃]; simp only [hl_ne0.symm, false_and, ↓reduceIte, s]
          have := Int.emod_def (W₂.e p0 l) d
          linear_combination -this
        have hrem_ne : W₃.e p0 l ≠ 0 := by rw [hrem]; exact fun h => h0 (Int.dvd_of_emod_eq_zero h)
        have hrem_lt : (W₃.e p0 l).natAbs < M := by
          rw [hrem]
          have ha := Int.emod_nonneg (W₂.e p0 l) (ne_of_gt hd_pos)
          have hb := Int.emod_lt_of_pos (W₂.e p0 l) hd_pos
          omega
        obtain ⟨hk'', W₄, hsf₄, hpre₄⟩ := ih (W₃.e p0 l).natAbs hrem_lt W₃ hpre₃
          ⟨p0, l, by simp [p0], by omega, hrem_ne, le_rfl⟩
        exact ⟨hk'', W₄, ((hsf₁.trans hsf₂).trans hsf₃).trans hsf₄, hpre₄⟩

private theorem clearPairB {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) {m q : ℕ} (hq : 2 * q ≤ m)
    (diag : Fin q → ℤ) (k : Fin q) :
    ∀ (M : ℕ) (W : WordForm m),
      (∀ r l : Fin m, r < l →
        W.e r l = if h : r.val % 2 = 0 ∧ l.val = r.val + 1 ∧ r.val / 2 < q
          then diag ⟨r.val / 2, h.2.2⟩ else 0) →
      (W.b ⟨2 * k.val, by omega⟩).natAbs + (W.b ⟨2 * k.val + 1, by omega⟩).natAbs ≤ M →
      ∃ W' : WordForm m, SameFibre h3 W W' ∧
        (∀ r l, W'.e r l = W.e r l) ∧
        (∀ i : Fin m, i.val ≠ 2 * k.val → i.val ≠ 2 * k.val + 1 → W'.b i = W.b i) ∧
        W'.b ⟨2 * k.val + 1, by omega⟩ = 0 := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro W heW hM
    let p0 : Fin m := ⟨2 * k.val, by omega⟩
    let p1 : Fin m := ⟨2 * k.val + 1, by omega⟩
    have hp01 : p0 ≠ p1 := fun h => by have := congrArg Fin.val h; simp [p0, p1] at this
    have he_out : ∀ x : Fin m, x ≠ p0 → x ≠ p1 → W.e p0 x = 0 ∧ W.e p1 x = 0 := by
      intro x hx0 hx1
      have hsub : ∀ a b : Fin m, a ≠ b →
          ¬ (a.val % 2 = 0 ∧ b.val = a.val + 1 ∧ a.val / 2 < q) →
          ¬ (b.val % 2 = 0 ∧ a.val = b.val + 1 ∧ b.val / 2 < q) → W.e a b = 0 := by
        intro a b hab h1 h2
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · rw [heW a b hlt]; simp [h1]
        · rw [W.e_skew, heW b a hgt]; simp [h2]
      have hx0v : x.val ≠ 2 * k.val := fun h => hx0 (Fin.ext h)
      have hx1v : x.val ≠ 2 * k.val + 1 := fun h => hx1 (Fin.ext h)
      refine ⟨hsub p0 x hx0.symm (by simp [p0]; omega) (by simp [p0]; omega),
        hsub p1 x hx1.symm (by simp [p1]) (by simp [p1]; omega)⟩
    by_cases hb1 : W.b p1 = 0
    · exact ⟨W, SameFibre.refl W, fun _ _ => rfl, fun _ _ _ => rfl, hb1⟩
    · by_cases hb0 : W.b p0 = 0
      · obtain ⟨W₁, hsf₁, hb₁, he₁⟩ := exists_wordForm_perm h3 W (Equiv.swap p0 p1)
        obtain ⟨W₂, hsf₂, hb₂, he₂⟩ := exists_wordForm_negCoord h3 W₁ p0
        have he₂_eq : ∀ r l, W₂.e r l = W.e r l := by
          intro r l
          rw [he₂, he₁]
          by_cases hr0 : r = p0
          · subst hr0
            by_cases hl1 : l = p1
            · subst hl1
              simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, hp01.symm, ↓reduceIte]
              rw [W.e_skew p0 p1]; ring
            · by_cases hl0 : l = p0
              · subst hl0; simp [W.e_diag]
              · simp [Equiv.swap_apply_of_ne_of_ne hl0 hl1, (he_out l hl0 hl1).1, (he_out l hl0 hl1).2]
          · by_cases hr1 : r = p1
            · subst hr1
              by_cases hl0 : l = p0
              · subst hl0
                simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, hp01.symm, ↓reduceIte]
                rw [W.e_skew p0 p1]; ring
              · by_cases hl1 : l = p1
                · subst hl1; simp [W.e_diag]
                · simp [Equiv.swap_apply_of_ne_of_ne hl0 hl1, (he_out l hl0 hl1).1, (he_out l hl0 hl1).2]
            · by_cases hl0 : l = p0
              · subst hl0
                simp only [hr0, ↓reduceIte, Equiv.swap_apply_left,
                  Equiv.swap_apply_of_ne_of_ne hr0 hr1]
                rw [W.e_skew p1 r, W.e_skew p0 r, (he_out r hr0 hr1).1, (he_out r hr0 hr1).2]
                ring
              · by_cases hl1 : l = p1
                · subst hl1
                  simp only [hr0, hl0, ↓reduceIte, Equiv.swap_apply_right,
                    Equiv.swap_apply_of_ne_of_ne hr0 hr1]
                  rw [W.e_skew p0 r, W.e_skew p1 r, (he_out r hr0 hr1).1, (he_out r hr0 hr1).2]
                  ring
                · simp [hr0, hl0, Equiv.swap_apply_of_ne_of_ne hr0 hr1, Equiv.swap_apply_of_ne_of_ne hl0 hl1]
        refine ⟨W₂, hsf₁.trans hsf₂, he₂_eq, ?_, ?_⟩
        · intro i hi0 hi1
          have h0' : i ≠ p0 := fun h => hi0 (by subst h; rfl)
          have h1' : i ≠ p1 := fun h => hi1 (by subst h; rfl)
          rw [hb₂, ite_eq_right_iff.mpr (fun h => absurd h h0'), hb₁,
            Equiv.swap_apply_of_ne_of_ne h0' h1']
        · rw [hb₂, ite_eq_right_iff.mpr (fun h => absurd h hp01.symm), hb₁,
            Equiv.swap_apply_right, hb0]
      · have htrans_pres : ∀ {a b : Fin m} (hab : a ≠ b) (hpair : (a = p0 ∧ b = p1) ∨ (a = p1 ∧ b = p0))
            (s : ℤ) (W' : WordForm m),
            (∀ r l, W'.e r l =
              if r = a ∧ l = a then 0
              else if r = a then W.e a l + s * W.e b l
              else if l = a then W.e r a + s * W.e r b
              else W.e r l) →
            ∀ r l, W'.e r l = W.e r l := by
          intro a b hab hpair s W' he' r l
          rw [he']
          by_cases hra : r = a
          · subst r
            by_cases hla : l = a
            · subst l; simp [W.e_diag]
            · simp only [hla, and_false, ↓reduceIte]
              by_cases hlb : l = b
              · subst l; simp [W.e_diag]
              · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · simp [(he_out l hla hlb).2]
                · simp [(he_out l hlb hla).1]
          · by_cases hla : l = a
            · subst l
              simp only [hra, false_and, ↓reduceIte]
              by_cases hrb : r = b
              · subst r; simp [W.e_diag]
              · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rw [W.e_skew p1 r, (he_out r hra hrb).2]; simp
                · rw [W.e_skew p0 r, (he_out r hrb hra).1]; simp
            · simp [hra, hla]
        by_cases hle : (W.b p1).natAbs ≤ (W.b p0).natAbs
        · let s : ℤ := -(W.b p0 / W.b p1)
          obtain ⟨W₁, hsf₁, hb₁, he₁⟩ := exists_wordForm_transvect h3 W hp01 s
          have he₁_eq := htrans_pres hp01 (Or.inl ⟨rfl, rfl⟩) s W₁ he₁
          have hrem : W₁.b p0 = W.b p0 % W.b p1 := by
            rw [hb₁]; simp only [↓reduceIte, s]
            have := Int.emod_def (W.b p0) (W.b p1)
            linear_combination -this
          have hlt : (W₁.b p0).natAbs + (W₁.b p1).natAbs < M := by
            rw [hrem, hb₁, ite_eq_right_iff.mpr (fun h => absurd h hp01.symm)]
            have ha := Int.emod_nonneg (W.b p0) hb1
            have hb := Int.emod_lt (W.b p0) hb1
            have hM' : (W.b p0).natAbs + (W.b p1).natAbs ≤ M := hM
            omega
          obtain ⟨W₂, hsf₂, he₂, hb₂, hzero⟩ := ih ((W₁.b p0).natAbs + (W₁.b p1).natAbs) hlt W₁
            (fun r l h => by rw [he₁_eq]; exact heW r l h) le_rfl
          refine ⟨W₂, hsf₁.trans hsf₂, fun r l => (he₂ r l).trans (he₁_eq r l), ?_, hzero⟩
          intro i hi0 hi1
          have h0' : i ≠ p0 := fun h => hi0 (by subst h; rfl)
          rw [hb₂ i hi0 hi1, hb₁, ite_eq_right_iff.mpr (fun h => absurd h h0')]
        · let s : ℤ := -(W.b p1 / W.b p0)
          obtain ⟨W₁, hsf₁, hb₁, he₁⟩ := exists_wordForm_transvect h3 W hp01.symm s
          have he₁_eq := htrans_pres hp01.symm (Or.inr ⟨rfl, rfl⟩) s W₁ he₁
          have hrem : W₁.b p1 = W.b p1 % W.b p0 := by
            rw [hb₁]; simp only [↓reduceIte, s]
            have := Int.emod_def (W.b p1) (W.b p0)
            linear_combination -this
          have hlt : (W₁.b p0).natAbs + (W₁.b p1).natAbs < M := by
            rw [hrem, hb₁, ite_eq_right_iff.mpr (fun h => absurd h hp01)]
            have ha := Int.emod_nonneg (W.b p1) hb0
            have hb := Int.emod_lt (W.b p1) hb0
            have hM' : (W.b p0).natAbs + (W.b p1).natAbs ≤ M := hM
            omega
          obtain ⟨W₂, hsf₂, he₂, hb₂, hzero⟩ := ih ((W₁.b p0).natAbs + (W₁.b p1).natAbs) hlt W₁
            (fun r l h => by rw [he₁_eq]; exact heW r l h) le_rfl
          refine ⟨W₂, hsf₁.trans hsf₂, fun r l => (he₂ r l).trans (he₁_eq r l), ?_, hzero⟩
          intro i hi0 hi1
          have h1' : i ≠ p1 := fun h => hi1 (by subst h; rfl)
          rw [hb₂ i hi0 hi1, hb₁, ite_eq_right_iff.mpr (fun h => absurd h h1')]

/-- Any `WordForm m` can be brought into alternating Smith normal form with zero `x`-row
coefficient on the second letter of every pair. -/
theorem exists_smith_wordForm {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) {m : ℕ} (W : WordForm m) :
    ∃ (W' : WordForm m) (q : ℕ) (hq : 2 * q ≤ m) (diag : Fin q → ℤ),
      SameFibre h3 W W' ∧ IsSmithForm W' q hq diag := by
  have hloop : ∀ (rem k : ℕ) (hk : 2 * k ≤ m), m - 2 * k ≤ rem →
      ∀ W₀ : WordForm m, SmithPrefix k hk W₀ →
      ∃ (W₁ : WordForm m) (q : ℕ) (hq : 2 * q ≤ m),
        SameFibre h3 W₀ W₁ ∧ SmithPrefix q hq W₁ ∧
        (∀ i j : Fin m, 2 * q ≤ i.val → 2 * q ≤ j.val → W₁.e i j = 0) := by
    intro rem
    induction rem with
    | zero =>
      intro k hk hrem W₀ hpre
      exact ⟨W₀, k, hk, SameFibre.refl W₀, hpre, fun i _ hi => by omega⟩
    | succ rem ih =>
      intro k hk hrem W₀ hpre
      by_cases hex : ∃ i j : Fin m, 2 * k ≤ i.val ∧ 2 * k ≤ j.val ∧ W₀.e i j ≠ 0
      · obtain ⟨i, j, hi, hj, hne⟩ := hex
        obtain ⟨hk', W₁, hsf₁, hpre₁⟩ := smithPrefix_step h3 hk (W₀.e i j).natAbs W₀ hpre
          ⟨i, j, hi, hj, hne, le_rfl⟩
        obtain ⟨W₂, q, hq, hsf₂, hpre₂, hzero⟩ := ih (k + 1) hk' (by omega) W₁ hpre₁
        exact ⟨W₂, q, hq, hsf₁.trans hsf₂, hpre₂, hzero⟩
      · push Not at hex
        exact ⟨W₀, k, hk, SameFibre.refl W₀, hpre, hex⟩
  obtain ⟨W₁, q, hq, hsf₁, hpre₁, hzero₁⟩ :=
    hloop m 0 (Nat.zero_le m) (by omega) W (smithPrefix_zero W)
  let diag : Fin q → ℤ := fun k => W₁.e ⟨2 * k.val, by omega⟩ ⟨2 * k.val + 1, by omega⟩
  have hmat₁ : ∀ r l : Fin m, r < l →
      W₁.e r l = if h : r.val % 2 = 0 ∧ l.val = r.val + 1 ∧ r.val / 2 < q
        then diag ⟨r.val / 2, h.2.2⟩ else 0 := by
    intro r l hrl
    by_cases hr : r.val < 2 * q
    · rw [hpre₁.2.2.2 r l hr hrl]
      by_cases h1 : r.val % 2 = 0 ∧ l.val = r.val + 1
      · have h2 : r.val / 2 < q := by omega
        simp [h1, h2, diag]
      · have h1' : ¬ (r.val % 2 = 0 ∧ l.val = r.val + 1 ∧ r.val / 2 < q) :=
          fun h => h1 ⟨h.1, h.2.1⟩
        simp [h1, h1']
    · have hl : 2 * q ≤ l.val := by have : r.val < l.val := hrl; omega
      have hnot : ¬ (r.val % 2 = 0 ∧ l.val = r.val + 1 ∧ r.val / 2 < q) := by omega
      simp [hnot, hzero₁ r l (by omega) hl]
  have hclearB : ∀ (t : ℕ) (ht : t ≤ q),
      ∃ W₂ : WordForm m, SameFibre h3 W₁ W₂ ∧
        (∀ r l, W₂.e r l = W₁.e r l) ∧
        (∀ k : Fin q, k.val < t → W₂.b ⟨2 * k.val + 1, by omega⟩ = 0) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨W₁, SameFibre.refl W₁, fun _ _ => rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    | succ t ih =>
      intro ht
      obtain ⟨W₂, hsf₂, he₂, hb₂⟩ := ih (by omega)
      let kt : Fin q := ⟨t, ht⟩
      obtain ⟨W₃, hsf₃, he₃, hb₃, hz₃⟩ := clearPairB h3 hq diag kt
        ((W₂.b ⟨2 * kt.val, by omega⟩).natAbs + (W₂.b ⟨2 * kt.val + 1, by omega⟩).natAbs) W₂
        (fun r l h => by rw [he₂]; exact hmat₁ r l h) le_rfl
      refine ⟨W₃, hsf₂.trans hsf₃, fun r l => (he₃ r l).trans (he₂ r l), fun k hk => ?_⟩
      by_cases hkt : k.val = t
      · have hk_eq : k = kt := Fin.ext hkt
        subst hk_eq; exact hz₃
      · rw [hb₃ _ (by dsimp [kt]; omega) (by dsimp [kt]; omega)]
        exact hb₂ k (by omega)
  obtain ⟨W₂, hsf₂, he₂, hb₂⟩ := hclearB q le_rfl
  refine ⟨W₂, q, hq, diag, hsf₁.trans hsf₂, hpre₁.1, hpre₁.2.1, ?_, fun k => hb₂ k k.isLt⟩
  intro r l hrl
  rw [he₂]
  exact hmat₁ r l hrl

end AmitClass3Rank2

