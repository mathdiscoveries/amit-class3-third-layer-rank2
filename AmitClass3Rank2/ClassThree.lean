/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.Reduction
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.GroupTheory.Subgroup.Center

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Subgroup.Finsupp
import Mathlib.Data.Fintype.BigOperators

/-!
# Commutators in class at most three

When the third layer `[[G, G], G]` is central, the commutator `[z, x]` with `z` in the derived
subgroup is a homomorphism in each variable to the centre. The derived subgroup is therefore
abelian, and the value of a word of the derived subgroup of the free group is a product of
powers of the commutators `[g_i, g_j]` and `[[g_i, g_j], g_l]`, with exponents that do not
depend on the tuple `g`.
-/

public section

namespace AmitClass3Rank2

open scoped commutatorElement IsMulCommutative

variable {G : Type*} [Group G]

/-- In class at most three the third layer is central. -/
theorem thirdLayer_top_le_center [Group.IsNilpotent G] (h : Group.nilpotencyClass G ≤ 3) :
    thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G := by
  have h3 := Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr h
  rw [Subgroup.lowerCentralSeries_succ _ 2, Subgroup.lowerCentralSeries_succ _ 1,
    Subgroup.lowerCentralSeries_succ _ 0, Subgroup.lowerCentralSeries_zero] at h3
  exact Subgroup.commutator_top_right_eq_bot_iff_le_center.mp h3

theorem bracket_mem (x y : G) : ⁅x, y⁆ ∈ commutator G := by
  rw [commutator_def]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)

/-! ### The commutator with an element of the derived subgroup -/

section Central

variable (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
include h3

theorem bracket_mem_center {z : G} (hz : z ∈ commutator G) (x : G) :
    ⁅z, x⁆ ∈ Subgroup.center G := by
  rw [commutator_def] at hz
  exact h3 (Subgroup.commutator_mem_commutator hz (Subgroup.mem_top x))

theorem bracket_mul_right {z : G} (hz : z ∈ commutator G) (x y : G) :
    ⁅z, x * y⁆ = ⁅z, x⁆ * ⁅z, y⁆ := by
  have hy := Subgroup.mem_center_iff.mp (bracket_mem_center h3 hz y) x
  rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc ⁅z, x⁆ x, hy, ← mul_assoc,
    mul_inv_cancel_right]

theorem bracket_mul_left (z : G) {z' : G} (hz' : z' ∈ commutator G) (x : G) :
    ⁅z * z', x⁆ = ⁅z, x⁆ * ⁅z', x⁆ := by
  have h1 := Subgroup.mem_center_iff.mp (bracket_mem_center h3 hz' x) z
  have h2 := Subgroup.mem_center_iff.mp (bracket_mem_center h3 hz' x) ⁅z, x⁆
  rw [commutatorElement_mul_left_eq_conj_mul, h1, mul_inv_cancel_right, h2]

/-- The commutator `[z, x]` for `z` in the derived subgroup, as a homomorphism in each
variable to the centre. -/
def layerHom : commutator G →* G →* Subgroup.center G :=
  MonoidHom.mk' (fun z => MonoidHom.mk'
    (fun x => ⟨⁅(z : G), x⁆, bracket_mem_center h3 z.2 x⟩)
    (fun x y => Subtype.ext (bracket_mul_right h3 z.2 x y)))
    (fun z z' => MonoidHom.ext fun x => Subtype.ext (bracket_mul_left h3 z z'.2 x))

theorem coe_layerHom (z : commutator G) (x : G) : (layerHom h3 z x : G) = ⁅(z : G), x⁆ := by
  unfold layerHom
  rfl

theorem bracket_inv_left {z : G} (hz : z ∈ commutator G) (x : G) : ⁅z⁻¹, x⁆ = ⁅z, x⁆⁻¹ := by
  have h : layerHom h3 (⟨z, hz⟩⁻¹) x = (layerHom h3 ⟨z, hz⟩ x)⁻¹ := by
    rw [map_inv, MonoidHom.inv_apply]
  have h' := congrArg Subtype.val h
  rw [coe_layerHom, Subgroup.coe_inv, Subgroup.coe_inv, coe_layerHom] at h'
  exact h'

theorem bracket_inv_right {z : G} (hz : z ∈ commutator G) (x : G) : ⁅z, x⁻¹⁆ = ⁅z, x⁆⁻¹ := by
  have h' := congrArg Subtype.val (map_inv (layerHom h3 ⟨z, hz⟩) x)
  rw [coe_layerHom, Subgroup.coe_inv, coe_layerHom] at h'
  exact h'

/-- The derived subgroup is abelian. -/
theorem bracket_eq_one {z a : G} (hz : z ∈ commutator G) (ha : a ∈ commutator G) :
    ⁅z, a⁆ = 1 := by
  have h := MonoidHom.mem_ker.mp
    (Abelianization.commutator_subset_ker (layerHom h3 ⟨z, hz⟩) ha)
  have h' := congrArg Subtype.val h
  rw [coe_layerHom] at h'
  exact h'

/-- The derived subgroup with its commutative group structure. -/
@[expose, reducible]
def derivedCommGroup : CommGroup (commutator G) where
  toGroup := inferInstance
  mul_comm a b :=
    Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mp (bracket_eq_one h3 a.2 b.2))

end Central

/-! ### The values of a word of the derived subgroup -/

/-- The commutator of two elements, in the derived subgroup. -/
@[expose] def pairOf (x y : G) : commutator G := ⟨⁅x, y⁆, bracket_mem x y⟩

/-- The triple commutator of three elements, in the derived subgroup. -/
@[expose] def tripleOf (x y z : G) : commutator G := ⟨⁅⁅x, y⁆, z⁆, bracket_mem ⁅x, y⁆ z⟩

theorem coe_pairOf (x y : G) : (pairOf x y : G) = ⁅x, y⁆ := by
  unfold pairOf
  rfl

theorem coe_tripleOf (x y z : G) : (tripleOf x y z : G) = ⁅⁅x, y⁆, z⁆ := by
  unfold tripleOf
  rfl

variable {k : ℕ}

/-- The functions of a tuple generated by the triple commutators of its entries. -/
def tripleSpan (G : Type*) [Group G] (k : ℕ) : Subgroup ((Fin k → G) → G) :=
  Subgroup.closure (Set.range fun (q : Fin k × Fin k × Fin k) (g : Fin k → G) =>
    ⁅⁅g q.1, g q.2.1⁆, g q.2.2⁆)

/-- The functions of a tuple generated by the commutators and the triple commutators of its
entries. -/
def wordSpan (G : Type*) [Group G] (k : ℕ) : Subgroup ((Fin k → G) → G) :=
  Subgroup.closure (Set.range (Sum.elim
    (fun (q : Fin k × Fin k) (g : Fin k → G) => ⁅g q.1, g q.2⁆)
    (fun (q : Fin k × Fin k × Fin k) (g : Fin k → G) => ⁅⁅g q.1, g q.2.1⁆, g q.2.2⁆)))

theorem triple_mem_tripleSpan (i j l : Fin k) :
    (fun g : Fin k → G => ⁅⁅g i, g j⁆, g l⁆) ∈ tripleSpan G k := by
  unfold tripleSpan
  exact Subgroup.subset_closure ⟨(i, j, l), rfl⟩

theorem pair_mem_wordSpan (i j : Fin k) :
    (fun g : Fin k → G => ⁅g i, g j⁆) ∈ wordSpan G k := by
  unfold wordSpan
  exact Subgroup.subset_closure ⟨Sum.inl (i, j), rfl⟩

theorem tripleSpan_le_wordSpan : tripleSpan G k ≤ wordSpan G k := by
  unfold tripleSpan wordSpan
  refine Subgroup.closure_mono ?_
  rintro _ ⟨q, rfl⟩
  exact ⟨Sum.inr q, rfl⟩

theorem apply_mem_of_mem_wordSpan {φ : (Fin k → G) → G} (h : φ ∈ wordSpan G k)
    (g : Fin k → G) : φ g ∈ commutator G := by
  unfold wordSpan at h
  induction h using Subgroup.closure_induction with
  | mem φ hφ =>
    obtain ⟨q | q, rfl⟩ := hφ
    · exact bracket_mem _ _
    · exact bracket_mem _ _
  | one => exact one_mem _
  | mul φ ψ _ _ hφ hψ => exact mul_mem hφ hψ
  | inv φ _ hφ => exact inv_mem hφ

section Span

variable (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
include h3

theorem bracket_letter_mem_tripleSpan {φ : (Fin k → G) → G} (h : φ ∈ wordSpan G k)
    (l : Fin k) : (fun g => ⁅φ g, g l⁆) ∈ tripleSpan G k := by
  have h' := h
  unfold wordSpan at h'
  induction h' using Subgroup.closure_induction with
  | mem φ hφ =>
    obtain ⟨q | q, rfl⟩ := hφ
    · exact triple_mem_tripleSpan q.1 q.2 l
    · have : (fun g : Fin k → G => ⁅⁅⁅g q.1, g q.2.1⁆, g q.2.2⁆, g l⁆) = 1 := by
        funext g
        have hc := bracket_mem_center h3 (bracket_mem (g q.1) (g q.2.1)) (g q.2.2)
        exact commutatorElement_eq_one_iff_mul_comm.mpr
          (Subgroup.mem_center_iff.mp hc (g l)).symm
      change (fun g : Fin k → G => ⁅⁅⁅g q.1, g q.2.1⁆, g q.2.2⁆, g l⁆) ∈ _
      rw [this]
      exact one_mem _
  | one =>
    have : (fun g : Fin k → G => ⁅(1 : (Fin k → G) → G) g, g l⁆) = 1 := by
      funext g
      exact commutatorElement_one_left (g l)
    rw [this]
    exact one_mem _
  | mul φ ψ hφ hψ ihφ ihψ =>
    have hφ' : φ ∈ wordSpan G k := by unfold wordSpan; exact hφ
    have hψ' : ψ ∈ wordSpan G k := by unfold wordSpan; exact hψ
    have : (fun g : Fin k → G => ⁅(φ * ψ) g, g l⁆) =
        (fun g => ⁅φ g, g l⁆) * fun g => ⁅ψ g, g l⁆ := by
      funext g
      exact bracket_mul_left h3 (φ g)
        (apply_mem_of_mem_wordSpan hψ' g) (g l)
    rw [this]
    exact mul_mem (ihφ hφ') (ihψ hψ')
  | inv φ hφ ihφ =>
    have hφ' : φ ∈ wordSpan G k := by unfold wordSpan; exact hφ
    have : (fun g : Fin k → G => ⁅φ⁻¹ g, g l⁆) = (fun g => ⁅φ g, g l⁆)⁻¹ := by
      funext g
      exact bracket_inv_left h3 (apply_mem_of_mem_wordSpan hφ' g) (g l)
    rw [this]
    exact inv_mem (ihφ hφ')

theorem bracket_word_mem_tripleSpan {φ : (Fin k → G) → G} (h : φ ∈ wordSpan G k)
    (t : FreeGroup (Fin k)) : (fun g => ⁅φ g, FreeGroup.lift g t⁆) ∈ tripleSpan G k := by
  induction t using FreeGroup.induction_on with
  | one =>
    have : (fun g : Fin k → G => ⁅φ g, FreeGroup.lift g 1⁆) = 1 := by
      funext g
      rw [map_one]
      exact commutatorElement_one_right (φ g)
    rw [this]
    exact one_mem _
  | of l =>
    have : (fun g : Fin k → G => ⁅φ g, FreeGroup.lift g (FreeGroup.of l)⁆) =
        fun g => ⁅φ g, g l⁆ := by
      funext g
      rw [FreeGroup.lift_apply_of]
    rw [this]
    exact bracket_letter_mem_tripleSpan h3 h l
  | inv_of l ih =>
    have : (fun g : Fin k → G => ⁅φ g, FreeGroup.lift g (FreeGroup.of l)⁻¹⁆) =
        (fun g => ⁅φ g, FreeGroup.lift g (FreeGroup.of l)⁆)⁻¹ := by
      funext g
      rw [map_inv]
      exact bracket_inv_right h3 (apply_mem_of_mem_wordSpan h g) _
    rw [this]
    exact inv_mem ih
  | mul s t ihs iht =>
    have : (fun g : Fin k → G => ⁅φ g, FreeGroup.lift g (s * t)⁆) =
        (fun g => ⁅φ g, FreeGroup.lift g s⁆) * fun g => ⁅φ g, FreeGroup.lift g t⁆ := by
      funext g
      rw [map_mul]
      exact bracket_mul_right h3 (apply_mem_of_mem_wordSpan h g) _ _
    rw [this]
    exact mul_mem ihs iht

/-- If the commutators of the letters with `t` lie in the span, so do those of all words. -/
theorem bracket_mem_wordSpan_of_letters (t : FreeGroup (Fin k))
    (ht : ∀ i, (fun g : Fin k → G => ⁅g i, FreeGroup.lift g t⁆) ∈ wordSpan G k)
    (u : FreeGroup (Fin k)) :
    (fun g : Fin k → G => ⁅FreeGroup.lift g u, FreeGroup.lift g t⁆) ∈ wordSpan G k := by
  induction u using FreeGroup.induction_on with
  | one =>
    have : (fun g : Fin k → G => ⁅FreeGroup.lift g 1, FreeGroup.lift g t⁆) = 1 := by
      funext g
      rw [map_one]
      exact commutatorElement_one_left _
    rw [this]
    exact one_mem _
  | of l =>
    have : (fun g : Fin k → G => ⁅FreeGroup.lift g (FreeGroup.of l), FreeGroup.lift g t⁆) =
        fun g => ⁅g l, FreeGroup.lift g t⁆ := by
      funext g
      rw [FreeGroup.lift_apply_of]
    rw [this]
    exact ht l
  | inv_of l ih =>
    have hmem := inv_mem ih
    have htr := tripleSpan_le_wordSpan
      (bracket_word_mem_tripleSpan h3 hmem (FreeGroup.of l)⁻¹)
    have : (fun g : Fin k → G =>
          ⁅FreeGroup.lift g (FreeGroup.of l)⁻¹, FreeGroup.lift g t⁆) =
        (fun g => ⁅(fun g : Fin k → G =>
          ⁅FreeGroup.lift g (FreeGroup.of l), FreeGroup.lift g t⁆)⁻¹ g,
            FreeGroup.lift g (FreeGroup.of l)⁻¹⁆)⁻¹ *
          (fun g => ⁅FreeGroup.lift g (FreeGroup.of l), FreeGroup.lift g t⁆)⁻¹ := by
      funext g
      simp only [Pi.mul_apply, Pi.inv_apply, map_inv, commutatorElement_def]
      group
    rw [this]
    exact mul_mem (inv_mem htr) hmem
  | mul s u ihs ihu =>
    have htr := tripleSpan_le_wordSpan (bracket_word_mem_tripleSpan h3 ihu s)
    have : (fun g : Fin k → G => ⁅FreeGroup.lift g (s * u), FreeGroup.lift g t⁆) =
        (fun g => ⁅⁅FreeGroup.lift g u, FreeGroup.lift g t⁆, FreeGroup.lift g s⁆)⁻¹ *
          (fun g => ⁅FreeGroup.lift g u, FreeGroup.lift g t⁆) *
            fun g => ⁅FreeGroup.lift g s, FreeGroup.lift g t⁆ := by
      funext g
      simp only [Pi.mul_apply, Pi.inv_apply, map_mul, commutatorElement_def]
      group
    rw [this]
    exact mul_mem (mul_mem (inv_mem htr) ihu) ihs

theorem bracket_words_mem_wordSpan (u t : FreeGroup (Fin k)) :
    (fun g : Fin k → G => ⁅FreeGroup.lift g u, FreeGroup.lift g t⁆) ∈ wordSpan G k := by
  refine bracket_mem_wordSpan_of_letters h3 t (fun i => ?_) u
  have hi := bracket_mem_wordSpan_of_letters h3 (FreeGroup.of i) (fun j => by
    simp only [FreeGroup.lift_apply_of]
    exact pair_mem_wordSpan j i) t
  have : (fun g : Fin k → G => ⁅g i, FreeGroup.lift g t⁆) =
      (fun g => ⁅FreeGroup.lift g t, FreeGroup.lift g (FreeGroup.of i)⁆)⁻¹ := by
    funext g
    rw [Pi.inv_apply, commutatorElement_inv, FreeGroup.lift_apply_of]
  rw [this]
  exact inv_mem hi

/-- The value function of a word of the derived subgroup lies in the span. -/
theorem lift_mem_wordSpan {v : FreeGroup (Fin k)} (hv : v ∈ commutator (FreeGroup (Fin k))) :
    (fun g : Fin k → G => FreeGroup.lift g v) ∈ wordSpan G k := by
  have hle : commutator (FreeGroup (Fin k)) ≤
      (wordSpan G k).comap (MonoidHom.pi fun g : Fin k → G => FreeGroup.lift g) := by
    rw [commutator_def, Subgroup.commutator_le]
    intro u _ t _
    rw [Subgroup.mem_comap, map_commutatorElement]
    exact bracket_words_mem_wordSpan h3 u t
  exact hle hv

/-- The value of a word of the derived subgroup is a product of powers of commutators and
triple commutators of the entries, with exponents independent of the tuple. -/
theorem exists_pairs_triples {v : FreeGroup (Fin k)}
    (hv : v ∈ commutator (FreeGroup (Fin k))) :
    letI := derivedCommGroup h3
    ∃ (e : Fin k × Fin k → ℤ) (c : Fin k × Fin k × Fin k → ℤ), ∀ g : Fin k → G,
      FreeGroup.lift g v = (((∏ q, pairOf (g q.1) (g q.2) ^ e q) *
        ∏ q, tripleOf (g q.1) (g q.2.1) (g q.2.2) ^ c q : commutator G) : G) := by
  let := derivedCommGroup h3
  let f : (Fin k × Fin k) ⊕ (Fin k × Fin k × Fin k) → (Fin k → G) → commutator G :=
    Sum.elim (fun q g => pairOf (g q.1) (g q.2))
      (fun q g => tripleOf (g q.1) (g q.2.1) (g q.2.2))
  have hspan : wordSpan G k = (Subgroup.closure (Set.range f)).map
      ((commutator G).subtype.compLeft (Fin k → G)) := by
    unfold wordSpan
    rw [MonoidHom.map_closure, ← Set.range_comp]
    congr 2
    funext q
    rcases q with q | q
    · funext g
      exact (coe_pairOf _ _).symm
    · funext g
      exact (coe_tripleOf _ _ _).symm
  have hmem := lift_mem_wordSpan h3 hv
  rw [hspan] at hmem
  obtain ⟨y, hy, hyv⟩ := hmem
  obtain ⟨a, rfl⟩ := Subgroup.exists_of_mem_closure_range f y hy
  refine ⟨fun q => a (Sum.inl q), fun q => a (Sum.inr q), fun g => ?_⟩
  have h := (congrFun hyv g).symm
  refine h.trans (congrArg Subtype.val ?_)
  rw [Fintype.prod_sum_type, Pi.mul_apply, Finset.prod_apply, Finset.prod_apply]
  rfl

end Span

end AmitClass3Rank2
