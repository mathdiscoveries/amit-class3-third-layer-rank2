/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Sylow

/-!
# Palomar Challenge: identity fibres of word maps on nilpotent groups of class at most three

A partial case of the Amit conjecture, which stays open in general. Definitions verbatim
as in `AmitClass3Rank2/Defs.lean`; two compared theorems, matched by `Solution.lean` via
`comparator.json`:
1. `amit_class_three_rank_two_third_layer`
2. `amit_class_three_cyclic_third_layer`
-/

@[expose] public section

namespace AmitClass3Rank2

/-- `D` is cyclic, or isomorphic to `C_p × C_p`. -/
def CyclicOrElementaryRankTwo (p : ℕ) (D : Type*) [Group D] : Prop :=
  IsCyclic D ∨ Nonempty (D ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))

/-- The third lower central term `[[S, S], S]` of a subgroup `S` of `G`. -/
def thirdLayer {G : Type*} [Group G] (S : Subgroup G) : Subgroup G := ⁅⁅S, S⁆, S⁆

/-- The `k`-tuples `g` of elements of `G` with `w(g) = 1`. -/
def identityFibre (G : Type*) [Group G] {k : ℕ} (w : FreeGroup (Fin k)) : Set (Fin k → G) :=
  {g | FreeGroup.lift g w = 1}

/-- Let `G` be a finite nilpotent group of class at most three. Suppose that for every prime
`p` and every Sylow `p`-subgroup `P`, the subgroup `[[P, P], P]` is cyclic or isomorphic to
`C_p × C_p`. Then every word `w` in `k ≥ 1` letters has at least `|G| ^ (k - 1)` solutions
of `w = 1` in `G ^ k`. -/
theorem amit_class_three_rank_two_third_layer
    (G : Type*) [Group G] [Finite G] [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 3)
    (hlayer : ∀ p : ℕ, p.Prime → ∀ P : Sylow p G,
      CyclicOrElementaryRankTwo p (thirdLayer (P : Subgroup G)))
    (k : ℕ) (hk : 1 ≤ k) (w : FreeGroup (Fin k)) :
    Nat.card G ^ (k - 1) ≤ Nat.card (identityFibre G w) := by
  sorry

/-- The same bound when the third lower central term `[[G, G], G]` is itself cyclic. -/
theorem amit_class_three_cyclic_third_layer
    (G : Type*) [Group G] [Finite G] [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 3)
    (hlayer : IsCyclic (thirdLayer (⊤ : Subgroup G)))
    (k : ℕ) (hk : 1 ≤ k) (w : FreeGroup (Fin k)) :
    Nat.card G ^ (k - 1) ≤ Nat.card (identityFibre G w) := by
  sorry

end AmitClass3Rank2
