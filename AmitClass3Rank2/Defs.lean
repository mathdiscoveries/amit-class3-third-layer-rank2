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
# Definitions for the class-three identity-fibre bound

The three definitions used by the compared statements, verbatim as in `Challenge.lean`.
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

end AmitClass3Rank2
