/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.IntermAveragingCore
public import AmitClass3Rank2.IntermAveragingT3
public import AmitClass3Rank2.IntermAveragingT4
public import AmitClass3Rank2.IntermParams

/-!
# Branch 3, appendix §27.4: Averaging lemmas for `betaPlus` (`t = 3` and `t = 4, s = 5`)

Public entry point re-exporting `validWeight`, `avg_three_forms`, and `avg_four_forms_five`, and
specializing them directly to the intermediate-layer pairing `betaPlus p h3 r : Lspace →ₗ Lspace →ₗ
Pspace` from `AmitClass3Rank2.IntermParams`:

* `exists_validWeight_betaPlus_t3`: `tI p h3 r = 3`, `4 ≤ sI p G r`, `3 ≤ mI p h3 r`, all `p ≥ 2`.
* `exists_validWeight_betaPlus_t4_s5`: `tI p h3 r = 4`, `sI p G r = 5`, `4 ≤ mI p h3 r`, all
  `p ≥ 2`.
-/

public section

namespace AmitClass3Rank2

open scoped BigOperators

/-- Specialization of `avg_three_forms` to `betaPlus p h3 r` (`tI = 3`, `4 ≤ sI`, `3 ≤ mI`, all
primes `p ≥ 2`). -/
theorem exists_validWeight_betaPlus_t3 {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ)
    (ht : tI p h3 r = 3) (hs : 4 ≤ sI p G r) (hm : 3 ≤ mI p h3 r) :
    letI : Fintype (Lspace p G r) := Fintype.ofFinite (Lspace p G r)
    ∃ wt : Lspace p G r → ℕ, (∀ y, validWeight (betaPlus p h3 r) (mI p h3 r) (wt y) y) ∧
      p ^ (sI p G r + 7) ≤ ∑ y : Lspace p G r, wt y :=
  avg_three_forms (betaPlus p h3 r) (betaPlus_self p h3 r) (betaPlus_span_eq_top p h3 r)
    hs ht hm

/-- Specialization of `avg_four_forms_five` to `betaPlus p h3 r` (`tI = 4`, `sI = 5`, `4 ≤ mI`,
all primes `p ≥ 2`). -/
theorem exists_validWeight_betaPlus_t4_s5 {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (r : ℕ)
    (ht : tI p h3 r = 4) (hs : sI p G r = 5) (hm : 4 ≤ mI p h3 r) :
    letI : Fintype (Lspace p G r) := Fintype.ofFinite (Lspace p G r)
    ∃ wt : Lspace p G r → ℕ, (∀ y, validWeight (betaPlus p h3 r) (mI p h3 r) (wt y) y) ∧
      p ^ (sI p G r + 7) ≤ ∑ y : Lspace p G r, wt y := by
  rw [hs]
  exact avg_four_forms_five (betaPlus p h3 r) (betaPlus_self p h3 r) (betaPlus_span_eq_top p h3 r)
    hs ht hm

end AmitClass3Rank2
