/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.DescendedBrackets
public import AmitClass3Rank2.PowerDensity
public import AmitClass3Rank2.SmithForm

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Section 11: words whose power absorbs all residual pairs

Let `G` be a finite `p`-group of class at most three with cyclic third layer `D = [[G, G], G]`, and
let `A = [G, G]`. If `a ^ W.e i j = a ^ (W.n * q i j)` on `A` for all `i < j`, the word takes the
value `1` on at least `|G| ^ m` tuples.

1. `commutatorQuotientCommGroup`, `closure_bracketAV`: the abelian group `G ⧸ A`, and the fact that
   the pairing `A × G ⧸ A → D` generates `D`.
2. `fibreBoundWF_of_absorbed_pairs`: the substitution `x ↦ x * ∏ i < j, ⁅y i, y j⁆ ^ (-q i j)` for
   `x ∈ A` removes the residual pairs, and `card_zeros_power_tail_ge` counts the solutions.
3. `fibreBoundWF_of_smith_absorbed`: the case of a word in Smith form.
-/

public section

namespace AmitClass3Rank2

open scoped commutatorElement

/-- The abelian group structure on `G ⧸ [G, G]`, with the group structure of the quotient. -/
@[expose, reducible]
def commutatorQuotientCommGroup (G : Type*) [Group G] : CommGroup (G ⧸ commutator G) where
  toGroup := inferInstance
  mul_comm := (inferInstance : CommGroup (Abelianization G)).mul_comm

/-- The brackets `⁅a, y⁆` with `a ∈ [G, G]` generate the third layer. -/
theorem closure_bracketAV {G : Type*} [Group G]
    (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) :
    Subgroup.closure {d : thirdLayer (⊤ : Subgroup G) |
      ∃ (a : commutator G) (v : G ⧸ commutator G), bracketAV h3 a v = d} = ⊤ := by
  let K : Subgroup (thirdLayer (⊤ : Subgroup G)) :=
    Subgroup.closure {d | ∃ (a : commutator G) (v : G ⧸ commutator G), bracketAV h3 a v = d}
  have hle : thirdLayer (⊤ : Subgroup G) ≤ K.map (thirdLayer (⊤ : Subgroup G)).subtype := by
    change ⁅commutator G, (⊤ : Subgroup G)⁆ ≤ _
    rw [Subgroup.commutator_le]
    intro a ha y _
    exact ⟨bracketAV h3 ⟨a, ha⟩ (QuotientGroup.mk' (commutator G) y),
      Subgroup.subset_closure ⟨⟨a, ha⟩, QuotientGroup.mk' (commutator G) y, rfl⟩, rfl⟩
  refine (Subgroup.eq_top_iff' K).mpr fun d => ?_
  obtain ⟨d', hd', h⟩ := hle d.2
  have hdd : d' = d := Subtype.ext h
  rw [← hdd]; exact hd'

/-- **Section 11 (absorbed residual pairs).** Let `G` be a finite `p`-group of class at most three
with cyclic third layer. If every residual pair exponent `W.e i j` with `i < j` acts on `[G, G]` as
a multiple of `W.n`, then `FibreBoundWF G h3 W` holds. -/
theorem fibreBoundWF_of_absorbed_pairs {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (hcyc : IsCyclic (thirdLayer (⊤ : Subgroup G)))
    {m : ℕ} (W : WordForm m)
    (habsorb : ∀ i j : Fin m, i < j → ∃ q : ℤ, ∀ a : commutator G, a ^ W.e i j = a ^ (W.n * q)) :
    FibreBoundWF G h3 W := by
  let : CommGroup (commutator G) := derivedCommGroup h3
  let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
  let : CommGroup (G ⧸ commutator G) := commutatorQuotientCommGroup G
  have hq_ex : ∀ i j : Fin m, ∃ q : ℤ, i < j → ∀ a : commutator G,
      a ^ W.e i j = a ^ (q * W.n) := fun i j => by
    by_cases h : i < j
    · obtain ⟨q, hq⟩ := habsorb i j h
      exact ⟨q, fun _ a => by rw [hq a, mul_comm]⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose q hq using hq_ex
  let ι : thirdLayer (⊤ : Subgroup G) →* commutator G :=
    Subgroup.inclusion thirdLayer_le_commutator
  let c : Fin m → Fin m → Fin m → ℤ := fun r l s =>
    (if r < l then -(q r l * W.b s) else 0) + W.c (r.succ, l.succ, s.succ)
  have hcount := card_zeros_power_tail_ge (A := commutator G) (D := thirdLayer (⊤ : Subgroup G))
    (V := G ⧸ commutator G) (hP.to_subgroup _) (hP.to_subgroup _) (hP.to_quotient _) hcyc ι
    (Subgroup.inclusion_injective _) (bracketAV h3)
    (fun d v => bracketAV_eq_one_of_mem_thirdLayer h3 (a := ι d) d.2 v) (closure_bracketAV h3)
    (tripleV h3) (fun x y => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) x
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) y
      exact ⟨pairOf x y, fun w => tripleV_eq_bracketAV h3 x y w⟩)
    (tripleV_self h3) (tripleV_jacobi h3) W.n (linTail h3 W.b) W.b (fun _ _ => rfl)
    (cubicTail h3 c) c (fun _ _ _ => rfl)
  let πV : (Fin m → G) →* (Fin m → G ⧸ commutator G) :=
    (QuotientGroup.mk' (commutator G)).compLeft (Fin m)
  let φ : commutator G × (Fin m → G) →* commutator G × (Fin m → G ⧸ commutator G) :=
    MonoidHom.prodMap (MonoidHom.id _) πV
  have hφ : Function.Surjective φ := by
    rintro ⟨x, v⟩
    choose y hy using fun i => QuotientGroup.mk'_surjective (commutator G) (v i)
    exact ⟨(x, y), Prod.ext rfl (funext hy)⟩
  have hpull := (density_of_pullback φ hφ (fun av =>
    av.1 ^ W.n * ι (linTail h3 W.b av.1 av.2 * cubicTail h3 c av.2 av.2 av.2) = 1)
    (Nat.card (commutator G))).mpr (by
      rw [Nat.card_prod]; exact Nat.mul_le_mul_left _ hcount)
  rw [Nat.card_prod] at hpull
  have hG := Nat.le_of_mul_le_mul_left hpull Nat.card_pos
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin] at hG
  refine hG.trans (Nat.card_le_card_of_injective
    (fun xy => ⟨(((xy.1.1 * (pairProd h3 q xy.1.2)⁻¹ : commutator G) : G), xy.1.2), ?_⟩)
    fun a b hab => ?_)
  · rw [eval_mul_pairProd_inv h3 W q hq]
    have h := congrArg (fun z : commutator G => (z : G)) xy.2
    exact h
  · have h : (((a.1.1 * (pairProd h3 q a.1.2)⁻¹ : commutator G) : G), a.1.2) =
        (((b.1.1 * (pairProd h3 q b.1.2)⁻¹ : commutator G) : G), b.1.2) := by
      have h' := congrArg Subtype.val hab; exact h'
    have hy : a.1.2 = b.1.2 := by have h' := congrArg Prod.snd h; exact h'
    have hx : a.1.1 * (pairProd h3 q a.1.2)⁻¹ = b.1.1 * (pairProd h3 q b.1.2)⁻¹ :=
      Subtype.ext (by have h' := congrArg Prod.fst h; exact h')
    rw [hy] at hx
    exact Subtype.ext (Prod.ext (mul_right_cancel hx) hy)

/-- Corollary: `fibreBoundWF_of_absorbed_pairs` applies whenever `W` is in Smith normal form
and either `q = 0`, `¬ p ∣ W.n`, or `Int.gcd W.n (Monoid.exponent (commutator G)) ∣ diag 0`. -/
theorem fibreBoundWF_of_smith_absorbed {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup p G) (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
    (hcyc : IsCyclic (thirdLayer (⊤ : Subgroup G)))
    {m q : ℕ} {hq : 2 * q ≤ m} {diag : Fin q → ℤ} {W : WordForm m}
    (hsmith : IsSmithForm W q hq diag)
    (hcond : q = 0 ∨ ∀ k : Fin q, (Int.gcd W.n (Monoid.exponent (commutator G)) : ℤ) ∣ diag k) :
    FibreBoundWF G h3 W := by
  refine fibreBoundWF_of_absorbed_pairs hP h3 hcyc W fun i j hij => ?_
  rw [hsmith.2.2.1 i j hij]
  split_ifs with h
  · rcases hcond with rfl | hdvd
    · exact absurd h.2.2 (Nat.not_lt_zero _)
    · obtain ⟨c, hc⟩ := hdvd ⟨i.val / 2, h.2.2⟩
      have hbez := Int.gcd_eq_gcd_ab W.n (Monoid.exponent (commutator G))
      refine ⟨Int.gcdA W.n (Monoid.exponent (commutator G)) * c, fun a => ?_⟩
      have hexp : a ^ (Monoid.exponent (commutator G) : ℤ) = 1 := by
        rw [zpow_natCast]; exact Monoid.pow_exponent_eq_one a
      have hdecomp : diag ⟨i.val / 2, h.2.2⟩ =
          W.n * (Int.gcdA W.n (Monoid.exponent (commutator G)) * c) +
          (Monoid.exponent (commutator G) : ℤ) * (Int.gcdB W.n (Monoid.exponent (commutator G)) * c) := by
        rw [hc]
        linear_combination c * hbez
      rw [hdecomp, zpow_add, zpow_mul a (Monoid.exponent (commutator G) : ℤ), hexp, one_zpow, mul_one]
  · exact ⟨0, fun a => by simp⟩

end AmitClass3Rank2
