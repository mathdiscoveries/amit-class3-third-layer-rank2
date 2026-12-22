/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.Defs
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Reduction to Sylow subgroups

The identity-fibre bound passes along isomorphisms, finite products and automorphisms of the
free group. A finite nilpotent group is the product of its Sylow subgroups, so both compared
theorems follow from their `p`-group cases.
-/

public section

namespace AmitClass3Rank2

universe u

variable {G H : Type*} [Group G] [Group H] {k : ℕ}

/-- The bound `|G| ^ (k - 1) ≤ #{g | w(g) = 1}`. -/
@[expose] def FibreBound (G : Type*) [Group G] {k : ℕ} (w : FreeGroup (Fin k)) : Prop :=
  Nat.card G ^ (k - 1) ≤ Nat.card (identityFibre G w)

theorem lift_map (f : G →* H) (g : Fin k → G) (w : FreeGroup (Fin k)) :
    FreeGroup.lift (fun i => f (g i)) w = f (FreeGroup.lift g w) := by
  have h : FreeGroup.lift (fun i => f (g i)) = f.comp (FreeGroup.lift g) :=
    FreeGroup.ext_hom _ _ fun i => by simp
  rw [h, MonoidHom.comp_apply]

theorem mem_identityFibre {g : Fin k → G} {w : FreeGroup (Fin k)} :
    g ∈ identityFibre G w ↔ FreeGroup.lift g w = 1 := Iff.rfl

/-- Identity fibres of isomorphic groups correspond. -/
theorem card_identityFibre_congr (e : G ≃* H) (w : FreeGroup (Fin k)) :
    Nat.card (identityFibre G w) = Nat.card (identityFibre H w) := by
  refine Nat.card_congr ((Equiv.piCongrRight fun _ => e.toEquiv).subtypeEquiv fun g => ?_)
  have h : FreeGroup.lift (fun i => e (g i)) w = e (FreeGroup.lift g w) :=
    lift_map e.toMonoidHom g w
  change FreeGroup.lift g w = 1 ↔ FreeGroup.lift (fun i => e (g i)) w = 1
  rw [h, map_eq_one_iff e e.injective]

theorem FibreBound.congr (e : G ≃* H) {w : FreeGroup (Fin k)} (h : FibreBound G w) :
    FibreBound H w := by
  unfold FibreBound at h ⊢
  rwa [← card_identityFibre_congr e, ← Nat.card_congr e.toEquiv]

/-- The identity fibre of a product is the product of the identity fibres. -/
def identityFibrePi {ι : Type*} (K : ι → Type*) [∀ i, Group (K i)] (w : FreeGroup (Fin k)) :
    identityFibre (∀ i, K i) w ≃ ∀ i, identityFibre (K i) w where
  toFun g i := ⟨fun j => g.1 j i, by
    have h := lift_map (Pi.evalMonoidHom K i) g.1 w
    have hg : FreeGroup.lift g.1 w = 1 := g.2
    rw [hg, map_one] at h
    exact h⟩
  invFun g := ⟨fun j i => (g i).1 j, by
    change FreeGroup.lift _ w = 1
    funext i
    have h := lift_map (Pi.evalMonoidHom K i) (fun j i => (g i).1 j) w
    have hg : FreeGroup.lift (g i).1 w = 1 := (g i).2
    exact h.symm.trans hg⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem FibreBound.pi {ι : Type*} [Finite ι] {K : ι → Type*} [∀ i, Group (K i)]
    {w : FreeGroup (Fin k)} (h : ∀ i, FibreBound (K i) w) : FibreBound (∀ i, K i) w := by
  cases nonempty_fintype ι
  unfold FibreBound at h ⊢
  rw [Nat.card_congr (identityFibrePi K w), Nat.card_pi, Nat.card_pi, ← Finset.prod_pow]
  exact Finset.prod_le_prod fun i _ => h i

/-- A free-group automorphism permutes the tuples and carries one fibre to the other. -/
theorem card_identityFibre_aut (φ : FreeGroup (Fin k) ≃* FreeGroup (Fin k))
    (w : FreeGroup (Fin k)) :
    Nat.card (identityFibre G (φ w)) = Nat.card (identityFibre G w) := by
  have key (ψ : FreeGroup (Fin k) ≃* FreeGroup (Fin k)) (g : Fin k → G)
      (v : FreeGroup (Fin k)) :
      FreeGroup.lift (fun i => FreeGroup.lift g (ψ (FreeGroup.of i))) v =
        FreeGroup.lift g (ψ v) := by
    have h : FreeGroup.lift (fun i => FreeGroup.lift g (ψ (FreeGroup.of i))) =
        (FreeGroup.lift g).comp ψ.toMonoidHom := FreeGroup.ext_hom _ _ fun i => by simp
    rw [h]; rfl
  let e : (Fin k → G) ≃ (Fin k → G) :=
    { toFun := fun g i => FreeGroup.lift g (φ (FreeGroup.of i))
      invFun := fun g i => FreeGroup.lift g (φ.symm (FreeGroup.of i))
      left_inv := fun g => by funext i; simp [key φ g]
      right_inv := fun g => by funext i; simp [key φ.symm g] }
  refine Nat.card_congr (e.subtypeEquiv fun g => ?_)
  change FreeGroup.lift g (φ w) = 1 ↔ FreeGroup.lift (e g) w = 1
  rw [← key φ g w]
  exact Iff.rfl

theorem fibreBound_aut (φ : FreeGroup (Fin k) ≃* FreeGroup (Fin k)) {w : FreeGroup (Fin k)} :
    FibreBound G (φ w) ↔ FibreBound G w := by
  unfold FibreBound
  rw [card_identityFibre_aut]

/-- The bound on every Sylow subgroup gives the bound on a finite nilpotent group. -/
theorem fibreBound_of_sylow [Finite G] [Group.IsNilpotent G] {w : FreeGroup (Fin k)}
    (h : ∀ p : ℕ, p.Prime → ∀ P : Sylow p G, FibreBound (P : Subgroup G) w) :
    FibreBound G w := by
  obtain ⟨e⟩ := ((Group.isNilpotent_of_finite_tfae (G := G)).out 1 5 rfl rfl).mp ‹_›
  refine FibreBound.congr e (FibreBound.pi fun p => FibreBound.pi fun P => ?_)
  exact h p (Nat.prime_of_mem_primeFactors p.2) P

/-- The third lower central term of `S`, formed inside `S`. -/
theorem map_thirdLayer_top (S : Subgroup G) :
    (thirdLayer (⊤ : Subgroup S)).map S.subtype = thirdLayer S := by
  simp only [thirdLayer, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
    Subgroup.range_subtype]

/-- `[[S, S], S]` is the same group whether formed in `S` or in `G`. -/
noncomputable def thirdLayerTopEquiv (S : Subgroup G) :
    thirdLayer (⊤ : Subgroup S) ≃* thirdLayer S :=
  (Subgroup.equivMapOfInjective _ S.subtype S.subtype_injective).trans
    (MulEquiv.subgroupCongr (map_thirdLayer_top S))

theorem CyclicOrElementaryRankTwo.congr {p : ℕ} (e : G ≃* H)
    (h : CyclicOrElementaryRankTwo p G) : CyclicOrElementaryRankTwo p H := by
  rcases h with h | ⟨⟨f⟩⟩
  · exact Or.inl (isCyclic_of_injective e.symm.toMonoidHom e.symm.injective)
  · exact Or.inr ⟨e.symm.trans f⟩

/-- The first compared theorem follows from its `p`-group case. -/
theorem fibreBound_of_pgroup_case
    (main : ∀ (p : ℕ) [Fact p.Prime] (P : Type u) [Group P] [Finite P] [Group.IsNilpotent P],
      IsPGroup p P → Group.nilpotencyClass P ≤ 3 →
      CyclicOrElementaryRankTwo p (thirdLayer (⊤ : Subgroup P)) →
      ∀ (k : ℕ), 1 ≤ k → ∀ w : FreeGroup (Fin k), FibreBound P w)
    (G : Type u) [Group G] [Finite G] [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 3)
    (hlayer : ∀ p : ℕ, p.Prime → ∀ P : Sylow p G,
      CyclicOrElementaryRankTwo p (thirdLayer (P : Subgroup G)))
    (k : ℕ) (hk : 1 ≤ k) (w : FreeGroup (Fin k)) : FibreBound G w := by
  refine fibreBound_of_sylow fun p hp P => ?_
  have : Fact p.Prime := ⟨hp⟩
  exact main p P P.isPGroup' ((Subgroup.nilpotencyClass_le (P : Subgroup G)).trans hclass)
    ((hlayer p hp P).congr (thirdLayerTopEquiv (P : Subgroup G)).symm) k hk w

/-- The second compared theorem follows from its `p`-group case. -/
theorem fibreBound_of_cyclic_pgroup_case
    (main : ∀ (p : ℕ) [Fact p.Prime] (P : Type u) [Group P] [Finite P] [Group.IsNilpotent P],
      IsPGroup p P → Group.nilpotencyClass P ≤ 3 →
      IsCyclic (thirdLayer (⊤ : Subgroup P)) →
      ∀ (k : ℕ), 1 ≤ k → ∀ w : FreeGroup (Fin k), FibreBound P w)
    (G : Type u) [Group G] [Finite G] [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 3)
    (hlayer : IsCyclic (thirdLayer (⊤ : Subgroup G)))
    (k : ℕ) (hk : 1 ≤ k) (w : FreeGroup (Fin k)) : FibreBound G w := by
  refine fibreBound_of_sylow fun p hp P => ?_
  have : Fact p.Prime := ⟨hp⟩
  have hle : thirdLayer (P : Subgroup G) ≤ thirdLayer (⊤ : Subgroup G) :=
    Subgroup.commutator_mono (Subgroup.commutator_mono le_top le_top) le_top
  have hcyc : IsCyclic (thirdLayer (P : Subgroup G)) :=
    isCyclic_of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
  have htop : IsCyclic (thirdLayer (⊤ : Subgroup (P : Subgroup G))) :=
    isCyclic_of_injective (thirdLayerTopEquiv (P : Subgroup G)).toMonoidHom
      (thirdLayerTopEquiv (P : Subgroup G)).injective
  exact main p P P.isPGroup' ((Subgroup.nilpotencyClass_le (P : Subgroup G)).trans hclass)
    htop k hk w

end AmitClass3Rank2
