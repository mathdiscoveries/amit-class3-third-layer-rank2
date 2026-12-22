/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.SubgroupSlice

/-!
# The enlarged first letter of Section 17

Section 17 samples the first letter `x` in the preimage `H` of `Ω = (p ^ r V)[p]`, not in
`A = [G, G]`. This file turns the descent hypotheses of `SubgroupSlice` into conditions that the
choice of `H` makes visible, and adds the variant of the slice count that Section 17 uses.

1. `card_le_card_classes` : a count over `H × V ^ m` lifts to `H × G ^ m`, the fibres of the
   letter classes all having size `|A| ^ m`.
2. `fibreBoundWF_of_subgroup_slice_good` : the slice count with the first remaining letter drawn
   from any set of good classes. Either every good class pairs `A` onto `D`, or `D ^ e` is
   trivial and no filling step is needed.
3. `commutator_mem_of_class_zpow`, `triple_mem_of_class_zpow` : if the class of every element of
   `H` in `V` is an `e`-th power, then `⁅H, A⁆` and every triple commutator with first entry in
   `H` lie in `D ^ e`, by bilinearity and trilinearity of the descended brackets.
4. `zpow_mem_of_pow_mem`, `corr_mem_of_pow_mem` : if `x ^ p ∈ A` on `H` and `p` divides `n` and
   `C(n, 2)`, then `x ^ n ∈ A` on `H` and the class-two correction `⁅y, x⁆ ^ C(n, 2)` lies in
   `D ^ e`, because `⁅y, x⁆ ^ p = ⁅y ^ p, x⁆` up to a triple commutator.
-/

public section

namespace AmitClass3Rank2

open scoped commutatorElement

/-! ### Lifting a count on letter classes -/

/-- **Counting on letter classes.** Every fibre of `H × G ^ m → H × V ^ m` has size `|A| ^ m`, so
a lower bound `c * |V| ^ m` for a condition on `H × V ^ m` gives the lower bound `c * |G| ^ m` for
its pullback to `H × G ^ m`. -/
theorem card_le_card_classes {G : Type*} [Group G] [Finite G] (H : Subgroup G) {m : ℕ}
    (P : H × (Fin m → G ⧸ commutator G) → Prop) (c : ℕ)
    (h : c * Nat.card (G ⧸ commutator G) ^ m ≤ Nat.card {p // P p}) :
    c * Nat.card G ^ m ≤ Nat.card {p : H × (Fin m → G) //
      P (p.1, fun i => QuotientGroup.mk' (commutator G) (p.2 i))} := by
  let πV : (Fin m → G) →* (Fin m → G ⧸ commutator G) :=
    (QuotientGroup.mk' (commutator G)).compLeft (Fin m)
  let φ : H × (Fin m → G) →* H × (Fin m → G ⧸ commutator G) :=
    MonoidHom.prodMap (MonoidHom.id _) πV
  have hφ : Function.Surjective φ := by
    rintro ⟨x, v⟩
    choose y hy using fun i => QuotientGroup.mk'_surjective (commutator G) (v i)
    exact ⟨(x, y), Prod.ext rfl (funext hy)⟩
  have hk := card_pullback_mul φ hφ P
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun,
    Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin] at hk
  have hpos : 0 < Nat.card H * Nat.card (G ⧸ commutator G) ^ m :=
    Nat.mul_pos Nat.card_pos (pow_pos Nat.card_pos m)
  have hmain : c * Nat.card G ^ m ≤ Nat.card {p : H × (Fin m → G) // P (φ p)} := by
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    rw [hk]
    calc Nat.card H * Nat.card (G ⧸ commutator G) ^ m * (c * Nat.card G ^ m)
        = Nat.card H * Nat.card G ^ m * (c * Nat.card (G ⧸ commutator G) ^ m) := by ac_rfl
      _ ≤ Nat.card H * Nat.card G ^ m * Nat.card {k // P k} := Nat.mul_le_mul_left _ h
  exact hmain

/-! ### The slice count with a good first remaining letter -/

section GoodSlice

variable {G : Type*} [Group G] (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G)
  (H : Subgroup G)
include h3

/-- **The slice `x ∈ H` with good first remaining letters.** It suffices that the inputs of
`H × V ^ m` whose first remaining letter is good and whose slice value vanishes make up at least
`|D ^ e| * |V| ^ m`, where `e` is the first Smith form diagonal entry, provided either every good
class pairs `A` onto `D` or `D ^ e` is trivial. -/
theorem fibreBoundWF_of_subgroup_slice_good [Finite G] {m : ℕ} {W : WordForm m} {q : ℕ}
    {hq : 2 * q ≤ m} {diag : Fin q → ℤ} (hsmith : IsSmithForm W q hq diag) (hq_pos : 0 < q)
    (hHA : ∀ x ∈ H, ∀ a ∈ commutator G,
      ⁅x, a⁆ ∈ endpointPowerAmbient h3 (diag ⟨0, hq_pos⟩))
    (htrip : ∀ x ∈ H, ∀ g₁ g₂ : G,
      ⁅⁅x, g₁⁆, g₂⁆ ∈ endpointPowerAmbient h3 (diag ⟨0, hq_pos⟩))
    (hpow : ∀ x ∈ H, x ^ W.n ∈ commutator G) {f : Fin q → ℤ}
    (hf : ∀ k, diag k = diag ⟨0, hq_pos⟩ * f k) (good : G ⧸ commutator G → Prop)
    (hgood : Nat.card (endpointPower h3 (diag ⟨0, hq_pos⟩)) = 1 ∨
      ∀ v, good v → Function.Surjective (fun a => bracketAV h3 a v))
    (hcount : Nat.card (endpointPower h3 (diag ⟨0, hq_pos⟩)) *
        Nat.card (G ⧸ commutator G) ^ m ≤
      Nat.card {p : H × (Fin m → G ⧸ commutator G) //
        good (p.2 ⟨0, by omega⟩) ∧
          sliceValueH h3 (diag ⟨0, hq_pos⟩) H hHA htrip W hpow hq f p.1 p.2 = 1}) :
    FibreBoundWF G h3 W := by
  rcases hgood with h1 | hsurj
  · have hc := card_le_card_classes H
      (fun p => sliceValueH h3 (diag ⟨0, hq_pos⟩) H hHA htrip W hpow hq f p.1 p.2 = 1) 1
      (by
        rw [one_mul]
        rw [h1, one_mul] at hcount
        refine hcount.trans ?_
        refine Nat.card_le_card_of_injective (fun p => ⟨p.1, p.2.2⟩) ?_
        intro p p' h
        exact Subtype.ext (by have h' := congrArg Subtype.val h; exact h'))
    rw [one_mul] at hc
    have hsub : Subsingleton (endpointPower h3 (diag ⟨0, hq_pos⟩)) :=
      (Nat.card_eq_one_iff_unique.mp h1).1
    show Nat.card G ^ m ≤ Nat.card {p : G × (Fin m → G) // W.eval h3 p.1 p.2 = 1}
    refine hc.trans (Nat.card_le_card_of_injective
      (fun p => ⟨((p.1.1 : G), p.1.2), ?_⟩) ?_)
    · obtain ⟨a, ha, he⟩ := eval_mem_endpointPower_of_sliceValueH h3 (diag ⟨0, hq_pos⟩) H hHA
        htrip W hpow hsmith hf p.1.1 p.1.2 p.2
      have ha1 : a = 1 := by
        have h' := congrArg Subtype.val
          (Subsingleton.elim (⟨a, ha⟩ : endpointPower h3 (diag ⟨0, hq_pos⟩)) 1)
        exact h'
      show W.eval h3 (p.1.1 : G) p.1.2 = 1
      rw [he, ha1]
      rfl
    · rintro ⟨⟨x, y⟩, hp⟩ ⟨⟨x', y'⟩, hp'⟩ h
      have h' := congrArg Subtype.val h
      have h1 : (x : G) = x' := by have h'' := congrArg Prod.fst h'; exact h''
      have h2 : y = y' := by have h'' := congrArg Prod.snd h'; exact h''
      exact Subtype.ext (Prod.ext (Subtype.ext h1) h2)
  · refine fibreBoundWF_of_subgroup_slice_V h3 H hsmith hq_pos hHA htrip hpow hf
      (hcount.trans ?_)
    refine Nat.card_le_card_of_injective (fun p => ⟨p.1, hsurj _ p.2.1, p.2.2⟩) ?_
    intro p p' h
    exact Subtype.ext (by have h' := congrArg Subtype.val h; exact h')

end GoodSlice

/-! ### The descent hypotheses from `e`-th power classes -/

section ClassPower

variable {G : Type*} [Group G] (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (e : ℤ)
  (H : Subgroup G)
include h3

/-- **`⁅H, A⁆ ≤ D ^ e`.** If the class of `x` in `V` is `w ^ e`, then `⁅a, x⁆` is the descended
pairing at `w ^ e`, which is the `e`-th power of the pairing at `w`. -/
theorem commutator_mem_of_class_zpow
    (hHe : ∀ x ∈ H, ∃ w : G ⧸ commutator G, w ^ e = QuotientGroup.mk' (commutator G) x) :
    ∀ x ∈ H, ∀ a ∈ commutator G, ⁅x, a⁆ ∈ endpointPowerAmbient h3 e := by
  intro x hx a ha
  obtain ⟨w, hw⟩ := hHe x hx
  rw [← commutatorElement_inv]
  refine inv_mem ((mem_endpointPowerAmbient h3 e).mpr ⟨bracketAV h3 ⟨a, ha⟩ w, ?_⟩)
  have h1 : bracketAV h3 ⟨a, ha⟩ (w ^ e) = bracketAV h3 ⟨a, ha⟩ w ^ e := map_zpow _ w e
  rw [hw] at h1
  calc ((bracketAV h3 ⟨a, ha⟩ w : thirdLayer (⊤ : Subgroup G)) : G) ^ e
      = ((bracketAV h3 ⟨a, ha⟩ w ^ e : thirdLayer (⊤ : Subgroup G)) : G) :=
        (Subgroup.coe_zpow _ _ _).symm
    _ = ((bracketAV h3 ⟨a, ha⟩ (QuotientGroup.mk' (commutator G) x) :
          thirdLayer (⊤ : Subgroup G)) : G) := by rw [h1]
    _ = ⁅a, x⁆ := coe_bracketAV h3 ⟨a, ha⟩ x

/-- **Triples with first entry in `H` lie in `D ^ e`.** If the class of `x` in `V` is `w ^ e`, the
triple commutator `⁅⁅x, g₁⁆, g₂⁆` is the descended triple at `w ^ e`, which is the `e`-th power of
the triple at `w`. -/
theorem triple_mem_of_class_zpow
    (hHe : ∀ x ∈ H, ∃ w : G ⧸ commutator G, w ^ e = QuotientGroup.mk' (commutator G) x) :
    ∀ x ∈ H, ∀ g₁ g₂ : G, ⁅⁅x, g₁⁆, g₂⁆ ∈ endpointPowerAmbient h3 e := by
  intro x hx g₁ g₂
  obtain ⟨w, hw⟩ := hHe x hx
  let u₁ := QuotientGroup.mk' (commutator G) g₁
  let u₂ := QuotientGroup.mk' (commutator G) g₂
  refine (mem_endpointPowerAmbient h3 e).mpr ⟨tripleV h3 w u₁ u₂, ?_⟩
  have h1 : tripleV h3 (w ^ e) u₁ u₂ = tripleV h3 w u₁ u₂ ^ e := by
    let : CommGroup (thirdLayer (⊤ : Subgroup G)) := thirdLayerCommGroup h3
    rw [map_zpow, MonoidHom.zpow_apply]
    exact MonoidHom.zpow_apply _ _ _
  rw [hw] at h1
  calc ((tripleV h3 w u₁ u₂ : thirdLayer (⊤ : Subgroup G)) : G) ^ e
      = ((tripleV h3 w u₁ u₂ ^ e : thirdLayer (⊤ : Subgroup G)) : G) :=
        (Subgroup.coe_zpow _ _ _).symm
    _ = ((tripleV h3 (QuotientGroup.mk' (commutator G) x) u₁ u₂ :
          thirdLayer (⊤ : Subgroup G)) : G) := by rw [h1]
    _ = ⁅⁅x, g₁⁆, g₂⁆ := coe_tripleV h3 x g₁ g₂

end ClassPower

/-! ### The power hypotheses from `x ^ p ∈ A` -/

/-- **`x ^ n ∈ A` on `H`.** If `x ^ p ∈ A` for every `x ∈ H` and `p` divides `n`, then
`x ^ n = (x ^ p) ^ (n / p)` lies in `A`. -/
theorem zpow_mem_of_pow_mem {G : Type*} [Group G] (H : Subgroup G) {p : ℕ}
    (hHp : ∀ x ∈ H, x ^ p ∈ commutator G) {n : ℤ} (hpn : (p : ℤ) ∣ n) :
    ∀ x ∈ H, x ^ n ∈ commutator G := by
  intro x hx
  obtain ⟨k, rfl⟩ := hpn
  rw [zpow_mul, zpow_natCast]
  exact zpow_mem (hHp x hx) k

section Correction

variable {G : Type*} [Group G] (h3 : thirdLayer (⊤ : Subgroup G) ≤ Subgroup.center G) (e : ℤ)
  (H : Subgroup G)
include h3

/-- **The class-two correction lies in `D ^ e`.** For `x, y ∈ H` the power law gives
`⁅y ^ p, x⁆ = ⁅y, x⁆ ^ p * ⁅⁅y, x⁆, y⁆⁻¹ ^ C(p, 2)`. The left side lies in `D ^ e` because
`y ^ p ∈ A`, and the triple because `y ∈ H`. So `⁅y, x⁆ ^ p ∈ D ^ e`, and with it
`⁅y, x⁆ ^ C(n, 2)` whenever `p` divides `C(n, 2)`. -/
theorem corr_mem_of_pow_mem
    (hHA : ∀ x ∈ H, ∀ a ∈ commutator G, ⁅x, a⁆ ∈ endpointPowerAmbient h3 e)
    (htrip : ∀ x ∈ H, ∀ g₁ g₂ : G, ⁅⁅x, g₁⁆, g₂⁆ ∈ endpointPowerAmbient h3 e) {p : ℕ}
    (hHp : ∀ x ∈ H, x ^ p ∈ commutator G) {n : ℤ} (hpn : (p : ℤ) ∣ choose2 n) :
    ∀ x ∈ H, ∀ y ∈ H, ⁅y, x⁆ ^ choose2 n ∈ endpointPowerAmbient h3 e := by
  intro x hx y hy
  have hp : ⁅y, x⁆ ^ (p : ℤ) ∈ endpointPowerAmbient h3 e := by
    have h := congrArg Subtype.val (pairOf_zpow_left h3 y x (p : ℤ))
    rw [Subgroup.coe_mul, Subgroup.coe_zpow, Subgroup.coe_zpow, Subgroup.coe_inv, coe_pairOf,
      coe_pairOf, coe_tripleOf] at h
    rw [eq_mul_inv_of_mul_eq h.symm]
    refine mul_mem ?_ (inv_mem (zpow_mem (inv_mem (htrip y hy x y)) _))
    rw [← commutatorElement_inv]
    refine inv_mem (hHA x hx _ ?_)
    rw [zpow_natCast]
    exact hHp y hy
  obtain ⟨k, hk⟩ := hpn
  rw [hk, zpow_mul]
  exact zpow_mem hp k

end Correction

end AmitClass3Rank2
