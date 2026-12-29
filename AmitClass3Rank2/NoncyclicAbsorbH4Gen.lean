/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitClass3Rank2.NoncyclicAbsorbSetup
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# `h = 4`, Section 3: generic generator lemmas for `PartialSplit alg 1`

Every Section 3 rule (`orbits/SECTION3-PLAN.md`) builds `PartialSplit alg 1` from explicit
generators `gᵢ = ∑ⱼ xᵢⱼ eⱼ + uᵢ` (`e` a basis of a complement of `K = ker Γ`, `uᵢ ∈ K`), with
`K` added to one span to form `T₀` or `S₀`. This module proves the rule-independent parts:

* `isCompl_span_range_of_gens`, `isCompl_span_range_sup_of_gens`: the complement condition
  from a generator count and a spanning check;
* `trilin_eq_zero_span_range`, `trilin_eq_zero_span_range_sup`: trilinear vanishing on
  `span t` (resp. `span t ⊔ K`) from the `i < j` generator triples (and the mixed `K` terms);
* `chi_Γ_β_gv`: `χ_a (Γ g₃ (β g₁ g₂))` in coordinates, for any `Γ`-table `G` of the orbit
  normal form and any coordinates `ℓ` of `W`;
* `sep_ne_zero`, `sep_comb_ne_zero`: nonvanishing of a separating pair of functionals;
* `partialSplit_one_of_gens_S`, `partialSplit_one_of_gens_T`: the assembly into
  `PartialSplit alg 1` for `K ⊆ S₀` and `K ⊆ T₀`.

All statements hold for every prime `p`.
-/

public section

namespace AmitClass3Rank2

section H4GenCompl

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]

/-- If `e` is linearly independent, `span e` complements `N`, `#t + #s = #e` and every `eᵢ` lies
in `span t ⊔ (span s ⊔ N)`, then `span t` complements `span s ⊔ N`. -/
theorem isCompl_span_range_of_gens {n : ℕ} {e : Fin n → V} {N : Submodule K V}
    (he : LinearIndependent K e) (hc : IsCompl (Submodule.span K (Set.range e)) N)
    {nt ns : ℕ} (t : Fin nt → V) (s : Fin ns → V) (hn : nt + ns = n)
    (hgen : ∀ i, e i ∈
      Submodule.span K (Set.range t) ⊔ (Submodule.span K (Set.range s) ⊔ N)) :
    IsCompl (Submodule.span K (Set.range t)) (Submodule.span K (Set.range s) ⊔ N) := by
  set A := Submodule.span K (Set.range t) with hA
  set S := Submodule.span K (Set.range s) with hS
  have hsup : A ⊔ (S ⊔ N) = ⊤ := by
    rw [eq_top_iff, ← hc.sup_eq_top]
    refine sup_le (Submodule.span_le.mpr ?_) (le_sup_right.trans le_sup_right)
    rintro _ ⟨i, rfl⟩
    exact hgen i
  have hV := Submodule.finrank_add_eq_of_isCompl hc
  rw [finrank_span_eq_card he, Fintype.card_fin] at hV
  have hA' : Module.finrank K A ≤ Fintype.card (Fin nt) := finrank_range_le_card t
  have hS' : Module.finrank K S ≤ Fintype.card (Fin ns) := finrank_range_le_card s
  rw [Fintype.card_fin] at hA' hS'
  have hB' := Submodule.finrank_add_le_finrank_add_finrank S N
  have hsi := Submodule.finrank_sup_add_finrank_inf_eq A (S ⊔ N)
  have htop : Module.finrank K (A ⊔ (S ⊔ N) : Submodule K V) = Module.finrank K V := by
    rw [hsup, finrank_top]
  have hinf : Module.finrank K (A ⊓ (S ⊔ N) : Submodule K V) = 0 := by omega
  exact ⟨disjoint_iff.mpr (Submodule.finrank_eq_zero.mp hinf), codisjoint_iff.mpr hsup⟩

/-- `isCompl_span_range_of_gens` with `N` on the side of `t`. -/
theorem isCompl_span_range_sup_of_gens {n : ℕ} {e : Fin n → V} {N : Submodule K V}
    (he : LinearIndependent K e) (hc : IsCompl (Submodule.span K (Set.range e)) N)
    {nt ns : ℕ} (t : Fin nt → V) (s : Fin ns → V) (hn : nt + ns = n)
    (hgen : ∀ i, e i ∈
      (Submodule.span K (Set.range t) ⊔ N) ⊔ Submodule.span K (Set.range s)) :
    IsCompl (Submodule.span K (Set.range t) ⊔ N) (Submodule.span K (Set.range s)) :=
  (isCompl_span_range_of_gens he hc s t (by omega) fun i => by
    rw [sup_comm]; exact hgen i).symm

end H4GenCompl

section H4GenTrilin

variable {p : ℕ} [Fact p.Prime] {V W M : Type*}
  [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
  [AddCommGroup M] [Module (ZMod p) M]

/-- `(a, b, c) ↦ φ (Γ c (β a b))` vanishes on `span G` once it vanishes on `G`. -/
theorem trilin_eq_zero_span (alg : AbsorbAlg p V W) (φ : (ZMod p × ZMod p) →ₗ[ZMod p] M)
    {G : Set V} (hG : ∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, φ (alg.Γ c (alg.β a b)) = 0) :
    ∀ a ∈ Submodule.span (ZMod p) G, ∀ b ∈ Submodule.span (ZMod p) G,
      ∀ c ∈ Submodule.span (ZMod p) G, φ (alg.Γ c (alg.β a b)) = 0 := by
  have h1 : ∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ Submodule.span (ZMod p) G,
      φ (alg.Γ c (alg.β a b)) = 0 := by
    intro a ha b hb c hc
    have hle : Submodule.span (ZMod p) G ≤ LinearMap.ker (φ.comp (alg.Γ.flip (alg.β a b))) :=
      Submodule.span_le.mpr fun c' hc' => by
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.flip_apply]
        exact hG a ha b hb c' hc'
    have := LinearMap.mem_ker.mp (hle hc)
    rwa [LinearMap.comp_apply, LinearMap.flip_apply] at this
  have h2 : ∀ a ∈ G, ∀ b ∈ Submodule.span (ZMod p) G, ∀ c ∈ Submodule.span (ZMod p) G,
      φ (alg.Γ c (alg.β a b)) = 0 := by
    intro a ha b hb c hc
    have hle : Submodule.span (ZMod p) G ≤ LinearMap.ker (φ.comp ((alg.Γ c).comp (alg.β a))) :=
      Submodule.span_le.mpr fun b' hb' => by
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply]
        exact h1 a ha b' hb' c hc
    have := LinearMap.mem_ker.mp (hle hb)
    rwa [LinearMap.comp_apply, LinearMap.comp_apply] at this
  intro a ha b hb c hc
  have hle : Submodule.span (ZMod p) G ≤
      LinearMap.ker (φ.comp ((alg.Γ c).comp (alg.β.flip b))) :=
    Submodule.span_le.mpr fun a' ha' => by
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.flip_apply]
      exact h2 a' ha' b hb c hc
  have := LinearMap.mem_ker.mp (hle ha)
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.flip_apply] at this

/-- `trilin_eq_zero_span` for `span G ⊔ K`: triples with `c ∈ K` or `a, b ∈ K` vanish, so only
`G`-triples and the mixed terms `φ (Γ c (β a u))` (`a, c ∈ G`, `u ∈ K`) need checking. -/
theorem trilin_eq_zero_span_sup (alg : AbsorbAlg p V W) (φ : (ZMod p × ZMod p) →ₗ[ZMod p] M)
    {G : Set V} (hG : ∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, φ (alg.Γ c (alg.β a b)) = 0)
    (hK : ∀ a ∈ G, ∀ u ∈ alg.actionKer, ∀ c ∈ G, φ (alg.Γ c (alg.β a u)) = 0) :
    ∀ a ∈ Submodule.span (ZMod p) G ⊔ alg.actionKer,
      ∀ b ∈ Submodule.span (ZMod p) G ⊔ alg.actionKer,
        ∀ c ∈ Submodule.span (ZMod p) G ⊔ alg.actionKer, φ (alg.Γ c (alg.β a b)) = 0 := by
  have hspan : Submodule.span (ZMod p) G ⊔ alg.actionKer =
      Submodule.span (ZMod p) (G ∪ (alg.actionKer : Set V)) := by
    rw [Submodule.span_union, Submodule.span_eq]
  rw [hspan]
  refine trilin_eq_zero_span alg φ ?_
  intro a ha b hb c hc
  rcases hc with hc | hc
  · rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hG a ha b hb c hc
    · exact hK a ha b hb c hc
    · rw [alg.β_skew, map_neg, map_neg, hK b hb a ha c hc, neg_zero]
    · rw [alg.β_actionKer_eq_zero ha hb, map_zero, map_zero]
  · have hΓ : alg.Γ c = 0 := LinearMap.mem_ker.mp hc
    rw [hΓ, LinearMap.zero_apply, map_zero]

/-- Generator triples of a family `t` reduce to `i < j` by `β_self` and `β_skew`. -/
theorem trilin_range_of_lt (alg : AbsorbAlg p V W) (φ : (ZMod p × ZMod p) →ₗ[ZMod p] M)
    {n : ℕ} (t : Fin n → V)
    (h : ∀ i j : Fin n, i < j → ∀ l, φ (alg.Γ (t l) (alg.β (t i) (t j))) = 0) :
    ∀ a ∈ Set.range t, ∀ b ∈ Set.range t, ∀ c ∈ Set.range t,
      φ (alg.Γ c (alg.β a b)) = 0 := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨l, rfl⟩
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact h i j hij l
  · rw [alg.β_self, map_zero, map_zero]
  · rw [alg.β_skew, map_neg, map_neg, h j i hij l, neg_zero]

/-- Vanishing on `span (range t)` from the `i < j` generator triples. -/
theorem trilin_eq_zero_span_range (alg : AbsorbAlg p V W)
    (φ : (ZMod p × ZMod p) →ₗ[ZMod p] M) {n : ℕ} (t : Fin n → V)
    (h : ∀ i j : Fin n, i < j → ∀ l, φ (alg.Γ (t l) (alg.β (t i) (t j))) = 0) :
    ∀ a ∈ Submodule.span (ZMod p) (Set.range t), ∀ b ∈ Submodule.span (ZMod p) (Set.range t),
      ∀ c ∈ Submodule.span (ZMod p) (Set.range t), φ (alg.Γ c (alg.β a b)) = 0 :=
  trilin_eq_zero_span alg φ (trilin_range_of_lt alg φ t h)

/-- Vanishing on `span (range t) ⊔ K` from the `i < j` generator triples and the mixed terms. -/
theorem trilin_eq_zero_span_range_sup (alg : AbsorbAlg p V W)
    (φ : (ZMod p × ZMod p) →ₗ[ZMod p] M) {n : ℕ} (t : Fin n → V)
    (h : ∀ i j : Fin n, i < j → ∀ l, φ (alg.Γ (t l) (alg.β (t i) (t j))) = 0)
    (hK : ∀ i l : Fin n, ∀ u ∈ alg.actionKer, φ (alg.Γ (t l) (alg.β (t i) u)) = 0) :
    ∀ a ∈ Submodule.span (ZMod p) (Set.range t) ⊔ alg.actionKer,
      ∀ b ∈ Submodule.span (ZMod p) (Set.range t) ⊔ alg.actionKer,
        ∀ c ∈ Submodule.span (ZMod p) (Set.range t) ⊔ alg.actionKer,
          φ (alg.Γ c (alg.β a b)) = 0 :=
  trilin_eq_zero_span_sup alg φ (trilin_range_of_lt alg φ t h) (by
    rintro _ ⟨i, rfl⟩ u hu _ ⟨l, rfl⟩
    exact hK i l u hu)

/-- On `K`: `Γ c (β a u) = Γ a (β c u)` (Jacobi with `Γ u = 0`). -/
theorem Γ_β_actionKer_swap (alg : AbsorbAlg p V W) {u : V} (hu : u ∈ alg.actionKer)
    (a c : V) : alg.Γ c (alg.β a u) = alg.Γ a (alg.β c u) := by
  have hjac := alg.Γ_jacobi a u c
  have hΓ : alg.Γ u = 0 := LinearMap.mem_ker.mp hu
  rw [hΓ, LinearMap.zero_apply, add_zero, alg.β_skew u c, map_neg] at hjac
  exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact hjac)

end H4GenTrilin

section H4GenSep

variable {p : ℕ} [Fact p.Prime]

/-- A separating pair `χ` of functionals on `𝔽_p²` has nonzero combinations
`c₀ χ₀ + c₁ χ₁` for `(c₀, c₁) ≠ 0`. -/
theorem sep_comb_ne_zero {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p}
    (hsep : ∀ d : ZMod p × ZMod p, (∀ a, χ a d = 0) → d = 0) {c₀ c₁ : ZMod p}
    (hc : c₀ ≠ 0 ∨ c₁ ≠ 0) : c₀ • χ 0 + c₁ • χ 1 ≠ 0 := by
  let F : (ZMod p × ZMod p) →ₗ[ZMod p] (ZMod p × ZMod p) := (χ 0).prod (χ 1)
  have hF : ∀ d, F d = (χ 0 d, χ 1 d) := fun _ => rfl
  have hinj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    rw [hF, Prod.mk_eq_zero] at hd
    exact hsep d fun a => by fin_cases a; exacts [hd.1, hd.2]
  have hsurj : Function.Surjective F :=
    (LinearMap.injective_iff_surjective (K := ZMod p) (f := F)).mp hinj
  obtain ⟨d₀, hd₀⟩ := hsurj (1, 0)
  obtain ⟨d₁, hd₁⟩ := hsurj (0, 1)
  rw [hF, Prod.mk.injEq] at hd₀ hd₁
  intro h0
  have e₀ := LinearMap.congr_fun h0 d₀
  have e₁ := LinearMap.congr_fun h0 d₁
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
    hd₀.1, hd₀.2, hd₁.1, hd₁.2, mul_one, mul_zero, add_zero, zero_add] at e₀ e₁
  rcases hc with hc | hc
  · exact hc e₀
  · exact hc e₁

/-- Each member of a separating pair is nonzero. -/
theorem sep_ne_zero {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p}
    (hsep : ∀ d : ZMod p × ZMod p, (∀ a, χ a d = 0) → d = 0) (a : Fin 2) : χ a ≠ 0 := by
  fin_cases a
  · have := sep_comb_ne_zero hsep (c₀ := 1) (c₁ := 0) (Or.inl one_ne_zero)
    simpa using this
  · have := sep_comb_ne_zero hsep (c₀ := 0) (c₁ := 1) (Or.inr one_ne_zero)
    simpa using this

end H4GenSep

section H4GenCoord

variable {p : ℕ} [Fact p.Prime] {V W : Type*}
  [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]

/-- Coordinates for an independent triple `w` in a 3-dimensional `W`. -/
theorem exists_coord_three {w : Fin 3 → W} (hw : LinearIndependent (ZMod p) w)
    (hW : Module.finrank (ZMod p) W = 3) :
    ∃ ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p), ∀ d : W, d = ∑ k, ℓ k d • w k := by
  let wb := basisOfLinearIndependentOfCardEqFinrank hw ((Fintype.card_fin 3).trans hW.symm)
  refine ⟨fun k => wb.coord k, fun d => ?_⟩
  conv_lhs => rw [← wb.sum_repr d]
  simp only [Module.Basis.coord_apply, wb, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- The generator `∑ xᵢ eᵢ + u`. -/
@[expose] def gv (e : Fin 4 → V) (x : Fin 4 → ZMod p) (u : V) : V := ∑ i, x i • e i + u

/-- `χ_a (Γ (∑ xᵢ eᵢ + u) d)` read off the table `G` for `u ∈ K`. -/
theorem chi_Γ_gv (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p}
    {G : (Fin 4 → ZMod p) → Fin 2 → Fin 3 → ZMod p}
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, G x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k)
    (x : Fin 4 → ZMod p) {u : V} (hu : u ∈ alg.actionKer) (d : W) (a : Fin 2) :
    χ a (alg.Γ (gv e x u) d) = ∑ j, G x a j * ℓ j d := by
  have h1 : χ a (alg.Γ (∑ i, x i • e i) (∑ k, ℓ k d • w k)) = ∑ j, G x a j * ℓ j d :=
    htab x (fun k => ℓ k d) a
  rw [← hℓ d] at h1
  have hΓ : alg.Γ u = 0 := LinearMap.mem_ker.mp hu
  rw [gv, map_add, LinearMap.add_apply, hΓ, LinearMap.zero_apply, add_zero, h1]

/-- `β` of two generators: the `e`-`e` block plus the mixed `e`-`K` terms (`β(K, K) = 0`). -/
theorem β_gv (alg : AbsorbAlg p V W) (e : Fin 4 → V) (x₁ x₂ : Fin 4 → ZMod p) {u₁ u₂ : V}
    (hu₁ : u₁ ∈ alg.actionKer) (hu₂ : u₂ ∈ alg.actionKer) :
    alg.β (gv e x₁ u₁) (gv e x₂ u₂) =
      ∑ i, ∑ j, (x₁ i * x₂ j) • alg.β (e i) (e j) +
        ∑ i, (x₁ i • alg.β (e i) u₂ - x₂ i • alg.β (e i) u₁) := by
  have hKK : alg.β u₁ u₂ = 0 := alg.β_actionKer_eq_zero hu₁ hu₂
  have hsk : ∀ j, alg.β u₁ (e j) = -alg.β (e j) u₁ := fun j => alg.β_skew u₁ (e j)
  have hA : ∀ (y : Fin 4 → ZMod p) (v : V),
      alg.β (∑ i, y i • e i) v = ∑ i, y i • alg.β (e i) v := by
    intro y v
    rw [map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply]
  have hB : ∀ (y : Fin 4 → ZMod p) (v : V),
      alg.β v (∑ j, y j • e j) = ∑ j, y j • alg.β v (e j) := by
    intro y v
    rw [map_sum]
    simp only [map_smul]
  simp only [gv, map_add, LinearMap.add_apply, hKK, add_zero]
  rw [hA x₁ (∑ j, x₂ j • e j), hA x₁ u₂, hB x₂ u₁]
  simp only [hB, Finset.smul_sum, smul_smul, hsk, smul_neg, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  abel

/-- Pair reduction for `Fin 4`: an alternating `f` contributes only `i < j`. -/
theorem sum_four_alt {R : Type*} [CommRing R] (f : Fin 4 → Fin 4 → R)
    (hs : ∀ i, f i i = 0) (hk : ∀ i j, f j i = -f i j) (x y : Fin 4 → R) :
    ∑ i, ∑ j, x i * y j * f i j =
      (x 0 * y 1 - x 1 * y 0) * f 0 1 + (x 0 * y 2 - x 2 * y 0) * f 0 2 +
        (x 0 * y 3 - x 3 * y 0) * f 0 3 + (x 1 * y 2 - x 2 * y 1) * f 1 2 +
          (x 1 * y 3 - x 3 * y 1) * f 1 3 + (x 2 * y 3 - x 3 * y 2) * f 2 3 := by
  simp only [Fin.sum_univ_four, hs, mul_zero, add_zero, zero_add]
  rw [hk 0 1, hk 0 2, hk 0 3, hk 1 2, hk 1 3, hk 2 3]
  ring

/-- The workhorse: `χ_a (Γ g₃ (β g₁ g₂))` in coordinates, `gᵢ = ∑ xᵢ e + uᵢ`, `uᵢ ∈ K`. -/
theorem chi_Γ_β_gv (alg : AbsorbAlg p V W) {e : Fin 4 → V} {w : Fin 3 → W}
    {χ : Fin 2 → (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p}
    {G : (Fin 4 → ZMod p) → Fin 2 → Fin 3 → ZMod p}
    (htab : ∀ (x : Fin 4 → ZMod p) (y : Fin 3 → ZMod p) (a : Fin 2),
      χ a (alg.Γ (∑ i, x i • e i) (∑ j, y j • w j)) = ∑ j, G x a j * y j)
    {ℓ : Fin 3 → (W →ₗ[ZMod p] ZMod p)} (hℓ : ∀ d : W, d = ∑ k, ℓ k d • w k)
    (x₁ x₂ x₃ : Fin 4 → ZMod p) {u₁ u₂ u₃ : V} (hu₁ : u₁ ∈ alg.actionKer)
    (hu₂ : u₂ ∈ alg.actionKer) (hu₃ : u₃ ∈ alg.actionKer) (a : Fin 2) :
    χ a (alg.Γ (gv e x₃ u₃) (alg.β (gv e x₁ u₁) (gv e x₂ u₂))) =
      ∑ k, G x₃ a k *
        ((x₁ 0 * x₂ 1 - x₁ 1 * x₂ 0) * ℓ k (alg.β (e 0) (e 1)) +
          (x₁ 0 * x₂ 2 - x₁ 2 * x₂ 0) * ℓ k (alg.β (e 0) (e 2)) +
          (x₁ 0 * x₂ 3 - x₁ 3 * x₂ 0) * ℓ k (alg.β (e 0) (e 3)) +
          (x₁ 1 * x₂ 2 - x₁ 2 * x₂ 1) * ℓ k (alg.β (e 1) (e 2)) +
          (x₁ 1 * x₂ 3 - x₁ 3 * x₂ 1) * ℓ k (alg.β (e 1) (e 3)) +
          (x₁ 2 * x₂ 3 - x₁ 3 * x₂ 2) * ℓ k (alg.β (e 2) (e 3)) +
          ∑ i, (x₁ i * ℓ k (alg.β (e i) u₂) - x₂ i * ℓ k (alg.β (e i) u₁))) := by
  rw [chi_Γ_gv alg htab hℓ x₃ hu₃, β_gv alg e x₁ x₂ hu₁ hu₂]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have hf := sum_four_alt (fun i j => ℓ k (alg.β (e i) (e j)))
    (fun i => by simp only [alg.β_self, map_zero])
    (fun i j => by simp only [alg.β_skew (e j) (e i), map_neg]) x₁ x₂
  simp only [map_add, map_sum, map_smul, map_sub, smul_eq_mul] at hf ⊢
  rw [hf]

end H4GenCoord

section H4GenAssembly

variable {p : ℕ} [Fact p.Prime] {V W : Type*}
  [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
  [AddCommGroup W] [Module (ZMod p) W]

/-- **Rule with `K ⊆ S₀`:** `T₀ = span t`, `S₀ = span s ⊔ K`, `χ`-split on `S₀`. -/
theorem partialSplit_one_of_gens_S (alg : AbsorbAlg p V W) {e : Fin 4 → V}
    (he : LinearIndependent (ZMod p) e)
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer)
    {nt ns : ℕ} (t : Fin nt → V) (s : Fin ns → V) (hn : nt + ns = 4)
    (hgen : ∀ i, e i ∈ Submodule.span (ZMod p) (Set.range t) ⊔
      (Submodule.span (ZMod p) (Set.range s) ⊔ alg.actionKer))
    (hT : ∀ i j : Fin nt, i < j → ∀ l, alg.Γ (t l) (alg.β (t i) (t j)) = 0)
    (χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p) (hχ : χ ≠ 0)
    (hS : ∀ i j : Fin ns, i < j → ∀ l, χ (alg.Γ (s l) (alg.β (s i) (s j))) = 0)
    (hSK : ∀ i l : Fin ns, ∀ u ∈ alg.actionKer, χ (alg.Γ (s l) (alg.β (s i) u)) = 0) :
    PartialSplit alg 1 :=
  ⟨_, _, isCompl_span_range_of_gens (K := ZMod p) he hc t s hn hgen,
    trilin_eq_zero_span_range alg LinearMap.id t hT,
    Or.inr (Or.inl ⟨rfl, χ, hχ, trilin_eq_zero_span_range_sup alg χ s hS hSK⟩)⟩

/-- **Rule with `K ⊆ T₀`:** `T₀ = span t ⊔ K`, `S₀ = span s`, `χ`-split on `S₀`. -/
theorem partialSplit_one_of_gens_T (alg : AbsorbAlg p V W) {e : Fin 4 → V}
    (he : LinearIndependent (ZMod p) e)
    (hc : IsCompl (Submodule.span (ZMod p) (Set.range e)) alg.actionKer)
    {nt ns : ℕ} (t : Fin nt → V) (s : Fin ns → V) (hn : nt + ns = 4)
    (hgen : ∀ i, e i ∈ (Submodule.span (ZMod p) (Set.range t) ⊔ alg.actionKer) ⊔
      Submodule.span (ZMod p) (Set.range s))
    (hT : ∀ i j : Fin nt, i < j → ∀ l, alg.Γ (t l) (alg.β (t i) (t j)) = 0)
    (hTK : ∀ i l : Fin nt, ∀ u ∈ alg.actionKer, alg.Γ (t l) (alg.β (t i) u) = 0)
    (χ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p) (hχ : χ ≠ 0)
    (hS : ∀ i j : Fin ns, i < j → ∀ l, χ (alg.Γ (s l) (alg.β (s i) (s j))) = 0) :
    PartialSplit alg 1 :=
  ⟨_, _, isCompl_span_range_sup_of_gens (K := ZMod p) he hc t s hn hgen,
    trilin_eq_zero_span_range_sup alg LinearMap.id t hT hTK,
    Or.inr (Or.inl ⟨rfl, χ, hχ, trilin_eq_zero_span_range alg χ s hS⟩)⟩

end H4GenAssembly

end AmitClass3Rank2
